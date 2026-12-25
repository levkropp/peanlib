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
= 12 5
imp 174 7
all 175
imp 176 7
imp 173 177
all 178
all 179"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
= 70 5
imp 909 89
all 910
imp 911 89
= 326 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 330 917
all 918
all 919
all 920
* 5 584
s 922
+ 923 1
= 924 273
imp 925 89
all 926
imp 927 89
+ 278 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 266 936
imp 251 937
all 938
all 939
= 737 234
imp 941 89
all 942
imp 943 89
+ 239 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 247 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 591
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 273
imp 1000 89
all 1001
imp 1002 89
+ 278 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 266 1011
imp 996 1012
all 1013
all 1014
* 635 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 247 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 634 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 247 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 273
imp 1088 89
all 1089
imp 1090 89
+ 278 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 266 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 247 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 584
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 267 112
s 1123
+ 1124 1
+ 584 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 247 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 634 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 247 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 421 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 912
imp 1219 1225
all 1226
all 1227
all 1228
= 232 267
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 273
imp 1238 89
all 1239
imp 1240 89
+ 278 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 266 1249
imp 996 1250
all 1251
all 1252
imp 1253 1031
imp 1254 89
imp 1255 89
imp 247 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 267 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 795
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 591
* 1281 5
s 1282
= 737 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 247 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 569
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
+ 267 1
= 1329 51
imp 1330 89
all 1331
imp 1332 89
imp 1333 1218
= 112 0
imp 1335 1218
imp 1165 1250
all 1337
all 1338
= 737 1170
imp 1340 89
all 1341
imp 1342 89
+ 1175 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1339 1352
imp 1353 89
imp 1354 89
imp 247 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 1 17
= 1364 127
imp 1365 89
imp 1363 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1335 89
= 1268 17
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1372 1377
imp 1233 1378
imp 1379 89
imp 1371 1380
imp 1381 89
imp 1382 89
imp 1336 1383
imp 1384 89
imp 1385 89
imp 1334 1386
imp 1387 89
imp 1209 1265
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
all 1394
= 128 51
imp 1396 89
all 1397
imp 1398 89
= 5 0
imp 1399 1400
imp 1218 1400
imp 1265 89
imp 1209 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 232 127
imp 1409 89
all 1410
imp 1411 89
* 127 1
= 1413 5
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1219 1418
imp 1412 1419
imp 1420 89
imp 1408 1421
imp 1422 89
imp 1423 89
imp 1402 1424
imp 1425 89
imp 1426 89
imp 1401 1427
imp 1428 89
all 1389
imp 1429 1430
all 1431
all 1432
all 1433
all 1434
imp 1429 1420
all 1436
all 1437
all 1438
all 1439
imp 1209 569
all 1441
imp 1429 1442
all 1443
all 1444
all 1445
all 1446
= 113 51
imp 1448 89
all 1449
imp 1450 89
imp 1451 1400
= 0 0
imp 1453 1400
= 64 0
imp 1455 89
imp 1042 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 232 112
imp 1462 89
all 1463
imp 1464 89
imp 1453 89
imp 916 89
imp 1466 1467
imp 1465 1468
imp 1469 89
imp 1461 1470
imp 1471 89
imp 1472 89
imp 1454 1473
imp 1474 89
imp 1475 89
imp 1452 1476
imp 1477 89
imp 1478 1400
all 1479
all 1480
all 1481
imp 1429 1401
all 1483
all 1484
all 1485
all 1486
+ 584 1
= 1488 51
imp 1489 89
all 1490
imp 1491 89
imp 1492 1335
= 127 0
imp 1494 1335
v n11
* 5 1496
s 1497
+ 1498 1
= 1499 273
imp 1500 89
all 1501
imp 1502 89
+ 278 1497
= 127 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 266 1511
imp 1277 1512
all 1513
all 1514
imp 1515 1297
imp 1516 89
imp 1517 89
imp 247 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 1043 267
imp 1527 89
imp 1526 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
= 232 584
imp 1534 89
all 1535
imp 1536 89
imp 1494 89
* 584 1
= 1539 112
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1537 1545
imp 1546 89
imp 1533 1547
imp 1548 89
imp 1549 89
imp 1495 1550
imp 1551 89
imp 1552 89
imp 1493 1553
imp 1554 89
imp 1492 1400
imp 1494 1400
imp 996 1512
all 1558
all 1559
imp 1560 1031
imp 1561 89
imp 1562 89
imp 247 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
= 64 267
imp 1572 89
imp 1571 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
= 1539 5
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1538 1583
imp 1537 1584
imp 1585 89
imp 1578 1586
imp 1587 89
imp 1588 89
imp 1557 1589
imp 1590 89
imp 1591 89
imp 1556 1592
imp 1593 89
= 112 5
imp 1594 1595
imp 1555 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
imp 912 89
imp 1429 89
all 1605
imp 1606 89
imp 1607 191
all 1608
imp 1604 1609
all 1610
all 1611
imp 356 89
= 232 17
imp 1614 89
all 1615
imp 1616 89
imp 965 89
= 1 17
imp 1618 1619
imp 488 1620
all 1621
imp 1622 89
imp 1617 1623
imp 1624 89
imp 1335 1400
= 64 127
imp 1627 89
imp 1042 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1372 1467
imp 1465 1634
imp 1635 89
imp 1633 1636
imp 1637 89
imp 1638 89
imp 1626 1639
imp 1640 89
imp 1641 89
imp 1452 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1625 1647
imp 1625 89
imp 1649 191
imp 1650 89
imp 1648 1651
imp 1652 89
imp 1653 191
all 1654
imp 1613 1655
all 1656
all 1657
hyp
imp 488 89
imp 1042 1573
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1538 1467
imp 1465 1666
imp 1667 89
imp 1665 1668
imp 1669 89
imp 1670 89
imp 1557 1671
imp 1672 89
imp 1673 89
imp 1452 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1625 1679
imp 1680 1651
imp 1681 89
imp 1682 191
all 1683
imp 1660 1684
spec 1657 5 1659
spec 1685 1 1686
mp 1613 1687 1659
mp 1655 1659 1688
intro 1689
dne 1690
intro 1691
gen 1692
gen 1693
intro 1694
mp 1650 1659 1659
intro 1696
intro 1697
mp 1652 1659 1698
intro 1699
dne 1700
mp 1649 1701 1659
mp 191 1659 1702
intro 1703
imp 1209 1573
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1538 1418
imp 1412 1710
imp 1711 89
imp 1709 1712
imp 1713 89
imp 1714 89
imp 1557 1715
imp 1716 89
imp 1717 89
imp 1401 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 191
= 70 112
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 1333 1400
imp 1264 1403
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1219 1273
imp 1233 1736
imp 1737 89
imp 1735 1738
imp 1739 89
imp 1740 89
imp 1402 1741
imp 1742 89
imp 1743 89
imp 1730 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 191
all 1750
imp 1467 1751
spec 1611 5 1659
spec 1752 17 1753
mp 1729 1754 1659
spec 1724 1 1755
mp 1648 1659 1659
intro 1757
intro 1758
mp 1652 1659 1759
intro 1760
dne 1761
mp 1625 1762 1659
mp 1647 1756 1763
mp 191 1659 1764
intro 1765
mp 1649 1704 1766
intro 1767
dne 1768
intro 1769
gen 1770
intro 1771
gen 1772
gen 1773
mp 1658 1695 1774
intro 1775
imp 1399 1453
imp 1218 1453
imp 251 1100
all 1779
all 1780
imp 1781 953
imp 1782 89
imp 1783 89
imp 247 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
= 1043 112
imp 1793 89
imp 1792 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
= 1413 112
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1219 1804
imp 1412 1805
imp 1806 89
imp 1799 1807
imp 1808 89
imp 1809 89
imp 1778 1810
imp 1811 89
imp 1812 89
imp 1777 1813
imp 1814 89
imp 1333 1453
imp 1335 1453
imp 251 1250
all 1818
all 1819
imp 1820 953
imp 1821 89
imp 1822 89
imp 247 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 1628
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1372 1273
imp 1233 1837
imp 1838 89
imp 1836 1839
imp 1840 89
imp 1841 89
imp 1817 1842
imp 1843 89
imp 1844 89
imp 1816 1845
imp 1846 89
imp 1847 1218
imp 1388 1848
+ 591 1
= 1850 51
imp 1851 89
all 1852
imp 1853 89
imp 1854 1494
= 267 0
imp 1856 1494
= 169 1234
imp 1858 89
all 1859
imp 1860 89
v n12
* 5 1862
s 1863
+ 1864 1
= 1865 273
imp 1866 89
all 1867
imp 1868 89
+ 278 1863
= 127 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1869 1875
imp 1876 89
imp 266 1877
imp 1861 1878
all 1879
all 1880
s 762
* 1882 5
s 1883
= 737 1884
imp 1885 89
all 1886
imp 1887 89
* 1 1884
+ 1889 112
= 17 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
imp 1897 89
imp 1881 1898
imp 1899 89
imp 1900 89
imp 247 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
= 1043 584
imp 1910 89
imp 1909 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
= 232 591
imp 1917 89
all 1918
imp 1919 89
imp 1856 89
* 591 1
= 1922 112
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1921 1927
imp 1920 1928
imp 1929 89
imp 1916 1930
imp 1931 89
imp 1932 89
imp 1857 1933
imp 1934 89
imp 1935 89
imp 1855 1936
imp 1937 89
imp 1854 1400
imp 1856 1400
imp 996 1878
all 1941
all 1942
imp 1943 1031
imp 1944 89
imp 1945 89
imp 247 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
= 64 584
imp 1955 89
imp 1954 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
= 1922 5
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1921 1966
imp 1920 1967
imp 1968 89
imp 1961 1969
imp 1970 89
imp 1971 89
imp 1940 1972
imp 1973 89
imp 1974 89
imp 1939 1975
imp 1976 89
= 127 5
imp 1977 1978
imp 1938 1979
all 1980
all 1981
+ 762 1
= 1983 51
imp 1984 89
all 1985
imp 1986 89
imp 1987 1335
= 584 0
imp 1989 1335
v n13
* 5 1991
s 1992
+ 1993 1
= 1994 273
imp 1995 89
all 1996
imp 1997 89
+ 278 1992
= 127 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1998 2004
imp 2005 89
imp 266 2006
imp 1277 2007
all 2008
all 2009
imp 2010 1297
imp 2011 89
imp 2012 89
imp 247 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
= 1043 591
imp 2022 89
imp 2021 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
= 232 762
imp 2029 89
all 2030
imp 2031 89
imp 1989 89
* 762 1
= 2034 112
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2033 2039
imp 2032 2040
imp 2041 89
imp 2028 2042
imp 2043 89
imp 2044 89
imp 1990 2045
imp 2046 89
imp 2047 89
imp 1988 2048
imp 2049 89
imp 1987 1400
imp 1989 1400
imp 996 2007
all 2053
all 2054
imp 2055 1031
imp 2056 89
imp 2057 89
imp 247 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
= 64 591
imp 2067 89
imp 2066 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
= 2034 5
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2033 2078
imp 2032 2079
imp 2080 89
imp 2073 2081
imp 2082 89
imp 2083 89
imp 2052 2084
imp 2085 89
imp 2086 89
imp 2051 2087
imp 2088 89
imp 2089 1595
imp 2050 2090
all 2091
all 2092
all 2093
+ 795 1
= 2095 51
imp 2096 89
all 2097
imp 2098 89
imp 2099 1335
v n14
* 5 2101
s 2102
+ 2103 1
= 2104 273
imp 2105 89
all 2106
imp 2107 89
+ 278 2102
= 127 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2108 2114
imp 2115 89
imp 266 2116
imp 1277 2117
all 2118
all 2119
imp 2120 1297
imp 2121 89
imp 2122 89
imp 247 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 1528
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
= 232 795
imp 2137 89
all 2138
imp 2139 89
* 795 1
= 2141 112
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 1538 2146
imp 2140 2147
imp 2148 89
imp 2136 2149
imp 2150 89
imp 2151 89
imp 1495 2152
imp 2153 89
imp 2154 89
imp 2100 2155
imp 2156 89
imp 2099 1400
imp 996 2117
all 2159
all 2160
imp 2161 1031
imp 2162 89
imp 2163 89
imp 247 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 1573
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
= 2141 5
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 1538 2182
imp 2140 2183
imp 2184 89
imp 2177 2185
imp 2186 89
imp 2187 89
imp 1557 2188
imp 2189 89
imp 2190 89
imp 2158 2191
imp 2192 89
imp 2193 1595
imp 2157 2194
all 2195
all 2196
all 2197
all 2198
spec 1602 112 1659
spec 2199 17 2200
spec 2094 5 2201
spec 1982 1 2202
spec 1598 0 2203
spec 1849 17 2204
mp 1429 2205 1659
refl 0
law 2207
intro 2208
mp 1777 1659 2209
mp 1778 1659 2209
imp 251 1012
all 2212
all 2213
imp 2214 291
imp 2215 89
imp 2216 89
imp 247 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
* 51 17
= 2226 17
imp 2227 89
imp 2225 2228
imp 2229 89
spec 1797 51 1659
spec 302 112 1659
mp 2225 1659 2232
spec 56 17 1659
mp 2227 2233 2234
intro 2235
mp 2230 2231 2236
intro 2237
mp 1799 1659 2238
intro 1659
intro 2240
mp 1806 2239 2241
intro 2242
mp 1809 2211 2243
intro 2244
mp 1812 2210 2245
intro 2246
mp 1815 2206 2247
mp 1400 1659 2248
intro 2249
gen 2250
mp 1606 1659 2251
intro 2252
dne 2253
intro 2254
gen 2255
intro 2256
gen 2257
gen 2258
mp 1612 1776 2259
intro 2260
imp 1492 89
= 25 127
imp 2263 89
all 2264
imp 2265 89
= 1329 5
imp 2267 89
all 2268
imp 2269 89
= 8 267
imp 2271 89
all 2272
imp 2273 89
= 127 1
imp 2274 2275
imp 2270 2276
spec 214 112 1659
spec 2277 5 2278
= 59 584
imp 2280 89
all 2281
imp 2282 89
imp 1526 2283
all 2284
imp 2285 1314
imp 1314 2285
imp 2287 89
imp 2286 2288
imp 1571 1572
all 2290
imp 1165 1878
all 2292
all 2293
imp 2294 1352
imp 2295 89
imp 2296 89
imp 247 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 1955
all 2306
= 59 591
imp 2308 89
all 2309
imp 2310 89
imp 1909 2311
all 2312
= 1329 112
imp 2314 89
all 2315
imp 2316 89
imp 2313 2317
imp 2317 2313
imp 2319 89
imp 2318 2320
imp 2321 89
imp 1966 2322
imp 2307 2323
imp 1921 2324
imp 1920 2325
imp 2066 2067
all 2327
= 169 1496
imp 2329 89
all 2330
imp 2331 89
imp 2332 2007
all 2333
all 2334
s 795
* 2336 5
s 2337
= 737 2338
imp 2339 89
all 2340
imp 2341 89
* 1 2338
+ 2343 112
= 17 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
imp 2342 2349
imp 2350 89
imp 2351 89
imp 2335 2352
imp 2353 89
imp 2354 89
imp 247 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
= 59 762
imp 2364 89
all 2365
imp 2366 89
imp 2363 2367
all 2368
= 1488 17
imp 2370 89
all 2371
imp 2372 89
imp 2369 2373
imp 2373 2369
imp 2375 89
imp 2374 2376
imp 2377 89
imp 2078 2378
imp 2328 2379
imp 2033 2380
imp 2032 2381
all 2382
imp 2172 1265
all 2384
= 169 1862
imp 2386 89
all 2387
imp 2388 89
imp 2389 2117
all 2390
all 2391
s 1234
* 2393 5
s 2394
= 737 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 112
= 17 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
imp 2408 89
imp 2392 2409
imp 2410 89
imp 2411 89
imp 247 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 569
all 2421
= 1850 17
imp 2423 89
all 2424
imp 2425 89
imp 2422 2426
imp 2426 2422
imp 2428 89
imp 2427 2429
imp 2430 89
imp 2182 2431
imp 2385 2432
imp 1219 2433
imp 2140 2434
all 2435
all 2436
= 232 1234
imp 2438 89
all 2439
imp 2440 89
v n15
* 5 2442
s 2443
+ 2444 1
= 2445 273
imp 2446 89
all 2447
imp 2448 89
+ 278 2443
= 127 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2449 2455
imp 2456 89
imp 266 2457
imp 996 2458
all 2459
all 2460
imp 2461 1031
imp 2462 89
imp 2463 89
imp 247 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 1265
all 2473
* 1234 1
= 2475 5
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 1277 2458
all 2481
all 2482
imp 2483 1297
imp 2484 89
imp 2485 89
imp 247 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 569
all 2495
imp 2496 1314
imp 1314 2496
imp 2498 89
imp 2497 2499
imp 2500 89
imp 2480 2501
imp 2474 2502
imp 1219 2503
imp 2441 2504
all 2505
all 2506
all 2507
spec 1327 267 1659
spec 2508 112 2509
spec 2437 127 2510
spec 2383 5 2511
spec 2326 1 2512
= 1850 5
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
= 7 591
imp 2519 89
all 2520
imp 2521 89
imp 2518 2522
spec 631 267 1659
spec 2523 51 2524
mp 2262 2525 1659
mp 1537 2513 2526
mp 1538 2527 1659
imp 1854 1218
imp 1856 1218
imp 2305 1956
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 1969
imp 2536 89
imp 2537 89
imp 2530 2538
imp 2539 89
imp 2540 89
imp 2529 2541
imp 2542 89
imp 2543 2307
imp 2089 2328
all 2545
imp 2172 1403
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 1219 2182
imp 2140 2552
imp 2553 89
imp 2551 2554
imp 2555 89
imp 2556 89
imp 1402 2557
imp 2558 89
imp 2559 89
imp 2158 2560
imp 2561 89
imp 2562 2385
all 2563
all 2564
spec 1434 267 1659
spec 2565 127 2566
spec 2546 5 2567
spec 2544 1 2568
mp 1594 2569 1659
mp 2291 2528 2570
imp 2543 1968
imp 2089 2080
all 2573
imp 2562 2553
all 2575
all 2576
spec 1439 267 1659
spec 2577 127 2578
spec 2574 5 2579
spec 2572 1 2580
mp 1594 2581 1659
mp 1537 2582 2526
mp 1538 2583 1659
mp 1583 2571 2584
mp 2286 1659 1659
intro 2586
intro 2587
mp 2289 2585 2588
intro 2589
dne 2590
imp 1909 1956
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 1969
imp 2597 89
imp 2598 89
imp 1857 2599
imp 2600 89
imp 2601 89
imp 1855 2602
imp 2603 89
imp 2604 2313
imp 2066 2367
all 2606
imp 2089 2607
all 2608
imp 2172 569
all 2610
imp 2562 2611
all 2612
all 2613
spec 1446 267 1659
spec 2614 127 2615
spec 2609 112 2616
spec 2605 17 2617
mp 1555 2618 1659
mp 2285 2591 2619
mp 1314 2279 2620
imp 1571 2283
all 2622
imp 2623 2266
imp 2266 2623
imp 2625 89
imp 2624 2626
imp 1526 1527
all 2628
imp 1909 1955
all 2630
imp 2305 2311
all 2632
= 113 267
imp 2634 89
all 2635
imp 2636 89
imp 2633 2637
imp 2637 2633
imp 2639 89
imp 2638 2640
imp 2641 89
imp 1966 2642
imp 2631 2643
imp 1921 2644
imp 1920 2645
imp 2021 2367
all 2647
imp 2648 1314
imp 1314 2648
imp 2650 89
imp 2649 2651
imp 2652 89
imp 2078 2653
imp 2328 2654
imp 2033 2655
imp 2032 2656
all 2657
imp 1861 2117
all 2659
all 2660
imp 2661 1898
imp 2662 89
imp 2663 89
imp 247 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 569
all 2673
= 1329 17
imp 2675 89
all 2676
imp 2677 89
imp 2674 2678
imp 2678 2674
imp 2680 89
imp 2679 2681
imp 2682 89
imp 2182 2683
imp 2385 2684
imp 1219 2685
imp 2140 2686
all 2687
all 2688
spec 2508 5 2509
spec 2689 127 2690
spec 2658 112 2691
spec 2646 17 2692
mp 1537 2693 2526
mp 1538 2694 1659
imp 2604 2631
spec 2546 112 2567
spec 2696 17 2697
mp 1555 2698 1659
mp 2629 2695 2699
imp 2604 1968
spec 2574 112 2579
spec 2701 17 2702
mp 1555 2703 1659
mp 1537 2704 2526
mp 1538 2705 1659
mp 1544 2700 2706
mp 2624 1659 1659
intro 2708
intro 2709
mp 2627 2707 2710
intro 2711
dne 2712
imp 2543 2633
spec 2609 5 2616
spec 2714 1 2715
mp 1594 2716 1659
mp 2623 2713 2717
mp 2266 2621 2718
mp 1595 1659 2719
intro 2720
imp 1571 1456
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 1466 1583
imp 1537 2727
imp 2728 89
imp 2726 2729
imp 2730 89
imp 2731 89
imp 1454 2732
imp 2733 89
imp 2734 89
imp 1556 2735
imp 2736 89
imp 1453 1218
imp 2305 1456
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 1466 1966
imp 1920 2744
imp 2745 89
imp 2743 2746
imp 2747 89
imp 2748 89
imp 2738 2749
imp 2750 89
imp 2751 89
imp 2529 2752
imp 2753 89
imp 2754 1218
imp 2066 1456
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 1466 2078
imp 2032 2761
imp 2762 89
imp 2760 2763
imp 2764 89
imp 2765 89
imp 1454 2766
imp 2767 89
imp 2768 89
imp 2051 2769
imp 2770 89
imp 2771 1400
all 2772
spec 1481 267 1659
spec 2773 5 2774
spec 2755 1 2775
imp 191 1218
= 1364 5
imp 2778 89
imp 2305 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
= 1922 17
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 192 2789
imp 1920 2790
imp 2791 89
imp 2784 2792
imp 2793 89
imp 2794 89
imp 2777 2795
imp 2796 89
imp 2797 89
imp 2529 2798
imp 2799 89
subst 2800 127 0 1659 1659
mp 2737 2776 2801
refl 5
law 2803
subst 1619 5 0 2802 2804
imp 1453 1335
= 1043 0
imp 2807 89
imp 1526 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 1466 1544
imp 1537 2814
imp 2815 89
imp 2813 2816
imp 2817 89
imp 2818 89
imp 2806 2819
imp 2820 89
imp 2821 89
imp 1493 2822
imp 2823 89
imp 1453 1494
imp 1909 1456
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 2746
imp 2831 89
imp 2832 89
imp 2825 2833
imp 2834 89
imp 2835 89
imp 1855 2836
imp 2837 89
imp 2838 1494
spec 2773 112 2774
spec 2839 17 2840
imp 191 1494
* 1 127
= 2843 5
imp 2844 89
imp 1909 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
= 1922 127
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 192 2855
imp 1920 2856
imp 2857 89
imp 2850 2858
imp 2859 89
imp 2860 89
imp 2842 2861
imp 2862 89
imp 2863 89
imp 1855 2864
imp 2865 89
subst 2866 127 0 1659 1659
mp 2824 2841 2867
subst 2275 0 5 2805 2868
mp 1595 1659 2869
intro 2870
mp 1538 2721 2871
intro 2872
dne 2873
mp 1595 1659 2874
intro 2875
imp 2543 2529
imp 2089 2051
all 2878
imp 2562 2158
all 2880
all 2881
spec 1486 267 1659
spec 2882 127 2883
spec 2879 5 2884
spec 2877 1 2885
mp 1594 2886 1659
mp 1492 2887 1659
subst 1619 5 0 2888 2804
imp 2604 1855
spec 2879 112 2884
spec 2890 17 2891
mp 1555 2892 1659
mp 1492 2893 1659
subst 2275 0 5 2889 2894
mp 1595 1659 2895
intro 2896
mp 2262 2876 2897
intro 2898
dne 2899
intro 2900
intro 2901
gen 2902
gen 2903
gen 2904
gen 2905
gen 2906
gen 2907
mp 1603 2261 2908
intro 2909
mp 1399 1659 1659
intro 2911
mp 1420 1659 1659
intro 2913
intro 2914
mp 1422 1659 2915
intro 2916
dne 2917
mp 1420 2912 2918
intro 2919
mp 1408 1659 1659
intro 2921
intro 2922
mp 1422 1659 2923
intro 2924
dne 2925
mp 1408 2920 2926
intro 2927
mp 1423 1659 1659
intro 2929
intro 2930
mp 1425 1659 2931
intro 2932
dne 2933
mp 1423 2928 2934
intro 2935
mp 1402 1659 1659
intro 2937
intro 2938
mp 1425 1659 2939
intro 2940
dne 2941
mp 1402 2936 2942
intro 2943
mp 1426 1659 1659
intro 2945
intro 2946
mp 1428 1659 2947
intro 2948
dne 2949
mp 1426 2944 2950
intro 2951
mp 1401 1659 1659
intro 2953
intro 2954
mp 1428 1659 2955
intro 2956
dne 2957
mp 1401 2952 2958
intro 2959
mp 1429 2960 1659
intro 2961
intro 2962
gen 2963
gen 2964
gen 2965
gen 2966
mp 1487 2910 2967
intro 2968
mp 1453 1659 2208
intro 2970
mp 1469 1659 1659
intro 2972
intro 2973
mp 1471 1659 2974
intro 2975
dne 2976
mp 1469 2971 2977
intro 2978
mp 1461 1659 1659
intro 2980
intro 2981
mp 1471 1659 2982
intro 2983
dne 2984
mp 1461 2979 2985
intro 2986
mp 1472 1659 1659
intro 2988
intro 2989
mp 1474 1659 2990
intro 2991
dne 2992
mp 1472 2987 2993
intro 2994
mp 1454 1659 1659
intro 2996
intro 2997
mp 1474 1659 2998
intro 2999
dne 3000
mp 1454 2995 3001
intro 3002
mp 1475 1659 1659
intro 3004
intro 3005
mp 1477 1659 3006
intro 3007
dne 3008
mp 1475 3003 3009
intro 3010
mp 1452 1659 1659
intro 3012
intro 3013
mp 1477 1659 3014
intro 3015
dne 3016
mp 1452 3011 3017
intro 3018
mp 1478 3019 1659
intro 3020
gen 3021
gen 3022
gen 3023
mp 1482 2969 3024
intro 3025
spec 567 5 1659
imp 1363 1365
imp 1555 3028
= 1364 584
imp 3030 89
imp 1909 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 1921 2789
imp 1920 3037
imp 3038 89
imp 3036 3039
imp 3040 89
imp 3041 89
imp 1857 3042
imp 3043 89
imp 3044 89
imp 1855 3045
imp 3046 89
imp 1526 1572
imp 3047 3048
all 3049
imp 1987 1218
imp 1989 1218
imp 1165 2007
all 3053
all 3054
imp 3055 1352
imp 3056 89
imp 3057 89
imp 247 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
= 1364 591
imp 3067 89
imp 3066 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
= 2034 17
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 2033 3078
imp 2032 3079
imp 3080 89
imp 3073 3081
imp 3082 89
imp 3083 89
imp 3052 3084
imp 3085 89
imp 3086 89
imp 3051 3087
imp 3088 89
imp 1954 1955
imp 3089 3090
all 3091
all 3092
imp 2099 1218
imp 1165 2117
all 3095
all 3096
imp 3097 1352
imp 3098 89
imp 3099 89
imp 247 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 1366
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
= 2141 17
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 1372 3118
imp 2140 3119
imp 3120 89
imp 3113 3121
imp 3122 89
imp 3123 89
imp 1336 3124
imp 3125 89
imp 3126 89
imp 3094 3127
imp 3128 89
imp 2066 1265
imp 3129 3130
all 3131
all 3132
all 3133
spec 1394 127 1659
spec 3134 112 3135
spec 3093 17 3136
spec 3050 5 3137
spec 3029 1 3138
mp 1388 3139 1659
mp 1209 3140 1659
mp 1265 3027 3141
intro 3142
intro 3143
gen 3144
intro 3145
gen 3146
gen 3147
gen 3148
gen 3149
mp 1447 3026 3150
intro 3151
mp 1412 1659 1659
mp 1219 3153 1659
intro 3154
mp 1420 3155 2918
intro 3156
mp 1408 3157 2926
intro 3158
mp 1423 3159 2934
intro 3160
mp 1402 3161 2942
intro 3162
mp 1426 3163 2950
intro 3164
mp 1401 3165 2958
intro 3166
mp 1429 3167 1659
intro 3168
intro 3169
intro 3170
gen 3171
gen 3172
gen 3173
gen 3174
mp 1440 3152 3175
intro 3176
intro 3141
gen 3178
intro 3179
gen 3180
gen 3181
gen 3182
gen 3183
mp 1435 3177 3184
intro 3185
* 5 17
= 3187 127
imp 1339 1184
imp 3189 89
imp 3190 89
imp 247 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
= 634 1283
imp 3200 89
all 3201
imp 3202 89
+ 1288 127
= 17 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
imp 3211 89
imp 1515 3212
imp 3213 89
imp 3214 89
imp 247 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 1526 104
imp 3223 3224
= 634 1884
imp 3226 89
all 3227
imp 3228 89
+ 1889 127
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3229 3235
imp 3236 89
imp 3237 89
imp 1881 3238
imp 3239 89
imp 3240 89
imp 247 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 1909 104
imp 3249 3250
all 3251
imp 2055 1067
imp 3253 89
imp 3254 89
imp 247 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 2066 104
imp 3263 3264
all 3265
all 3266
spec 1083 267 1659
spec 3267 112 3268
spec 3252 1 3269
spec 3225 5 3270
mp 1363 3271 1659
mp 3199 3272 1659
subst 1527 1 5 3273 1659
intro 3274
mp 1365 1659 1659
intro 3276
intro 3277
mp 1367 1659 3278
intro 3279
dne 3280
mp 1365 3275 3281
intro 3282
mp 1363 1659 1659
intro 3284
intro 3285
mp 1367 1659 3286
intro 3287
dne 3288
mp 1363 3283 3289
intro 3290
mp 1368 3291 1659
mp 3188 1659 3292
intro 3293
gen 3294
mp 1370 1659 3295
intro 3296
dne 3297
intro 3298
mp 1379 1659 1659
intro 3300
intro 3301
mp 1381 1659 3302
intro 3303
dne 3304
mp 1379 3299 3305
intro 3306
mp 1371 1659 1659
intro 3308
intro 3309
mp 1381 1659 3310
intro 3311
dne 3312
mp 1371 3307 3313
intro 3314
mp 1382 1659 1659
intro 3316
intro 3317
mp 1384 1659 3318
intro 3319
dne 3320
mp 1382 3315 3321
intro 3322
mp 1336 1659 1659
intro 3324
intro 3325
mp 1384 1659 3326
intro 3327
dne 3328
mp 1336 3323 3329
intro 3330
mp 1385 1659 1659
intro 3332
intro 3333
mp 1387 1659 3334
intro 3335
dne 3336
mp 1385 3331 3337
intro 3338
mp 1334 1659 1659
intro 3340
intro 3341
mp 1387 1659 3342
intro 3343
dne 3344
mp 1334 3339 3345
intro 3346
mp 1388 3347 1659
intro 3348
intro 3349
gen 3350
gen 3351
gen 3352
gen 3353
gen 3354
mp 1395 3186 3355
intro 3356
imp 1264 89
all 3358
imp 755 1512
all 3360
all 3361
imp 3362 849
imp 3363 89
imp 3364 89
imp 247 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
spec 907 127 1659
spec 3376 5 3377
imp 1861 1512
all 3379
all 3380
imp 3381 1898
imp 3382 89
imp 3383 89
imp 247 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 755 1878
all 3395
all 3396
imp 3397 849
imp 3398 89
imp 3399 89
imp 247 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
spec 907 267 1659
spec 3411 127 3412
* 17 591
* 3414 1
= 3415 267
imp 3416 89
all 3417
imp 3418 89
* 17 112
= 3415 3420
imp 3421 89
all 3422
imp 3423 89
imp 1400 89
* 112 762
* 3426 1
= 3427 148
imp 3428 89
all 3429
imp 3430 89
imp 3431 2077
imp 1219 3432
* 146 1
* 127 5
= 3434 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 912
imp 1372 3440
all 3441
spec 1228 5 1659
spec 3442 584 3443
spec 3433 17 3444
= 267 1
subst 1619 5 0 1659 2804
spec 49 17 1659
subst 2807 0 5 3447 3448
= 1 3420
refl 3187
law 3451
subst 3450 3187 127 1659 3452
subst 3446 3187 0 3449 3453
mp 1494 1659 3454
intro 3455
mp 3425 3445 3456
= 3427 5
imp 3458 89
all 3459
imp 3460 89
subst 3461 127 3187 3453 1659
mp 3424 3457 3462
mp 1926 1659 3463
intro 3464
= 3415 5
imp 3466 89
all 3467
imp 3468 89
= 3427 17
imp 3470 89
all 3471
imp 3472 89
imp 912 3461
imp 3473 3474
* 127 795
* 3476 1
= 3477 17
imp 3478 89
all 3479
imp 3480 89
= 3477 5
imp 3482 89
all 3483
imp 3484 89
imp 912 3485
imp 3481 3486
all 3487
spec 920 922 1659
spec 3488 1 3489
spec 3475 127 3490
= 169 1882
imp 3492 89
all 3493
imp 3494 89
imp 3495 1512
all 3496
all 3497
s 3476
+ 3499 1
s 861
* 3501 5
s 3502
= 3500 3503
imp 3504 89
all 3505
imp 3506 89
* 1 3503
+ 3508 3476
= 17 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3507 3514
imp 3515 89
imp 3516 89
imp 3498 3517
imp 3518 89
imp 3519 89
imp 247 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
= 634 584
imp 3529 89
all 3530
imp 3531 89
+ 635 1
= 3533 591
imp 3534 89
all 3535
imp 3536 89
= 169 2336
imp 3538 89
all 3539
imp 3540 89
imp 3541 1878
all 3542
all 3543
* 267 1234
s 3545
+ 3546 1
s 1281
* 3548 5
s 3549
= 3547 3550
imp 3551 89
all 3552
imp 3553 89
* 1 3550
+ 3555 3545
= 17 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3554 3561
imp 3562 89
imp 3563 89
imp 3544 3564
imp 3565 89
imp 3566 89
imp 247 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 2332 1878
all 3576
all 3577
imp 3578 2352
imp 3579 89
imp 3580 89
imp 247 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 3461
imp 3575 3590
imp 3537 3591
+ 861 1
= 3593 762
imp 3594 89
all 3595
imp 3596 89
= 169 2393
imp 3598 89
all 3599
imp 3600 89
imp 3601 2007
all 3602
all 3603
s 1882
* 3605 5
s 3606
= 634 3607
imp 3608 89
all 3609
imp 3610 89
* 1 3607
+ 3612 127
= 17 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3611 3618
imp 3619 89
imp 3620 89
imp 3604 3621
imp 3622 89
imp 3623 89
imp 247 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 2389 2007
all 3633
all 3634
imp 3635 2409
imp 3636 89
imp 3637 89
imp 247 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 912
imp 3632 3647
imp 3597 3648
all 3649
+ 1281 1
= 3651 112
imp 3652 89
all 3653
imp 3654 89
s 1496
= 169 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 2117
all 3661
all 3662
s 2336
* 3664 5
s 3665
= 634 3666
imp 3667 89
all 3668
imp 3669 89
* 1 3666
+ 3671 127
= 17 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3670 3677
imp 3678 89
imp 3679 89
imp 3663 3680
imp 3681 89
imp 3682 89
imp 247 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 2172 912
imp 3691 3692
imp 3655 3693
all 3694
all 3695
imp 1165 2458
all 3697
all 3698
imp 3699 1184
imp 3700 89
imp 3701 89
imp 247 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 2472 912
imp 3710 3711
imp 132 3712
all 3713
all 3714
all 3715
spec 1216 584 1659
spec 3716 371 3717
spec 3696 267 3718
spec 3650 922 3719
spec 3592 1 3720
= 1488 127
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
spec 2523 112 2524
mp 3726 3727 1659
mp 3532 3721 3728
imp 1165 1512
all 3730
all 3731
imp 3732 1184
imp 3733 89
imp 3734 89
imp 247 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 1277 1878
all 3744
all 3745
imp 3746 1297
imp 3747 89
imp 3748 89
imp 247 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
* 112 1234
s 3758
+ 3759 1
= 3760 3550
imp 3761 89
all 3762
imp 3763 89
+ 3555 3758
= 17 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 3764 3770
imp 3771 89
imp 3772 89
imp 3544 3773
imp 3774 89
imp 3775 89
imp 247 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3757 3784
imp 755 2007
all 3786
all 3787
imp 3788 849
imp 3789 89
imp 3790 89
imp 247 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 865 2007
all 3800
all 3801
* 112 1496
s 3803
+ 3804 1
= 3805 874
imp 3806 89
all 3807
imp 3808 89
+ 879 3803
= 17 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
imp 3817 89
imp 3802 3818
imp 3819 89
imp 3820 89
imp 247 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3799 3829
all 3830
spec 902 584 1659
spec 3831 112 3832
spec 3785 5 3833
mp 3743 3834 1659
mp 3528 3729 3835
mp 3392 3836 1659
mp 3469 3491 3837
imp 3589 2283
spec 3839 1 1659
mp 3392 3840 1659
mp 440 3838 3841
mp 3419 3465 3842
intro 3843
imp 3757 1527
spec 3845 5 1659
mp 3743 3846 1659
mp 3188 3844 3847
mp 89 1659 3848
intro 3849
gen 3850
mp 3394 3413 3851
intro 3852
dne 3853
mp 89 1659 3854
intro 3855
gen 3856
mp 3359 3378 3857
intro 3858
dne 3859
intro 3860
dne 3861
intro 3862
mp 1315 1659 3863
imp 3732 1352
imp 3865 89
imp 3866 89
imp 247 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
spec 3411 17 3412
= 70 267
imp 3879 89
all 3880
imp 3881 89
= 1413 17
imp 3883 89
all 3884
imp 3885 89
imp 912 1417
imp 3886 3887
all 3888
spec 920 5 1659
spec 3889 1 3890
spec 918 127 3891
imp 3381 3238
imp 3893 89
imp 3894 89
imp 247 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
= 1850 267
imp 3904 89
all 3905
imp 3906 89
= 3533 2338
imp 3908 89
all 3909
imp 3910 89
+ 2343 267
= 17 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3911 3917
imp 3918 89
imp 3919 89
imp 3578 3920
imp 3921 89
imp 3922 89
imp 247 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3757 916
imp 3931 3932
imp 3907 3933
= 1983 584
imp 3935 89
all 3936
imp 3937 89
= 634 2395
imp 3939 89
all 3940
imp 3941 89
+ 2400 127
= 17 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3942 3948
imp 3949 89
imp 3950 89
imp 3635 3951
imp 3952 89
imp 3953 89
imp 247 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 1861 2007
all 3963
all 3964
imp 3965 1898
imp 3966 89
imp 3967 89
imp 247 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 912
imp 3962 3977
imp 3938 3978
all 3979
= 2095 112
imp 3981 89
all 3982
imp 3983 89
= 169 1991
imp 3985 89
all 3986
imp 3987 89
imp 3988 2117
all 3989
all 3990
* 3656 5
s 3992
= 634 3993
imp 3994 89
all 3995
imp 3996 89
* 1 3993
+ 3998 127
= 17 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3997 4004
imp 4005 89
imp 4006 89
imp 3991 4007
imp 4008 89
imp 4009 89
imp 247 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 3692
imp 3984 4019
all 4020
all 4021
spec 3716 267 3717
spec 4022 112 4023
spec 3980 5 4024
spec 3934 1 4025
mp 3725 4026 1659
mp 3903 4027 1659
mp 3875 4028 1659
mp 912 3892 4029
spec 438 17 1659
spec 3845 1 1659
mp 3875 4032 1659
mp 1365 4031 4033
intro 4034
mp 440 4030 4035
mp 3882 1659 4036
intro 4037
gen 4038
mp 3877 3878 4039
intro 4040
dne 4041
intro 4042
gen 4043
intro 4044
mp 1316 3864 4045
intro 4046
intro 4047
intro 4048
intro 4049
intro 4050
gen 4051
gen 4052
gen 4053
gen 4054
gen 4055
mp 1328 3357 4056
intro 4057
spec 328 1 1659
= 127 193
imp 4060 89
all 4061
spec 198 112 1659
mp 1372 4063 1659
= 148 17
* 148 193
= 4066 220
* 146 193
* 112 193
= 4068 4069
= 146 112
imp 4070 4071
* 1123 193
= 4073 221
= 1123 5
imp 4074 4075
all 4076
spec 229 148 1659
spec 4077 17 4078
spec 4072 1 4079
= 3434 326
* 146 267
= 4082 1
* 127 112
* 4084 5
* 17 127
* 267 127
* 4087 17
= 4088 1
* 1 267
= 1268 4090
spec 66 127 1659
spec 4091 17 4092
subst 4089 146 4086 4093 1659
* 112 127
* 5 4095
= 1 4088
* 4095 5
* 127 267
* 4099 17
= 4100 1
* 5 127
* 112 4102
* 17 267
* 127 4104
= 4105 1
* 5 112
* 4107 127
* 4086 1
* 17 1413
= 4109 4110
* 148 1
* 112 59
= 4112 4113
all 4114
spec 86 5 1659
spec 4115 112 4116
spec 4111 127 4117
* 148 127
= 4082 4090
= 1413 2843
spec 66 112 1659
spec 4121 5 4122
refl 4119
law 4124
subst 4120 148 4107 4123 4125
= 1 4082
* 127 70
= 3434 4128
* 267 5
* 4130 1
* 267 59
= 4131 4132
all 4133
spec 86 112 1659
spec 4134 5 4135
spec 4129 127 4136
subst 4127 4119 4103 4137 4125
subst 4106 4119 4108 4126 4138
subst 4106 4108 4096 4118 4139
* 112 3435
* 267 17
* 127 4142
= 4143 1413
spec 4091 5 4092
refl 4141
law 4146
subst 4144 3435 4102 4145 4147
* 4099 1
* 127 1268
= 4149 4150
spec 4134 127 4135
spec 4151 5 4152
subst 4101 4141 4103 4148 4153
subst 4101 4103 4096 4140 4154
= 4088 1364
spec 4091 112 4092
refl 4085
law 4158
subst 4156 4084 4095 4157 4159
subst 4089 4098 4096 4155 4160
subst 4097 4085 4096 4161 4159
subst 4083 4108 4096 4118 4126
subst 4083 4096 4085 4162 4163
subst 4083 4085 4086 4094 4164
subst 4081 127 193 1659 4165
mp 4067 4080 4166
mp 4065 1659 4167
intro 4168
gen 4169
mp 4062 4064 4170
intro 4171
dne 4172
mp 909 4059 4173
intro 4174
mp 330 1659 4175
intro 4176
gen 4177
mp 1223 1659 4178
intro 4179
dne 4180
intro 4181
intro 4182
gen 4183
gen 4184
gen 4185
mp 1229 4058 4186
intro 4187
spec 3411 1 3412
= 3533 1283
imp 4190 89
all 4191
imp 4192 89
+ 1288 267
= 17 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4193 4199
imp 4200 89
imp 4201 89
imp 1515 4202
imp 4203 89
imp 4204 89
imp 247 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
* 584 112
s 4214
+ 4215 1
= 4216 1283
imp 4217 89
all 4218
imp 4219 89
+ 1288 4214
= 17 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4220 4226
imp 4227 89
imp 4228 89
imp 1515 4229
imp 4230 89
imp 4231 89
imp 247 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
* 591 127
s 4241
+ 4242 1
= 4243 1884
imp 4244 89
all 4245
imp 4246 89
+ 1889 4241
= 17 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4247 4253
imp 4254 89
imp 4255 89
imp 1881 4256
imp 4257 89
imp 4258 89
imp 247 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
= 3435 1
imp 1909 4268
imp 4267 4269
= 634 2338
imp 4271 89
all 4272
imp 4273 89
+ 2343 127
= 17 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4274 4280
imp 4281 89
imp 4282 89
imp 2335 4283
imp 4284 89
imp 4285 89
imp 247 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 2363 104
imp 4294 4295
all 4296
imp 2161 1067
imp 4298 89
imp 4299 89
imp 247 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 2172 104
imp 4308 4309
all 4310
all 4311
spec 1083 584 1659
spec 4312 127 4313
spec 4297 326 4314
spec 4270 17 4315
imp 583 1878
all 4317
all 4318
* 371 5
s 4320
= 4243 4321
imp 4322 89
all 4323
imp 4324 89
* 1 4321
+ 4326 4241
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4325 4332
imp 4333 89
imp 4334 89
imp 4319 4335
imp 4336 89
imp 4337 89
imp 247 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
+ 1496 591
= 169 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 1878
all 4352
all 4353
* 591 112
s 4355
+ 4356 1
+ 795 267
s 4358
* 4359 5
s 4360
= 4357 4361
imp 4362 89
all 4363
imp 4364 89
* 1 4361
+ 4366 4355
= 17 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 4365 4372
imp 4373 89
imp 4374 89
imp 4354 4375
imp 4376 89
imp 4377 89
imp 247 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 1954 4386
+ 1862 584
= 169 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 2007
all 4393
all 4394
* 762 112
s 4396
+ 4397 1
+ 1234 127
s 4399
* 4400 5
s 4401
= 4398 4402
imp 4403 89
all 4404
imp 4405 89
* 1 4402
+ 4407 4396
= 17 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4406 4413
imp 4414 89
imp 4415 89
imp 4395 4416
imp 4417 89
imp 4418 89
imp 247 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 3799 4427
all 4428
= 3593 1884
imp 4430 89
all 4431
imp 4432 89
+ 1889 584
= 17 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4433 4439
imp 4440 89
imp 4441 89
imp 3381 4442
imp 4443 89
imp 4444 89
imp 247 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 755 2117
all 4454
all 4455
imp 4456 849
imp 4457 89
imp 4458 89
imp 247 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
+ 1991 584
= 169 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 2117
all 4473
all 4474
+ 1496 127
s 4476
* 4477 5
s 4478
= 1125 4479
imp 4480 89
all 4481
imp 4482 89
* 1 4479
+ 4484 1123
= 17 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4483 4490
imp 4491 89
imp 4492 89
imp 4475 4493
imp 4494 89
imp 4495 89
imp 247 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4467 4504
all 4505
all 4506
imp 3589 4507
imp 755 2458
all 4509
all 4510
imp 4511 849
imp 4512 89
imp 4513 89
imp 247 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 1119 2458
all 4523
all 4524
imp 4525 1143
imp 4526 89
imp 4527 89
imp 247 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4522 4536
all 4537
all 4538
imp 3799 4539
all 4540
spec 1160 584 1659
spec 4541 267 4542
spec 4508 112 4543
mp 4453 4544 1659
spec 4429 5 4545
spec 4387 1 4546
mp 3373 4547 1659
subst 4346 547 127 1659 4548
mp 4240 4316 4549
mp 4213 4550 1659
= 326 326
= 1413 3435
imp 4553 89
spec 4554 1 1659
refl 326
law 4556
mp 4552 4555 4557
intro 4558
subst 1272 326 17 4551 4559
mp 1803 1659 4560
intro 4561
gen 4562
mp 3375 4189 4563
intro 4564
dne 4565
mp 330 1659 4566
intro 4567
gen 4568
mp 131 1659 4569
intro 4570
dne 4571
intro 4572
intro 4573
intro 4574
gen 4575
gen 4576
gen 4577
gen 4578
gen 4579
mp 1217 4188 4580
intro 4581
imp 865 1100
all 4583
all 4584
imp 4585 981
imp 4586 89
imp 4587 89
imp 247 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
+ 762 861
= 169 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 1100
all 4602
all 4603
+ 584 633
s 4605
* 4606 5
s 4607
= 1125 4608
imp 4609 89
all 4610
imp 4611 89
* 1 4608
+ 4613 1123
= 17 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4612 4619
imp 4620 89
imp 4621 89
imp 4604 4622
imp 4623 89
imp 4624 89
imp 247 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4596 4633
all 4634
imp 1156 4635
all 4636
imp 2214 953
imp 4638 89
imp 4639 89
imp 247 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
+ 591 0
= 169 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 1012
all 4654
all 4655
s 4084
+ 4657 1
+ 267 0
s 4659
* 4660 5
s 4661
= 4658 4662
imp 4663 89
all 4664
imp 4665 89
* 1 4662
+ 4667 4084
= 17 4668
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 4666 4673
imp 4674 89
imp 4675 89
imp 4656 4676
imp 4677 89
imp 4678 89
imp 247 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4648 4687
all 4688
ind 1156
+ 762 0
= 169 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 1100
all 4696
all 4697
+ 584 0
s 4699
* 4700 5
s 4701
= 737 4702
imp 4703 89
all 4704
imp 4705 89
* 1 4702
+ 4707 112
= 17 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4706 4713
imp 4714 89
imp 4715 89
imp 4698 4716
imp 4717 89
imp 4718 89
imp 247 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
= 1 69
= 70 17
= 1 5
imp 1792 965
spec 967 112 1659
spec 4731 1 4732
mp 4648 4733 1659
refl 1
law 4735
subst 4730 1 51 4734 4736
spec 53 5 1659
subst 4729 51 1 4737 4738
refl 59
law 4740
subst 4728 59 5 4739 4741
imp 583 1100
all 4743
all 4744
= 3533 4321
imp 4746 89
all 4747
imp 4748 89
+ 4326 267
= 17 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
imp 4757 89
imp 4745 4758
imp 4759 89
imp 4760 89
imp 247 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
+ 17 0
+ 112 0
= 1 4771
add0 17
law 4773
refl 4770
law 4775
subst 4772 4770 17 4774 4776
subst 4769 17 4770 4777 1659
subst 4727 5 59 4742 4778
intro 4779
gen 4780
mp 4689 4690 4781
= 5 4090
imp 4783 89
imp 1264 4784
imp 4785 89
imp 4786 89
all 4787
= 169 1281
imp 4789 89
all 4790
imp 4791 89
imp 4792 1250
all 4793
all 4794
s 635
* 4796 5
s 4797
= 737 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 112
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
imp 4811 89
imp 4795 4812
imp 4813 89
imp 4814 89
imp 247 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
* 1 584
= 5 4824
imp 4825 89
imp 3875 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4823 4831
imp 865 1512
all 4833
all 4834
imp 4835 981
imp 4836 89
imp 4837 89
imp 247 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
* 1 591
= 5 4847
imp 4848 89
imp 1954 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4846 4854
all 4855
spec 1053 127 1659
spec 4856 5 4857
spec 4832 1 4858
mp 4596 4859 1659
+ 795 1281
= 169 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 1250
all 4866
all 4867
* 584 127
s 4869
+ 4870 1
+ 591 635
s 4872
* 4873 5
s 4874
= 4871 4875
imp 4876 89
all 4877
imp 4878 89
* 1 4875
+ 4880 4869
= 17 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 4879 4886
imp 4887 89
imp 4888 89
imp 4868 4889
imp 4890 89
imp 4891 89
imp 247 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
+ 1234 1882
= 169 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 1512
all 4906
all 4907
s 4597
* 4909 5
s 4910
= 737 4911
imp 4912 89
all 4913
imp 4914 89
* 1 4911
+ 4916 112
= 17 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 4915 4922
imp 4923 89
imp 4924 89
imp 4908 4925
imp 4926 89
imp 4927 89
imp 247 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
* 326 267
* 3435 584
= 4938 1
* 112 4090
* 127 922
= 4941 1413
subst 1619 5 4090 1659 2804
refl 4940
law 4944
subst 4942 4090 5 4943 4945
* 1 869
= 1 4941
= 4941 1
* 1043 267
* 4102 1
* 5 1413
= 4951 4952
spec 86 1 1659
spec 85 112 4954
spec 4953 267 4955
= 4938 4824
spec 4121 1 4122
refl 4937
law 4959
subst 4957 326 1043 4958 4960
= 1 4938
* 3435 1
* 127 59
= 4963 4964
spec 4134 1 4135
spec 4965 267 4966
subst 4962 4937 4940 4967 4960
subst 4949 4937 4950 4961 4968
subst 4949 4950 4947 4956 4969
subst 4948 4940 4947 4970 4945
subst 4939 4950 4947 4956 4961
subst 4939 4947 4940 4971 4972
subst 4939 4940 148 4946 4973
imp 583 1512
all 4975
all 4976
* 4241 795
s 4978
+ 4979 1
= 4980 4321
imp 4981 89
all 4982
imp 4983 89
+ 4326 4978
= 17 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4984 4990
imp 4991 89
imp 4992 89
imp 4977 4993
imp 4994 89
imp 4995 89
imp 247 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
s 133
+ 127 168
+ 267 112
s 5007
= 5008 1
+ 17 127
+ 51 5010
+ 267 371
= 1 5012
= 5012 1
+ 51 17
+ 127 5015
+ 51 112
+ 267 5017
= 5018 1
+ 51 133
+ 51 5007
= 5021 304
+ 1 267
= 1329 5023
spec 15 127 1659
spec 5024 17 5025
refl 5020
law 5027
subst 5022 133 5010 5026 5028
+ 267 304
+ 51 1329
= 5030 5031
+ 584 8
+ 5 1488
= 5033 5034
all 5035
spec 34 127 1659
spec 5036 51 5037
spec 5032 17 5038
subst 5019 5020 5011 5029 5039
= 5012 1329
= 371 1
+ 17 51
+ 1 112
= 113 5044
spec 15 17 1659
spec 5045 51 5046
+ 112 51
= 1 5048
= 5048 1
s 4770
s 4771
= 5052 193
refl 5051
law 5054
subst 5053 4770 17 4774 5055
addS 17 0
law 5057
subst 5050 5051 168 5056 5058
refl 5043
law 5060
subst 5049 5043 168 5059 5061
subst 5042 5043 5015 5047 5062
refl 5006
law 5064
subst 5041 168 5015 5063 5065
subst 5014 5016 5011 5040 5066
subst 5013 5006 5011 5067 5065
+ 5010 51
+ 112 267
+ 5070 51
= 5071 1
+ 51 127
+ 17 5073
+ 112 304
+ 51 113
= 5075 5076
+ 127 8
+ 5 128
= 5078 5079
all 5080
spec 34 17 1659
spec 5081 51 5082
spec 5077 127 5083
+ 127 51
+ 17 5085
+ 267 51
+ 112 5087
= 5088 113
spec 5024 51 5025
refl 5086
law 5091
subst 5089 5085 5073 5090 5092
+ 5070 1
+ 112 1329
= 5094 5095
+ 127 5
+ 5097 1
= 5098 5078
all 5099
spec 23 17 1659
spec 5100 127 5101
spec 5096 51 5102
subst 5072 5086 5074 5093 5103
subst 5072 5074 5011 5084 5104
s 5010
= 1 5071
+ 5010 0
s 5108
+ 5070 0
s 5110
= 5111 193
add0 5010
law 5113
refl 5109
law 5115
subst 5112 5108 5010 5114 5116
addS 5010 0
law 5118
subst 5072 5109 5106 5117 5119
refl 5069
law 5121
subst 5107 5069 5106 5120 5122
= 5008 193
refl 5005
law 5125
subst 5124 133 5010 5026 5126
subst 5009 5106 5069 5123 5127
subst 5009 5069 5011 5105 5128
subst 5009 5011 5006 5068 5129
+ 795 591
= 169 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 1250
all 5136
all 5137
+ 591 267
s 5139
* 5140 5
s 5141
= 4216 5142
imp 5143 89
all 5144
imp 5145 89
* 1 5142
+ 5147 4214
= 17 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5146 5153
imp 5154 89
imp 5155 89
imp 5138 5156
imp 5157 89
imp 5158 89
imp 247 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
+ 1234 762
= 169 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 1512
all 5173
all 5174
s 1115
* 5176 5
s 5177
= 737 5178
imp 5179 89
all 5180
imp 5181 89
* 1 5178
+ 5183 112
= 17 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5182 5189
imp 5190 89
imp 5191 89
imp 5175 5192
imp 5193 89
imp 5194 89
imp 247 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
s 5168
= 169 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 1512
all 5209
all 5210
* 112 795
s 5212
+ 5213 1
s 5176
* 5215 5
s 5216
= 5214 5217
imp 5218 89
all 5219
imp 5220 89
* 1 5217
+ 5222 5212
= 17 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 5221 5228
imp 5229 89
imp 5230 89
imp 5211 5231
imp 5232 89
imp 5233 89
imp 247 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5203 5242
imp 865 1878
all 5244
all 5245
= 3760 874
imp 5247 89
all 5248
imp 5249 89
+ 879 3758
= 17 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5250 5256
imp 5257 89
imp 5258 89
imp 5246 5259
imp 5260 89
imp 5261 89
imp 247 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 3408 5270
all 5271
spec 902 267 1659
spec 5272 133 5273
spec 5243 326 5274
= 4357 5178
imp 5276 89
all 5277
imp 5278 89
+ 5183 4355
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
imp 5175 5288
imp 5289 89
imp 5290 89
imp 247 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 3875 5299
spec 5300 1 1659
mp 1264 5301 1659
mp 5167 5275 5302
subst 5004 5005 5006 5130 5303
subst 4936 4937 148 4974 5304
intro 5305
mp 4783 1659 1659
intro 5307
intro 5308
mp 4785 1659 5309
intro 5310
dne 5311
mp 4783 5306 5312
intro 5313
mp 1264 1659 1659
intro 5315
intro 5316
mp 4785 1659 5317
intro 5318
dne 5319
mp 1264 5314 5320
intro 5321
mp 4786 5322 1659
mp 4900 1659 5323
intro 5324
gen 5325
mp 4788 4860 5326
intro 5327
dne 5328
intro 5329
gen 5330
intro 5331
gen 5332
mp 4637 4782 5333
intro 5334
gen 5335
gen 5336
gen 5337
mp 1161 4582 5338
intro 5339
imp 4792 1012
all 5341
all 5342
= 634 4798
imp 5344 89
all 5345
imp 5346 89
+ 4803 127
= 17 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 5347 5353
imp 5354 89
imp 5355 89
imp 5343 5356
imp 5357 89
imp 5358 89
imp 247 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5343 4812
imp 5368 89
imp 5369 89
imp 247 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 104
imp 5367 5379
all 5380
all 5381
imp 1082 5382
all 5383
imp 251 845
all 5385
all 5386
= 634 234
imp 5388 89
all 5389
imp 5390 89
+ 239 127
= 17 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5391 5397
imp 5398 89
imp 5399 89
imp 5387 5400
imp 5401 89
imp 5402 89
imp 247 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5387 953
imp 5412 89
imp 5413 89
imp 247 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 104
imp 5411 5423
all 5424
all 5425
ind 1082
= 17 1
imp 4648 965
spec 967 17 1659
spec 5429 1 5430
mp 5422 5431 1659
subst 4730 1 51 5432 4736
spec 5429 5 5430
mp 5411 5434 1659
subst 5428 51 1 5433 5435
intro 5436
intro 5437
gen 5438
gen 5439
mp 5426 5427 5440
imp 1168 1352
imp 5442 89
imp 5443 89
imp 247 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
= 17 2843
imp 5453 89
imp 5452 5454
imp 5455 89
imp 5456 89
all 5457
imp 3495 1100
all 5459
all 5460
= 737 3503
imp 5462 89
all 5463
imp 5464 89
+ 3508 112
= 17 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5465 5471
imp 5472 89
imp 5473 89
imp 5461 5474
imp 5475 89
imp 5476 89
imp 247 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 1308 4784
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5485 5490
imp 865 1250
all 5492
all 5493
imp 5494 981
imp 5495 89
imp 5496 89
imp 247 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 1571 4826
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5505 5510
all 5511
spec 1053 112 1659
spec 5512 17 5513
spec 5491 5 5514
mp 5367 5515 1659
= 17 4090
imp 5517 89
imp 1308 5518
imp 5519 89
imp 5520 89
all 5521
= 634 3503
imp 5523 89
all 5524
imp 5525 89
+ 3508 127
= 17 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5526 5532
imp 5533 89
imp 5534 89
imp 5461 5535
imp 5536 89
imp 5537 89
imp 247 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 3541 1250
all 5547
all 5548
= 737 3550
imp 5550 89
all 5551
imp 5552 89
+ 3555 112
= 17 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5553 5559
imp 5560 89
imp 5561 89
imp 5549 5562
imp 5563 89
imp 5564 89
imp 247 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 3392 4826
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5573 5578
spec 4856 112 4857
spec 5579 5 5580
mp 5546 5581 1659
= 112 17
* 17 584
= 5584 1
= 1 112
mp 5517 1659 1659
intro 5587
intro 5588
mp 5519 1659 5589
intro 5590
dne 5591
refl 17
law 5593
subst 5586 17 4090 5592 5594
= 5584 4824
imp 1280 3212
imp 5597 89
imp 5598 89
imp 247 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
= 3533 1884
imp 5608 89
all 5609
imp 5610 89
+ 1889 267
= 17 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5611 5617
imp 5618 89
imp 5619 89
imp 3381 5620
imp 5621 89
imp 5622 89
imp 247 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 3392 5428
imp 5631 5632
imp 3578 4283
imp 5634 89
imp 5635 89
imp 247 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 3589 104
imp 5644 5645
all 5646
spec 5647 5 1659
spec 5633 1 5648
= 112 268
imp 5650 89
imp 5607 5651
mp 5607 1659 1659
intro 5653
intro 5654
mp 5652 1659 5655
intro 5656
dne 5657
mp 5607 5649 5658
mp 1308 1659 1659
intro 5660
intro 5661
mp 5519 1659 5662
intro 5663
dne 5664
mp 1308 5659 5665
refl 268
law 5667
subst 5596 5 1 5666 5668
subst 5585 4090 17 5595 5669
mp 5650 1659 1659
intro 5671
intro 5672
mp 5652 1659 5673
intro 5674
dne 5675
subst 2275 268 17 5670 5676
mp 5583 1659 5677
intro 5678
gen 5679
mp 5522 5582 5680
intro 5681
dne 5682
mp 37 1659 5683
intro 5684
gen 5685
mp 5458 5516 5686
intro 5687
dne 5688
intro 5689
intro 5690
gen 5691
gen 5692
intro 5693
gen 5694
mp 5384 5441 5695
gen 5696
mp 1084 5340 5697
intro 5698
imp 5458 89
= 112 4090
imp 5701 89
imp 1308 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
* 635 17
s 5708
= 7 5709
imp 5710 89
all 5711
imp 5712 89
* 1 5709
+ 5714 5
= 112 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5713 5720
imp 5721 89
imp 5722 89
all 5723
= 267 259
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 257 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
all 5734
spec 408 5 1659
spec 5735 1 5736
spec 406 112 5737
= 127 4824
imp 5739 89
imp 3392 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
spec 5743 1 1659
= 127 240
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 238 5751
imp 5752 89
= 584 259
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 257 5758
imp 5759 89
= 584 1092
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 1091 5765
imp 5766 89
imp 5760 5767
imp 1165 5768
all 5769
all 5770
= 169 1170
imp 5772 89
all 5773
imp 5774 89
+ 1175 17
= 127 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5775 5781
imp 5782 89
imp 5783 89
imp 5771 5784
imp 5785 89
imp 5786 89
imp 5753 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
spec 1306 17 1659
s 2226
= 232 5794
imp 5795 89
all 5796
imp 5797 89
* 1 5794
+ 5799 51
= 112 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5798 5805
imp 5806 89
* 271 127
s 5808
= 999 5809
imp 5810 89
all 5811
imp 5812 89
* 1 5809
+ 5814 997
= 267 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5813 5820
imp 5821 89
imp 819 5822
imp 996 5823
all 5824
all 5825
imp 5826 5723
imp 5827 89
imp 5828 89
imp 5807 5829
imp 5830 89
spec 5790 5 1659
mp 5807 1659 1659
= 737 1882
imp 5834 89
all 5835
imp 5836 89
= 7 456
imp 5838 89
all 5839
imp 5840 89
* 1 456
+ 5842 5
= 584 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5841 5848
imp 5849 89
s 371
* 5851 267
s 5852
= 1087 5853
imp 5854 89
all 5855
imp 5856 89
* 1 5853
+ 5858 1085
= 584 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 5857 5864
imp 5865 89
imp 5850 5866
imp 5837 5867
* 271 584
s 5869
= 1237 5870
imp 5871 89
all 5872
imp 5873 89
* 1 5870
+ 5875 1235
= 591 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5874 5881
imp 5882 89
imp 600 5883
imp 3541 5884
all 5885
spec 5886 5 1659
spec 5868 1 5887
= 1850 1281
imp 5889 89
all 5890
imp 5891 89
= 737 762
imp 5893 89
all 5894
imp 5895 89
= 1983 5
imp 5897 89
all 5898
imp 5899 89
= 737 5
imp 5901 89
all 5902
imp 5903 89
imp 5900 5904
imp 5896 5905
= 634 17
imp 5907 89
all 5908
imp 5909 89
= 634 5
imp 5911 89
all 5912
imp 5913 89
imp 108 5914
imp 5910 5915
all 5916
spec 125 6 1659
spec 5917 584 5918
spec 5906 861 5919
mp 996 5920 1659
spec 102 584 1659
mp 5892 5921 5922
mp 4792 5888 5923
mp 819 5924 1659
intro 5925
intro 5926
gen 5927
gen 5928
mp 5826 1659 5929
mp 5722 5930 1659
intro 5931
mp 5828 5833 5932
intro 5933
mp 5831 5832 5934
intro 5935
mp 5792 5793 5936
intro 5937
mp 1308 1659 5938
* 4796 17
s 5940
= 924 5941
imp 5942 89
all 5943
imp 5944 89
* 1 5941
+ 5946 922
= 112 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5945 5952
imp 5953 89
= 634 5941
imp 5955 89
all 5956
imp 5957 89
+ 5946 127
= 112 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5958 5964
imp 5965 89
* 3501 112
s 5967
= 3533 5968
imp 5969 89
all 5970
imp 5971 89
* 1 5968
+ 5973 267
= 127 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5972 5979
imp 5980 89
= 7 5968
imp 5982 89
all 5983
imp 5984 89
+ 5973 5
= 127 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5985 5991
imp 5992 89
imp 5993 2275
imp 5981 5994
* 3548 127
s 5996
= 169 5997
imp 5998 89
all 5999
imp 6000 89
* 1 5997
+ 6002 17
= 267 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6001 6008
imp 6009 89
= 7 5997
imp 6011 89
all 6012
imp 6013 89
+ 6002 5
= 267 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6014 6020
imp 6021 89
imp 6022 104
imp 6010 6023
all 6024
= 169 456
imp 6026 89
all 6027
imp 6028 89
+ 5842 17
= 584 6030
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 6029 6035
imp 6036 89
imp 5850 104
imp 6037 6038
all 6039
all 6040
= 591 534
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 532 6046
imp 6047 89
= 591 689
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 688 6053
imp 6054 89
imp 6055 104
imp 6048 6056
all 6057
all 6058
all 6059
spec 702 17 1659
spec 6060 5 6061
spec 6041 633 6062
spec 6025 112 6063
spec 5995 4090 6064
mp 5966 6065 1659
= 3533 635
imp 6067 89
all 6068
imp 6069 89
= 3593 861
imp 6071 89
all 6072
imp 6073 89
* 861 112
s 6075
= 7 6076
imp 6077 89
all 6078
imp 6079 89
* 1 6076
+ 6081 5
= 127 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6080 6087
imp 6088 89
= 832 5968
imp 6090 89
all 6091
imp 6092 89
+ 5973 830
= 127 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6093 6099
imp 6100 89
imp 6089 6101
imp 6074 6102
imp 4792 5823
all 6104
spec 6105 127 1659
spec 6103 1 6106
spec 92 633 1659
mp 6070 6107 6108
mp 5722 6109 1659
mp 5954 6066 6110
mp 5701 5939 6111
intro 6112
mp 5704 5746 6113
intro 6114
mp 5745 1659 6115
intro 6116
gen 6117
mp 5724 5738 6118
intro 6119
dne 6120
intro 6121
mp 980 1659 1659
intro 6123
intro 6124
mp 982 1659 6125
intro 6126
dne 6127
mp 980 6122 6128
intro 6129
mp 868 1659 1659
intro 6131
intro 6132
mp 982 1659 6133
intro 6134
dne 6135
mp 868 6130 6136
intro 6137
mp 983 1659 1659
intro 6139
intro 6140
mp 985 1659 6141
intro 6142
dne 6143
mp 983 6138 6144
intro 6145
mp 247 1659 1659
intro 6147
intro 6148
mp 985 1659 6149
intro 6150
dne 6151
mp 247 6146 6152
intro 6153
mp 986 6154 1659
mp 5707 1659 6155
intro 6156
gen 6157
mp 988 1659 6158
intro 6159
dne 6160
mp 5700 1659 6161
intro 6162
gen 6163
mp 991 1659 6164
intro 6165
dne 6166
intro 6167
gen 6168
gen 6169
gen 6170
mp 1054 5699 6171
intro 6172
= 5 51
= 17 51
= 634 5794
imp 6176 89
all 6177
imp 6178 89
+ 5799 127
= 112 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6179 6185
imp 6186 89
= 7 5794
imp 6188 89
all 6189
imp 6190 89
+ 5799 5
= 112 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 6191 6197
imp 6198 89
= 112 1
imp 6199 6200
imp 6187 6201
* 51 112
s 6203
= 169 6204
imp 6205 89
all 6206
imp 6207 89
* 1 6204
+ 6209 17
= 127 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6208 6215
imp 6216 89
= 7 6204
imp 6218 89
all 6219
imp 6220 89
+ 6209 5
= 127 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6221 6227
imp 6228 89
imp 6229 104
imp 6217 6230
all 6231
= 584 534
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 532 6237
imp 6238 89
= 584 689
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 688 6244
imp 6245 89
imp 6246 104
imp 6239 6247
all 6248
all 6249
all 6250
spec 702 5 1659
spec 6251 1 6252
spec 700 0 6253
spec 6232 17 6254
spec 6202 51 6255
mp 952 6256 1659
mp 247 6257 1659
intro 6258
mp 952 1659 1659
intro 6260
intro 6261
mp 954 1659 6262
intro 6263
dne 6264
mp 952 6259 6265
intro 6266
mp 940 1659 1659
intro 6268
intro 6269
mp 954 1659 6270
intro 6271
dne 6272
mp 940 6267 6273
intro 6274
mp 955 1659 1659
intro 6276
intro 6277
mp 957 1659 6278
intro 6279
dne 6280
mp 955 6275 6281
intro 6282
mp 957 1659 6149
intro 6284
dne 6285
mp 247 6283 6286
intro 6287
mp 958 6288 1659
mp 6175 1659 6289
intro 6290
gen 6291
mp 960 1659 6292
intro 6293
dne 6294
mp 6174 1659 6295
intro 6296
gen 6297
mp 963 1659 6298
intro 6299
dne 6300
intro 6301
gen 6302
gen 6303
mp 968 6173 6304
intro 6305
= 1268 112
imp 6307 89
all 6308
imp 6309 89
= 4964 17
spec 6308 59 1659
* 267 69
= 6313 1
* 4142 5
= 6315 1
= 6315 64
refl 4963
law 6318
subst 6317 3435 112 1659 6319
subst 6316 326 17 1659 6320
= 1 6315
* 4142 1
* 267 70
= 6323 6324
* 584 5
* 6326 1
* 584 59
= 6327 6328
all 6329
spec 86 127 1659
spec 6330 5 6331
spec 6325 1 6332
subst 6322 4963 4964 6333 6319
subst 6314 4963 17 6321 6334
mp 6311 6312 6335
intro 6336
mp 6310 1659 6337
intro 6338
gen 6339
mp 329 1659 6340
intro 6341
dne 6342
mp 3886 1659 6343
intro 6344
gen 6345
mp 329 1659 6346
intro 6347
dne 6348
intro 6349
intro 6350
gen 6351
gen 6352
gen 6353
mp 921 6306 6354
intro 6355
imp 992 89
all 6357
imp 6358 89
imp 906 6359
all 6360
imp 964 89
all 6362
imp 6363 89
ind 906
spec 6362 51 1659
spec 302 1 1659
mp 302 6366 6367
intro 6368
mp 6364 6365 6369
imp 5378 89
all 6371
imp 6372 89
spec 6371 1364 1659
* 112 584
s 6375
+ 6376 1
= 6377 4798
imp 6378 89
all 6379
imp 6380 89
+ 4803 6375
= 17 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6381 6387
imp 6388 89
imp 6389 89
imp 5343 6390
imp 6391 89
imp 6392 89
imp 247 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 1042 6401
* 112 591
s 6403
+ 6404 1
= 6405 874
imp 6406 89
all 6407
imp 6408 89
+ 879 6403
= 17 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6409 6415
imp 6416 89
imp 6417 89
imp 4585 6418
imp 6419 89
imp 6420 89
imp 247 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 1114 6429
all 6430
spec 902 17 1659
spec 6431 5 6432
spec 6402 1 6433
mp 860 6434 1659
mp 899 6374 6435
intro 6436
mp 6373 1659 6437
intro 6438
gen 6439
mp 905 1659 6440
intro 6441
dne 6442
intro 6443
gen 6444
mp 6361 6370 6445
gen 6446
mp 908 6356 6447
intro 6448
* 127 584
s 6450
+ 6451 1
= 6452 4798
imp 6453 89
all 6454
imp 6455 89
+ 4803 6450
= 17 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6456 6462
imp 6463 89
imp 6464 89
imp 5343 6465
imp 6466 89
imp 6467 89
imp 247 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
* 267 591
s 6477
+ 6478 1
= 6479 3503
imp 6480 89
all 6481
imp 6482 89
+ 3508 6477
= 17 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6483 6489
imp 6490 89
imp 6491 89
imp 5461 6492
imp 6493 89
imp 6494 89
imp 247 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
= 7 453
imp 6504 89
all 6505
imp 6506 89
* 1 453
+ 6508 5
= 584 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6507 6514
imp 6515 89
imp 6516 266
imp 3495 6517
all 6518
all 6519
imp 6520 89
imp 6491 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 600 266
imp 3541 6529
all 6530
all 6531
imp 6532 89
imp 5561 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
= 795 764
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 761 6546
imp 6547 89
imp 6548 266
imp 755 6549
all 6550
all 6551
imp 6552 89
imp 751 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
all 6561
all 6562
spec 787 5 1659
spec 6563 1 6564
spec 785 371 6565
spec 6541 4086 6566
* 584 762
s 6568
+ 6569 1
= 6570 3550
imp 6571 89
all 6572
imp 6573 89
+ 3555 6568
= 17 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6574 6580
imp 6581 89
imp 6582 89
imp 5549 6583
imp 6584 89
imp 6585 89
imp 247 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 3601 1512
all 6595
all 6596
* 591 795
s 6598
+ 6599 1
= 6600 3607
imp 6601 89
all 6602
imp 6603 89
+ 3612 6598
= 17 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6604 6610
imp 6611 89
imp 6612 89
imp 6597 6613
imp 6614 89
imp 6615 89
imp 247 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
= 112 240
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 238 6629
imp 6630 89
= 267 1242
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 1241 6636
imp 6637 89
imp 5731 6638
imp 3541 6639
all 6640
all 6641
= 112 6575
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 6574 6647
imp 6648 89
imp 6649 89
imp 6642 6650
imp 6651 89
imp 6652 89
imp 6631 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
spec 6622 5 1659
spec 6656 1 1659
= 232 6204
imp 6661 89
all 6662
imp 6663 89
+ 6209 51
= 127 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6664 6670
imp 6671 89
= 304 861
imp 6673 89
all 6674
imp 6675 89
= 304 1281
imp 6677 89
all 6678
imp 6679 89
* 51 127
s 6681
= 7 6682
imp 6683 89
all 6684
imp 6685 89
* 1 6682
+ 6687 5
= 267 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
imp 6695 6199
imp 6680 6696
spec 6519 0 1659
spec 6697 51 6698
spec 308 267 1659
mp 6676 6699 6700
mp 6672 6701 1659
mp 247 1659 6702
= 5 591
imp 6704 89
* 271 267
s 6706
= 1087 6707
imp 6708 89
all 6709
imp 6710 89
* 1 6707
+ 6712 1085
= 584 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
+ 271 1
= 6721 1882
imp 6722 89
all 6723
imp 6724 89
+ 5851 1
= 6726 2336
imp 6727 89
all 6728
imp 6729 89
* 5851 584
s 6731
= 7 6732
imp 6733 89
all 6734
imp 6735 89
* 1 6732
+ 6737 5
= 591 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6736 6743
imp 6744 89
* 5851 127
s 6746
= 7 6747
imp 6748 89
all 6749
imp 6750 89
* 1 6747
+ 6752 5
= 267 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6751 6758
imp 6759 89
imp 6745 6760
imp 6730 6761
* 1 762
imp 771 6516
imp 3601 6764
all 6765
spec 6766 6 1659
spec 6762 6763 6767
= 6726 6
imp 6769 89
all 6770
imp 6771 89
imp 5904 6772
spec 175 6 1659
spec 6773 591 6774
mp 1165 6775 1659
mp 6725 6768 6776
= 737 795
imp 6778 89
all 6779
imp 6780 89
* 371 584
s 6782
= 7 6783
imp 6784 89
all 6785
imp 6786 89
* 1 6783
+ 6788 5
= 591 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6787 6794
imp 6795 89
= 1237 6732
imp 6797 89
all 6798
imp 6799 89
+ 6737 1235
= 591 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6800 6806
imp 6807 89
imp 6796 6808
imp 6781 6809
* 271 591
s 6811
= 1499 6812
imp 6813 89
all 6814
imp 6815 89
* 1 6812
+ 6817 1497
= 762 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6816 6823
imp 6824 89
imp 771 6825
imp 1861 6826
all 6827
spec 6828 5 1659
spec 6810 1 6829
mp 1165 6830 1659
all 6766
imp 3660 805
all 6833
all 6834
= 737 2336
imp 6836 89
all 6837
imp 6838 89
imp 696 6796
imp 6839 6840
imp 6835 6841
s 1862
= 169 6843
imp 6844 89
all 6845
imp 6846 89
* 168 795
s 6848
= 7 6849
imp 6850 89
all 6851
imp 6852 89
* 1 6849
+ 6854 5
= 1234 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 6853 6860
imp 6861 89
imp 6862 771
imp 6847 6863
all 6864
all 6865
imp 6516 771
imp 3601 6867
imp 6866 6868
all 6869
* 168 1234
s 6871
= 7 6872
imp 6873 89
all 6874
imp 6875 89
* 1 6872
+ 6877 5
= 1496 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6876 6883
imp 6884 89
imp 6885 804
imp 583 6886
all 6887
all 6888
imp 600 804
imp 812 6890
imp 6889 6891
all 6892
all 6893
* 168 1496
s 6895
= 7 6896
imp 6897 89
all 6898
imp 6899 89
* 1 6896
+ 6901 5
= 1862 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6900 6907
imp 6908 89
= 1234 593
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 590 6914
imp 6915 89
imp 6909 6916
imp 583 6917
all 6918
all 6919
= 762 715
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 713 6925
imp 6926 89
imp 6927 6862
imp 812 6928
imp 6920 6929
all 6930
all 6931
all 6932
* 168 1862
s 6934
= 7 6935
imp 6936 89
all 6937
imp 6938 89
* 1 6935
+ 6940 5
= 1991 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6939 6946
imp 6947 89
imp 6948 600
imp 583 6949
all 6950
all 6951
imp 819 6885
imp 812 6953
imp 6952 6954
all 6955
all 6956
all 6957
all 6958
= 2101 797
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 794 6964
imp 6965 89
imp 6966 600
imp 583 6967
all 6968
all 6969
= 1862 593
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 590 6975
imp 6976 89
imp 819 6977
imp 812 6978
imp 6970 6979
all 6980
all 6981
all 6982
all 6983
all 6984
spec 828 267 1659
spec 6985 127 6986
spec 6959 112 6987
spec 6933 17 6988
spec 6894 1281 6989
spec 6870 5 6990
spec 6842 1 6991
mp 6832 6992 1659
mp 3495 6993 1659
mp 266 6994 1659
mp 6516 6831 6995
mp 6720 6777 6996
intro 6997
= 25 762
imp 6999 89
all 7000
imp 7001 89
imp 5428 89
imp 7003 5904
imp 121 7004
spec 210 5 1659
spec 7005 591 7006
= 737 6
imp 7008 89
all 7009
imp 7010 89
imp 7011 121
spec 340 5 1659
spec 7012 591 7013
mp 3495 7014 1659
mp 7002 7007 7015
mp 6705 7016 1659
mp 1165 6998 7017
mp 1099 1659 7018
intro 7019
* 17 1234
s 7021
+ 7022 1
s 6
* 7024 127
s 7025
= 7023 7026
imp 7027 89
all 7028
imp 7029 89
* 1 7026
+ 7031 7021
= 267 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 7030 7037
imp 7038 89
subst 1619 5 591 1659 2804
* 3664 127
s 7041
= 1237 7042
imp 7043 89
all 7044
imp 7045 89
* 1 7042
+ 7047 1235
= 267 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 7046 7053
imp 7054 89
* 1882 112
s 7056
= 7 7057
imp 7058 89
all 7059
imp 7060 89
* 1 7057
+ 7062 5
= 127 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 7061 7068
imp 7069 89
= 3651 7057
imp 7071 89
all 7072
imp 7073 89
+ 7062 591
= 127 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7074 7080
imp 7081 89
+ 1882 1
* 2336 127
s 7084
= 7083 7085
imp 7086 89
all 7087
imp 7088 89
* 1 7085
+ 7090 762
= 267 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7089 7096
imp 7097 89
= 7 7085
imp 7099 89
all 7100
imp 7101 89
+ 7090 5
= 267 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 7102 7108
imp 7109 89
= 591 1
imp 7110 7111
imp 7098 7112
* 2393 267
s 7114
= 169 7115
imp 7116 89
all 7117
imp 7118 89
* 1 7115
+ 7120 17
= 584 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7119 7126
imp 7127 89
= 7 7115
imp 7129 89
all 7130
imp 7131 89
+ 7120 5
= 584 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7132 7138
imp 7139 89
imp 7140 104
imp 7128 7141
all 7142
= 169 6783
imp 7144 89
all 7145
imp 7146 89
+ 6788 17
= 591 7148
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 7147 7153
imp 7154 89
imp 6796 104
imp 7155 7156
all 7157
all 7158
= 762 534
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 532 7164
imp 7165 89
= 762 689
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 688 7171
imp 7172 89
imp 7173 104
imp 7166 7174
all 7175
all 7176
all 7177
spec 702 112 1659
spec 7178 17 7179
spec 7159 591 7180
spec 7143 584 7181
spec 7113 1 7182
* 1882 267
s 7184
= 3651 7185
imp 7186 89
all 7187
imp 7188 89
* 1 7185
+ 7190 591
= 584 7191
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 7189 7196
imp 7197 89
= 7083 1882
imp 7199 89
all 7200
imp 7201 89
+ 2336 1
= 7203 2336
imp 7204 89
all 7205
imp 7206 89
* 2336 584
s 7208
= 7 7209
imp 7210 89
all 7211
imp 7212 89
* 1 7209
+ 7214 5
= 591 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
imp 7222 7110
imp 7207 7223
spec 6766 591 1659
spec 7224 584 7225
spec 92 1281 1659
mp 7202 7226 7227
mp 7198 7228 1659
mp 7082 7183 7229
= 169 497
imp 7231 89
all 7232
imp 7233 89
* 1 497
+ 7235 17
= 267 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7234 7241
imp 7242 89
subst 7243 5 591 1659 1659
mp 7070 7230 7244
subst 7055 584 1 7245 1659
subst 7039 591 5 7040 7246
mp 1099 1659 7247
intro 7248
mp 6705 7020 7249
intro 7250
dne 7251
intro 7252
intro 7253
gen 7254
gen 7255
mp 5461 1659 7256
mp 6491 7257 1659
intro 7258
mp 6494 6703 7259
intro 7260
mp 6497 6660 7261
intro 7262
mp 6658 6659 7263
intro 7264
intro 7265
mp 6520 1659 1659
intro 7267
intro 7268
mp 6522 1659 7269
intro 7270
dne 7271
mp 6520 7266 7272
intro 7273
mp 6491 1659 1659
intro 7275
intro 7276
mp 6522 1659 7277
intro 7278
dne 7279
mp 6491 7274 7280
intro 7281
mp 6523 7282 1659
mp 6624 1659 7283
intro 7284
gen 7285
mp 6525 1659 7286
intro 7287
dne 7288
mp 6594 1659 7289
intro 7290
gen 7291
mp 6528 6567 7292
intro 7293
dne 7294
intro 7295
mp 751 1659 1659
intro 7297
intro 7298
mp 850 1659 7299
intro 7300
dne 7301
mp 751 7296 7302
intro 7303
mp 848 1659 1659
intro 7305
intro 7306
mp 850 1659 7307
intro 7308
dne 7309
mp 848 7304 7310
intro 7311
mp 851 1659 1659
intro 7313
intro 7314
mp 853 1659 7315
intro 7316
dne 7317
mp 851 7312 7318
intro 7319
mp 853 1659 6149
intro 7321
dne 7322
mp 247 7320 7323
intro 7324
mp 854 7325 1659
mp 6503 1659 7326
intro 7327
gen 7328
mp 856 1659 7329
intro 7330
dne 7331
mp 6476 1659 7332
intro 7333
gen 7334
mp 859 1659 7335
intro 7336
dne 7337
intro 7338
gen 7339
gen 7340
gen 7341
mp 903 6449 7342
intro 7343
* 371 591
s 7345
= 7 7346
imp 7347 89
all 7348
imp 7349 89
* 1 7346
+ 7351 5
= 762 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7350 7357
imp 7358 89
imp 7359 89
all 7360
imp 804 89
all 7362
imp 7363 89
= 1234 259
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 257 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
all 7374
spec 408 584 1659
spec 7375 267 7376
spec 7364 5 7377
= 169 7346
imp 7379 89
all 7380
imp 7381 89
+ 7351 17
= 762 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 7382 7388
imp 7389 89
* 633 762
s 7391
= 7 7392
imp 7393 89
all 7394
imp 7395 89
* 1 7392
+ 7397 5
= 795 7398
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 7396 7403
imp 7404 89
* 633 584
s 7406
= 169 7407
imp 7408 89
all 7409
imp 7410 89
* 1 7407
+ 7412 17
= 591 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7411 7418
imp 7419 89
= 7 7407
imp 7421 89
all 7422
imp 7423 89
+ 7412 5
= 591 7425
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
imp 7424 7430
imp 7431 89
imp 7432 104
imp 7420 7433
* 635 591
s 7435
= 169 7436
imp 7437 89
all 7438
imp 7439 89
* 1 7436
+ 7441 17
= 762 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7440 7447
imp 7448 89
= 7 7436
imp 7450 89
all 7451
imp 7452 89
+ 7441 5
= 762 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7453 7459
imp 7460 89
imp 7461 104
imp 7449 7462
all 7463
* 371 762
s 7465
= 169 7466
imp 7467 89
all 7468
imp 7469 89
* 1 7466
+ 7471 17
= 795 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7470 7477
imp 7478 89
= 7 7466
imp 7480 89
all 7481
imp 7482 89
+ 7471 5
= 795 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 7483 7489
imp 7490 89
imp 7491 104
imp 7479 7492
all 7493
all 7494
= 1234 534
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 532 7500
imp 7501 89
= 1234 689
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 688 7507
imp 7508 89
imp 7509 104
imp 7502 7510
all 7511
all 7512
all 7513
spec 702 267 1659
spec 7514 127 7515
spec 7495 17 7516
spec 7464 1 7517
spec 7434 5 7518
= 737 127
imp 7520 89
all 7521
imp 7522 89
= 634 267
imp 7524 89
all 7525
imp 7526 89
imp 7405 7432
imp 7527 7528
imp 755 6863
all 7530
spec 7531 17 1659
spec 7529 1 7532
mp 7523 7533 1659
mp 7359 7534 1659
mp 5850 7519 7535
mp 6037 7536 1659
subst 7405 1 5 7537 1659
mp 7390 1659 7538
intro 7539
gen 7540
mp 7361 7378 7541
intro 7542
dne 7543
intro 7544
intro 7545
intro 7546
gen 7547
gen 7548
gen 7549
gen 7550
gen 7551
gen 7552
gen 7553
mp 829 7344 7554
intro 7555
imp 436 356
imp 317 7557
all 7558
+ 267 17
+ 7560 1
= 7561 5
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7559 7566
imp 7567 89
imp 7568 89
imp 317 7569
imp 7570 89
imp 7571 89
all 7572
+ 584 112
+ 7574 1
= 7575 5
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 359 7580
imp 7581 89
imp 7582 89
imp 317 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
spec 369 113 1659
spec 7588 5 7589
imp 804 266
imp 996 7591
all 7592
all 7593
imp 7594 89
imp 1066 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 771 722
imp 755 7604
all 7605
all 7606
imp 7607 89
all 7608
imp 2274 356
imp 317 7610
all 7611
= 1488 5
imp 7613 89
all 7614
imp 7615 89
imp 804 722
imp 996 7617
all 7618
all 7619
imp 7620 89
all 7621
imp 7622 89
imp 7616 7623
imp 7612 7624
imp 317 7625
imp 6862 722
imp 583 7627
all 7628
all 7629
imp 7630 89
all 7631
imp 7632 89
imp 2517 7633
imp 359 7634
imp 317 7635
all 7636
= 1496 593
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 590 7642
imp 7643 89
imp 7644 722
imp 583 7645
all 7646
all 7647
imp 7648 89
all 7649
imp 7650 89
imp 5900 7651
imp 359 7652
imp 317 7653
all 7654
all 7655
spec 735 127 1659
spec 7656 112 7657
spec 7637 17 7658
spec 7626 1 7659
mp 317 7660 1659
mp 7559 7661 1659
= 1329 7560
imp 7663 89
all 7664
imp 7665 89
= 1488 7574
imp 7667 89
all 7668
imp 7669 89
imp 7579 7616
imp 7670 7671
imp 108 2517
imp 2426 7673
all 7674
spec 125 127 1659
spec 7675 5097 7676
spec 7672 1 7677
= 5097 5097
spec 7664 5 1659
refl 5097
law 7681
mp 7679 7680 7682
intro 7683
mp 7666 7678 7684
mp 7565 7685 1659
mp 2270 7662 7686
= 3533 1170
imp 7688 89
all 7689
imp 7690 89
+ 1175 267
= 17 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7691 7697
imp 7698 89
imp 6862 266
imp 1165 7700
all 7701
all 7702
imp 7703 89
imp 7699 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
* 635 112
s 7713
= 634 7714
imp 7715 89
all 7716
imp 7717 89
* 1 7714
+ 7719 127
= 5 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 7718 7725
imp 7726 89
= 127 6509
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 6507 7732
imp 7733 89
= 112 6509
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 6507 7739
imp 7740 89
imp 7734 7741
imp 996 7742
all 7743
all 7744
imp 7745 89
imp 7727 7746
imp 7747 89
imp 7748 89
all 7749
imp 2274 488
imp 317 7751
all 7752
= 8 584
imp 7754 89
all 7755
imp 7756 89
imp 7757 569
imp 317 7758
all 7759
* 861 127
s 7761
= 169 7762
imp 7763 89
all 7764
imp 7765 89
* 1 7762
+ 7767 17
= 5 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7766 7773
imp 7774 89
= 267 593
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 590 7780
imp 7781 89
imp 7782 607
imp 1165 7783
all 7784
all 7785
imp 7786 89
imp 7775 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 352 7792
imp 7760 7793
imp 565 7794
imp 352 440
imp 317 7796
all 7797
= 5 6030
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 6029 7803
imp 7804 89
= 584 764
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 761 7810
imp 7811 89
= 112 764
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 761 7817
imp 7818 89
imp 7812 7819
imp 583 7820
all 7821
all 7822
imp 7823 89
imp 7805 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 436 7829
imp 7798 7830
imp 432 7831
all 7832
spec 623 1 1659
spec 622 5 7834
spec 7833 112 7835
spec 7795 17 7836
mp 313 7837 1659
mp 7753 7838 1659
= 7575 17
imp 7840 89
all 7841
imp 7842 89
= 113 7574
imp 7844 89
all 7845
imp 7846 89
+ 591 127
= 128 7848
imp 7849 89
all 7850
imp 7851 89
+ 7848 1
= 7853 5
imp 7854 89
all 7855
imp 7856 89
imp 7857 707
imp 7852 7858
imp 108 2270
imp 2678 7860
all 7861
spec 125 17 1659
spec 7862 7560 7863
spec 7859 5 7864
+ 17 267
= 7866 7560
spec 7845 267 1659
spec 5045 267 5046
mp 7867 7868 7869
intro 7870
mp 7847 7865 7871
mp 7843 7872 1659
mp 117 7839 7873
= 3593 1283
imp 7875 89
all 7876
imp 7877 89
+ 1288 584
= 17 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7878 7884
imp 7885 89
imp 6885 266
imp 1277 7887
all 7888
all 7889
imp 7890 89
imp 7886 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
spec 7897 1 1659
imp 804 7741
imp 996 7901
all 7902
all 7903
imp 7904 89
imp 7727 7905
imp 7906 89
spec 7707 17 1659
mp 7727 1659 1659
= 267 6789
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 6787 7914
imp 7915 89
= 127 6789
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 6787 7921
imp 7922 89
imp 7916 7923
imp 5896 7924
= 267 764
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 761 7930
imp 7931 89
imp 7812 7932
imp 1277 7933
all 7934
spec 7935 5 1659
spec 7925 1 7936
mp 996 7937 1659
* 371 795
s 7939
= 7 7940
imp 7941 89
all 7942
imp 7943 89
* 1 7940
+ 7945 5
= 1234 7946
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
imp 7944 7951
imp 7952 89
imp 7953 7916
imp 5896 7954
imp 6885 7812
imp 1277 7956
all 7957
spec 7958 5 1659
spec 7955 1 7959
mp 996 7960 1659
mp 804 7961 1659
mp 7734 7938 7962
intro 7963
intro 7964
gen 7965
gen 7966
mp 7904 7909 7967
intro 7968
mp 7907 7908 7969
intro 7970
mp 7709 7900 7971
intro 7972
intro 7973
mp 7745 1659 1659
intro 7975
intro 7976
mp 7747 1659 7977
intro 7978
dne 7979
mp 7745 7974 7980
intro 7981
intro 7909
intro 7983
mp 7747 1659 7984
intro 7985
dne 7986
mp 7727 7982 7987
intro 7988
mp 7748 7989 1659
mp 7899 1659 7990
intro 7991
gen 7992
mp 7750 7874 7993
intro 7994
dne 7995
mp 7712 1659 7996
intro 7997
gen 7998
mp 7609 7687 7999
intro 8000
dne 8001
intro 8002
mp 7565 1659 1659
intro 8004
intro 8005
mp 7567 1659 8006
intro 8007
dne 8008
mp 7565 8003 8009
intro 8010
mp 7559 1659 1659
intro 8012
intro 8013
mp 7567 1659 8014
intro 8015
dne 8016
mp 7559 8011 8017
intro 8018
mp 7568 1659 1659
intro 8020
intro 8021
mp 7570 1659 8022
intro 8023
dne 8024
mp 7568 8019 8025
intro 8026
mp 317 1659 1659
intro 8028
intro 8029
mp 7570 1659 8030
intro 8031
dne 8032
mp 317 8027 8033
intro 8034
mp 7571 8035 1659
mp 7603 1659 8036
intro 8037
gen 8038
mp 7573 7590 8039
intro 8040
dne 8041
gen 8042
gen 8043
gen 8044
gen 8045
mp 788 7556 8046
intro 8047
= 169 127
imp 8049 89
all 8050
imp 8051 89
imp 771 7741
imp 8052 8053
all 8054
all 8055
imp 8056 89
all 8057
imp 8058 89
imp 352 8059
all 8060
= 25 17
imp 8062 89
all 8063
imp 8064 89
spec 8060 5 1659
spec 92 5 1659
mp 8065 8066 8067
intro 8068
= 169 633
imp 8070 89
all 8071
imp 8072 89
imp 8073 8053
all 8074
all 8075
imp 8076 89
all 8077
imp 8078 89
imp 495 8079
imp 8060 8080
all 8081
= 2 17
imp 8083 89
all 8084
imp 8085 89
imp 251 723
all 8087
all 8088
imp 8089 89
all 8090
imp 8091 89
imp 8086 8092
ind 8060
= 0 259
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 257 8099
imp 8100 89
imp 6516 8101
imp 251 8102
all 8103
all 8104
spec 8090 0 1659
= 169 17
imp 8107 89
all 8108
imp 8109 89
spec 181 5 1659
= 737 0
imp 8112 89
all 8113
imp 8114 89
imp 97 5904
imp 8115 8116
spec 5917 0 5918
spec 8117 5 8118
mp 251 8119 1659
spec 97 5 1659
mp 8086 8120 8121
mp 8110 8111 8122
intro 8123
dne 8124
intro 8125
intro 8126
gen 8127
gen 8128
mp 8105 8106 8129
intro 8130
intro 8131
mp 8093 8094 8132
mp 352 1659 1659
= 169 635
imp 8135 89
all 8136
imp 8137 89
imp 804 607
imp 8138 8139
all 8140
all 8141
imp 8142 89
all 8143
imp 8144 89
imp 6796 89
all 8146
imp 771 89
all 8148
imp 8149 89
= 795 259
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 257 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
all 8160
spec 408 267 1659
spec 8161 127 8162
spec 8150 5 8163
imp 6862 7819
imp 865 8165
all 8166
all 8167
imp 8168 89
all 8169
imp 8170 89
* 633 267
s 8172
= 169 8173
imp 8174 89
all 8175
imp 8176 89
* 1 8173
+ 8178 17
= 5 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8177 8184
imp 8185 89
imp 7932 7819
imp 755 8187
all 8188
all 8189
imp 8190 89
imp 8186 8191
imp 8192 89
imp 8193 89
all 8194
= 304 267
imp 8196 89
all 8197
imp 8198 89
imp 2274 2283
imp 317 8200
all 8201
* 635 584
s 8203
= 169 8204
imp 8205 89
all 8206
imp 8207 89
* 1 8204
+ 8209 17
= 5 8210
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 8208 8215
imp 8216 89
= 584 797
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 794 8222
imp 8223 89
= 112 797
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 794 8229
imp 8230 89
imp 8224 8231
imp 996 8232
all 8233
all 8234
imp 8235 89
imp 8217 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 2274 8241
imp 8202 8242
imp 8199 8243
= 304 584
imp 8245 89
all 8246
imp 8247 89
imp 352 2311
imp 317 8249
all 8250
= 5 7383
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
imp 7382 8256
imp 8257 89
= 591 6855
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 6853 8263
imp 8264 89
= 112 6855
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 6853 8270
imp 8271 89
imp 8265 8272
imp 583 8273
all 8274
all 8275
imp 8276 89
imp 8258 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 7757 8282
imp 8251 8283
imp 8248 8284
all 8285
= 762 593
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 590 8291
imp 8292 89
imp 8293 607
imp 583 8294
all 8295
all 8296
imp 8297 89
imp 579 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 352 8303
imp 572 8304
imp 565 8305
all 8306
all 8307
spec 623 5 1659
spec 8308 112 8309
spec 8286 17 8310
spec 8244 1 8311
mp 432 8312 1659
= 8 591
imp 8314 89
all 8315
imp 8316 89
imp 8317 2283
imp 317 8318
spec 8319 1 1659
mp 317 8320 1659
= 128 584
imp 8322 89
all 8323
imp 8324 89
= 25 267
imp 8326 89
all 8327
imp 8328 89
imp 2270 108
imp 8329 8330
spec 125 1 1659
spec 124 112 8332
spec 8331 267 8333
mp 436 8334 1659
mp 8325 8335 1659
mp 7757 8321 8336
intro 8337
intro 8338
gen 8339
mp 443 8313 8340
= 1850 127
imp 8342 89
all 8343
imp 8344 89
imp 5900 108
imp 7002 8346
spec 124 584 8332
spec 8347 112 8348
* 633 591
s 8350
= 7 8351
imp 8352 89
all 8353
imp 8354 89
* 1 8351
+ 8356 5
= 762 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8355 8362
imp 8363 89
= 8 762
imp 8365 89
all 8366
imp 8367 89
imp 8364 8368
= 8 795
imp 8370 89
all 8371
imp 8372 89
imp 804 8373
all 8374
= 8 1234
imp 8376 89
all 8377
imp 8378 89
imp 7371 8379
all 8380
all 8381
spec 628 584 1659
spec 8382 267 8383
spec 8375 17 8384
spec 8369 1 8385
mp 6796 8386 1659
mp 8317 8349 8387
mp 8345 8388 1659
mp 436 8341 8389
imp 6885 8231
imp 4792 8391
all 8392
all 8393
imp 8394 89
all 8395
imp 8396 89
spec 8395 1 1659
= 5 267
imp 8399 89
= 737 591
imp 8401 89
all 8402
imp 8403 89
= 584 7484
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 7483 8409
imp 8410 89
= 127 7484
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 7483 8416
imp 8417 89
imp 8411 8418
imp 8404 8419
= 267 6855
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 6853 8425
imp 8426 89
imp 8265 8427
imp 1165 8428
all 8429
spec 8430 5 1659
spec 8420 1 8431
mp 755 8432 1659
* 371 1234
s 8434
= 7 8435
imp 8436 89
all 8437
imp 8438 89
* 1 8435
+ 8440 5
= 1496 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
imp 8448 8411
imp 8404 8449
imp 6909 8265
imp 1165 8451
all 8452
spec 8453 5 1659
spec 8450 1 8454
mp 755 8455 1659
mp 6862 8456 1659
mp 7932 8433 8457
intro 8458
= 25 584
imp 8460 89
all 8461
imp 8462 89
spec 7005 267 7006
spec 7012 267 7013
mp 865 8465 1659
mp 8463 8464 8466
mp 8400 8467 1659
mp 755 8459 8468
mp 7819 1659 8469
intro 8470
* 6 762
s 8472
= 169 8473
imp 8474 89
all 8475
imp 8476 89
* 1 8473
+ 8478 17
= 127 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8477 8484
imp 8485 89
subst 1619 5 267 1659 2804
* 861 795
s 8488
= 7 8489
imp 8490 89
all 8491
imp 8492 89
* 1 8489
+ 8494 5
= 1234 8495
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
imp 8493 8500
imp 8501 89
* 1281 762
s 8503
= 7 8504
imp 8505 89
all 8506
imp 8507 89
* 1 8504
+ 8509 5
= 127 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8508 8515
imp 8516 89
= 634 8489
imp 8518 89
all 8519
imp 8520 89
+ 8494 127
= 1234 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8521 8527
imp 8528 89
* 1281 1234
s 8530
= 3533 8531
imp 8532 89
all 8533
imp 8534 89
* 1 8531
+ 8536 267
= 1496 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8535 8542
imp 8543 89
= 7 8531
imp 8545 89
all 8546
imp 8547 89
+ 8536 5
= 1496 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
imp 8556 2275
imp 8544 8557
* 1882 1496
s 8559
= 169 8560
imp 8561 89
all 8562
imp 8563 89
* 1 8560
+ 8565 17
= 1862 8566
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 8564 8571
imp 8572 89
= 7 8560
imp 8574 89
all 8575
imp 8576 89
+ 8565 5
= 1862 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8577 8583
imp 8584 89
imp 8585 104
imp 8573 8586
all 8587
* 371 1862
s 8589
= 169 8590
imp 8591 89
all 8592
imp 8593 89
* 1 8590
+ 8595 17
= 1991 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8594 8601
imp 8602 89
= 7 8590
imp 8604 89
all 8605
imp 8606 89
+ 8595 5
= 1991 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
imp 8607 8613
imp 8614 89
imp 8615 104
imp 8603 8616
all 8617
all 8618
= 2101 534
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
imp 532 8624
imp 8625 89
= 2101 689
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 688 8631
imp 8632 89
imp 8633 104
imp 8626 8634
all 8635
all 8636
all 8637
spec 702 795 1659
spec 8638 762 8639
spec 8619 267 8640
spec 8588 112 8641
spec 8558 1 8642
mp 8529 8643 1659
mp 8502 8644 1659
subst 8517 112 1 8645 1659
intro 8646
* 6 1234
s 8648
= 169 8649
imp 8650 89
all 8651
imp 8652 89
* 1 8649
+ 8654 17
= 1496 8655
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 8653 8660
imp 8661 89
= 1 584
refl 267
law 8664
subst 8663 267 5 8487 8665
subst 8662 5 267 8666 1659
mp 8502 8647 8667
subst 8486 267 5 8487 8668
mp 7819 1659 8669
intro 8670
mp 8400 8471 8671
intro 8672
dne 8673
intro 8674
intro 8675
gen 8676
gen 8677
mp 8168 8398 8678
intro 8679
intro 8680
mp 8190 1659 1659
intro 8682
intro 8683
mp 8192 1659 8684
intro 8685
dne 8686
mp 8190 8681 8687
intro 8688
mp 8186 1659 1659
intro 8690
intro 8691
mp 8192 1659 8692
intro 8693
dne 8694
mp 8186 8689 8695
intro 8696
mp 8193 8697 1659
mp 8397 1659 8698
intro 8699
gen 8700
mp 8195 8390 8701
intro 8702
dne 8703
mp 8171 1659 8704
intro 8705
gen 8706
mp 8147 8164 8707
intro 8708
dne 8709
mp 8145 1659 8710
intro 8711
gen 8712
mp 8058 8134 8713
intro 8714
dne 8715
intro 8716
= 25 168
imp 8718 89
all 8719
imp 8720 89
imp 186 108
imp 8721 8722
spec 124 193 8332
spec 8723 17 8724
spec 102 1 1659
mp 102 8725 8726
mp 495 8727 1659
mp 352 8717 8728
intro 8729
intro 8730
gen 8731
mp 8082 8133 8732
mp 8061 8069 8733
intro 8734
intro 8735
intro 8736
gen 8737
gen 8738
gen 8739
gen 8740
mp 736 8048 8741
intro 8742
+ 542 5
= 8744 267
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 688 8749
imp 8750 89
+ 542 17
= 8752 267
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 532 8757
imp 8758 89
= 737 8173
imp 8760 89
all 8761
imp 8762 89
* 8173 1
+ 8764 112
= 8765 584
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8763 8770
imp 8771 89
= 7 8173
imp 8773 89
all 8774
imp 8775 89
+ 8764 5
= 8777 584
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 8776 8782
imp 8783 89
imp 8784 5428
imp 8772 8785
* 8204 1
+ 8787 17
= 8788 591
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8208 8793
imp 8794 89
= 7 8204
imp 8796 89
all 8797
imp 8798 89
+ 8787 5
= 8800 591
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 8799 8805
imp 8806 89
imp 8807 104
imp 8795 8808
all 8809
= 659 762
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 658 8815
imp 8816 89
= 377 762
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 375 8822
imp 8823 89
imp 8824 104
imp 8817 8825
all 8826
all 8827
spec 678 127 1659
spec 8828 252 8829
spec 8810 5 8830
spec 8786 1 8831
+ 8178 5
= 584 8833
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 8776 8838
imp 8839 89
imp 8840 8784
* 586 1
+ 8842 5
= 8843 591
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 590 8848
imp 8849 89
imp 600 8850
all 8851
= 762 259
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 257 8857
imp 8858 89
= 391 762
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 257 8864
imp 8865 89
imp 8859 8866
all 8867
all 8868
spec 683 127 1659
spec 8869 112 8870
spec 8852 17 8871
spec 8841 5 8872
mp 541 8873 1659
mp 8759 8832 8874
spec 8841 1 8872
mp 696 8876 1659
mp 8751 8875 8877
intro 8878
intro 8879
gen 8880
gen 8881
gen 8882
gen 8883
gen 8884
mp 703 8743 8885
intro 8886
mp 257 1659 1659
intro 8888
intro 8889
mp 265 1659 8890
intro 8891
dne 8892
mp 257 1659 8893
mp 263 1659 1659
intro 8895
intro 8896
mp 265 1659 8897
intro 8898
dne 8899
spec 8754 1 1659
* 500 5
+ 8902 17
= 8903 1
= 1 267
refl 127
law 8906
subst 8905 127 259 1659 8907
= 8903 42
= 542 533
spec 66 253 1659
spec 8910 1 8911
refl 391
law 8913
subst 8909 390 258 8912 8914
subst 8904 259 127 8908 8915
mp 392 8901 8916
intro 8917
mp 8756 1659 8918
intro 8919
gen 8920
mp 262 8900 8921
intro 8922
dne 8923
mp 395 8894 8924
intro 8925
intro 8926
gen 8927
gen 8928
gen 8929
gen 8930
mp 684 8887 8931
intro 8932
imp 645 89
all 8934
+ 640 17
= 641 8936
+ 1 127
= 8938 5044
= 127 112
imp 8939 8940
= 5023 13
= 267 5
imp 8942 8943
all 8944
spec 46 112 1659
spec 8945 17 8946
spec 8941 640 8947
+ 5708 127
= 8949 1
= 584 1
* 635 1
+ 8952 112
+ 5708 112
= 8953 8954
imp 352 5428
imp 121 8956
spec 214 5 1659
spec 8957 1 8958
= 737 635
imp 8960 89
all 8961
imp 8962 89
= 634 861
imp 8964 89
all 8965
imp 8966 89
+ 1016 112
= 8968 584
+ 8952 127
= 8970 584
imp 8971 204
imp 8969 8972
imp 8967 8973
= 3533 1281
imp 8975 89
all 8976
imp 8977 89
+ 1169 127
= 8979 591
* 861 1
+ 8981 267
= 8982 591
imp 8983 204
imp 8980 8984
imp 8978 8985
all 8986
= 3593 1882
imp 8988 89
all 8989
imp 8990 89
+ 1282 267
= 8992 762
* 1281 1
+ 8994 17
= 8995 762
imp 8996 204
imp 8993 8997
imp 8991 8998
all 8999
all 9000
= 634 2336
imp 9002 89
all 9003
imp 9004 89
+ 1883 112
= 9006 795
* 1882 1
+ 9008 17
= 9009 795
imp 9010 204
imp 9007 9011
imp 9005 9012
all 9013
all 9014
all 9015
= 641 1234
= 644 1234
imp 9018 204
imp 9017 9019
imp 639 9020
all 9021
all 9022
all 9023
all 9024
spec 653 267 1659
spec 9025 127 9026
spec 9016 17 9027
spec 9001 112 9028
spec 8987 1 9029
spec 8974 5 9030
mp 8963 9031 1659
mp 645 9032 1659
mp 642 9033 1659
mp 108 8959 9034
= 3533 861
imp 9036 89
all 9037
imp 9038 89
= 8949 584
= 8953 584
imp 9041 352
imp 9040 9042
imp 9039 9043
= 3593 1281
imp 9045 89
all 9046
imp 9047 89
+ 1169 267
= 9049 591
+ 8981 127
= 9051 591
imp 9052 204
imp 9050 9053
imp 9048 9054
all 9055
= 3651 1882
imp 9057 89
all 9058
imp 9059 89
+ 1282 584
= 9061 762
imp 9062 8997
imp 9060 9063
all 9064
all 9065
spec 9016 112 9027
spec 9066 17 9067
spec 9056 5 9068
spec 9044 1 9069
mp 639 9070 1659
mp 642 9071 1659
mp 645 9072 1659
mp 204 9035 9073
subst 1619 5 1 9074 2804
subst 4730 1 5 9075 4736
refl 8936
law 9077
subst 8955 5 1 9076 9078
= 1 8968
refl 644
law 9081
subst 9080 644 267 1659 9082
subst 8951 644 8936 9079 9083
subst 8950 267 8936 9084 1659
mp 8937 8948 9085
mp 5583 1659 9086
intro 9087
gen 9088
mp 8935 1659 9089
intro 9090
dne 9091
mp 37 1659 9092
intro 9093
gen 9094
mp 662 1659 9095
intro 9096
dne 9097
intro 9098
mp 670 1659 1659
intro 9100
intro 9101
mp 672 1659 9102
intro 9103
dne 9104
mp 670 9099 9105
intro 9106
mp 375 1659 1659
intro 9108
intro 9109
mp 672 1659 9110
intro 9111
dne 9112
mp 375 9107 9113
intro 9114
mp 673 9115 1659
intro 9116
mp 663 1659 1659
intro 9118
intro 9119
mp 665 1659 9120
intro 9121
dne 9122
mp 663 9117 9123
intro 9124
mp 658 1659 1659
intro 9126
intro 9127
mp 665 1659 9128
intro 9129
dne 9130
mp 658 9125 9131
intro 9132
mp 666 9133 1659
intro 9134
intro 9135
gen 9136
gen 9137
gen 9138
gen 9139
mp 679 8933 9140
intro 9141
s 8949
+ 9143 1
= 9144 8949
imp 9145 89
all 9146
imp 9147 89
spec 181 641 1659
+ 8968 1
= 9150 8949
imp 9151 89
all 9152
imp 9153 89
= 9144 8968
imp 9155 89
all 9156
imp 9157 89
+ 6075 267
s 9159
+ 9160 1
* 861 17
+ 9162 127
= 9161 9163
imp 9164 89
all 9165
imp 9166 89
+ 9163 1
= 9168 5
imp 9169 89
all 9170
imp 9171 89
= 9161 5
imp 9173 89
all 9174
imp 9175 89
imp 9172 9176
imp 9167 9177
* 1281 127
+ 9179 584
s 9180
+ 9181 1
= 9182 17
imp 9183 89
all 9184
imp 9185 89
= 9182 5
imp 9187 89
all 9188
imp 9189 89
imp 108 9190
imp 9186 9191
all 9192
s 641
spec 125 9194 1659
spec 9193 644 9195
spec 9178 641 9196
+ 5708 635
+ 9198 1
= 9199 8968
imp 9200 89
all 9201
imp 9202 89
= 9144 9198
imp 9204 89
all 9205
imp 9206 89
+ 6075 861
= 9161 9208
imp 9209 89
all 9210
imp 9211 89
+ 9208 1
= 9213 5
imp 9214 89
all 9215
imp 9216 89
imp 9217 9176
imp 9212 9218
+ 640 633
spec 9193 9220 9195
spec 9219 644 9221
+ 5708 633
+ 9223 1
= 9224 9198
imp 9225 89
all 9226
imp 9227 89
= 9144 9223
imp 9229 89
all 9230
imp 9231 89
+ 6075 635
= 9161 9233
imp 9234 89
all 9235
imp 9236 89
+ 9233 1
= 9238 5
imp 9239 89
all 9240
imp 9241 89
imp 9242 9176
imp 9237 9243
+ 640 371
spec 9193 9245 9195
spec 9244 9220 9246
= 9194 9245
= 9143 1
imp 9249 9176
spec 110 9194 1659
spec 9250 9245 9251
= 1 9223
addS 640 112
law 9254
refl 9245
law 9256
subst 9253 9245 9194 9255 9257
mp 9248 9252 9258
mp 9232 9247 9259
+ 5708 1
= 9261 5708
imp 9262 89
all 9263
imp 9264 89
+ 6075 1
= 9266 6075
imp 9267 89
all 9268
imp 9269 89
= 3533 5
imp 9271 89
all 9272
imp 9273 89
+ 6075 5
= 9238 9275
imp 9276 89
all 9277
imp 9278 89
imp 9274 9279
imp 9270 9280
+ 9179 1
= 9282 9179
imp 9283 89
all 9284
imp 9285 89
+ 9179 17
+ 9287 1
+ 9179 5
= 9288 9289
imp 9290 89
all 9291
imp 9292 89
imp 108 9293
imp 9286 9294
all 9295
+ 7184 1
= 9297 112
imp 9298 89
all 9299
imp 9300 89
+ 7184 17
+ 9302 1
= 9303 135
imp 9304 89
all 9305
imp 9306 89
imp 108 9307
imp 9301 9308
all 9309
all 9310
spec 144 640 1659
spec 9311 640 9312
spec 9296 371 9313
spec 9281 633 9314
spec 92 640 1659
mp 9265 9315 9316
mp 639 9317 1659
mp 9228 9260 9318
mp 9207 9222 9319
+ 1016 1
= 9321 8968
imp 9322 89
all 9323
imp 9324 89
= 9199 1016
imp 9326 89
all 9327
imp 9328 89
= 9213 9162
imp 9330 89
all 9331
imp 9332 89
+ 9162 1
= 9334 5
imp 9335 89
all 9336
imp 9337 89
imp 9338 9217
imp 9333 9339
+ 9179 1281
+ 9341 1
= 9342 17
imp 9343 89
all 9344
imp 9345 89
= 9342 5
imp 9347 89
all 9348
imp 9349 89
imp 108 9350
imp 9346 9351
all 9352
spec 125 9220 1659
spec 9353 643 9354
spec 9340 644 9355
* 635 168
+ 9357 1
= 9358 1016
imp 9359 89
all 9360
imp 9361 89
= 9199 9357
imp 9363 89
all 9364
imp 9365 89
* 861 371
= 9213 9367
imp 9368 89
all 9369
imp 9370 89
+ 9367 1
= 9372 5
imp 9373 89
all 9374
imp 9375 89
imp 9376 9217
imp 9371 9377
* 633 6
spec 9353 9379 9354
spec 9378 643 9380
= 9220 9379
= 9198 1
imp 9383 9217
spec 110 9220 1659
spec 9384 9379 9385
= 1 9357
mulS 633 5
law 9388
refl 9379
law 9390
subst 9387 9379 9220 9389 9391
mp 9382 9386 9392
mp 9366 9381 9393
= 9372 1169
imp 9395 89
all 9396
imp 9397 89
imp 5904 9398
imp 6074 9399
= 3651 1281
imp 9401 89
all 9402
imp 9403 89
* 1281 17
+ 9405 1
= 9406 1282
imp 9407 89
all 9408
imp 9409 89
imp 108 9410
imp 9404 9411
all 9412
= 7083 112
imp 9414 89
all 9415
imp 9416 89
* 1882 17
+ 9418 1
= 9419 148
imp 9420 89
all 9421
imp 9422 89
imp 108 9423
imp 9417 9424
all 9425
all 9426
spec 157 633 1659
spec 9427 633 9428
spec 9413 6 9429
spec 9400 1 9430
mp 6070 9431 6108
mp 186 9432 1659
mp 9362 9394 9433
mp 9329 9356 9434
= 644 644
spec 9323 17 1659
mp 9436 9437 9082
intro 9438
mp 9325 9435 9439
mp 9203 9320 9440
mp 9158 9197 9441
= 644 641
= 8968 1
imp 9444 9172
spec 110 644 1659
spec 9445 641 9446
= 1 8949
refl 641
law 9449
subst 9448 641 267 1659 9450
subst 9444 267 641 9451 1659
mp 9443 9447 9452
mp 9154 9442 9453
mp 9148 9149 9454
intro 9455
imp 204 89
spec 631 1 1659
spec 630 5 9458
mp 9457 9459 1659
mp 186 9456 9460
intro 9461
dne 9462
intro 9463
intro 9464
intro 9465
gen 9466
gen 9467
gen 9468
gen 9469
gen 9470
gen 9471
mp 654 9142 9472
intro 9473
imp 4730 89
spec 210 1 1659
spec 209 5 9476
imp 360 352
spec 206 5 1659
spec 9478 1 9479
mp 200 9480 1659
mp 204 9477 9481
imp 5428 121
spec 110 5 1659
spec 9483 1 9484
subst 4730 1 5 1659 4736
mp 104 9485 9486
mp 108 1659 9487
intro 9488
mp 9475 9482 9489
intro 9490
gen 9491
gen 9492
mp 632 9474 9493
intro 9494
+ 5 258
= 9496 127
spec 8327 258 1659
* 5 500
+ 17 9499
= 9500 1
= 25 42
spec 15 5 1659
spec 9502 258 9503
subst 9501 259 127 8908 9504
mp 9497 9498 9505
intro 9506
mp 8329 1659 9507
intro 9508
gen 9509
mp 262 8900 9510
intro 9511
dne 9512
intro 9513
gen 9514
gen 9515
gen 9516
gen 9517
mp 629 9495 9518
intro 9519
= 7 127
imp 9521 89
all 9522
imp 9523 89
* 6 267
s 9525
* 9526 1
* 8173 17
s 9528
= 9527 9529
imp 9530 89
all 9531
imp 9532 89
imp 9524 9533
all 9534
imp 9535 89
all 9536
imp 204 440
imp 317 9538
all 9539
* 6 584
s 9541
* 9542 1
* 6783 17
s 9544
= 9543 9545
imp 9546 89
all 9547
imp 9548 89
imp 495 9549
all 9550
imp 9551 89
all 9552
imp 9553 89
imp 9540 9554
imp 432 9555
spec 514 17 1659
spec 9556 5 9557
mp 565 9558 1659
mp 572 9559 1659
+ 8178 112
= 5 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 8763 9566
imp 9567 89
imp 771 7819
imp 755 9569
all 9570
all 9571
imp 9572 89
imp 9568 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
s 8902
* 499 267
+ 9580 17
* 9579 9581
+ 267 9582
= 9583 534
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
imp 532 9588
imp 9589 89
* 8204 112
s 9591
* 8203 591
+ 9593 127
* 9592 9594
+ 591 9595
= 9596 593
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 590 9601
imp 9602 89
imp 600 9603
imp 583 9604
all 9605
all 9606
imp 9607 89
imp 9590 9608
imp 9609 89
s 390
* 252 127
+ 9612 5
* 9611 9613
+ 127 9614
spec 9576 9615 1659
= 25 499
imp 9617 89
all 9618
imp 9619 89
imp 121 7011
spec 175 5 1659
spec 9621 252 9622
= 128 499
imp 9624 89
all 9625
imp 9626 89
imp 2270 121
imp 2637 9628
imp 108 707
imp 1314 9630
all 9631
spec 125 5 1659
spec 9632 112 9633
spec 9629 252 9634
mp 2266 9635 1659
+ 6681 1
= 9637 499
imp 9638 89
all 9639
imp 9640 89
= 128 6681
imp 9642 89
all 9643
imp 9644 89
* 51 267
= 1329 9646
imp 9647 89
all 9648
imp 9649 89
+ 9646 1
= 9651 5
imp 9652 89
all 9653
imp 9654 89
imp 9655 2270
imp 9650 9656
imp 108 7616
imp 2373 9658
all 9659
spec 125 112 1659
spec 9660 6203 9661
spec 9657 252 9662
= 112 6203
imp 2275 2270
spec 110 112 1659
spec 9665 6203 9666
= 1 6681
spec 56 112 1659
refl 6203
law 9670
subst 9668 6203 112 9669 9671
mp 9664 9667 9672
mp 9645 9663 9673
= 128 127
imp 9675 89
all 9676
imp 9677 89
= 304 371
imp 9679 89
all 9680
imp 9681 89
= 304 633
imp 9683 89
all 9684
imp 9685 89
= 9651 640
imp 9687 89
all 9688
imp 9689 89
imp 2270 9690
imp 9686 9691
= 304 635
imp 9693 89
all 9694
imp 9695 89
+ 2226 1
= 9697 1016
imp 9698 89
all 9699
imp 9700 89
imp 108 9701
imp 9696 9702
all 9703
= 9697 148
imp 9705 89
all 9706
imp 9707 89
imp 108 9708
imp 565 9709
all 9710
all 9711
spec 157 51 1659
spec 9712 168 9713
spec 9704 112 9714
spec 9692 112 9715
spec 308 17 1659
mp 9682 9716 9717
spec 92 112 1659
mp 9678 9718 9719
mp 9641 9674 9720
mp 9627 9636 9721
mp 9620 9623 9722
mp 532 1659 9723
* 1 9613
+ 9725 127
* 9726 253
+ 9727 5
= 9615 9728
spec 9585 9726 1659
s 542
* 9731 9581
+ 267 9732
* 1 9581
+ 9734 267
* 9735 500
+ 9736 17
= 9733 9737
s 8764
* 8172 584
+ 9740 5
* 9739 9741
+ 584 9742
* 1 9741
+ 9744 584
* 9745 8173
+ 9746 5
= 9743 9747
all 9748
s 8787
* 8203 17
+ 9751 5
* 9750 9752
+ 17 9753
* 1 9752
+ 9755 17
* 9756 8204
+ 9757 5
= 9754 9758
all 9759
all 9760
spec 527 252 1659
spec 9761 127 9762
spec 9749 5 9763
spec 9738 1 9764
mp 9729 9730 9765
intro 9766
mp 9587 9724 9767
intro 9768
mp 9590 1659 9769
= 8842 9595
imp 9771 89
all 9772
imp 9773 89
* 7346 1
= 9775 5
imp 9776 89
all 9777
imp 9778 89
+ 762 5
= 9780 7383
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 7382 9785
imp 9786 89
imp 9779 9787
imp 7390 9788
+ 9740 112
* 9529 9790
= 169 7392
imp 9792 89
all 9793
imp 9794 89
+ 7397 17
= 795 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9795 9801
imp 9802 89
* 7392 1
= 9804 5
imp 9805 89
all 9806
imp 9807 89
+ 795 5
= 9809 9796
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 9795 9814
imp 9815 89
imp 9808 9816
imp 9803 9817
all 9818
= 169 7940
imp 9820 89
all 9821
imp 9822 89
+ 7945 17
= 1234 9824
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9823 9829
imp 9830 89
* 7940 1
= 9832 5
imp 9833 89
all 9834
imp 9835 89
+ 1234 5
= 9837 9824
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 9823 9842
imp 9843 89
imp 9836 9844
imp 9831 9845
all 9846
all 9847
= 1496 534
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 532 9853
imp 9854 89
+ 1496 5
= 9856 534
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 532 9861
imp 9862 89
imp 546 9863
imp 9855 9864
all 9865
all 9866
all 9867
spec 560 584 1659
spec 9868 267 9869
spec 9848 5 9870
spec 9819 1 9871
spec 9789 9791 9872
mp 600 9873 1659
= 8842 9592
imp 9875 89
all 9876
imp 9877 89
* 861 591
s 9879
* 9880 127
s 9881
= 9775 9882
imp 9883 89
all 9884
imp 9885 89
* 9882 5
= 9775 9887
imp 9888 89
all 9889
imp 9890 89
imp 9886 9891
= 9804 17
imp 9893 89
all 9894
imp 9895 89
= 9804 69
imp 9897 89
all 9898
imp 9899 89
imp 9896 9900
all 9901
spec 337 9526 1659
spec 9902 9529 9903
spec 9892 9790 9904
= 7 584
imp 9906 89
all 9907
imp 9908 89
* 6 591
s 9910
* 9911 1
= 9912 9882
imp 9913 89
all 9914
imp 9915 89
imp 9909 9916
spec 9917 5 1659
mp 583 9918 1659
mp 9878 9905 9919
mp 9774 9874 9920
intro 9921
intro 9922
gen 9923
gen 9924
mp 9607 9770 9925
intro 9926
mp 9610 9616 9927
intro 9928
mp 9578 1659 9929
intro 9930
gen 9931
mp 9537 9560 9932
intro 9933
dne 9934
intro 9935
intro 9936
intro 9937
gen 9938
gen 9939
gen 9940
gen 9941
mp 624 9520 9942
intro 9943
mp 532 1659 1659
intro 9945
intro 9946
mp 540 1659 9947
intro 9948
dne 9949
mp 532 1659 9950
mp 538 1659 1659
intro 9952
intro 9953
mp 540 1659 9954
intro 9955
dne 9956
+ 584 17
= 9958 9561
imp 9959 89
all 9960
imp 9961 89
= 8764 17
imp 9963 89
all 9964
+ 591 112
+ 8209 127
= 9966 9967
imp 9968 89
all 9969
imp 9970 89
* 8 8173
+ 9972 112
= 9958 9973
spec 9969 8 1659
* 18 8204
+ 9976 127
= 5044 9977
* 5 8173
+ 9979 112
= 1 591
refl 584
law 9982
subst 9981 584 9980 1659 9983
* 17 8204
+ 9985 127
+ 9986 1
= 9987 9977
* 8204 5
= 1 9989
refl 8764
law 9991
subst 9990 8764 17 1659 9992
subst 5586 17 8764 9993 5594
+ 9986 9989
= 9995 1
* 1 4099
* 5 4099
+ 268 112
+ 9998 9999
+ 5 10000
+ 4090 10001
+ 9997 10002
+ 1 10003
= 1 9977
= 9977 1
+ 9998 268
+ 5 10007
+ 4090 10008
+ 9997 10009
+ 1 10010
+ 10011 112
* 267 584
* 5 10013
* 17 10013
+ 10015 5584
+ 17 10016
+ 922 10017
+ 10014 10018
+ 5 10019
+ 10020 127
= 10021 1
+ 10010 112
+ 1 10023
+ 10019 127
+ 5 10025
= 10026 8
= 10025 1
+ 10009 112
+ 9997 10029
+ 10018 127
+ 10014 10031
+ 10014 1
= 10032 10033
= 10031 1
+ 10008 112
+ 4090 10036
+ 10017 127
+ 922 10038
+ 922 1
= 10039 10040
= 10038 1
+ 10007 112
+ 5 10043
+ 10016 127
+ 17 10045
= 10046 25
+ 10016 1
+ 5584 1
+ 10015 10049
= 10048 10050
* 584 591
* 112 10052
+ 10053 5
+ 10054 1
+ 10053 8
= 10055 10056
all 10057
spec 23 9998 1659
spec 10058 268 10059
spec 10051 112 10060
refl 10044
law 10062
subst 10047 10043 10000 10061 10063
+ 10017 1
+ 17 10048
= 10065 10066
+ 112 8
= 159 10068
all 10069
spec 23 5 1659
spec 10070 10007 10071
spec 10067 112 10072
subst 10042 10044 10001 10064 10073
refl 10037
law 10075
subst 10041 10036 10001 10074 10076
+ 10018 1
+ 922 10065
= 10078 10079
+ 3414 5
+ 10081 1
+ 3414 8
= 10082 10083
all 10084
spec 23 4090 1659
spec 10085 10008 10086
spec 10080 112 10087
subst 10035 10037 10002 10077 10088
refl 10030
law 10090
subst 10034 10029 10002 10089 10091
+ 10019 1
+ 10014 10078
= 10093 10094
* 17 10052
+ 10096 5
+ 10097 1
+ 10096 8
= 10098 10099
all 10100
spec 23 9997 1659
spec 10101 10009 10102
spec 10095 112 10103
subst 10028 10030 10003 10092 10104
refl 10024
law 10106
subst 10027 10023 10003 10105 10107
+ 10020 1
+ 5 10093
= 10109 10110
spec 23 1 1659
spec 22 10010 10112
spec 10111 112 10113
subst 10022 10024 10004 10108 10114
= 9977 8938
= 9976 1
+ 4099 267
+ 51 10118
* 13 10119
+ 5 17
+ 10013 584
+ 51 10122
* 10121 10123
= 10124 1
+ 9997 4090
+ 1 10126
+ 10127 10008
+ 10014 922
+ 5 10129
+ 10130 10017
= 10131 1
+ 10126 10008
+ 1 10133
+ 10129 10017
+ 5 10135
= 10136 8
+ 10129 1
+ 10014 10040
= 10138 10139
spec 10101 4090 10102
spec 10140 10008 10141
refl 10134
law 10143
subst 10137 10133 10010 10142 10144
+ 10130 1
+ 5 10138
= 10146 10147
spec 22 10126 10112
spec 10148 10008 10149
subst 10132 10134 10011 10145 10150
* 1 10119
* 5 10119
+ 10152 10153
* 5 10123
* 17 10123
+ 10155 10156
= 10157 1
+ 10127 10153
+ 10130 10156
= 10160 10146
= 10156 1
* 5 51
* 5 10118
+ 10163 10164
* 17 51
* 17 10122
+ 10166 10167
= 10168 1
+ 5 10164
+ 17 10167
= 10171 25
+ 10013 1
* 17 10173
+ 10015 70
= 10174 10175
* 112 8
+ 148 326
= 10177 10178
all 10179
spec 74 5 1659
spec 10180 4099 10181
spec 10176 267 10182
refl 10170
law 10184
subst 10172 10164 10007 10183 10185
+ 1 10167
= 10168 10187
refl 10165
law 10189
subst 10188 10163 5 4738 10190
subst 10169 10170 10008 10186 10191
* 17 304
+ 10166 70
= 10193 10194
spec 10180 51 10181
spec 10195 10118 10196
subst 10162 10165 10008 10192 10197
refl 10159
law 10199
subst 10161 10153 10008 10198 10200
+ 1 10156
= 10157 10202
= 10155 1
* 1 10118
+ 52 10205
* 5 10122
+ 10163 10207
= 10208 1
+ 1 10205
+ 5 10207
= 10211 8
* 5 10173
+ 10014 59
= 10213 10214
spec 74 1 1659
spec 73 4099 10216
spec 10215 267 10217
refl 10210
law 10219
subst 10212 10205 10126 10218 10220
+ 1 10207
= 10208 10222
spec 53 1 1659
refl 10206
law 10225
subst 10223 52 1 10224 10226
subst 10209 10210 10127 10221 10227
* 5 304
+ 10163 59
= 10229 10230
spec 73 51 10216
spec 10231 10118 10232
subst 10204 10206 10127 10228 10233
refl 10154
law 10235
subst 10203 10152 10127 10234 10236
subst 10158 10159 10128 10201 10237
* 10121 1
+ 59 70
= 10239 10240
spec 80 1 1659
spec 79 5 10242
spec 10241 10119 10243
subst 10125 10154 10128 10238 10244
subst 10125 10128 10011 10151 10245
* 13 8173
* 10121 8204
= 10248 10239
= 8204 1
+ 10118 51
+ 10122 51
= 10252 1
+ 51 267
+ 4099 10254
+ 10013 304
+ 51 10173
= 10256 10257
+ 10052 8
+ 10052 1
+ 5 10260
= 10259 10261
all 10262
spec 34 4099 1659
spec 10263 51 10264
spec 10258 267 10265
+ 4099 5087
+ 584 51
+ 10013 10268
= 10269 10173
+ 1 584
= 1488 10271
spec 15 267 1659
spec 10272 51 10273
refl 10267
law 10275
subst 10270 5087 10254 10274 10276
+ 10122 1
+ 10013 1488
= 10278 10279
+ 10052 5
+ 10281 1
= 10282 10259
all 10283
spec 23 4099 1659
spec 10284 267 10285
spec 10280 51 10286
subst 10253 10267 10255 10277 10287
subst 10253 10255 10119 10266 10288
s 10118
= 1 10252
+ 10118 0
s 10292
+ 10122 0
s 10294
= 10295 193
add0 10118
law 10297
refl 10293
law 10299
subst 10296 10292 10118 10298 10300
addS 10118 0
law 10302
subst 10253 10293 10290 10301 10303
refl 10251
law 10305
subst 10291 10251 10290 10304 10306
= 8204 193
= 8203 1
* 5073 267
* 10254 584
= 10311 1
+ 267 4099
spec 10272 4099 10273
+ 9646 4099
* 51 584
+ 10316 10013
+ 1 10013
= 10317 10318
spec 56 267 1659
refl 10315
law 10321
subst 10319 9646 267 10320 10322
* 10254 1
+ 55 1268
= 10324 10325
+ 51 5
* 10327 1
+ 55 59
= 10328 10329
all 10330
spec 80 51 1659
spec 10331 127 10332
spec 10326 267 10333
subst 10312 10315 10313 10323 10334
subst 10312 10313 10118 10314 10335
= 8203 4824
= 635 1
= 1 5087
= 5087 1
+ 127 0
s 10341
= 4660 193
add0 127
law 10344
refl 10342
law 10346
subst 10343 10341 127 10345 10347
addS 127 0
law 10349
subst 10340 10342 633 10348 10350
refl 5085
law 10352
subst 10339 5085 633 10351 10353
subst 10338 5085 5073 5090 10354
refl 8172
law 10356
subst 10337 633 5073 10355 10357
subst 10309 10310 10118 10336 10358
refl 8173
law 10360
subst 10308 8172 10118 10359 10361
subst 10250 10290 10251 10307 10362
subst 10250 10251 10119 10289 10363
refl 10247
law 10365
subst 10249 8173 10119 10364 10366
= 9976 8209
spec 9502 1 9503
refl 9972
law 10370
subst 10368 8 13 10369 10371
subst 10117 10247 10120 10367 10372
subst 10117 10120 10011 10246 10373
refl 9973
law 10375
subst 10116 9972 10011 10374 10376
subst 10006 10012 10004 10115 10377
subst 10005 9973 10004 10378 10376
+ 10001 10127
+ 5584 127
+ 10015 10381
+ 17 10382
+ 10383 10130
= 10384 1
+ 4090 10000
+ 9997 10386
+ 1 10387
+ 5 10388
+ 922 10382
+ 10014 10390
+ 5 10391
+ 17 10392
= 10393 1
+ 5 10387
+ 1 10395
+ 17 10391
+ 5 10397
= 10398 8
= 10397 1
+ 5 10386
+ 9997 10401
+ 17 10390
+ 10014 10403
= 10404 10033
+ 17 10040
+ 922 25
= 10406 10407
+ 5 113
= 10068 10409
all 10410
spec 34 5 1659
spec 10411 4090 10412
spec 10408 10000 10413
refl 10402
law 10415
subst 10405 10401 10002 10414 10416
+ 17 10033
+ 10014 25
= 10418 10419
spec 10411 9997 10412
spec 10420 10386 10421
subst 10400 10402 10003 10417 10422
refl 10396
law 10424
subst 10399 10395 10003 10423 10425
spec 10411 1 10412
spec 32 10387 10427
subst 10394 10396 10004 10426 10428
+ 10000 10127
+ 5 10430
+ 10382 10130
+ 17 10432
= 10433 25
= 10432 1
+ 4090 9999
+ 9997 10436
+ 1 10437
+ 9998 10438
+ 922 10381
+ 10014 10440
+ 5 10441
+ 10015 10442
= 10443 1
+ 9998 10437
+ 1 10445
+ 10015 10441
+ 5 10447
= 10448 8
= 10447 1
+ 9998 10436
+ 9997 10451
+ 10015 10440
+ 10014 10453
= 10454 10033
+ 10015 10040
+ 10015 1
+ 922 10457
= 10456 10458
+ 10053 1
+ 5 10460
= 10056 10461
all 10462
spec 34 9998 1659
spec 10463 4090 10464
spec 10459 9999 10465
refl 10452
law 10467
subst 10455 10451 10386 10466 10468
+ 10015 10033
+ 10014 10457
= 10470 10471
spec 10463 9997 10464
spec 10472 10436 10473
subst 10450 10452 10387 10469 10474
refl 10446
law 10476
subst 10449 10445 10387 10475 10477
+ 10015 8
+ 5 10457
= 10479 10480
spec 10463 1 10464
spec 10481 10437 10482
subst 10444 10446 10388 10478 10483
+ 9999 10127
+ 9998 10485
+ 10381 10130
+ 10015 10487
= 10488 10457
= 10487 1
+ 4090 112
+ 9997 10491
+ 1 10492
+ 268 10493
+ 922 127
+ 10014 10495
+ 5 10496
+ 5584 10497
= 10498 1
+ 268 10492
+ 1 10500
+ 5584 10496
+ 5 10502
= 10503 8
= 10502 1
+ 268 10491
+ 9997 10506
+ 5584 10495
+ 10014 10508
= 10509 10033
+ 5584 10040
+ 922 10049
= 10511 10512
+ 6403 8
+ 6403 1
+ 5 10515
= 10514 10516
all 10517
spec 34 268 1659
spec 10518 4090 10519
spec 10513 112 10520
refl 10507
law 10522
subst 10510 10506 10436 10521 10523
+ 5584 10033
+ 10014 10049
= 10525 10526
spec 10518 9997 10519
spec 10527 10491 10528
subst 10505 10507 10437 10524 10529
refl 10501
law 10531
subst 10504 10500 10437 10530 10532
+ 5584 8
+ 5 10049
= 10534 10535
spec 10518 1 10519
spec 10536 10492 10537
subst 10499 10501 10438 10533 10538
+ 112 10127
+ 268 10540
+ 127 10130
+ 5584 10542
= 10543 10049
= 10542 1
+ 112 10126
+ 1 10546
+ 127 10129
+ 5 10548
= 10549 8
= 10548 1
+ 112 4090
+ 9997 10552
+ 127 922
+ 10014 10554
= 10555 10033
= 128 8938
spec 15 112 1659
spec 10557 4090 10558
refl 10553
law 10560
subst 10556 10552 10491 10559 10561
+ 127 10033
+ 10014 128
= 10563 10564
+ 267 8
+ 5 1329
= 10566 10567
all 10568
spec 34 112 1659
spec 10569 9997 10570
spec 10565 4090 10571
subst 10551 10553 10492 10562 10572
refl 10547
law 10574
subst 10550 10546 10492 10573 10575
spec 10569 1 10570
spec 5080 10126 10577
subst 10545 10547 10493 10576 10578
refl 10541
law 10580
subst 10544 10540 10493 10579 10581
+ 10381 1
+ 5584 128
= 10583 10584
+ 6403 5
+ 10586 1
= 10587 10514
all 10588
spec 23 268 1659
spec 10589 112 10590
spec 10585 10127 10591
subst 10490 10541 10494 10582 10592
subst 10490 10494 10438 10539 10593
refl 10486
law 10595
subst 10489 10485 10438 10594 10596
+ 10382 1
+ 10015 10583
= 10598 10599
spec 10058 9999 10059
spec 10600 10127 10601
subst 10435 10486 10439 10597 10602
subst 10435 10439 10388 10484 10603
refl 10431
law 10605
subst 10434 10430 10388 10604 10606
+ 10383 1
+ 17 10598
= 10608 10609
spec 10070 10000 10071
spec 10610 10127 10611
subst 10385 10431 10389 10607 10612
subst 10385 10389 10004 10429 10613
+ 10001 8764
+ 10383 9989
= 10616 10608
= 9989 1
* 10119 1
* 10123 5
= 10620 1
* 10118 1
+ 55 10622
* 10122 5
+ 233 10624
= 10625 1
+ 1 10622
+ 5 10624
= 10628 8
= 10624 1
+ 4149 1268
* 10013 5
+ 10632 6326
= 10633 1
+ 9997 1268
+ 10014 6326
= 10636 10033
= 1539 4824
spec 66 267 1659
spec 10638 1 10639
refl 10635
law 10641
subst 10637 1268 4090 10640 10642
+ 1 6326
= 10633 10644
= 10632 1
* 127 4090
* 267 922
= 10648 1
* 2843 267
* 268 1
* 5 1268
= 10651 10652
spec 85 127 4954
spec 10653 267 10654
* 1413 267
* 4130 584
= 10657 4824
spec 4091 1 4092
refl 10656
law 10660
subst 10658 1413 2843 10659 10661
= 1 10657
spec 6330 1 6331
spec 4133 267 10664
subst 10663 10656 10647 10665 10661
subst 10649 10656 10650 10662 10666
subst 10649 10650 9997 10655 10667
* 267 6326
= 10669 1268
refl 4150
law 10671
subst 10670 1268 4090 10640 10672
* 10013 1
* 267 1539
= 10674 10675
spec 6330 267 6331
spec 10676 1 10677
subst 10646 4150 10647 10673 10678
subst 10646 10647 9997 10668 10679
refl 10631
law 10681
subst 10645 4149 9997 10680 10682
subst 10634 10635 10126 10643 10683
* 10122 1
+ 10674 1539
= 10685 10686
* 10281 1
* 10052 1
+ 10689 59
= 10688 10690
all 10691
spec 80 4099 1659
spec 10692 267 10693
spec 10687 1 10694
subst 10630 10631 10126 10684 10695
refl 10627
law 10697
subst 10629 10622 10126 10696 10698
+ 1 10624
= 10625 10700
spec 56 1 1659
refl 10623
law 10703
subst 10701 55 1 10702 10704
subst 10626 10627 10127 10699 10705
* 10123 1
+ 55 10685
= 10707 10708
spec 10331 10118 10332
spec 10709 1 10710
subst 10621 10623 10127 10706 10711
= 9989 64
subst 10713 8173 10119 10364 9992
subst 10618 10619 10127 10712 10714
refl 10615
law 10716
subst 10617 8764 10127 10715 10717
+ 1 9989
= 9995 10719
= 9986 1
= 9986 8938
= 9985 1
= 9985 70
refl 9979
law 10725
subst 10724 8173 10119 10364 10726
subst 10723 10153 10008 10198 10727
refl 9980
law 10729
subst 10722 9979 10008 10728 10730
subst 10721 10036 10001 10074 10731
+ 9980 8764
refl 10733
law 10734
subst 10720 9980 10001 10732 10735
subst 9996 10615 10380 10718 10736
subst 9996 10380 10004 10614 10737
subst 9996 10004 9973 10379 10738
subst 9988 8764 17 9994 10739
subst 9978 9980 584 9984 10740
mp 9974 9975 10741
intro 10742
mp 9971 1659 10743
intro 10744
gen 10745
mp 9965 1659 10746
intro 10747
dne 10748
mp 9962 1659 10749
intro 10750
gen 10751
mp 537 9957 10752
intro 10753
dne 10754
mp 551 9951 10755
intro 10756
intro 10757
intro 10758
gen 10759
gen 10760
gen 10761
gen 10762
gen 10763
mp 561 9944 10764
intro 10765
+ 4084 17
* 738 10767
+ 112 10768
= 10769 1
* 1 4107
* 1 3420
* 112 112
* 17 10773
* 1 10774
+ 17 3420
+ 5 10776
+ 10775 10777
+ 10772 10778
+ 10771 10779
+ 64 10780
* 5 10767
+ 10782 112
* 10783 633
+ 10784 17
= 1 10785
= 10785 1
+ 10775 10776
+ 10772 10788
+ 10771 10789
+ 64 10790
+ 10791 5
* 5 4086
* 127 127
* 112 10794
* 5 10795
+ 112 4095
+ 10796 10797
+ 4096 10798
+ 10793 10799
+ 3187 10800
+ 10801 17
= 10802 1
+ 10790 5
+ 64 10804
+ 10800 17
+ 3187 10806
+ 3187 1
= 10807 10808
= 10806 1
+ 10789 5
+ 10771 10811
+ 10799 17
+ 10793 10813
+ 10793 1
= 10814 10815
= 10813 1
+ 10788 5
+ 10772 10818
+ 10798 17
+ 4096 10820
+ 4096 1
= 10821 10822
= 10820 1
+ 10776 5
+ 10775 10825
+ 10797 17
+ 10796 10827
+ 10796 1
= 10828 10829
= 10827 1
+ 5 3420
+ 17 10832
+ 112 25
+ 17 113
= 10834 10835
spec 5081 5 5082
spec 10836 3420 10837
+ 3420 5
+ 17 10839
+ 4095 17
+ 112 10841
= 10842 113
+ 4095 1
+ 1 4095
= 10844 10845
spec 15 3420 1659
spec 10846 5 10847
refl 10840
law 10849
subst 10843 10839 10832 10848 10850
+ 10797 1
+ 112 10844
= 10852 10853
spec 5100 3420 5101
spec 10854 5 10855
subst 10831 10840 10833 10851 10856
subst 10831 10833 10777 10838 10857
refl 10826
law 10859
subst 10830 10825 10777 10858 10860
+ 10798 1
+ 10796 10852
= 10862 10863
* 267 267
* 127 10865
* 17 10866
+ 10867 5
+ 10868 1
+ 10867 8
= 10869 10870
all 10871
spec 23 10775 1659
spec 10872 10776 10873
spec 10864 5 10874
subst 10824 10826 10778 10861 10875
refl 10819
law 10877
subst 10823 10818 10778 10876 10878
+ 10799 1
+ 4096 10862
= 10880 10881
* 17 4099
+ 10883 5
+ 10884 1
+ 10883 8
= 10885 10886
all 10887
spec 23 10772 1659
spec 10888 10788 10889
spec 10882 5 10890
subst 10817 10819 10779 10879 10891
refl 10812
law 10893
subst 10816 10811 10779 10892 10894
+ 10800 1
+ 10793 10880
= 10896 10897
* 17 869
+ 10899 5
+ 10900 1
+ 10899 8
= 10901 10902
all 10903
spec 23 10771 1659
spec 10904 10789 10905
spec 10898 5 10906
subst 10810 10812 10780 10895 10907
refl 10805
law 10909
subst 10809 10804 10780 10908 10910
+ 10801 1
+ 3187 10896
= 10912 10913
+ 10839 1
+ 3420 8
= 10915 10916
all 10917
spec 23 64 1659
spec 10918 10790 10919
spec 10914 5 10920
subst 10803 10805 10781 10911 10921
= 10785 42
= 10784 1
+ 10772 17
+ 64 10925
* 10926 5017
+ 4096 112
+ 3187 10928
* 10929 5073
= 10930 1
+ 64 10771
+ 10932 10789
+ 3187 10793
+ 10934 1
+ 3187 10815
= 10935 10936
spec 10918 10771 10919
spec 10937 10789 10938
* 64 5017
* 10925 5017
+ 10940 10941
* 3187 5073
* 10928 5073
+ 10943 10944
= 10945 1
+ 10932 10941
+ 10934 10944
= 10948 10935
= 10944 1
+ 10772 10775
+ 10951 10776
+ 4096 10796
+ 10953 1
+ 4096 10829
= 10954 10955
spec 10888 10775 10889
spec 10956 10776 10957
* 10772 5017
* 17 5017
+ 10959 10960
* 4096 5073
* 112 5073
+ 10962 10963
= 10964 1
+ 10951 10960
+ 10953 10963
= 10967 10954
= 10963 1
+ 10166 3420
* 112 51
+ 10971 4095
= 10972 10845
spec 53 17 1659
refl 10970
law 10975
subst 10973 10166 17 10974 10976
* 112 304
+ 10971 326
= 10978 10979
* 127 8
+ 3435 1413
= 10981 10982
all 10983
spec 74 17 1659
spec 10984 51 10985
spec 10980 112 10986
subst 10969 10970 10776 10977 10987
refl 10966
law 10989
subst 10968 10960 10776 10988 10990
+ 1 10963
= 10964 10992
= 10962 1
* 10772 51
* 10772 112
+ 10995 10996
* 4096 51
* 4096 127
+ 10998 10999
= 11000 1
+ 10772 10996
+ 4096 10999
= 11003 10822
= 10999 1
* 3420 112
* 1 11006
* 4095 127
* 5 11008
= 11009 59
* 4095 1
* 112 1413
= 11011 11012
all 4965
spec 86 17 1659
spec 11014 112 11015
spec 11013 112 11016
refl 11007
law 11018
subst 11010 11006 10774 11017 11019
* 4096 1
* 5 11011
= 11021 11022
spec 85 3420 4954
spec 11023 112 11024
subst 11005 11007 10775 11020 11025
refl 11002
law 11027
subst 11004 10996 10775 11026 11028
+ 1 10999
= 11000 11030
spec 53 10772 1659
refl 10997
law 11033
subst 11031 10995 10772 11032 11034
subst 11001 11002 10951 11029 11035
* 4096 304
+ 10998 11021
= 11037 11038
* 10883 8
* 10883 5
* 10883 1
+ 11041 11042
= 11040 11043
all 11044
spec 74 10772 1659
spec 11045 51 11046
spec 11039 112 11047
subst 10994 10997 10951 11036 11048
refl 10961
law 11050
subst 10993 10959 10951 11049 11051
subst 10965 10966 10952 10991 11052
* 10928 1
+ 11021 326
= 11054 11055
* 10884 1
+ 11042 59
= 11057 11058
all 11059
spec 80 10772 1659
spec 11060 17 11061
spec 11056 5017 11062
subst 10950 10961 10952 11053 11063
subst 10950 10952 10789 10958 11064
refl 10947
law 11066
subst 10949 10941 10789 11065 11067
+ 1 10944
= 10945 11069
= 10943 1
* 64 51
* 64 112
+ 11072 11073
* 3187 51
* 3187 127
+ 11075 11076
= 11077 1
+ 64 11073
+ 3187 11076
= 11080 10808
* 3187 1
* 5 70
= 11082 11083
spec 85 5 4954
spec 11084 112 11085
refl 11079
law 11087
subst 11081 11073 10771 11086 11088
+ 1 11076
= 11077 11090
spec 53 64 1659
refl 11074
law 11093
subst 11091 11072 64 11092 11094
subst 11078 11079 10932 11089 11095
* 3187 304
+ 11075 11082
= 11097 11098
* 3420 8
* 3420 5
* 3420 1
+ 11101 11102
= 11100 11103
all 11104
spec 74 64 1659
spec 11105 51 11106
spec 11099 112 11107
subst 11071 11074 10932 11096 11108
refl 10942
law 11110
subst 11070 10940 10932 11109 11111
subst 10946 10947 10933 11068 11112
* 10929 1
+ 11082 11054
= 11114 11115
* 10839 1
+ 11102 59
= 11117 11118
all 11119
spec 80 64 1659
spec 11120 10925 11121
spec 11116 5017 11122
subst 10931 10942 10933 11113 11123
subst 10931 10933 10791 10939 11124
* 10926 371
* 10929 633
= 11127 11114
= 633 1
spec 10557 51 10558
= 1 5085
= 5085 1
= 10342 193
add0 112
law 11134
refl 5052
law 11136
subst 11133 4771 112 11135 11137
addS 112 0
law 11139
subst 11132 5052 371 11138 11140
refl 5048
law 11142
subst 11131 5048 371 11141 11143
subst 11129 5048 5017 11130 11144
refl 11126
law 11146
subst 11128 371 5017 11145 11147
* 1 633
= 10784 11149
= 10783 1
+ 64 10772
+ 11152 17
+ 3187 4096
+ 11154 1
+ 3187 10822
= 11155 11156
spec 10918 10772 10919
spec 11157 17 11158
= 10783 5044
= 10782 1
* 1 10832
* 5 25
+ 3187 59
= 11163 11164
spec 73 5 10216
spec 11165 3420 11166
= 10782 59
= 10767 1
= 10767 42
spec 4121 17 4122
refl 517
law 11172
subst 11170 421 3420 11171 11173
subst 11169 10839 10832 10848 11174
refl 520
law 11176
subst 11168 517 10832 11175 11177
subst 11161 11162 11152 11167 11178
refl 521
law 11180
subst 11160 520 11152 11179 11181
subst 11151 11153 10926 11159 11182
refl 522
law 11184
subst 11150 521 10926 11183 11185
subst 10924 11126 10927 11148 11186
subst 10924 10927 10791 11125 11187
refl 523
law 11189
subst 10923 522 10791 11188 11190
subst 10787 10792 10781 10922 11191
subst 10786 523 10781 11192 11190
+ 10775 10832
+ 10772 11194
+ 10771 11195
+ 64 11196
+ 17 11197
+ 17 4095
+ 10796 11199
+ 4096 11200
+ 10793 11201
+ 3187 11202
+ 112 11203
= 11204 1
+ 17 11196
+ 64 11206
+ 112 11202
+ 3187 11208
= 11209 10808
= 11208 1
+ 17 11195
+ 10771 11212
+ 112 11201
+ 10793 11214
= 11215 10815
= 11214 1
+ 17 11194
+ 10772 11218
+ 112 11200
+ 4096 11220
= 11221 10822
= 11220 1
+ 10775 10833
+ 112 11199
+ 10796 11225
= 11226 10829
refl 11224
law 11228
subst 11227 10833 10777 10838 11229
+ 112 10829
+ 10796 113
= 11231 11232
spec 5081 10775 5082
spec 11233 10832 11234
subst 11223 11224 10778 11230 11235
refl 11219
law 11237
subst 11222 11218 10778 11236 11238
+ 112 10822
+ 4096 113
= 11240 11241
spec 5081 10772 5082
spec 11242 11194 11243
subst 11217 11219 10779 11239 11244
refl 11213
law 11246
subst 11216 11212 10779 11245 11247
+ 112 10815
+ 10793 113
= 11249 11250
spec 5081 10771 5082
spec 11251 11195 11252
subst 11211 11213 10780 11248 11253
refl 11207
law 11255
subst 11210 11206 10780 11254 11256
+ 112 10808
+ 3187 113
= 11258 11259
spec 5081 64 5082
spec 11260 11196 11261
subst 11205 11207 10781 11257 11262
= 10769 113
= 10768 1
+ 1 1043
+ 51 11266
* 11267 10832
+ 5 4102
+ 51 11269
* 11270 11199
= 11271 1
+ 10771 10951
+ 64 11273
+ 10832 11274
+ 10793 10953
+ 3187 11276
+ 11199 11277
= 11278 1
+ 10775 3420
+ 10772 11280
+ 10771 11281
+ 64 11282
+ 5 11283
+ 10796 4095
+ 4096 11285
+ 10793 11286
+ 3187 11287
+ 17 11288
= 11289 1
+ 5 11282
+ 64 11291
+ 17 11287
+ 3187 11293
= 11294 10808
= 11293 1
+ 5 11281
+ 10771 11297
+ 17 11286
+ 10793 11299
= 11300 10815
= 11299 1
+ 5 11280
+ 10772 11303
+ 17 11285
+ 4096 11305
= 11306 10822
+ 17 10829
+ 10796 25
= 11308 11309
spec 10411 10775 10412
spec 11310 3420 11311
refl 11304
law 11313
subst 11307 11303 11194 11312 11314
+ 17 10822
+ 4096 25
= 11316 11317
spec 10411 10772 10412
spec 11318 11280 11319
subst 11302 11304 11195 11315 11320
refl 11298
law 11322
subst 11301 11297 11195 11321 11323
+ 17 10815
+ 10793 25
= 11325 11326
spec 10411 10771 10412
spec 11327 11281 11328
subst 11296 11298 11196 11324 11329
refl 11292
law 11331
subst 11295 11291 11196 11330 11332
+ 17 10808
+ 3187 25
= 11334 11335
spec 10411 64 10412
spec 11336 11282 11337
subst 11290 11292 11197 11333 11338
+ 3420 11274
+ 5 11340
+ 4095 11277
+ 17 11342
= 11343 25
= 11342 1
+ 3420 11273
+ 64 11346
+ 4095 11276
+ 3187 11348
= 11349 10808
= 11348 1
+ 3420 10951
+ 10771 11352
+ 4095 10953
+ 10793 11354
= 11355 10815
= 11354 1
+ 3420 10775
+ 10772 11358
+ 4095 10796
+ 4096 11360
= 11361 10822
spec 10846 10775 10847
refl 11359
law 11364
subst 11362 11358 11280 11363 11365
+ 4095 10822
+ 4096 10844
= 11367 11368
+ 4099 8
+ 4099 1
+ 5 11371
= 11370 11372
all 11373
spec 34 3420 1659
spec 11374 10772 11375
spec 11369 10775 11376
subst 11357 11359 11281 11366 11377
refl 11353
law 11379
subst 11356 11352 11281 11378 11380
+ 4095 10815
+ 10793 10844
= 11382 11383
spec 11374 10771 11375
spec 11384 10951 11385
subst 11351 11353 11282 11381 11386
refl 11347
law 11388
subst 11350 11346 11282 11387 11389
+ 4095 10808
+ 3187 10844
= 11391 11392
spec 11374 64 11375
spec 11393 11273 11394
subst 11345 11347 11283 11390 11395
refl 11341
law 11397
subst 11344 11340 11283 11396 11398
+ 11199 1
+ 17 10844
= 11400 11401
spec 10070 3420 10071
spec 11402 11274 11403
subst 11279 11341 11284 11399 11404
subst 11279 11284 11197 11339 11405
* 51 10832
* 11266 10832
+ 11407 11408
* 51 11199
* 11269 11199
+ 11410 11411
= 11412 1
+ 10832 11408
+ 11199 11411
= 11415 11400
= 11411 1
+ 10771 10775
+ 11152 11418
+ 10793 10796
+ 11154 11420
= 11421 1
+ 10772 11418
+ 64 11423
+ 4096 11420
+ 3187 11425
= 11426 10808
+ 4096 10815
+ 10793 10822
= 11428 11429
+ 10883 1
+ 5 11431
= 10886 11432
all 11433
spec 34 10772 1659
spec 11434 10771 11435
spec 11430 10775 11436
refl 11424
law 11438
subst 11427 11423 11273 11437 11439
spec 11157 11418 11158
subst 11422 11424 11274 11440 11441
* 1043 10832
+ 11162 11443
* 5 11199
* 4102 11199
+ 11445 11446
= 11447 1
+ 11152 11443
+ 11154 11446
= 11450 11155
= 11446 1
* 1043 5
* 1043 3420
+ 11453 11454
* 4102 17
* 4102 4095
+ 11456 11457
= 11458 1
+ 10771 11454
+ 10793 11457
= 11461 10815
= 11457 1
* 112 3420
* 1 11464
* 127 4095
* 5 11466
= 11467 59
= 11466 1
* 421 112
* 4084 127
= 11471 2843
refl 11470
law 11473
subst 11472 421 3420 11171 11474
= 1 11471
* 4084 1
* 127 326
= 11477 11478
spec 4134 17 4135
spec 11479 112 11480
subst 11476 11470 11464 11481 11474
subst 11469 11470 11006 11475 11482
subst 11469 11006 10774 11017 11483
refl 11465
law 11485
subst 11468 11464 10774 11484 11486
spec 4953 3420 4955
subst 11463 11465 10775 11487 11488
refl 11460
law 11490
subst 11462 11454 10775 11489 11491
+ 1 11457
= 11458 11493
= 11456 1
* 1 148
* 5 146
= 11497 59
refl 11496
law 11499
subst 11498 148 4107 4123 11500
spec 4953 5 4955
subst 11495 11496 10771 11501 11502
refl 11455
law 11504
subst 11494 11453 10771 11503 11505
subst 11459 11460 11418 11492 11506
* 4102 25
+ 11456 4951
= 11508 11509
* 4104 8
* 4104 5
* 4104 1
+ 11512 11513
= 11511 11514
all 11515
spec 74 1043 1659
spec 11516 5 11517
spec 11510 3420 11518
subst 11452 11455 11418 11507 11519
refl 11449
law 11521
subst 11451 11443 11418 11520 11522
+ 1 11446
= 11447 11524
refl 11444
law 11526
subst 11525 11162 11152 11167 11527
subst 11448 11449 11419 11523 11528
* 11269 1
+ 59 4951
= 11530 11531
spec 79 1043 10242
spec 11532 10832 11533
subst 11417 11444 11419 11529 11534
subst 11417 11419 11274 11442 11535
refl 11414
law 11537
subst 11416 11408 11274 11536 11538
+ 1 11411
= 11412 11540
= 11410 1
* 51 3420
+ 233 11543
* 51 4095
+ 2226 11545
= 11546 1
+ 5 11543
+ 17 11545
= 11549 25
spec 56 3420 1659
refl 11548
law 11552
subst 11550 11543 3420 11551 11553
+ 1 11545
= 11546 11555
spec 56 5 1659
refl 11544
law 11558
subst 11556 233 5 11557 11559
subst 11547 11548 10832 11554 11560
* 51 25
+ 2226 55
= 11562 11563
* 51 8
+ 233 55
= 11565 11566
all 11567
spec 74 51 1659
spec 11568 5 11569
spec 11564 3420 11570
subst 11542 11544 10832 11561 11571
refl 11409
law 11573
subst 11541 11407 10832 11572 11574
subst 11413 11414 11275 11539 11575
* 11270 1
+ 55 11530
= 11577 11578
spec 10331 11266 10332
spec 11579 10832 11580
subst 11272 11409 11275 11576 11581
subst 11272 11275 11197 11406 11582
* 11267 517
* 11270 10767
= 11585 11577
refl 11584
law 11587
subst 11586 517 10832 11175 11588
* 1 10767
= 10768 11590
= 738 1
+ 11266 51
+ 11269 51
= 11594 1
+ 51 1043
+ 1 11596
+ 5 304
+ 51 8
= 11598 11599
spec 34 1 1659
spec 33 51 11601
spec 11600 1043 11602
+ 1043 51
+ 1 11604
+ 4102 51
+ 5 11606
= 11607 8
+ 4102 1
+ 1 4102
= 11609 11610
spec 15 1043 1659
spec 11611 51 11612
refl 11605
law 11614
subst 11608 11604 11596 11613 11615
+ 11269 1
+ 5 11609
= 11617 11618
spec 22 1043 10112
spec 11619 51 11620
subst 11595 11605 11597 11616 11621
subst 11595 11597 11267 11603 11622
s 11266
= 1 11594
+ 11266 0
s 11626
+ 11269 0
s 11628
= 11629 193
add0 11266
law 11631
refl 11627
law 11633
subst 11630 11626 11266 11632 11634
addS 11266 0
law 11636
subst 11595 11627 11624 11635 11637
refl 11593
law 11639
subst 11625 11593 11624 11638 11640
= 738 193
= 640 1
* 5017 1
* 5073 5
= 11645 1
+ 55 326
+ 233 3435
= 11648 1
+ 1 326
+ 5 3435
= 11651 8
refl 11650
law 11653
subst 11652 326 1043 4958 11654
+ 1 3435
= 11648 11656
refl 11647
law 11658
subst 11657 55 1 10702 11659
subst 11649 11650 11266 11655 11660
* 5073 1
+ 55 1413
= 11662 11663
spec 10331 112 10332
spec 11664 1 11665
subst 11646 11647 11266 11661 11666
= 640 64
refl 376
law 11669
subst 11668 371 5017 11145 11670
subst 11643 11644 11266 11667 11671
refl 516
law 11673
subst 11642 376 11266 11672 11674
subst 11592 11624 11593 11641 11675
subst 11592 11593 11267 11623 11676
refl 518
law 11678
subst 11591 516 11267 11677 11679
subst 11265 11584 11268 11589 11680
subst 11265 11268 11197 11583 11681
refl 519
law 11683
subst 11264 518 11197 11682 11684
subst 10770 11198 10781 11263 11685
subst 10770 10781 523 11193 11686
gen 11687
gen 11688
gen 11689
gen 11690
mp 528 10766 11691
intro 11692
imp 495 9533
all 11694
imp 11695 89
all 11696
imp 11697 89
imp 204 11698
all 11699
spec 11699 1 1659
spec 92 1 1659
mp 92 11701 11702
intro 11703
imp 375 9533
all 11705
imp 11706 89
all 11707
imp 11708 89
imp 451 11709
imp 11699 11710
all 11711
= 7 0
imp 11713 89
all 11714
imp 11715 89
imp 11716 506
all 11717
imp 11718 89
all 11719
imp 11720 89
imp 97 11721
ind 11699
* 6 112
s 11724
* 11725 1
* 253 0
s 11727
= 11726 11728
imp 11729 89
all 11730
imp 11731 89
imp 11716 11732
all 11733
spec 11719 0 1659
spec 181 1 1659
imp 97 186
imp 251 11737
= 737 17
imp 11739 89
all 11740
imp 11741 89
imp 108 5904
imp 11742 11743
all 11744
spec 125 193 1659
spec 11745 0 11746
spec 11738 1 11747
mp 11716 11748 1659
spec 97 1 1659
mp 97 11749 11750
mp 180 11736 11751
intro 11752
dne 11753
intro 11754
gen 11755
mp 11734 11735 11756
intro 11757
intro 11758
mp 11722 11723 11759
spec 8723 5 8724
mp 102 11761 8726
mp 451 11762 1659
mp 204 1659 11763
= 7 633
imp 11765 89
all 11766
imp 11767 89
* 8204 17
s 11769
= 9543 11770
imp 11771 89
all 11772
imp 11773 89
imp 11768 11774
all 11775
imp 11776 89
all 11777
imp 11778 89
* 456 5
= 11780 9739
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
= 113 112
imp 11787 89
all 11788
imp 11789 89
* 586 5
= 11791 9750
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 9524 11798
imp 9678 11799
imp 8202 11800
imp 8199 11801
imp 7757 2311
imp 317 11803
all 11804
* 757 5
s 9775
= 11806 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 451 11814
imp 8329 11815
imp 11805 11816
imp 8248 11817
all 11818
= 304 591
imp 11820 89
all 11821
imp 11822 89
imp 436 2367
imp 317 11824
all 11825
* 790 5
* 7466 1
s 11828
= 11827 11829
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 451 11836
imp 447 11837
imp 11826 11838
imp 11823 11839
all 11840
all 11841
spec 472 112 1659
spec 11842 17 11843
spec 11819 17 11844
spec 11802 5 11845
mp 432 11846 1659
mp 443 11847 1659
spec 92 17 1659
mp 11790 11848 11849
mp 812 11850 1659
= 7 635
imp 11852 89
all 11853
imp 11854 89
* 9880 17
s 11856
= 9912 11857
imp 11858 89
all 11859
imp 11860 89
imp 11855 11861
all 11862
imp 11863 89
all 11864
imp 11865 89
= 7 861
imp 11867 89
all 11868
imp 11869 89
* 8473 1
* 8504 17
s 11872
= 11871 11873
imp 11874 89
all 11875
imp 11876 89
imp 11870 11877
all 11878
imp 11879 89
all 11880
imp 11881 89
* 127 11857
+ 11883 17
* 9880 11884
s 11885
= 9912 11886
imp 11887 89
all 11888
imp 11889 89
imp 11855 11890
all 11891
* 17 9739
+ 11893 1
spec 11880 11894 1659
* 790 1
= 11896 5
imp 11897 89
all 11898
imp 11899 89
s 9989
* 9592 11901
* 112 11901
+ 11903 5
* 8204 11904
s 11905
= 1 11886
* 9880 1
s 11908
* 127 11909
+ 11910 1
* 9880 11911
s 11912
* 9882 11909
= 11913 11914
* 8504 1
s 11916
* 5 11917
+ 11918 1
* 8504 11919
s 11920
* 8504 5
s 11922
* 11923 11917
= 11921 11924
all 11925
spec 483 8204 1659
spec 11926 112 11927
spec 11915 5 11928
refl 11906
law 11930
subst 11907 11906 11902 11929 11931
= 1 127
imp 11933 89
* 9882 11857
= 9912 11935
imp 11936 89
all 11937
imp 11938 89
* 8504 267
s 11940
= 11896 11941
imp 11942 89
all 11943
imp 11944 89
* 11941 5
= 11896 11946
imp 11947 89
all 11948
imp 11949 89
imp 11945 11950
= 9832 17
imp 11952 89
all 11953
imp 11954 89
= 9832 69
imp 11956 89
all 11957
imp 11958 89
imp 11955 11959
all 11960
* 193 584
s 11962
spec 337 11963 1659
spec 11961 9592 11964
spec 11951 11901 11965
= 7 267
imp 11967 89
all 11968
imp 11969 89
= 11871 11941
imp 11971 89
all 11972
imp 11973 89
imp 9909 11974
spec 11975 1 1659
spec 209 127 9476
spec 340 1 1659
spec 339 127 11978
mp 11855 11979 1659
mp 2274 11977 11980
mp 11934 11981 1659
mp 11970 11976 11982
mp 9916 11966 11983
mp 11939 1659 11984
intro 11985
* 8504 112
s 11987
* 11941 11988
= 11871 11989
imp 11990 89
all 11991
imp 11992 89
subst 4730 1 127 1659 4736
* 861 762
s 11995
* 11996 1
= 11997 5
imp 11998 89
all 11999
imp 12000 89
* 11901 9592
= 1 11935
* 9882 1
* 1 9882
= 12004 12005
spec 66 9592 1659
spec 12006 11901 12007
refl 11902
law 12009
subst 12003 11902 12002 12008 12010
* 7436 1
= 12012 11857
imp 12013 89
all 12014
imp 12015 89
= 11997 11988
imp 12017 89
all 12018
imp 12019 89
* 11988 5
= 11997 12021
imp 12022 89
all 12023
imp 12024 89
imp 12020 12025
* 1281 795
s 12027
* 12028 1
= 12029 17
imp 12030 89
all 12031
imp 12032 89
= 12029 69
imp 12034 89
all 12035
imp 12036 89
imp 12033 12037
all 12038
spec 337 7407 1659
spec 12039 11901 12040
spec 12026 9592 12041
* 7407 17
= 12043 11901
spec 12014 17 1659
mp 12044 12045 1659
intro 12046
mp 12016 12042 12047
subst 12001 12002 11902 12011 12048
subst 11993 127 1 11994 12049
mp 11939 1659 12050
intro 12051
mp 11934 11986 12052
intro 12053
dne 12054
subst 11900 11902 11906 11932 12055
intro 12056
gen 12057
mp 11892 11895 12058
intro 12059
mp 11882 1659 12060
intro 12061
gen 12062
mp 11783 1659 12063
intro 12064
dne 12065
mp 11866 1659 12066
intro 12067
gen 12068
mp 11786 11851 12069
intro 12070
dne 12071
mp 11779 1659 12072
intro 12073
gen 12074
mp 11697 11764 12075
intro 12076
dne 12077
intro 12078
intro 12079
gen 12080
mp 11712 11760 12081
mp 11700 11704 12082
intro 12083
intro 12084
gen 12085
gen 12086
mp 515 11693 12087
intro 12088
s 148
* 17 12090
+ 12091 5
* 112 12092
s 12093
= 12094 1
* 17 17
* 5 12096
* 1 12097
+ 1364 3187
+ 12098 12099
+ 51 12100
s 421
* 12102 12090
= 1 12103
= 12103 1
+ 51 3187
+ 51 1364
* 12106 12107
+ 51 3420
+ 51 4107
* 12109 12110
= 12111 1
+ 12098 3187
+ 12107 12113
* 5 10774
+ 12115 3420
+ 12110 12116
= 12117 1
+ 1364 12113
+ 51 12119
+ 4107 12116
+ 51 12121
= 12122 304
+ 12115 1
+ 4107 12124
+ 4107 1
+ 12115 12126
= 12125 12127
+ 4086 8
+ 4086 1
+ 5 12130
= 12129 12131
all 12132
spec 34 1364 1659
spec 12133 12098 12134
spec 12128 3187 12135
refl 12120
law 12137
subst 12123 12119 12100 12136 12138
+ 12110 1
+ 51 12126
= 12140 12141
+ 10327 1
= 12143 11599
all 12144
spec 23 51 1659
spec 12145 1364 12146
spec 12142 12113 12147
subst 12118 12120 12101 12139 12148
* 51 12107
* 3187 12107
+ 12150 12151
* 51 12110
* 3420 12110
+ 12153 12154
= 12155 1
+ 12107 12151
+ 12110 12154
= 12158 12140
= 12154 1
+ 3187 12098
+ 3420 1
+ 1 3420
= 12162 12163
spec 15 3187 1659
spec 12164 12098 12165
* 3187 1364
+ 11075 12167
* 3420 51
* 3420 4107
+ 12169 12170
= 12171 1
+ 3187 12167
+ 3420 12170
= 12174 12162
= 12170 1
* 1 12096
* 5 12177
* 5 10773
* 17 12179
= 12180 1
* 64 12096
spec 11084 12096 11085
* 59 12096
* 69 10773
* 1 10773
= 12185 12186
= 70 1364
spec 66 5 1659
spec 12188 1 12189
refl 12184
law 12191
subst 12187 59 64 12190 12192
= 1 12185
spec 4115 1 4116
spec 84 12096 12195
subst 12194 12184 12178 12196 12192
subst 12181 12184 12182 12193 12197
subst 12181 12182 12098 12183 12198
* 17 1364
* 5 12200
* 112 4107
* 17 12202
= 12203 70
= 12202 1
* 1364 17
* 4107 1
* 5 326
= 12207 12208
spec 85 17 4954
spec 12209 17 12210
* 70 17
* 148 112
= 12213 1043
= 326 1043
spec 66 17 1659
spec 12215 1 12216
refl 12212
law 12218
subst 12214 70 1364 12217 12219
= 1 12213
spec 11014 1 11015
spec 4114 17 12222
subst 12221 12212 12200 12223 12219
subst 12205 12212 12206 12220 12224
subst 12205 12206 12177 12211 12225
refl 12201
law 12227
subst 12204 12200 12177 12226 12228
* 17 326
= 11102 12230
spec 4115 17 4116
spec 12231 1364 12232
subst 12176 12201 12178 12229 12233
subst 12176 12178 12098 12199 12234
refl 12173
law 12236
subst 12175 12167 12098 12235 12237
+ 1 12170
= 12171 12239
spec 53 3187 1659
refl 12168
law 12242
subst 12240 11075 3187 12241 12243
subst 12172 12173 12161 12238 12244
* 3420 304
+ 12169 11102
= 12246 12247
* 4095 8
+ 4098 11011
= 12249 12250
all 12251
spec 74 3187 1659
spec 12252 51 12253
spec 12248 1364 12254
subst 12160 12168 12161 12245 12255
subst 12160 12161 12113 12166 12256
refl 12157
law 12258
subst 12159 12151 12113 12257 12259
+ 1 12154
= 12155 12261
= 12153 1
* 51 51
* 51 1364
+ 12264 12265
* 51 4107
+ 12264 12267
= 12268 1
+ 51 12265
+ 51 12267
= 12271 304
spec 56 1364 1659
refl 12270
law 12274
subst 12272 12265 1364 12273 12275
+ 1 12267
= 12268 12277
spec 56 51 1659
refl 12266
law 12280
subst 12278 12264 51 12279 12281
subst 12269 12270 12107 12276 12282
* 51 304
+ 12264 55
= 12284 12285
spec 11568 51 11569
spec 12286 1364 12287
subst 12263 12266 12107 12283 12288
refl 12152
law 12290
subst 12262 12150 12107 12289 12291
subst 12156 12157 12114 12260 12292
* 12109 1
+ 55 11102
= 12294 12295
spec 10331 3187 10332
spec 12296 12107 12297
subst 12112 12152 12114 12293 12298
subst 12112 12114 12101 12149 12299
* 12106 474
* 12109 12090
= 12302 12294
= 12090 1
+ 1364 51
+ 1 4107
= 12126 12306
spec 15 1364 1659
spec 12307 51 12308
s 1364
+ 4107 51
= 1 12311
= 12311 1
+ 1364 0
s 12314
+ 4107 0
s 12316
= 12317 193
add0 1364
law 12319
refl 12315
law 12321
subst 12318 12314 1364 12320 12322
addS 1364 0
law 12324
subst 12313 12315 12310 12323 12325
refl 12305
law 12327
subst 12312 12305 12310 12326 12328
= 12090 193
refl 474
law 12331
subst 12330 70 1364 12217 12332
subst 12304 12310 12305 12329 12333
subst 12304 12305 12107 12309 12334
refl 12301
law 12336
subst 12303 474 12107 12335 12337
* 1 12090
= 12103 12339
= 12102 1
+ 3187 51
spec 12164 51 12165
s 3187
+ 3420 51
= 1 12345
= 12345 1
+ 3187 0
s 12348
+ 3420 0
s 12350
= 12351 193
add0 3187
law 12353
refl 12349
law 12355
subst 12352 12348 3187 12354 12356
addS 3187 0
law 12358
subst 12347 12349 12344 12357 12359
refl 12342
law 12361
subst 12346 12342 12344 12360 12362
= 12102 193
spec 12215 5 12216
refl 479
law 12366
subst 12364 69 3187 12365 12367
subst 12341 12344 12342 12363 12368
subst 12341 12342 12106 12343 12369
refl 480
law 12371
subst 12340 479 12106 12370 12372
subst 12105 12301 12108 12338 12373
subst 12105 12108 12101 12300 12374
subst 12104 480 12101 12375 12372
+ 12100 51
+ 4107 3420
+ 12115 12378
+ 12379 51
= 12380 1
+ 51 12099
+ 12098 12382
+ 12115 304
+ 51 12124
= 12384 12385
* 17 10795
+ 12387 8
+ 12387 1
+ 5 12389
= 12388 12390
all 12391
spec 34 12098 1659
spec 12392 51 12393
spec 12386 12099 12394
+ 12099 51
+ 12098 12396
+ 12378 51
+ 12115 12398
= 12399 12124
= 12398 1
+ 1364 12106
+ 4107 304
= 12403 12141
spec 12133 51 12134
spec 12404 3187 12405
+ 1364 12342
+ 4107 12345
= 12408 12126
refl 12407
law 12410
subst 12409 12342 12106 12343 12411
+ 12378 1
+ 4107 12162
= 12413 12414
+ 4086 5
+ 12416 1
= 12417 12129
all 12418
spec 23 1364 1659
spec 12419 3187 12420
spec 12415 51 12421
subst 12401 12407 12402 12412 12422
subst 12401 12402 12382 12406 12423
refl 12397
law 12425
subst 12400 12396 12382 12424 12426
+ 12379 1
+ 12115 12413
= 12428 12429
+ 12387 5
+ 12431 1
= 12432 12388
all 12433
spec 23 12098 1659
spec 12434 12099 12435
spec 12430 51 12436
subst 12381 12397 12383 12427 12437
subst 12381 12383 12101 12395 12438
s 12100
= 1 12380
+ 12100 0
s 12442
+ 12379 0
s 12444
= 12445 193
add0 12100
law 12447
refl 12443
law 12449
subst 12446 12442 12100 12448 12450
addS 12100 0
law 12452
subst 12381 12443 12440 12451 12453
refl 12377
law 12455
subst 12441 12377 12440 12454 12456
= 12094 193
= 12093 1
* 1 3187
+ 12460 5
+ 1 12461
* 17 12462
* 5 3420
+ 12464 17
+ 5 12465
* 112 12466
= 12467 1
* 17 12461
+ 70 12469
* 112 12465
+ 148 12471
= 12472 1
+ 1364 12469
+ 4107 12471
= 12475 12126
= 12471 1
* 17 12460
+ 12478 69
* 112 12464
+ 12480 421
= 12481 1
+ 12098 69
+ 12115 421
= 12484 12124
refl 12483
law 12486
subst 12485 69 3187 12365 12487
+ 1 421
= 12481 12489
= 12480 1
* 17 3187
* 1 12492
* 5 11464
= 12494 59
= 11464 1
* 3187 17
spec 12231 17 12232
* 69 17
= 11470 1043
refl 12499
law 12501
subst 12500 69 3187 12365 12502
= 1 11470
* 112 70
= 1220 12505
spec 11014 5 11015
spec 12506 17 12507
subst 12504 12499 12492 12508 12502
subst 12496 12499 12497 12503 12509
subst 12496 12497 12097 12498 12510
refl 12493
law 12512
subst 12495 12492 12097 12511 12513
* 1364 3187
spec 12209 3187 12210
* 70 3187
* 148 3420
= 12518 10772
refl 12517
law 12520
subst 12519 70 1364 12217 12521
= 1 12518
spec 4114 3187 12222
subst 12523 12517 12478 12524 12521
subst 12491 12517 12515 12522 12525
subst 12491 12515 12493 12516 12526
subst 12491 12493 12098 12514 12527
refl 12479
law 12529
subst 12490 12478 12098 12528 12530
subst 12482 12483 12113 12488 12531
+ 12464 1
* 112 12533
+ 12480 326
= 12534 12535
spec 10984 12460 10985
spec 12536 5 12537
subst 12477 12479 12113 12532 12538
refl 12474
law 12540
subst 12476 12469 12113 12539 12541
+ 1 12471
= 12472 12543
refl 12470
law 12545
subst 12544 70 1364 12217 12546
subst 12473 12474 12119 12542 12547
spec 10984 1 10985
spec 10179 12461 12549
subst 12468 12470 12119 12548 12550
subst 12468 12119 12100 12136 12551
= 12093 326
= 12092 1
+ 12461 1
+ 12465 5
= 12556 1
+ 12460 13
+ 12464 8
+ 5 12533
= 12559 12560
* 17 4095
+ 12562 8
+ 12562 1
+ 5 12564
= 12563 12565
all 12566
spec 34 12460 1659
spec 12567 1 12568
spec 12561 5 12569
+ 12460 8
+ 12464 18
= 12572 12533
refl 12571
law 12574
subst 12573 8 13 10369 12575
+ 12465 1
+ 12464 25
= 12577 12578
+ 12562 5
+ 12580 1
= 12581 12563
all 12582
spec 23 12460 1659
spec 12583 5 12584
spec 12579 1 12585
subst 12557 12571 12558 12576 12586
subst 12557 12558 12462 12570 12587
= 12092 13
= 12091 1
* 5 12107
* 17 12110
= 12592 1
+ 5 12460
spec 9502 12460 9503
* 5 1364
+ 10163 12596
* 17 4107
+ 10166 12598
= 12599 1
+ 5 12596
+ 17 12598
= 12602 25
= 12598 1
* 64 17
spec 11084 17 11085
* 59 17
* 69 112
= 12608 1043
refl 12607
law 12610
subst 12609 59 64 12190 12611
= 1 12608
spec 84 17 12195
subst 12613 12607 12596 12614 12611
subst 12604 12607 12605 12612 12615
subst 12604 12605 12460 12606 12616
refl 12601
law 12618
subst 12603 12596 12460 12617 12619
+ 1 12598
= 12599 12621
refl 12597
law 12623
subst 12622 10163 5 4738 12624
subst 12600 12601 12594 12620 12625
spec 10195 1364 10196
subst 12593 12597 12594 12626 12627
subst 12593 12594 12461 12595 12628
= 12091 70
refl 475
law 12631
subst 12630 474 12107 12335 12632
subst 12590 12591 12461 12629 12633
refl 476
law 12635
subst 12589 475 12461 12634 12636
subst 12554 12555 12462 12588 12637
refl 477
law 12639
subst 12553 476 12462 12638 12640
subst 12459 12463 12100 12552 12641
refl 478
law 12643
subst 12458 477 12100 12642 12644
subst 12095 12440 12377 12457 12645
subst 12095 12377 12101 12439 12646
subst 12095 12101 480 12376 12647
gen 12648
gen 12649
gen 12650
mp 484 12089 12651
intro 12652
* 6783 5
* 7407 1
s 12655
= 12654 12656
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
= 58 267
imp 12664 89
all 12665
spec 8201 193 1659
spec 308 1 1659
mp 308 12667 12668
= 113 127
imp 12670 89
all 12671
imp 12672 89
imp 707 186
imp 8052 12674
spec 11745 17 11746
spec 12675 112 12676
+ 193 5
= 12678 17
spec 493 5 1659
+ 6 17
= 12681 1
+ 51 13
+ 168 5
= 1 12684
= 12684 1
+ 5015 5
= 12687 1
+ 51 18
= 12689 304
refl 11599
law 12691
subst 12690 8 13 10369 12692
+ 5015 1
+ 51 25
= 12694 12695
spec 12145 5 12146
spec 12696 1 12697
subst 12688 11599 12683 12693 12698
= 12684 13
= 168 1
+ 5 51
spec 9502 51 9503
= 1 5043
= 5043 1
+ 5 0
s 12706
= 5051 193
add0 5
law 12709
refl 12707
law 12711
subst 12708 12706 5 12710 12712
addS 5 0
law 12714
subst 12705 12707 6 12713 12715
refl 12702
law 12717
subst 12704 12702 6 12716 12718
subst 12701 12702 10327 12703 12719
refl 7
law 12721
subst 12700 6 10327 12720 12722
subst 12686 12143 12683 12699 12723
subst 12685 7 12683 12724 12722
+ 304 5
spec 12145 1 12146
spec 12144 5 12727
= 12681 42
= 6 1
+ 1 51
spec 15 1 1659
spec 14 51 12732
= 1 12702
= 12702 1
+ 1 0
s 12736
= 12707 193
add0 1
law 12739
refl 12737
law 12741
subst 12738 12736 1 12740 12742
addS 1 0
law 12744
subst 12735 12737 193 12743 12745
refl 12731
law 12747
subst 12734 12731 193 12746 12748
subst 12730 12731 304 12733 12749
refl 12678
law 12751
subst 12729 193 304 12750 12752
subst 12682 12726 12683 12728 12753
subst 12682 12683 7 12725 12754
subst 12682 7 17 1659 12755
mp 12679 12680 12756
intro 12757
mp 495 12677 12758
mp 12673 12759 1659
mp 9524 12669 12760
* 8351 5
s 12012
= 12762 12763
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
* 6783 1
* 6782 6782
* 6782 12772
s 12773
= 12771 12774
imp 12775 89
all 12776
= 304 6782
imp 12778 89
all 12779
imp 12780 89
spec 419 452 1659
= 304 640
imp 12783 89
all 12784
imp 12785 89
imp 317 12786
imp 9686 12787
spec 324 168 1659
spec 12788 267 12789
mp 9682 12790 9717
mp 8248 12791 1659
mp 12781 12782 12792
* 635 762
s 12794
* 12795 5
s 11997
= 12796 12797
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
* 633 17
* 633 8350
* 12805 12806
+ 12807 5
* 8351 12808
= 12809 12763
imp 12810 89
all 12811
imp 12812 89
* 371 6782
* 4320 12814
+ 12815 1
spec 12802 12816 1659
* 6783 12816
* 7407 12815
s 12819
= 12818 12820
spec 12811 12815 1659
= 12809 1
* 6783 12815
+ 12824 12771
* 8351 12807
+ 12826 12762
= 12827 1
+ 12824 12774
* 8350 8350
* 8350 12830
s 12831
+ 12826 12832
= 12833 1
* 585 12815
s 12835
+ 12824 12836
* 7345 12807
s 12838
+ 12826 12839
= 12840 1
+ 6783 585
* 12842 12815
s 12843
+ 8351 7345
* 12845 12807
s 12846
* 1 12807
s 12848
= 12847 12849
= 1 7436
= 7436 1
+ 371 168
* 12853 584
s 12854
+ 633 371
* 12856 591
s 12857
= 12858 1
+ 6782 585
s 12860
= 1 12845
+ 8351 1
+ 8350 1
s 12864
= 12863 12865
spec 11 6782 1659
spec 12866 585 12867
refl 12842
law 12869
subst 12862 12842 12861 12868 12870
= 12858 193
* 12856 1
+ 643 376
= 12873 12874
+ 635 5
* 12876 1
+ 8952 59
= 12877 12878
all 12879
spec 80 371 1659
spec 12880 168 12881
spec 12875 584 12882
refl 12855
law 12884
subst 12872 12854 12860 12883 12885
subst 12859 12861 12842 12871 12886
s 4847
= 7436 12888
+ 371 17
s 12890
= 1 12856
addS 371 17
law 12893
refl 12853
law 12895
subst 12892 12853 12891 12894 12896
= 635 193
+ 633 112
= 1 12899
refl 12890
law 12901
subst 12900 12890 127 1659 12902
refl 633
law 12904
subst 12898 127 12890 12903 12905
subst 10338 12891 12853 12897 12906
refl 7407
law 12908
subst 12889 633 12853 12907 12909
subst 12852 12855 12842 12887 12910
subst 12851 7407 12842 12911 12909
refl 12844
law 12913
subst 12850 12842 7407 12912 12914
+ 12824 12835
s 12916
+ 12826 12838
s 12918
= 12919 193
= 1 12846
* 12845 1
* 8351 1
* 7345 1
+ 12923 12924
= 12922 12925
+ 12795 5
* 12927 1
* 12795 1
+ 12929 59
= 12928 12930
all 12931
spec 80 6783 1659
spec 12932 585 12933
spec 12926 12815 12934
refl 12843
law 12936
subst 12921 12843 12916 12935 12937
refl 12917
law 12939
subst 12920 12916 12843 12938 12940
addS 12824 12835
law 12942
subst 12841 12917 12844 12941 12943
subst 12841 12844 12820 12915 12944
+ 12826 193
= 12833 12946
= 1 12838
= 12838 1
* 168 4320
* 584 12814
* 12950 12951
* 591 12806
* 1 12953
= 12954 12831
* 371 12805
= 1 12956
= 12956 1
* 168 5
* 371 12959
* 371 17
* 633 12961
= 12962 643
refl 12960
law 12964
subst 12963 12959 584 1659 12965
+ 12464 4107
+ 3187 12967
+ 5 12968
= 1 12962
= 12962 1
+ 5 3187
* 5017 12972
* 5073 10776
= 12974 1
+ 12972 12967
+ 10776 1
+ 17 12162
= 12977 12978
spec 10070 3187 10071
spec 12979 12967 12980
* 51 12972
* 112 12972
+ 12982 12983
* 51 10776
* 127 10776
+ 12985 12986
= 12987 1
+ 12972 12983
+ 10776 12986
= 12990 12977
= 12986 1
+ 4107 12464
+ 1 4086
= 12130 12994
spec 15 4107 1659
spec 12995 12464 12996
* 112 3187
+ 148 12998
* 127 3420
+ 146 13000
= 13001 1
+ 4107 12998
+ 4086 13000
= 13004 12130
= 13000 1
* 5 421
* 17 4084
= 13008 70
refl 13007
law 13010
subst 13009 421 3420 11171 13011
* 4107 17
spec 4111 17 4117
* 148 17
* 146 112
= 13016 1043
refl 13015
law 13018
subst 13017 148 4107 4123 13019
= 1 13016
spec 4129 17 4136
subst 13021 13015 12998 13022 13019
subst 13006 13015 13013 13020 13023
subst 13006 13013 13007 13014 13024
subst 13006 13007 12464 13012 13025
refl 13003
law 13027
subst 13005 12998 12464 13026 13028
+ 1 13000
= 13001 13030
refl 12999
law 13032
subst 13031 148 4107 4123 13033
subst 13002 13003 12993 13029 13034
* 127 25
+ 146 1413
= 13036 13037
* 267 8
+ 4130 1268
= 13039 13040
all 13041
spec 74 112 1659
spec 13042 5 13043
spec 13038 3187 13044
subst 12992 12999 12993 13035 13045
subst 12992 12993 12967 12997 13046
refl 12989
law 13048
subst 12991 12983 12967 13047 13049
+ 1 12986
= 12987 13051
= 12985 1
* 51 3187
+ 233 13054
+ 2226 11543
= 13056 1
+ 5 13054
+ 17 11543
= 13059 25
spec 56 3187 1659
refl 13058
law 13062
subst 13060 13054 3187 13061 13063
+ 1 11543
= 13056 13065
refl 13055
law 13067
subst 13066 233 5 11557 13068
subst 13057 13058 12972 13064 13069
spec 11564 3187 11570
subst 13053 13055 12972 13070 13071
refl 12984
law 13073
subst 13052 12982 12972 13072 13074
subst 12988 12989 12976 13050 13075
spec 11664 12972 11665
subst 12975 12984 12976 13076 13077
subst 12975 12976 12969 12981 13078
* 5017 12959
* 5073 12961
= 13081 11662
= 12961 1
* 5015 5
* 5017 17
= 13085 1
+ 233 69
+ 2226 421
= 13088 1
+ 5 69
+ 17 421
= 13091 25
refl 13090
law 13093
subst 13092 69 3187 12365 13094
= 13088 12489
refl 13087
law 13097
subst 13096 233 5 11557 13098
subst 13089 13090 12972 13095 13099
= 11644 11647
spec 10331 17 10332
spec 13101 5 13102
subst 13086 13087 12972 13100 13103
= 12961 1364
refl 12959
law 13106
subst 13105 168 5015 5063 13107
subst 13083 13084 12972 13104 13108
refl 13080
law 13110
subst 13082 12959 12972 13109 13111
* 1 12961
= 12962 13113
subst 13114 371 5017 11145 12965
subst 12971 13080 12973 13112 13115
subst 12971 12973 12969 13079 13116
subst 12970 12960 12969 13117 12965
+ 5 4107
* 5015 13119
+ 17 4086
* 5017 13121
= 13122 1
+ 3187 12464
+ 13119 13124
+ 3420 12562
+ 13121 13126
= 13127 1
+ 4107 13124
+ 5 13129
+ 4086 13126
+ 17 13131
= 13132 25
= 13131 1
+ 3187 12993
+ 4086 12562
+ 3420 13136
= 13137 12162
refl 13135
law 13139
subst 13138 12993 12967 12997 13140
+ 4086 12162
+ 3420 12130
= 13142 13143
+ 869 8
+ 869 1
+ 5 13146
= 13145 13147
all 13148
spec 34 4107 1659
spec 13149 3187 13150
spec 13144 12464 13151
subst 13134 13135 12968 13141 13152
refl 13130
law 13154
subst 13133 13129 12968 13153 13155
+ 13121 1
+ 17 12130
= 13157 13158
spec 10070 4107 10071
spec 13159 13124 13160
subst 13128 13130 12969 13156 13161
* 51 13119
* 17 13119
+ 13163 13164
* 51 13121
* 112 13121
+ 13166 13167
= 13168 1
+ 13119 13164
+ 13121 13167
= 13171 13157
= 13167 1
+ 69 12598
* 112 4086
+ 421 13175
= 13176 1
+ 3187 12598
+ 3420 13175
= 13179 12162
= 13175 1
* 3187 112
spec 12231 112 12232
* 421 127
= 13184 2843
refl 12608
law 13186
subst 13185 69 3187 12365 13187
= 1 13184
spec 12506 112 12507
subst 13189 12608 12598 13190 13187
subst 13181 12608 13182 13188 13191
subst 13181 13182 12464 13183 13192
refl 13178
law 13194
subst 13180 12598 12464 13193 13195
+ 1 13175
= 13176 13197
refl 13174
law 13199
subst 13198 69 3187 12365 13200
subst 13177 13178 13124 13196 13201
* 112 25
+ 421 326
= 13203 13204
spec 10984 5 10985
spec 13205 4107 13206
subst 13173 13174 13124 13202 13207
refl 13170
law 13209
subst 13172 13164 13124 13208 13210
+ 1 13167
= 13168 13212
= 13166 1
+ 233 12267
* 51 4086
+ 2226 13216
= 13217 1
+ 5 12267
+ 17 13216
= 13220 25
spec 56 4107 1659
refl 13219
law 13223
subst 13221 12267 4107 13222 13224
+ 1 13216
= 13217 13226
refl 13215
law 13228
subst 13227 233 5 11557 13229
subst 13218 13219 13119 13225 13230
spec 11564 4107 11570
subst 13214 13215 13119 13231 13232
refl 13165
law 13234
subst 13213 13163 13119 13233 13235
subst 13169 13170 13125 13211 13236
spec 13101 13119 13102
subst 13123 13165 13125 13237 13238
subst 13123 13125 12969 13162 13239
* 5015 4320
* 5017 12805
= 13242 11644
= 12805 1
* 5017 5
* 5073 17
= 13246 1
+ 233 148
+ 2226 146
= 13249 1
+ 5 148
+ 17 146
= 13252 25
refl 13251
law 13254
subst 13253 148 4107 4123 13255
+ 1 146
= 13249 13257
refl 13248
law 13259
subst 13258 233 5 11557 13260
subst 13250 13251 13119 13256 13261
spec 11664 5 11665
subst 13247 13248 13119 13262 13263
= 12805 1364
refl 4320
law 13266
subst 13265 371 5017 11145 13267
subst 13244 13245 13119 13264 13268
refl 13241
law 13270
subst 13243 4320 13119 13269 13271
* 1 12805
= 12956 13273
refl 12950
law 13275
subst 13274 168 5015 5063 13276
subst 12958 13241 13120 13272 13277
subst 12958 13120 12969 13240 13278
subst 12958 12969 12960 13118 13279
subst 12958 12960 6782 12966 13280
subst 12957 12950 6782 13281 13276
* 8350 1
= 13283 12831
= 1 12953
= 12953 1
* 584 371
* 13287 6782
* 591 633
* 13289 8350
* 1 8350
= 13290 13291
= 1922 4847
spec 66 584 1659
spec 13293 371 13294
refl 13288
law 13296
subst 13292 13287 6782 13295 13297
= 1 13290
* 13289 1
* 591 643
= 13300 13301
* 762 5
* 13303 1
* 762 59
= 13304 13305
all 13306
spec 86 584 1659
spec 13307 371 13308
spec 13302 6782 13309
subst 13299 13288 12951 13310 13297
subst 13286 13288 12772 13298 13311
refl 12951
law 13313
subst 13285 12951 12772 13312 13314
refl 12773
law 13316
subst 13284 12772 12951 13315 13317
subst 12955 6782 12950 13282 13318
* 12805 1
* 7345 13320
* 12956 1922
= 13321 13322
* 7391 59
* 640 2034
= 13324 13325
all 13326
* 5708 59
* 1016 70
= 13328 13329
all 13330
all 13331
spec 427 168 1659
spec 13332 584 13333
spec 13327 4320 13334
spec 13323 12814 13335
subst 12949 12952 12773 13319 13336
refl 12835
law 13338
subst 12948 12835 12773 13337 13339
refl 12829
law 13341
subst 12947 12773 12835 13340 13342
subst 12834 12837 12820 12945 13343
+ 12826 1
= 12827 13345
refl 12825
law 13347
subst 13346 12771 12774 1659 13348
subst 12828 12829 12820 13344 13349
+ 12807 1
* 8351 13351
+ 12826 12923
= 13352 13353
* 12795 8
+ 12796 12929
= 13355 13356
all 13357
spec 74 6783 1659
spec 13358 12815 13359
spec 13354 1 13360
subst 12823 12825 12820 13350 13361
mp 12821 12822 13362
intro 13363
mp 12813 12817 13364
intro 13365
mp 12804 1659 13366
intro 13367
gen 13368
mp 12777 12793 13369
intro 13370
dne 13371
mp 12770 1659 13372
intro 13373
gen 13374
mp 12666 12761 13375
intro 13376
dne 13377
mp 12663 1659 13378
intro 13379
gen 13380
mp 450 1659 13381
intro 13382
dne 13383
intro 13384
intro 13385
intro 13386
intro 13387
gen 13388
gen 13389
gen 13390
gen 13391
mp 473 12653 13392
intro 13393
* 4084 69
= 13395 1
* 112 83
* 112 69
* 127 13398
= 13399 1
* 112 11083
* 146 148
= 1 13402
spec 4129 70 4136
refl 423
law 13405
subst 13403 423 13401 13404 13406
= 13399 1413
= 13398 1
* 17 148
= 1 13410
= 13410 1
= 13410 70
refl 11083
law 13414
subst 13413 70 1364 12217 13415
subst 13412 12596 12460 12617 13416
subst 13411 11083 12460 13417 13415
* 17 64
= 12998 1
* 1 69
= 13007 59
refl 13421
law 13423
subst 13422 69 3187 12365 13424
* 1364 5
spec 12209 5 12210
* 70 5
= 13015 1364
refl 13428
law 13430
subst 13429 70 1364 12217 13431
= 1 13015
spec 4114 5 12222
subst 13433 13428 13419 13434 13431
subst 13420 13428 13426 13432 13435
subst 13420 13426 13421 13427 13436
subst 13420 13421 12460 13425 13437
= 13398 326
refl 83
law 13440
subst 13439 59 64 12190 13441
subst 13409 13419 12460 13438 13442
subst 13409 12460 11083 13418 13443
refl 13397
law 13445
subst 13408 83 11083 13444 13446
subst 13400 13401 423 13407 13447
spec 11479 59 11480
subst 13396 13397 423 13448 13449
gen 13450
gen 13451
gen 13452
gen 13453
mp 428 13394 13454
intro 13455
spec 410 1 1659
mp 317 13457 1659
* 168 1
* 17 12096
s 13460
= 13459 13461
imp 13462 89
all 13463
imp 13464 89
s 59
* 6 13466
= 13467 414
spec 13463 13466 1659
s 64
* 193 13470
* 1 1
* 1 13472
s 13473
= 13471 13474
subst 1619 5 193 1659 2804
* 6 5
s 13477
* 7024 13478
= 13479 1
+ 13472 13473
+ 13472 13481
+ 13472 13482
+ 1 13483
+ 1 13484
+ 1 13485
+ 51 13486
+ 51 13487
* 193 193
* 193 13489
s 13490
* 6 6
* 6 13492
s 13493
= 1 13494
= 13494 1
+ 13487 51
+ 412 413
+ 412 13498
+ 412 13499
+ 5 13500
+ 5 13501
+ 5 13502
+ 51 13503
+ 13504 51
= 13505 1
+ 13486 51
+ 51 13507
+ 13503 51
+ 51 13509
= 13510 304
= 13509 1
+ 51 13485
+ 1 13513
spec 11600 13485 11602
+ 13485 51
+ 1 13516
+ 13502 51
+ 5 13518
= 13519 8
= 13518 1
+ 51 13484
+ 1 13522
spec 11600 13484 11602
+ 13484 51
+ 1 13525
+ 13501 51
+ 5 13527
= 13528 8
= 13527 1
+ 51 13483
+ 1 13531
spec 11600 13483 11602
+ 13483 51
+ 1 13534
+ 13500 51
+ 5 13536
= 13537 8
= 13536 1
+ 51 13482
+ 13472 13540
+ 412 304
+ 412 1
+ 51 13543
= 13542 13544
+ 12096 8
+ 12096 1
+ 5 13547
= 13546 13548
all 13549
spec 34 13472 1659
spec 13550 51 13551
spec 13545 13482 13552
+ 13482 51
+ 13472 13554
+ 13499 51
+ 412 13556
= 13557 13543
= 13556 1
+ 51 13481
+ 13472 13560
spec 13545 13481 13552
+ 13481 51
+ 13472 13563
+ 13498 51
+ 412 13565
= 13566 13543
= 13565 1
+ 51 13473
+ 13472 13569
spec 13545 13473 13552
+ 13473 51
+ 13472 13572
+ 413 51
+ 412 13574
= 13575 13543
+ 413 1
+ 1 413
= 13577 13578
spec 15 13473 1659
spec 13579 51 13580
refl 13573
law 13582
subst 13576 13572 13569 13581 13583
+ 13498 1
+ 412 13577
= 13585 13586
+ 12096 5
+ 13588 1
= 13589 13546
all 13590
spec 23 13472 1659
spec 13591 13473 13592
spec 13587 51 13593
subst 13568 13573 13570 13584 13594
subst 13568 13570 13560 13571 13595
refl 13564
law 13597
subst 13567 13563 13560 13596 13598
+ 13499 1
+ 412 13585
= 13600 13601
spec 13591 13481 13592
spec 13602 51 13603
subst 13559 13564 13561 13599 13604
subst 13559 13561 13540 13562 13605
refl 13555
law 13607
subst 13558 13554 13540 13606 13608
+ 13500 1
+ 412 13600
= 13610 13611
spec 13591 13482 13592
spec 13612 51 13613
subst 13539 13555 13541 13609 13614
subst 13539 13541 13531 13553 13615
refl 13535
law 13617
subst 13538 13534 13531 13616 13618
+ 13501 1
+ 5 13610
= 13620 13621
spec 22 13483 10112
spec 13622 51 13623
subst 13530 13535 13532 13619 13624
subst 13530 13532 13522 13533 13625
refl 13526
law 13627
subst 13529 13525 13522 13626 13628
+ 13502 1
+ 5 13620
= 13630 13631
spec 22 13484 10112
spec 13632 51 13633
subst 13521 13526 13523 13629 13634
subst 13521 13523 13513 13524 13635
refl 13517
law 13637
subst 13520 13516 13513 13636 13638
+ 13503 1
+ 5 13630
= 13640 13641
spec 22 13485 10112
spec 13642 51 13643
subst 13512 13517 13514 13639 13644
subst 13512 13514 13487 13515 13645
refl 13508
law 13647
subst 13511 13507 13487 13646 13648
+ 13504 1
+ 51 13640
= 13650 13651
spec 12145 13486 12146
spec 13652 51 13653
subst 13506 13508 13488 13649 13654
s 13487
= 1 13505
+ 13487 0
s 13658
+ 13504 0
s 13660
= 13661 193
add0 13487
law 13663
refl 13659
law 13665
subst 13662 13658 13487 13664 13666
addS 13487 0
law 13668
subst 13506 13659 13656 13667 13669
refl 13497
law 13671
subst 13657 13497 13656 13670 13672
= 13494 193
= 13493 1
+ 1 13472
+ 1 13676
+ 51 13677
* 304 13678
+ 5 412
+ 5 13680
+ 51 13681
* 10327 13682
= 13683 1
+ 1 13482
+ 13678 13685
+ 5 13499
+ 13682 13687
= 13688 1
+ 13677 13685
+ 51 13690
+ 13681 13687
+ 51 13692
= 13693 304
= 13692 1
+ 13676 13685
+ 1 13696
+ 13680 13687
+ 5 13698
= 13699 8
= 13698 1
+ 13472 13685
+ 1 13702
+ 412 13687
+ 5 13704
= 13705 8
+ 412 8
+ 5 13543
= 13707 13708
spec 13550 1 13551
spec 13709 13482 13710
refl 13703
law 13712
subst 13706 13702 13484 13711 13713
+ 13680 1
= 13715 13708
spec 22 13472 10112
spec 13716 13685 13717
subst 13701 13703 13485 13714 13718
refl 13697
law 13720
subst 13700 13696 13485 13719 13721
+ 13681 1
+ 5 13715
= 13723 13724
spec 22 13676 10112
spec 13725 13685 13726
subst 13695 13697 13486 13722 13727
refl 13691
law 13729
subst 13694 13690 13486 13728 13730
+ 13682 1
+ 51 13723
= 13732 13733
spec 12145 13677 12146
spec 13734 13685 13735
subst 13689 13691 13487 13731 13736
* 51 13678
* 1 13678
+ 13738 13739
* 51 13682
* 5 13682
+ 13741 13742
= 13743 1
+ 13678 13739
+ 13682 13742
= 13746 13732
= 13742 1
* 1 13677
+ 52 13749
* 5 13681
+ 10163 13751
= 13752 1
+ 1 13749
+ 5 13751
= 13755 8
= 13751 1
* 1 13676
+ 13472 13758
* 5 13680
+ 412 13760
= 13761 13543
* 5 8
+ 412 59
= 13763 13764
spec 73 1 10216
spec 13765 13472 13766
refl 13759
law 13768
subst 13762 13758 13481 13767 13769
spec 13765 13676 13766
subst 13757 13759 13482 13770 13771
refl 13754
law 13773
subst 13756 13749 13482 13772 13774
+ 1 13751
= 13752 13776
refl 13750
law 13778
subst 13777 52 1 10224 13779
subst 13753 13754 13685 13775 13780
spec 10231 13677 10232
subst 13748 13750 13685 13781 13782
refl 13745
law 13784
subst 13747 13739 13685 13783 13785
+ 1 13742
= 13743 13787
= 13741 1
* 51 13677
+ 12264 13790
* 51 13681
+ 12264 13792
= 13793 1
+ 51 13790
+ 51 13792
= 13796 304
= 13792 1
* 51 13676
+ 55 13799
* 51 13680
+ 233 13801
= 13802 1
+ 1 13799
+ 5 13801
= 13805 8
= 13801 1
* 51 13472
+ 55 13808
* 51 412
+ 233 13810
= 13811 1
+ 1 13808
+ 5 13810
= 13814 8
spec 56 13472 1659
refl 13813
law 13817
subst 13815 13808 13472 13816 13818
+ 1 13810
= 13811 13820
refl 13809
law 13822
subst 13821 55 1 10702 13823
subst 13812 13813 13676 13819 13824
spec 11568 1 11569
spec 11567 13472 13826
subst 13807 13809 13676 13825 13827
refl 13804
law 13829
subst 13806 13799 13676 13828 13830
+ 1 13801
= 13802 13832
refl 13800
law 13834
subst 13833 55 1 10702 13835
subst 13803 13804 13677 13831 13836
spec 11567 13676 13826
subst 13798 13800 13677 13837 13838
refl 13795
law 13840
subst 13797 13790 13677 13839 13841
+ 1 13792
= 13793 13843
refl 13791
law 13845
subst 13844 12264 51 12279 13846
subst 13794 13795 13678 13842 13847
spec 12286 13677 12287
subst 13789 13791 13678 13848 13849
refl 13740
law 13851
subst 13788 13738 13678 13850 13852
subst 13744 13745 13686 13786 13853
spec 10331 1 10332
spec 10330 13678 13855
subst 13684 13740 13686 13854 13856
subst 13684 13686 13487 13737 13857
* 304 13489
* 10327 13492
= 13860 10328
= 13492 1
* 304 304
* 10327 10327
= 13864 1
+ 304 13676
spec 12144 13676 12727
* 1 304
+ 12284 13868
* 51 10327
* 5 10327
+ 13870 13871
= 13872 1
+ 304 13868
+ 10327 13871
= 13875 12143
= 13871 1
+ 52 13472
+ 10163 412
+ 1 412
= 13879 13880
refl 13878
law 13882
subst 13881 52 1 10224 13883
spec 10231 1 10232
subst 13877 13878 13676 13884 13885
refl 13874
law 13887
subst 13876 13868 13676 13886 13888
+ 1 13871
= 13872 13890
= 13870 1
+ 12264 233
= 13893 1
+ 51 55
+ 51 233
= 13896 304
refl 13895
law 13898
subst 13897 55 1 10702 13899
+ 1 233
= 13893 13901
refl 12285
law 13903
subst 13902 12264 51 12279 13904
subst 13894 13895 304 13900 13905
spec 12286 1 12287
subst 13892 12285 304 13906 13907
refl 13869
law 13909
subst 13891 12284 304 13908 13910
subst 13873 13874 13866 13889 13911
spec 10330 304 13855
subst 13865 13869 13866 13912 13913
subst 13865 13866 13678 13867 13914
* 304 193
* 10327 6
= 13917 10328
refl 13916
law 13919
subst 13918 193 304 12750 13920
* 1 6
= 13492 13922
refl 13489
law 13924
subst 13923 193 304 12750 13925
subst 13862 13916 13863 13921 13926
subst 13862 13863 13678 13915 13927
refl 13859
law 13929
subst 13861 13489 13678 13928 13930
* 1 13492
= 13493 13932
refl 13490
law 13934
subst 13933 193 304 12750 13935
subst 13675 13859 13679 13931 13936
subst 13675 13679 13487 13858 13937
refl 13491
law 13939
subst 13674 13490 13487 13938 13940
subst 13496 13656 13497 13673 13941
subst 13496 13497 13488 13655 13942
subst 13495 13491 13488 13943 13940
+ 51 304
+ 51 13676
* 13945 13946
+ 51 10327
+ 51 13680
* 13948 13949
= 13950 1
+ 1 13685
+ 51 13952
+ 13946 13953
+ 5 13687
+ 51 13955
+ 13949 13956
= 13957 1
+ 13676 13953
+ 51 13959
+ 13680 13956
+ 51 13961
= 13962 304
= 13961 1
+ 13472 13953
+ 1 13965
+ 412 13956
+ 5 13967
= 13968 8
= 13967 1
+ 13472 13952
+ 51 13971
+ 412 13955
+ 51 13973
= 13974 304
= 13973 1
spec 13709 13685 13710
subst 13976 13703 13485 13714 13977
refl 13972
law 13979
subst 13975 13971 13485 13978 13980
spec 13545 13952 13552
subst 13970 13972 13513 13981 13982
refl 13966
law 13984
subst 13969 13965 13513 13983 13985
spec 13716 13953 13717
subst 13964 13966 13514 13986 13987
subst 13964 13514 13487 13515 13988
refl 13960
law 13990
subst 13963 13959 13487 13989 13991
+ 13949 1
+ 51 13715
= 13993 13994
spec 12145 13676 12146
spec 13995 13953 13996
subst 13958 13960 13488 13992 13997
* 51 13946
* 304 13946
+ 13999 14000
* 51 13949
* 10327 13949
+ 14002 14003
= 14004 1
+ 13946 14000
+ 13949 14003
= 14007 13993
= 14003 1
+ 1 13481
+ 13946 14010
+ 5 13498
+ 13949 14012
= 14013 1
+ 13676 14010
+ 51 14015
+ 13680 14012
+ 51 14017
= 14018 304
= 14017 1
+ 13472 14010
+ 1 14021
+ 412 14012
+ 5 14023
= 14024 8
spec 13709 13481 13710
refl 14022
law 14027
subst 14025 14021 13685 14026 14028
spec 13716 14010 13717
subst 14020 14022 13952 14029 14030
refl 14016
law 14032
subst 14019 14015 13952 14031 14033
spec 13995 14010 13996
subst 14014 14016 13953 14034 14035
* 1 13946
+ 13999 14037
* 5 13949
+ 14002 14039
= 14040 1
+ 13946 14037
+ 13949 14039
= 14043 13993
= 14039 1
+ 52 13758
+ 10163 13760
= 14047 1
+ 1 13758
+ 5 13760
= 14050 8
refl 14049
law 14052
subst 14051 13758 13481 13767 14053
+ 1 13760
= 14047 14055
refl 14046
law 14057
subst 14056 52 1 10224 14058
subst 14048 14049 14010 14054 14059
spec 10231 13676 10232
subst 14045 14046 14010 14060 14061
refl 14042
law 14063
subst 14044 14037 14010 14062 14064
+ 1 14039
= 14040 14066
= 14002 1
+ 12264 13799
+ 12264 13801
= 14070 1
+ 51 13799
+ 51 13801
= 14073 304
refl 14072
law 14075
subst 14074 13799 13676 13828 14076
= 14070 13832
refl 14069
law 14079
subst 14078 12264 51 12279 14080
subst 14071 14072 13946 14077 14081
spec 12286 13676 12287
subst 14068 14069 13946 14082 14083
refl 14038
law 14085
subst 14067 13999 13946 14084 14086
subst 14041 14042 14011 14065 14087
spec 10330 13946 13855
subst 14009 14038 14011 14088 14089
subst 14009 14011 13953 14036 14090
refl 14006
law 14092
subst 14008 14000 13953 14091 14093
+ 1 14003
= 14004 14095
refl 14001
law 14097
subst 14096 13999 13946 14084 14098
subst 14005 14006 13954 14094 14099
* 13948 1
+ 55 10328
= 14101 14102
spec 10331 304 10332
spec 14103 13946 14104
subst 13951 14001 13954 14100 14105
subst 13951 13954 13488 13998 14106
* 193 1
s 14108
* 13945 14109
* 13948 13478
= 14111 14101
= 13478 1
+ 13676 51
+ 13680 51
= 14115 1
+ 51 13472
+ 1 14117
spec 11600 13472 11602
+ 13472 51
+ 1 14120
+ 412 51
+ 5 14122
= 14123 8
= 13543 13880
spec 15 13472 1659
spec 14125 51 14126
refl 14121
law 14128
subst 14124 14120 14117 14127 14129
spec 13716 51 13717
subst 14116 14121 14118 14130 14131
subst 14116 14118 13946 14119 14132
s 13676
= 1 14115
+ 13676 0
s 14136
+ 13680 0
s 14138
= 14139 193
add0 13676
law 14141
refl 14137
law 14143
subst 14140 14136 13676 14142 14144
addS 13676 0
law 14146
subst 14116 14137 14134 14145 14147
refl 14114
law 14149
subst 14135 14114 14134 14148 14150
= 13478 193
= 13477 1
* 304 1
* 10327 5
= 14155 1
+ 55 13472
+ 233 412
= 14158 13880
refl 14157
law 14160
subst 14159 55 1 10702 14161
spec 10330 1 13855
subst 14156 14157 13676 14162 14163
= 13477 64
refl 14108
law 14166
subst 14165 193 304 12750 14167
subst 14153 14154 13676 14164 14168
refl 14109
law 14170
subst 14152 14108 13676 14169 14171
subst 14113 14134 14114 14151 14172
subst 14113 14114 13946 14133 14173
refl 14110
law 14175
subst 14112 14109 13946 14174 14176
* 1 13478
= 13479 14178
s 193
= 7024 1
+ 304 51
+ 10327 51
= 14183 1
+ 51 12731
+ 51 12702
= 14186 304
refl 14185
law 14188
subst 14187 12731 304 12733 14189
spec 12144 51 12727
subst 14184 14185 13945 14190 14191
s 304
= 1 14183
+ 304 0
s 14195
+ 10327 0
s 14197
= 14198 193
add0 304
law 14200
refl 14196
law 14202
subst 14199 14195 304 14201 14203
addS 304 0
law 14205
subst 14184 14196 14193 14204 14206
refl 14182
law 14208
subst 14194 14182 14193 14207 14209
= 7024 193
refl 14180
law 14212
subst 14211 193 304 12750 14213
subst 14181 14193 14182 14210 14214
subst 14181 14182 13945 14192 14215
* 14180 14109
refl 14217
law 14218
subst 14179 14180 13945 14216 14219
subst 13480 14110 13947 14177 14220
subst 13480 13947 13488 14107 14221
subst 13480 13488 13491 13944 14222
subst 13475 193 5 13476 14223
mp 13468 13469 14224
intro 14225
mp 13465 1659 14226
intro 14227
gen 14228
mp 196 13458 14229
intro 14230
dne 14231
intro 14232
gen 14233
mp 420 13456 14234
intro 14235
spec 198 1 1659
= 0 1
imp 14238 89
imp 317 14239
spec 189 0 1659
spec 14240 1 14241
mp 317 14242 1659
subst 4730 1 0 1659 4736
mp 14238 14243 14244
intro 14245
mp 192 14237 14246
intro 14247
gen 14248
mp 411 14236 14249
intro 14250
imp 398 89
all 14252
= 8744 17
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 688 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
* 193 5
spec 388 14264 1659
spec 14263 17 14265
imp 696 89
all 14267
imp 14268 89
spec 14267 1 1659
imp 8751 696
* 453 1
+ 14272 5
= 14273 584
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 6507 14278
imp 14279 89
imp 14280 6516
all 14281
= 391 591
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 257 14287
imp 14288 89
= 591 259
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 257 14294
imp 14295 89
imp 14289 14296
all 14297
all 14298
spec 402 112 1659
spec 14299 17 14300
spec 14282 5 14301
spec 14271 1 14302
mp 398 14303 1659
mp 266 14270 14304
intro 14305
mp 14269 1659 14306
intro 14307
gen 14308
mp 14253 14266 14309
intro 14310
dne 14311
gen 14312
gen 14313
gen 14314
mp 409 14251 14315
intro 14316
mp 397 1659 8890
intro 14318
dne 14319
mp 257 1659 14320
mp 395 1659 1659
intro 14322
intro 14323
mp 397 1659 14324
intro 14325
dne 14326
spec 536 1 1659
= 1 8903
subst 14329 391 127 1659 8914
subst 3446 391 259 8915 14330
mp 260 14328 14331
intro 14332
mp 538 1659 14333
intro 14334
gen 14335
mp 394 14327 14336
intro 14337
dne 14338
mp 263 14321 14339
intro 14340
intro 14341
gen 14342
gen 14343
gen 14344
gen 14345
mp 403 14317 14346
intro 14347
= 377 168
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 375 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 387 14358
all 14359
= 7 168
imp 14361 89
all 14362
imp 14363 89
+ 13459 5
= 14365 0
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 14364 14370
imp 14371 89
imp 14372 89
all 14373
imp 14374 89
ind 387
+ 58 0
= 14377 0
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 308 14382
imp 14383 89
spec 14373 0 1659
mp 308 1659 12668
* 193 0
+ 14387 0
= 14388 0
spec 14379 0 1659
* 6 0
+ 14391 0
= 14392 1
mul0 193
law 14394
add0 14387
law 14396
subst 14393 14387 0 14395 14397
mp 14389 14390 14398
intro 14399
mp 14381 14386 14400
intro 14401
mp 14384 14385 14402
intro 14403
mp 14375 14376 14404
+ 643 5
= 14406 371
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
imp 11768 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
mp 381 1659 1659
intro 14417
intro 14418
mp 383 1659 14419
intro 14420
dne 14421
+ 8952 5
= 14423 633
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
imp 11855 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
= 6 371
imp 14434 89
= 6721 633
imp 14436 89
all 14437
imp 14438 89
+ 643 168
= 14440 371
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 14439 14445
imp 14446 89
spec 14431 6 1659
imp 12701 89
= 6726 5
imp 14450 89
all 14451
imp 14452 89
imp 14449 14453
imp 5904 14454
spec 210 6 1659
spec 14455 371 14456
mp 8073 14457 1659
mp 14435 14458 1659
mp 14439 1659 14459
+ 376 6
= 14461 168
spec 14442 1 1659
+ 640 168
= 14464 1
s 377
s 8936
= 14467 193
refl 14466
law 14469
subst 14468 377 17 1659 14470
addS 376 5
law 14472
subst 14465 14466 168 14471 14473
mp 14462 14463 14474
intro 14475
mp 14444 14460 14476
intro 14477
mp 14447 14448 14478
intro 14479
mp 14433 1659 14480
intro 14481
+ 643 0
= 14483 371
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
imp 9686 14488
imp 14489 89
spec 14431 0 1659
spec 308 112 1659
mp 9686 1659 14492
* 371 193
+ 14494 0
= 14495 168
spec 14485 193 1659
+ 9379 0
= 14498 1
+ 376 371
= 9220 1
+ 64 1
+ 64 168
= 14502 14503
= 1 633
= 1 168
refl 6
law 14507
subst 14506 6 371 1659 14508
refl 371
law 14510
subst 14505 371 6 14509 14511
+ 58 6
refl 14513
law 14514
subst 14504 6 371 14512 14515
subst 14501 14461 168 14474 14516
mulS 371 1
law 14518
add0 14494
law 14520
subst 14499 14494 14500 14519 14521
subst 14499 14500 168 14517 14522
mp 14496 14497 14523
intro 14524
mp 14487 14493 14525
intro 14526
mp 14490 14491 14527
intro 14528
mp 14433 1659 14529
intro 14530
mp 14435 14482 14531
intro 14532
dne 14533
mp 14433 1659 14534
intro 14535
gen 14536
mp 380 14422 14537
intro 14538
dne 14539
intro 14540
mp 383 1659 9110
intro 14542
dne 14543
mp 375 14541 14544
mp 14416 1659 14545
intro 14546
gen 14547
mp 386 1659 14548
intro 14549
dne 14550
intro 14551
gen 14552
mp 14360 14405 14553
gen 14554
mp 389 14348 14555
intro 14556
= 8 371
imp 14558 89
all 14559
imp 14560 89
imp 14561 356
imp 317 14562
all 14563
imp 14564 360
imp 14565 89
imp 14566 89
imp 317 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 368 14572
all 14573
imp 216 89
all 14575
imp 14576 89
imp 14577 356
imp 317 14578
all 14579
imp 14580 200
imp 14581 89
imp 14582 89
imp 317 14583
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
ind 368
= 59 168
imp 14590 89
all 14591
imp 14592 89
imp 14577 14593
imp 317 14594
all 14595
imp 102 89
imp 14596 14597
imp 14598 89
imp 14599 89
imp 308 14600
imp 14601 89
spec 14586 193 1659
= 304 0
imp 14604 89
all 14605
imp 14606 89
spec 181 0 1659
imp 108 317
imp 313 14609
all 14610
spec 125 51 1659
spec 14611 1 14612
spec 14610 0 14613
mp 317 14614 1659
mp 14577 14615 1659
mp 14607 14608 14616
intro 14617
dne 14618
intro 14619
intro 14620
gen 14621
mp 14596 1659 14622
mp 102 14623 8726
intro 14624
mp 14599 14386 14625
intro 14626
mp 14602 14603 14627
intro 14628
mp 14588 14589 14629
= 8 633
imp 14631 89
all 14632
imp 14633 89
imp 14634 356
imp 317 14635
all 14636
imp 707 89
imp 14637 14638
imp 14639 89
imp 14640 89
imp 317 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
* 5 168
= 304 14647
imp 14648 89
all 14649
imp 14650 89
* 17 371
= 59 14652
imp 14653 89
all 14654
imp 14655 89
imp 14561 14656
imp 317 14657
all 14658
= 113 14647
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 14659 14664
imp 14665 89
imp 14666 89
imp 14651 14667
imp 14668 89
spec 14644 13922 1659
= 304 168
imp 14671 89
all 14672
imp 14673 89
spec 324 1 1659
spec 323 6 14675
mp 317 14676 1659
spec 308 5 1659
mp 14674 14677 14678
mp 14651 1659 14679
imp 14506 89
= 70 148
imp 14682 89
all 14683
imp 14684 89
imp 1728 14685
spec 337 1 1659
spec 336 5 14687
spec 14686 168 14688
imp 436 488
imp 317 14690
spec 14691 1 1659
mp 317 14692 1659
spec 339 17 11978
spec 209 168 9476
mp 14561 14695 1659
mp 14681 14696 1659
mp 375 14694 14697
mp 352 14693 14698
mp 356 14689 14699
mp 14656 1659 14700
intro 14701
= 64 14647
spec 14654 5 1659
= 1364 14652
subst 4730 1 168 1659 4736
* 1 371
= 376 14707
spec 66 168 1659
spec 14708 5 14709
subst 14705 168 1 14706 14710
mp 14703 14704 14711
intro 14712
mp 14656 1659 14713
intro 14714
mp 14681 14702 14715
intro 14716
dne 14717
intro 14718
intro 14719
gen 14720
mp 14659 1659 14721
= 8 14647
imp 14723 89
all 14724
imp 14725 89
spec 7862 1 7863
spec 9631 13922 14727
mp 121 14728 1659
spec 347 1 1659
spec 346 6 14730
mp 14674 14731 14678
mp 14726 14729 14732
mp 14663 14722 14733
intro 14734
mp 14666 14680 14735
intro 14736
mp 14669 14670 14737
intro 14738
intro 14739
mp 121 1659 1659
intro 14741
intro 14742
mp 361 1659 14743
intro 14744
dne 14745
mp 121 14740 14746
intro 14747
mp 359 1659 1659
intro 14749
intro 14750
mp 361 1659 14751
intro 14752
dne 14753
mp 359 14748 14754
intro 14755
mp 362 1659 1659
intro 14757
intro 14758
mp 364 1659 14759
intro 14760
dne 14761
mp 362 14756 14762
intro 14763
mp 364 1659 8030
intro 14765
dne 14766
mp 317 14764 14767
intro 14768
mp 365 14769 1659
mp 14646 1659 14770
intro 14771
gen 14772
mp 367 1659 14773
intro 14774
dne 14775
intro 14776
gen 14777
mp 14574 14630 14778
gen 14779
mp 370 14557 14780
intro 14781
+ 10166 1
= 14783 69
imp 14784 89
all 14785
imp 14786 89
= 25 10166
imp 14788 89
all 14789
imp 14790 89
= 113 10971
imp 14792 89
all 14793
imp 14794 89
+ 10971 1
= 14796 5
imp 14797 89
all 14798
imp 14799 89
imp 14800 121
imp 14795 14801
spec 9632 10163 9633
spec 14802 59 14803
= 5 10163
spec 9483 10163 9484
= 1 10166
refl 10163
law 14808
subst 14807 10163 5 4738 14809
mp 14805 14806 14810
mp 14791 14804 14811
= 14796 148
imp 14813 89
all 14814
imp 14815 89
imp 317 14816
imp 11790 14817
= 147 3435
imp 14819 89
all 14820
imp 14821 89
imp 108 14822
imp 9678 14823
all 14824
+ 4142 1
= 14826 148
imp 14827 89
all 14828
imp 14829 89
imp 108 14830
imp 2317 14831
all 14832
all 14833
spec 157 5 1659
spec 14834 5 14835
spec 14825 51 14836
spec 14818 1 14837
mp 8065 14838 8067
mp 317 14839 1659
mp 14787 14812 14840
intro 14841
gen 14842
gen 14843
mp 348 14782 14844
intro 14845
+ 5043 1
= 14847 12702
imp 14848 89
all 14849
imp 14850 89
= 5098 18
imp 14852 89
all 14853
imp 14854 89
imp 14855 1314
all 14856
spec 166 5 1659
spec 14857 1 14858
spec 164 51 14859
= 169 12702
imp 14861 89
all 14862
imp 14863 89
= 14847 168
imp 14865 89
all 14866
imp 14867 89
+ 5048 1
= 14869 371
imp 14870 89
all 14871
imp 14872 89
= 14869 5
imp 14874 89
all 14875
imp 14876 89
imp 5904 14877
imp 14873 14878
+ 5085 1
= 14880 17
imp 14881 89
all 14882
imp 14883 89
= 14880 5
imp 14885 89
all 14886
imp 14887 89
imp 108 14888
imp 14884 14889
all 14890
spec 125 12702 1659
spec 14891 6 14892
spec 14879 12731 14893
= 12702 6
imp 12705 14877
spec 110 12702 1659
spec 14896 6 14897
subst 14506 6 10327 12720 14508
subst 12705 10327 6 14899 12703
mp 14895 14898 14900
mp 14868 14894 14901
= 7 12702
imp 14903 89
all 14904
imp 14905 89
= 737 168
imp 14907 89
all 14908
imp 14909 89
imp 186 5904
imp 14910 14911
spec 5917 193 5918
spec 14912 12731 14913
mp 173 14914 1659
= 193 12731
imp 12730 186
spec 110 193 1659
spec 14917 12731 14918
subst 12734 12731 304 12733 12748
subst 12730 304 12731 14920 12750
mp 14916 14919 14921
mp 14906 14915 14922
mp 14864 14902 14923
mp 14851 14860 14924
intro 14925
gen 14926
gen 14927
mp 341 14846 14928
intro 14929
= 1413 421
imp 14931 89
all 14932
imp 14933 89
* 112 64
= 14935 69
spec 14932 64 1659
* 127 3187
= 14938 1
* 326 5
* 3435 17
= 14941 1364
refl 14940
law 14943
subst 14942 326 17 1659 14944
= 1 14941
spec 4965 5 4966
subst 14946 14940 14935 14947 14944
subst 14939 14940 69 14945 14948
mp 14936 14937 14949
intro 14950
mp 14934 1659 14951
intro 14952
gen 14953
mp 329 1659 14954
intro 14955
dne 14956
intro 14957
gen 14958
gen 14959
gen 14960
mp 338 14930 14961
intro 14962
+ 12264 1
= 14964 69
imp 14965 89
all 14966
imp 14967 89
= 304 12264
imp 14969 89
all 14970
imp 14971 89
= 14964 5
imp 14973 89
all 14974
imp 14975 89
imp 14976 317
imp 14972 14977
spec 14611 12264 14612
spec 14978 59 14979
= 51 12264
= 51 1
imp 14982 317
spec 110 51 1659
spec 14983 12264 14984
= 1 12264
refl 12264
law 14987
subst 14986 12264 51 12279 14988
mp 14981 14985 14989
mp 14972 14980 14990
= 14964 148
imp 14992 89
all 14993
imp 14994 89
imp 317 14995
imp 565 14996
= 9697 3435
imp 14998 89
all 14999
imp 15000 89
imp 108 15001
imp 432 15002
all 15003
spec 9712 5 9713
spec 15004 51 15005
spec 14997 1 15006
mp 313 15007 1659
mp 317 15008 1659
mp 14968 14991 15009
intro 15010
intro 15011
gen 15012
gen 15013
mp 325 14963 15014
intro 15015
imp 97 308
spec 175 0 1659
spec 15017 1 15018
mp 97 15019 11750
gen 15020
mp 309 15016 15021
intro 15022
= 51 240
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
imp 238 15028
imp 15029 89
= 51 259
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
imp 257 15035
imp 15036 89
s 4102
+ 15038 1
= 15039 273
imp 15040 89
all 15041
imp 15042 89
+ 278 4102
= 51 15044
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
imp 15043 15049
imp 15050 89
imp 15037 15051
imp 251 15052
all 15053
all 15054
imp 15030 89
imp 15055 15056
imp 15057 89
imp 15058 89
imp 15030 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
spec 300 51 1659
s 12264
= 232 15066
imp 15067 89
all 15068
imp 15069 89
* 1 15066
+ 15071 51
= 51 15072
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 15070 15077
imp 15078 89
* 168 51
s 15080
= 7 15081
imp 15082 89
all 15083
imp 15084 89
* 1 15081
+ 15086 5
= 51 15087
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
imp 15085 15092
imp 15093 89
s 4107
+ 15095 1
* 271 51
s 15097
= 15096 15098
imp 15099 89
all 15100
imp 15101 89
* 1 15098
+ 15103 4107
= 51 15104
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 15102 15109
imp 15110 89
imp 15094 15111
imp 251 15112
all 15113
all 15114
imp 15079 89
imp 15115 15116
imp 15117 89
imp 15118 89
imp 15079 15119
imp 15120 89
spec 15062 51 1659
+ 231 0
= 15123 15066
spec 15068 0 1659
= 15123 1
+ 51 51
= 1 15066
= 15066 1
= 1 15127
= 15127 1
+ 51 0
s 15132
= 15133 193
add0 51
law 15135
refl 15133
law 15137
subst 15134 15132 51 15136 15138
addS 51 0
law 15140
subst 15131 15133 231 15139 15141
refl 15127
law 15143
subst 15130 15127 231 15142 15144
= 15066 193
refl 15066
law 15147
subst 15146 12264 51 12279 15148
subst 15129 231 15127 15145 15149
subst 15128 15066 15127 15150 15148
+ 15127 0
add0 15127
law 15153
= 15123 12736
refl 15123
law 15156
subst 15155 231 15127 15145 15157
subst 15126 15152 15127 15154 15158
subst 15126 15127 15066 15151 15159
mp 15124 15125 15160
intro 15161
mp 15070 1659 15162
* 0 15066
+ 15164 51
= 51 15165
spec 15074 0 1659
= 1 15165
= 15165 1
+ 0 51
spec 3 51 1659
= 15165 12731
= 15164 1
* 0 15127
spec 49 15127 1659
= 15164 48
refl 15164
law 15177
subst 15176 15066 15127 15150 15178
subst 15173 15174 0 15175 15179
refl 15165
law 15181
subst 15172 15164 0 15180 15182
subst 15169 15170 51 15171 15183
subst 15168 15165 51 15184 15182
mp 15166 15167 15185
intro 15186
mp 15076 15163 15187
intro 15188
mp 15079 1659 15189
mp 15115 1659 8129
mp 15079 15191 15189
intro 15192
mp 15118 15190 15193
intro 15194
mp 15121 15122 15195
intro 15196
mp 15064 15065 15197
intro 15198
gen 15199
mp 303 15023 15200
intro 15201
imp 117 89
= 221 220
= 220 4069
= 17 112
imp 15205 15206
imp 12673 15207
= 4069 221
imp 15209 1595
imp 1314 15210
all 15211
spec 226 5 1659
spec 15212 17 15213
spec 15208 1 15214
imp 14638 436
spec 206 17 1659
spec 15216 5 15217
mp 15203 15218 1659
mp 447 15215 15219
* 112 6
= 1 15221
refl 220
law 15223
subst 15222 220 221 1659 15224
mp 15204 15220 15225
subst 1619 5 17 15226 2804
mp 37 1659 15227
intro 15228
= 4069 220
imp 15230 5583
imp 132 15231
* 127 193
= 15233 221
imp 15234 1978
imp 2678 15235
all 15236
spec 226 17 1659
spec 15237 5 15238
spec 15232 1 15239
mp 117 15240 1659
mp 222 15241 1659
mp 37 1659 15242
intro 15243
mp 15203 15229 15244
intro 15245
dne 15246
intro 15247
gen 15248
gen 15249
gen 15250
mp 230 15202 15251
intro 15252
= 13922 0
= 127 128
= 1 10341
refl 4771
law 15257
subst 15256 4771 112 11135 15258
subst 15255 0 1 14244 15259
subst 2275 113 17 1659 15260
intro 15261
= 14502 0
= 10808 0
imp 15264 191
spec 218 64 1659
spec 15265 1 15266
+ 3187 5
= 15268 1
= 1 14647
mulS 1 5
law 15271
refl 13922
law 15273
subst 15270 13922 14502 15272 15274
subst 15269 13922 0 1659 15275
mp 15263 15267 15276
mp 191 15262 15277
intro 15278
+ 15221 13922
+ 15221 0
= 15280 15281
+ 1 14647
= 15283 12736
= 14647 0
imp 15284 15285
+ 1 14652
= 15287 13
= 14652 5
imp 15288 15289
all 15290
spec 46 13922 1659
spec 15291 0 15292
spec 15286 15221 15293
* 127 168
+ 15295 14647
= 15296 1
* 113 6
* 5097 168
= 15299 1
* 17 6
* 112 168
= 15302 1
+ 15295 0
= 1 15304
add0 15221
law 15306
refl 15281
law 15308
subst 15305 15281 15221 15307 15309
= 1 15295
refl 15221
law 15312
subst 15311 15221 15301 1659 15313
subst 15303 15221 15281 15310 15314
* 1 168
= 15299 15316
refl 15298
law 15318
subst 15317 113 17 1659 15319
subst 15300 15301 15281 15315 15320
+ 4107 112
+ 64 15322
+ 1 15323
= 1 15299
* 5044 10327
+ 5 127
* 15327 5015
= 15328 1
+ 1 64
+ 15330 15322
+ 12972 1
+ 5 10808
= 15332 15333
spec 22 64 10112
spec 15334 15322 15335
* 1 10327
* 112 10327
+ 15337 15338
* 5 5015
* 127 5015
+ 15340 15341
= 15342 1
+ 15330 15338
+ 12972 15341
= 15345 15332
= 15341 1
+ 112 4107
spec 10557 4107 10558
+ 10971 148
* 127 51
+ 15351 146
= 15352 1
+ 112 148
+ 127 146
= 15355 128
refl 15354
law 15357
subst 15356 148 4107 4123 15358
= 15352 13257
spec 53 112 1659
refl 15350
law 15362
subst 15360 10971 112 15361 15363
subst 15353 15354 15348 15359 15364
* 127 304
+ 15351 1413
= 15366 15367
spec 13042 51 13043
spec 15368 5 15369
subst 15347 15350 15348 15365 15370
subst 15347 15348 15322 15349 15371
refl 15344
law 15373
subst 15346 15338 15322 15372 15374
+ 1 15341
= 15342 15376
= 15340 1
+ 52 64
+ 10163 3187
+ 1 3187
= 15380 15381
refl 15379
law 15383
subst 15382 52 1 10224 15384
spec 10231 5 10232
subst 15378 15379 15330 15385 15386
refl 15339
law 15388
subst 15377 15337 15330 15387 15389
subst 15343 15344 15331 15375 15390
* 15327 1
+ 59 1413
= 15392 15393
spec 79 112 10242
spec 15394 10327 15395
subst 15329 15339 15331 15391 15396
subst 15329 15331 15324 15336 15397
* 5044 6
* 15327 168
= 15400 15392
refl 15399
law 15402
subst 15401 6 10327 12720 15403
spec 10557 1 10558
subst 15317 113 5044 15405 15319
subst 15300 15399 15326 15404 15406
subst 15300 15326 15324 15398 15407
subst 15325 15298 15324 15408 15319
+ 15322 15330
+ 4086 127
+ 15411 12972
= 15412 1
+ 64 112
+ 1 15414
+ 4107 15415
+ 3187 127
+ 5 15417
+ 4086 15418
= 15419 1
+ 4107 15414
+ 1 15421
+ 4086 15417
+ 5 15423
= 15424 8
+ 4086 10808
+ 3187 12130
= 15426 15427
spec 13149 64 13150
spec 15428 112 15429
refl 15422
law 15431
subst 15425 15421 15323 15430 15432
spec 13149 1 13150
spec 12132 15414 15434
subst 15420 15422 15324 15433 15435
+ 112 15330
+ 4107 15437
+ 127 12972
+ 4086 15439
= 15440 12130
= 15439 1
+ 112 64
+ 1 15443
+ 127 3187
+ 5 15445
= 15446 8
spec 10557 64 10558
refl 15444
law 15449
subst 15447 15443 15414 15448 15450
spec 5080 64 10577
subst 15442 15444 15415 15451 15452
refl 15438
law 15454
subst 15441 15437 15415 15453 15455
+ 15411 1
+ 4086 128
= 15457 15458
+ 869 5
+ 15460 1
= 15461 13145
all 15462
spec 23 4107 1659
spec 15463 112 15464
spec 15459 15330 15465
subst 15413 15438 15416 15456 15466
subst 15413 15416 15324 15436 15467
+ 15322 13922
+ 15411 14647
= 15470 15457
= 14647 1
= 14647 59
subst 15473 6 10327 12720 15274
subst 15472 15337 15330 15387 15474
refl 15469
law 15476
subst 15471 13922 15330 15475 15477
= 15296 15283
= 15295 1
= 15295 1413
subst 15481 6 10327 12720 15313
subst 15480 15338 15322 15372 15482
refl 15280
law 15484
subst 15479 15221 15322 15483 15485
subst 15297 15469 15410 15478 15486
subst 15297 15410 15324 15468 15487
subst 15297 15324 15298 15409 15488
subst 15297 15298 15281 15321 15489
mp 15282 15294 15490
mp 15254 15279 15491
mp 5583 1659 15492
intro 15493
gen 15494
mp 116 1659 15495
intro 15496
dne 15497
intro 15498
intro 15499
gen 15500
gen 15501
gen 15502
mp 227 15253 15503
intro 15504
+ 5 193
= 15506 0
= 193 0
imp 15507 15508
imp 217 15509
all 15510
= 12736 0
imp 15512 1453
ind 217
mp 15513 15514 2209
= 9 0
nz 8
law 15517
s 18
= 15519 1
+ 17 6
= 1 15521
addS 5 1
law 15523
refl 15506
law 15525
subst 15522 15506 9 15524 15526
subst 15520 15506 0 1659 15527
mp 15516 15518 15528
intro 15529
dne 15530
intro 15531
intro 15532
gen 15533
mp 15511 15515 15534
gen 15535
mp 219 15505 15536
intro 15537
spec 5917 1 5918
spec 11744 5 15539
spec 7005 1 7006
mp 108 15541 1659
mp 187 15542 1659
mp 186 15540 15543
mp 204 15544 1659
mp 8110 8111 15545
intro 15546
dne 15547
intro 15548
intro 15549
gen 15550
gen 15551
mp 215 15538 15552
intro 15553
mp 192 14237 1659
= 634 112
imp 15556 89
all 15557
imp 15558 89
spec 15557 1 1659
+ 633 5
= 15561 1
= 1 133
refl 135
law 15564
subst 15563 135 17 1659 15565
subst 5586 17 135 15566 5594
= 15561 128
+ 51 5044
+ 112 193
+ 127 6
= 1 15571
= 15571 1
+ 127 10327
= 15574 1
+ 51 5097
= 15576 304
refl 5076
law 15578
subst 15577 113 5044 15405 15579
+ 127 304
+ 51 128
= 15581 15582
spec 10569 51 10570
spec 15583 1 15584
subst 15575 5076 15569 15580 15585
= 15571 128
refl 15570
law 15588
subst 15587 193 304 12750 15589
subst 15573 5075 15569 15586 15590
subst 15572 15570 15569 15591 15589
+ 5017 1
+ 5073 5
= 15594 1
+ 5073 1
= 15596 15582
spec 12145 112 12146
spec 15597 1 15598
subst 15595 5076 15569 15580 15599
= 15561 13
refl 737
law 15602
subst 15601 371 5017 11145 15603
subst 15562 15593 15569 15600 15604
subst 15562 15569 15570 15592 15605
subst 15568 193 5 13476 15606
subst 15562 135 17 15567 15607
mp 11739 15560 15608
intro 15609
mp 15559 1659 15610
intro 15611
gen 15612
mp 196 15555 15613
intro 15614
dne 15615
mp 11742 1659 15616
intro 15617
= 112 113
subst 15619 0 1 14244 4777
subst 6200 25 5 1659 15620
mp 37 1659 15621
intro 15622
dne 15623
mp 11742 1659 15624
intro 15625
mp 192 15618 15626
intro 15627
dne 15628
mp 11742 1659 15629
intro 15630
gen 15631
mp 107 1659 15632
intro 15633
dne 15634
intro 15635
intro 15636
gen 15637
gen 15638
mp 211 15554 15639
intro 15640
imp 186 89
= 8 168
imp 15643 89
all 15644
imp 15645 89
imp 15642 15646
all 15647
imp 206 15648
all 15649
imp 97 89
imp 15651 14577
all 15652
ind 206
mp 97 1659 11750
intro 15655
dne 15656
intro 15657
gen 15658
mp 15653 15654 15659
= 25 371
imp 15661 89
all 15662
imp 15663 89
spec 175 1 1659
spec 174 17 15665
spec 15216 1 1659
= 634 6
imp 15668 89
all 15669
imp 15670 89
imp 707 15671
spec 175 17 1659
spec 15672 1 15673
mp 121 15674 1659
subst 5914 193 5 13476 15675
mp 11742 1659 15676
intro 15677
mp 360 15667 15678
mp 352 15666 15679
subst 14634 193 5 13476 15680
mp 15664 1659 15681
intro 15682
gen 15683
mp 196 15555 15684
intro 15685
dne 15686
mp 15646 1659 15687
intro 15688
spec 97 6 1659
subst 14561 0 1 14244 15690
mp 15646 1659 15691
intro 15692
mp 192 15689 15693
intro 15694
dne 15695
intro 15696
gen 15697
intro 15698
gen 15699
mp 15650 15660 15700
mp 207 15641 15701
intro 15702
imp 15508 89
= 6 193
imp 15705 89
all 15706
imp 15707 89
imp 15704 15708
imp 198 15709
all 15710
= 0 193
imp 15712 89
all 15713
imp 15714 89
imp 1466 15715
ind 198
dne 2971
intro 15718
mp 15716 15717 15719
= 193 193
spec 15706 1 1659
refl 193
law 15723
mp 15721 15722 15724
intro 15725
intro 15726
intro 15727
gen 15728
mp 15711 15720 15729
mp 199 15703 15730
intro 15731
mp 186 15540 1659
spec 110 1 1659
spec 109 5 15734
subst 1619 5 1 1659 2804
mp 4730 15735 15736
mp 204 15733 15737
mp 8110 8111 15738
intro 15739
intro 15740
gen 15741
gen 15742
mp 190 15732 15743
intro 15744
nz 1
law 15746
= 15506 12706
+ 1 6
= 15749 12736
= 6 0
imp 15750 15751
+ 1 168
= 15753 13
= 168 5
imp 15754 15755
all 15756
spec 46 193 1659
spec 15757 0 15758
spec 15752 5 15759
= 15521 1
= 1 4770
refl 12706
law 15763
subst 15762 12706 5 12710 15764
subst 12686 5 12706 15765 1659
+ 17 10327
= 15767 1
+ 17 304
= 15769 12695
spec 10411 51 10412
spec 15770 1 15771
subst 15768 11599 12683 12693 15772
= 15521 25
subst 15774 193 304 12750 15526
subst 15761 11598 12683 15773 15775
subst 15761 12683 7 12725 15776
subst 15761 7 12706 15766 15777
mp 15748 15760 15778
mp 15508 15747 15779
mp 89 1659 15780
intro 15781
gen 15782
mp 179 1659 15783
intro 15784
dne 15785
intro 15786
gen 15787
mp 182 15745 15788
intro 15789
spec 14908 1 1659
+ 371 5
= 15792 193
= 1 135
refl 25
law 15795
subst 15794 25 5 1659 15796
subst 1619 5 25 15797 2804
= 15792 1
+ 51 42
s 25
s 135
= 1 15802
= 15802 1
+ 42 51
+ 5 112
+ 15806 51
= 15807 1
+ 1 5015
spec 11600 17 11602
+ 1 5043
+ 5 5048
= 15812 8
refl 15811
law 15814
subst 15813 5043 5015 5047 15815
+ 15806 1
= 15817 10409
spec 22 17 10112
spec 15818 51 15819
subst 15808 15811 15809 15816 15820
subst 15808 15809 15800 15810 15821
s 42
= 1 15807
+ 42 0
s 15825
+ 15806 0
s 15827
= 15828 193
add0 42
law 15830
refl 15826
law 15832
subst 15829 15825 42 15831 15833
addS 42 0
law 15835
subst 15808 15826 15823 15834 15836
refl 15805
law 15838
subst 15824 15805 15823 15837 15839
= 15802 193
spec 5045 1 5046
refl 15801
law 15843
subst 15841 25 42 15842 15844
subst 15804 15823 15805 15840 15845
subst 15804 15805 15800 15822 15846
subst 15803 15801 15800 15847 15844
+ 5017 5
= 15849 1
+ 51 135
= 15851 304
refl 12695
law 15853
subst 15852 25 42 15842 15854
= 15593 5076
spec 12145 17 12146
spec 15856 1 15857
subst 15850 12695 15800 15855 15858
= 15792 13
refl 169
law 15861
subst 15860 168 5015 5063 15862
subst 15799 12694 15800 15859 15863
subst 15799 15800 15801 15848 15864
subst 15793 25 5 15798 15865
mp 170 15791 15866
intro 15867
mp 14910 1659 15868
intro 15869
gen 15870
mp 107 1659 15871
intro 15872
dne 15873
intro 15874
gen 15875
gen 15876
mp 176 15790 15877
intro 15878
spec 130 1 1659
+ 113 5
= 15881 18
= 5098 113
= 5097 112
imp 15883 15884
= 7561 8
= 7560 5
imp 15886 15887
all 15888
spec 40 113 1659
spec 15889 17 15890
spec 15885 5 15891
+ 5097 17
= 15893 1
+ 1 15806
+ 133 5
= 1 15896
= 15896 1
+ 5010 5
= 15899 1
+ 5 5044
spec 32 112 10427
+ 17 5097
= 15903 25
refl 10409
law 15905
subst 15904 113 5044 15405 15906
+ 5010 1
+ 17 128
= 15908 15909
spec 10070 112 10071
spec 15910 1 15911
subst 15900 10409 15901 15907 15912
subst 15900 15901 15895 15902 15913
= 15896 13
spec 10557 5 10558
refl 159
law 15917
subst 15915 135 15806 15916 15918
subst 15898 15817 15895 15914 15919
subst 15897 159 15895 15920 15918
+ 5044 5
+ 15327 17
= 15923 1
+ 1 135
+ 5 133
= 15926 8
refl 15925
law 15928
subst 15927 135 15806 15916 15929
+ 15327 1
= 15931 5079
spec 22 112 10112
spec 15932 5 15933
subst 15924 15925 15895 15930 15934
= 15893 42
refl 15881
law 15937
subst 15936 113 5044 15405 15938
subst 15894 15922 15895 15935 15939
subst 15894 15895 159 15921 15940
subst 15894 159 18 1659 15941
mp 15882 15892 15942
mp 114 15880 15943
intro 15944
mp 132 1659 15945
intro 15946
gen 15947
mp 162 1659 15948
intro 15949
dne 15950
intro 15951
gen 15952
gen 15953
gen 15954
mp 167 15879 15955
intro 15956
+ 1123 1
= 15958 146
imp 15959 89
all 15960
imp 15961 89
+ 4869 1
= 15963 1123
imp 15964 89
all 15965
imp 15966 89
+ 4107 1413
+ 1123 15968
= 15969 146
spec 15965 15968 1659
+ 4086 64
+ 4869 15972
= 15973 1043
= 1 9958
refl 547
law 15976
subst 15975 547 127 1659 15977
subst 8905 127 547 15978 8907
* 9958 5
+ 4086 15980
+ 4869 15981
* 9958 1
= 15982 15983
= 1 5097
refl 113
law 15986
subst 15985 113 17 1659 15987
subst 5586 17 113 15988 5594
= 15982 1
+ 4107 869
+ 4090 15991
+ 64 15992
* 547 113
* 9958 5097
= 1 15995
= 15995 1
+ 5 267
* 15998 5044
+ 17 584
* 16000 15327
= 16001 1
+ 64 4107
+ 4090 869
+ 16003 16004
+ 3187 4086
+ 922 6450
+ 16006 16007
= 16008 1
+ 4107 16004
+ 64 16010
+ 4086 16007
+ 3187 16012
= 16013 10808
+ 4086 10040
+ 922 12130
= 16015 16016
spec 13149 4090 13150
spec 16017 869 16018
refl 16011
law 16020
subst 16014 16010 15992 16019 16021
+ 16006 1
= 16023 15427
spec 10918 4107 10919
spec 16024 16004 16025
subst 16009 16011 15993 16022 16026
* 5 5044
* 267 5044
+ 16028 16029
* 17 15327
* 584 15327
+ 16031 16032
= 16033 1
+ 16003 16029
+ 16006 16032
= 16036 16023
= 16032 1
+ 1268 1123
+ 6326 4869
= 16040 1
+ 4090 1123
+ 922 4869
= 16043 10040
spec 10638 112 10639
refl 16042
law 16046
subst 16044 1123 869 16045 16047
+ 1 4869
= 16040 16049
refl 16039
law 16051
subst 16050 1268 4090 10640 16052
subst 16041 16042 16004 16048 16053
* 584 8
+ 6326 1539
= 16055 16056
* 591 8
* 591 5
+ 16059 1922
= 16058 16060
all 16061
spec 74 267 1659
spec 16062 1 16063
spec 16057 112 16064
subst 16038 16039 16004 16054 16065
refl 16035
law 16067
subst 16037 16029 16004 16066 16068
+ 1 16032
= 16033 16070
= 16031 1
+ 59 4107
+ 69 4086
= 16074 12994
refl 16073
law 16076
subst 16075 59 64 12190 16077
spec 10180 1 10181
spec 72 112 16079
subst 16072 16073 16003 16078 16080
refl 16030
law 16082
subst 16071 16028 16003 16081 16083
subst 16034 16035 16005 16069 16084
* 16000 1
+ 70 1539
= 16086 16087
* 135 1
+ 326 59
= 16089 16090
all 16091
spec 80 5 1659
spec 16092 267 16093
spec 16088 5044 16094
subst 16002 16030 16005 16085 16095
subst 16002 16005 15993 16027 16096
* 15998 113
* 16000 5097
= 16099 16086
refl 16098
law 16101
subst 16100 113 5044 15405 16102
* 1 5097
= 15995 16104
spec 10272 5 10273
refl 15994
law 16107
subst 16105 547 15998 16106 16108
subst 15997 16098 15999 16103 16109
subst 15997 15999 15993 16097 16110
subst 15996 15994 15993 16111 16108
+ 4090 4107
+ 64 16113
+ 869 16114
+ 922 4086
+ 3187 16116
+ 6450 16117
= 16118 1
+ 869 16113
+ 64 16120
+ 6450 16116
+ 3187 16122
= 16123 10808
= 16122 1
+ 869 4107
+ 4090 16126
+ 6450 4086
+ 922 16128
= 16129 10040
+ 6450 1
+ 1 6450
= 16131 16132
spec 15 869 1659
spec 16133 4107 16134
refl 16127
law 16136
subst 16130 16126 15991 16135 16137
+ 6450 10040
+ 922 16131
= 16139 16140
+ 6477 8
+ 6477 1
+ 5 16143
= 16142 16144
all 16145
spec 34 869 1659
spec 16146 4090 16147
spec 16141 4107 16148
subst 16125 16127 15992 16138 16149
refl 16121
law 16151
subst 16124 16120 15992 16150 16152
+ 6450 10808
+ 3187 16131
= 16154 16155
spec 16146 64 16147
spec 16156 16113 16157
subst 16119 16121 15993 16153 16158
* 547 1
+ 4107 16160
+ 869 16161
+ 6450 15981
= 16163 16131
= 15981 1
+ 64 4090
+ 4107 16166
+ 3187 922
+ 4086 16168
= 16169 1
+ 4107 4090
+ 64 16171
+ 4086 922
+ 3187 16173
= 16174 10808
spec 12995 4090 12996
refl 16172
law 16177
subst 16175 16171 16113 16176 16178
spec 15428 4090 15429
subst 16170 16172 16114 16179 16180
= 15981 12130
= 15980 1
* 15998 1
* 16000 5
= 16185 1
+ 59 1268
+ 69 6326
= 16188 1
+ 64 1268
+ 3187 6326
= 16191 10808
refl 16190
law 16193
subst 16192 1268 4090 10640 16194
= 16188 10644
refl 16187
law 16197
subst 16196 59 64 12190 16198
subst 16189 16190 16166 16195 16199
spec 16088 1 16094
subst 16186 16187 16166 16200 16201
= 15980 64
refl 16160
law 16204
subst 16203 547 15998 16106 16205
subst 16183 16184 16166 16202 16206
refl 16161
law 16208
subst 16182 16160 16166 16207 16209
subst 16165 16167 16114 16181 16210
refl 16162
law 16212
subst 16164 16161 16114 16211 16213
+ 1 15981
= 15982 16215
+ 1123 16161
refl 16217
law 16218
subst 16216 1123 869 16045 16219
subst 15990 16162 16115 16214 16220
subst 15990 16115 15993 16159 16221
subst 15990 15993 15994 16112 16222
subst 15984 113 17 15989 16223
subst 15974 547 127 15979 16224
mp 15970 15971 16225
intro 16226
mp 15967 1659 16227
intro 16228
gen 16229
mp 116 1659 16230
intro 16231
dne 16232
mp 15962 1659 16233
intro 16234
gen 16235
mp 131 1659 16236
intro 16237
dne 16238
intro 16239
intro 16240
gen 16241
gen 16242
gen 16243
gen 16244
mp 158 15957 16245
intro 16246
+ 5007 1
= 16248 133
imp 16249 89
all 16250
imp 16251 89
+ 1126 1
= 16253 5007
imp 16254 89
all 16255
imp 16256 89
+ 5007 8
= 16258 133
spec 16255 8 1659
+ 1126 18
= 16261 5044
+ 9958 1
= 16261 16263
= 16261 1
+ 5 5070
+ 1 16266
+ 547 113
+ 9958 5097
= 1 16269
= 16269 1
+ 15998 5044
+ 16000 15327
= 16273 1
+ 1 5070
+ 5 16275
spec 32 5070 10427
+ 267 5044
+ 5 16278
+ 584 15327
+ 17 16280
= 16281 25
= 16280 1
+ 1 5007
+ 5 1126
= 16285 8
spec 10272 112 10273
refl 16284
law 16288
subst 16286 5007 5070 16287 16289
+ 591 8
+ 5 1850
= 16291 16292
all 16293
spec 34 267 1659
spec 16294 1 16295
spec 5035 112 16296
subst 16283 16284 16275 16290 16297
refl 16279
law 16299
subst 16282 16278 16275 16298 16300
+ 16000 1
+ 17 1488
= 16302 16303
spec 10070 267 10071
spec 16304 5044 16305
subst 16274 16279 16276 16301 16306
subst 16274 16276 16267 16277 16307
+ 15998 113
+ 16000 5097
= 16310 16302
refl 16309
law 16312
subst 16311 113 5044 15405 16313
+ 1 5097
= 16269 16315
refl 16268
law 16317
subst 16316 547 15998 16106 16318
subst 16271 16309 16272 16314 16319
subst 16271 16272 16267 16308 16320
subst 16270 16268 16267 16321 16318
+ 5070 13
+ 127 584
+ 16324 10121
= 16325 1
+ 1 15998
+ 112 16327
+ 5 16000
+ 127 16329
= 16330 1
+ 112 15998
+ 1 16332
+ 127 16000
+ 5 16334
= 16335 8
+ 127 25
= 16337 15909
spec 10569 5 10570
spec 16338 267 16339
refl 16333
law 16341
subst 16336 16332 16266 16340 16342
spec 5080 15998 10577
subst 16331 16333 16267 16343 16344
+ 267 13
+ 112 16346
+ 584 10121
+ 127 16348
= 16349 128
= 16348 1
+ 1 547
+ 5 9958
= 16353 8
refl 16352
law 16355
subst 16354 547 15998 16106 16356
spec 5035 5 16296
subst 16351 16352 16327 16357 16358
refl 16347
law 16360
subst 16350 16346 16327 16359 16361
+ 16324 1
+ 127 1488
= 16363 16364
+ 547 1
= 16366 10566
all 16367
spec 23 112 1659
spec 16368 267 16369
spec 16365 13 16370
subst 16326 16347 16328 16362 16371
subst 16326 16328 16267 16345 16372
+ 5070 8
+ 16324 18
= 16375 16363
refl 16374
law 16377
subst 16376 8 13 10369 16378
+ 1 18
= 16261 16380
refl 16258
law 16382
subst 16381 5007 5070 16287 16383
subst 16265 16374 16323 16379 16384
subst 16265 16323 16267 16373 16385
subst 16265 16267 16268 16322 16386
subst 16264 113 17 15989 16387
subst 16262 547 127 15979 16388
mp 16259 16260 16389
intro 16390
mp 16257 1659 16391
intro 16392
gen 16393
mp 116 1659 16394
intro 16395
dne 16396
mp 16252 1659 16397
intro 16398
gen 16399
mp 131 1659 16400
intro 16401
dne 16402
intro 16403
intro 16404
gen 16405
gen 16406
gen 16407
gen 16408
mp 145 16247 16409
intro 16410
= 5078 17
spec 2315 8 1659
+ 267 18
= 16414 1
= 16414 13
= 1 7560
subst 16417 5097 112 1659 7682
refl 112
law 16419
subst 11933 112 5097 16418 16420
+ 1 15327
+ 7560 5
= 1 16423
= 16423 1
+ 7866 5
= 16426 1
+ 5 8938
spec 32 127 10427
+ 17 547
= 16430 25
spec 5024 1 5025
refl 5079
law 16433
subst 16431 128 8938 16432 16434
+ 7866 1
+ 17 1329
= 16436 16437
spec 10070 127 10071
spec 16438 1 16439
subst 16427 5079 16428 16435 16440
subst 16427 16428 16422 16429 16441
= 16423 13
spec 5024 5 5025
refl 5098
law 16445
subst 16443 5097 15327 16444 16446
subst 16425 15931 16422 16442 16447
subst 16424 5098 16422 16448 16446
+ 127 13
+ 267 10121
= 16451 1
+ 5 7560
= 16453 8
refl 16315
law 16455
subst 16454 5097 15327 16444 16456
spec 5036 1 5037
spec 10568 5 16458
subst 16452 16315 16422 16457 16459
= 16414 1329
refl 5078
law 16462
subst 16461 8 13 10369 16463
subst 16415 16450 16422 16460 16464
subst 16415 16422 5098 16449 16465
subst 16416 5097 112 16421 16466
subst 16415 113 17 15989 16467
mp 16412 16413 16468
intro 16469
mp 2317 1659 16470
intro 16471
gen 16472
mp 116 1659 16473
intro 16474
dne 16475
mp 1314 1659 16476
intro 16477
gen 16478
mp 116 1659 16479
intro 16480
dne 16481
intro 16482
intro 16483
gen 16484
gen 16485
gen 16486
mp 126 16411 16487
intro 16488
= 12706 1
spec 106 0 1659
= 4770 1
subst 16492 5 1 1659 12710
mp 16490 16491 16493
intro 16494
intro 16495
gen 16496
gen 16497
mp 111 16489 16498
intro 16499
= 12731 193
spec 100 51 1659
= 1 6
subst 16503 193 304 12750 15724
subst 12735 304 193 16504 12733
mp 16501 16502 16505
intro 16506
gen 16507
mp 103 16500 16508
intro 16509
spec 95 1 1659
spec 3 1 1659
mp 3 16511 16512
intro 16513
gen 16514
mp 98 16510 16515
intro 16516
= 12736 1
spec 90 0 1659
mp 16518 16519 12740
intro 16520
gen 16521
mp 93 16517 16522
intro 16523
* 69 193
* 17 221
= 16525 16526
imp 84 16527
all 16528
* 59 0
* 1 0
* 5 16531
= 16530 16532
ind 84
* 69 0
= 16535 1
* 5 0
* 17 0
= 16538 70
= 1 16537
mul0 1
law 16541
refl 16531
law 16543
subst 16540 16531 0 16542 16544
refl 16537
law 16546
subst 16539 0 16531 16545 16547
= 1 16538
mul0 5
law 16550
subst 16549 16537 0 16551 16547
subst 14238 16537 16532 16548 16552
mul0 59
law 16554
subst 16536 0 16532 16553 16555
mp 16533 16534 16556
* 421 6
= 16558 1
+ 82 69
* 421 5
+ 16561 421
= 16562 1
+ 83 69
+ 13398 421
= 16565 1
+ 59 5
* 17 16567
+ 69 17
* 112 16569
= 16570 326
= 1 15301
mulS 5 1
law 16573
refl 221
law 16575
subst 16572 221 16567 16574 16576
refl 16568
law 16578
subst 16571 16567 221 16577 16579
= 1 16570
+ 69 1
* 112 16582
+ 13398 326
= 16583 16584
spec 10984 59 10985
spec 16585 5 16586
subst 16581 16568 16564 16587 16579
subst 16566 16568 16526 16580 16588
= 16562 12489
refl 16560
law 16591
subst 16590 82 83 1659 16592
subst 16563 16564 16526 16589 16593
mulS 69 1
law 16595
subst 16559 16560 16526 16594 16596
intro 16597
gen 16598
mp 16529 16557 16599
gen 16600
gen 16601
mp 87 16524 16602
intro 16603
+ 112 17
* 16605 5
= 16606 1
* 1 18
* 5 16605
= 16609 1
+ 1364 64
+ 4107 3187
= 16612 1
+ 70 64
+ 148 3187
+ 148 1
= 16615 16616
spec 66 1 1659
spec 65 5 16618
refl 16614
law 16620
subst 16617 64 59 16619 16621
= 16612 15381
spec 65 17 16618
refl 16611
law 16625
subst 16623 1364 70 16624 16626
subst 16613 16614 77 16622 16627
* 5 113
+ 4107 59
= 16629 16630
spec 73 17 10216
spec 16631 5 16632
subst 16610 16611 77 16628 16633
* 16605 1
* 1 16605
= 16635 16636
spec 66 18 1659
spec 16637 1 16638
subst 16607 16608 77 16634 16639
gen 16640
gen 16641
gen 16642
mp 81 16604 16643
intro 16644
* 17 15506
+ 69 220
= 16646 16647
imp 72 16648
all 16649
* 5 12736
+ 59 16537
= 16651 16652
ind 72
* 17 12706
= 16655 1
= 69 1
+ 59 0
+ 69 0
= 16659 16582
refl 16658
law 16661
subst 16660 0 16537 16552 16662
= 1 16659
add0 59
law 16665
subst 16664 16658 59 16666 16662
subst 16657 16658 16652 16663 16667
= 16655 70
refl 16651
law 16670
subst 16669 12736 1 12740 16671
subst 16656 59 16652 16668 16672
mp 16653 16654 16673
* 112 15521
= 16675 1
* 17 9
* 112 15519
= 16678 1
+ 68 17
* 112 18
+ 16681 112
= 16682 1
+ 71 17
+ 421 148
+ 16685 112
= 16686 1
+ 70 17
+ 69 16688
+ 148 112
+ 421 16690
+ 421 1
= 16691 16692
mulS 17 1
law 16694
subst 15222 220 16688 16695 15224
refl 16689
law 16697
subst 16693 16688 220 16696 16698
+ 16685 1
+ 421 16616
= 16700 16701
+ 4084 5
+ 16703 1
+ 4084 8
= 16704 16705
all 16706
spec 23 69 1659
spec 16707 70 16708
spec 16702 17 16709
subst 16687 16689 16647 16699 16710
= 16682 5044
refl 16680
law 16713
subst 16712 68 71 1659 16714
subst 16683 16684 16647 16711 16715
mulS 17 8
law 16717
subst 16679 16680 16647 16716 16718
= 16675 326
refl 16646
law 16721
subst 16720 15506 9 15524 16722
subst 16676 16677 16647 16719 16723
intro 16724
gen 16725
mp 16650 16674 16726
gen 16727
gen 16728
mp 75 16645 16729
intro 16730
= 221 14264
imp 65 16732
all 16733
= 16531 48
ind 65
= 16537 1
* 0 5
= 1 16738
spec 49 1 1659
refl 48
law 16741
subst 16739 48 0 16740 16742
subst 16737 0 48 16743 16542
mp 16735 16736 16744
= 15301 1
= 16569 1
+ 64 5
* 6 17
= 1 16749
spec 62 1 1659
spec 61 5 16751
refl 14264
law 16753
subst 16750 14264 16748 16752 16754
= 16569 42
refl 16567
law 16757
subst 16756 59 64 1659 16758
subst 16747 16748 14264 16755 16759
subst 16746 16567 14264 16760 16574
intro 16761
gen 16762
mp 16734 16745 16763
gen 16764
mp 67 16731 16765
intro 16766
* 6 193
+ 221 193
= 16768 16769
imp 61 16770
all 16771
+ 16531 0
= 14387 16773
ind 61
= 14391 1
+ 16537 0
= 1 16777
add0 16531
law 16779
refl 16773
law 16781
subst 16778 16773 16531 16780 16782
subst 14238 16531 16773 16783 16545
subst 16776 0 16773 16784 14395
mp 16774 16775 16785
* 168 6
= 16787 1
+ 12959 168
= 16789 1
+ 60 6
+ 69 5
+ 16792 168
= 16793 1
+ 60 5
s 16795
+ 16792 17
s 16797
= 16798 1
+ 16567 1
s 16800
+ 16569 5
s 16802
= 16803 1
+ 16567 193
+ 16569 6
= 16806 15749
refl 16805
law 16808
subst 16807 16567 221 16577 16809
= 1 16806
addS 16567 1
law 16812
subst 16811 16805 16801 16813 16809
subst 16804 16805 16769 16810 16814
= 16798 193
+ 16792 1
+ 16582 5
= 16817 16818
+ 517 1
+ 16692 5
= 16820 16821
all 16822
spec 29 59 1659
spec 16823 1 16824
spec 16819 5 16825
refl 16796
law 16827
subst 16816 16795 16800 16826 16828
subst 16799 16801 16769 16815 16829
addS 60 5
law 16831
subst 16794 16796 16769 16830 16832
= 16789 15753
subst 16834 58 60 1659 14515
subst 16790 16791 16769 16833 16835
mulS 6 1
law 16837
subst 16788 14513 16769 16836 16838
intro 16839
gen 16840
mp 16772 16786 16841
gen 16842
mp 63 16767 16843
intro 16844
* 51 193
= 16846 193
imp 56 16847
all 16848
* 51 0
= 16850 0
ind 56
mul0 51
law 16853
mp 16851 16852 16854
* 51 6
= 16856 1
+ 55 51
+ 233 51
= 16859 1
+ 55 0
s 16861
+ 233 0
s 16863
= 16864 1
s 55
= 234 193
refl 16866
law 16868
subst 16867 55 1 1659 16869
= 16864 193
add0 55
law 16872
refl 16862
law 16874
subst 16871 16861 55 16873 16875
subst 16865 16866 193 16870 16876
addS 55 0
law 16878
subst 16860 16862 193 16877 16879
mulS 51 1
law 16881
subst 16857 16858 193 16880 16882
intro 16883
gen 16884
mp 16849 16855 16885
mp 57 16845 16886
intro 16887
= 10163 1
+ 16531 1
+ 16537 5
= 16891 1
= 16891 13
refl 16890
law 16894
subst 16893 16531 0 16542 16895
subst 16892 2 1 16512 16896
mulS 1 0
law 16898
subst 16889 16890 1 16897 16899
gen 16900
mp 54 16888 16901
intro 16902
* 0 193
= 16904 0
imp 49 16905
all 16906
* 0 0
= 16908 0
ind 49
mul0 0
law 16911
mp 16909 16910 16912
* 0 6
= 16914 1
+ 48 0
+ 16738 0
= 16917 1
add0 48
law 16919
subst 16918 48 0 1659 16920
mulS 0 1
law 16922
subst 16915 16916 0 16921 16923
intro 16924
gen 16925
mp 16907 16913 16926
mp 50 16903 16927
intro 16928
= 113 25
imp 16930 5583
= 128 8
imp 16932 1978
all 16933
spec 40 17 1659
spec 16934 5 16935
spec 16931 1 16936
= 135 1
= 15806 1
spec 14 5 12732
subst 16939 13 8 16940 1659
subst 16938 42 8 16941 15842
mp 36 16937 16942
intro 16943
gen 16944
gen 16945
gen 16946
mp 47 16929 16947
intro 16948
+ 17 193
= 16950 15506
imp 16951 37
imp 38 16952
all 16953
= 12706 12736
imp 16955 104
ind 38
subst 16492 12736 1 12740 1659
subst 5428 12706 1 16958 15765
intro 16959
mp 16956 16957 16960
= 15801 9
inj 25 8
law 16963
+ 112 6
= 16965 1
subst 16966 15506 9 15524 1659
= 1 16965
addS 17 1
law 16969
refl 16950
law 16971
subst 16968 16950 15801 16970 16972
subst 15804 16950 9 16967 16973
mp 16962 16964 16974
mp 36 1659 16975
intro 16976
intro 16977
gen 16978
mp 16954 16961 16979
gen 16980
gen 16981
mp 41 16949 16982
intro 16983
+ 112 18
= 16985 1
+ 16605 5
= 16987 1
+ 10121 1
+ 17 112
+ 16990 1
= 16991 10835
spec 10070 17 10071
spec 16992 1 16993
= 16987 13
spec 5045 5 5046
refl 19
law 16997
subst 16995 18 10121 16996 16998
subst 16988 16989 31 16994 16999
= 1 16987
+ 16605 1
= 17002 10834
spec 5100 5 5101
spec 17003 1 17004
subst 17001 19 20 17005 16998
subst 16986 19 31 17000 17006
gen 17007
gen 17008
gen 17009
mp 35 16984 17010
intro 17011
+ 17 13
+ 135 17
= 1 17014
spec 5100 1 5101
spec 10069 5 17016
refl 26
law 17018
subst 17015 26 17013 17017 17019
= 16985 113
refl 20
law 17022
subst 17021 8 13 10369 17023
subst 16986 17013 26 17020 17024
subst 16988 20 26 17025 17005
gen 17026
gen 17027
gen 17028
mp 30 17012 17029
intro 17030
+ 18 193
+ 17 15506
= 17032 17033
imp 21 17034
all 17035
+ 8 0
+ 5 12736
= 17037 17038
ind 21
+ 18 0
= 17041 1
= 18 25
= 1 12706
refl 12736
law 17045
subst 17044 12736 1 12740 17046
refl 8
law 17048
subst 17043 1 12736 17047 17049
add0 8
law 17051
subst 17042 8 17038 17050 17052
mp 17039 17040 17053
+ 16605 6
= 17055 1
s 19
s 16987
= 17058 1
s 20
s 16985
= 17061 1
+ 17 9
+ 112 15519
= 17064 113
refl 17063
law 17066
subst 17065 9 15506 15527 17067
= 1 17064
addS 17 8
law 17070
subst 17069 17063 17060 17071 17067
subst 17062 17063 17033 17068 17072
= 17058 193
refl 17057
law 17075
subst 17074 19 20 1659 17076
subst 17059 17060 17033 17073 17077
addS 18 1
law 17079
subst 17056 17057 17033 17078 17080
intro 17081
gen 17082
mp 17036 17054 17083
gen 17084
gen 17085
mp 24 17031 17086
intro 17087
= 15506 12678
imp 14 17089
all 17090
= 12736 2
ind 14
+ 0 5
= 1 17094
refl 2
law 17096
subst 17095 2 1 16512 17097
subst 16490 1 2 17098 12740
mp 17092 17093 17099
s 13
= 1 12681
spec 11 1 1659
spec 10 5 17103
subst 17102 12678 17101 17104 12752
= 15519 193
refl 9
law 17107
subst 17106 8 13 1659 17108
subst 15520 17101 12678 17105 17109
subst 15761 9 12678 17110 15524
intro 17111
gen 17112
mp 17091 17100 17113
gen 17114
mp 16 17088 17115
intro 17116
+ 6 193
s 15506
= 17118 17119
imp 10 17120
all 17121
+ 193 0
= 17123 12737
ind 10
+ 6 0
= 17126 1
subst 15705 1 12736 17047 15724
add0 193
law 17129
subst 17127 193 12737 17128 17130
mp 17124 17125 17131
+ 168 6
= 17133 1
s 7
s 12684
= 17136 1
s 9
s 15519
= 17139 193
refl 17138
law 17141
subst 17140 9 15506 15527 17142
= 17136 193
refl 17135
law 17145
subst 17144 7 9 1659 17146
subst 17137 17138 17119 17143 17147
addS 6 1
law 17149
subst 17134 17135 17119 17148 17150
intro 17151
gen 17152
mp 17122 17132 17153
gen 17154
mp 12 17117 17155
intro 17156
+ 0 193
= 17158 193
imp 3 17159
all 17160
+ 0 0
= 17162 0
ind 3
add0 0
law 17165
mp 17163 17164 17166
+ 0 6
= 17168 1
s 2
s 17094
= 17171 193
refl 17170
law 17173
subst 17172 2 1 1659 17174
addS 0 1
law 17176
subst 17169 17170 193 17175 17177
intro 17178
gen 17179
mp 17161 17167 17180
mp 4 17157 17181"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (n2 = 0))) → False) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (n2 = 0))) → False) → (∃ n2 : Nat, ((n1 * n2) = n0))))) :=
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
