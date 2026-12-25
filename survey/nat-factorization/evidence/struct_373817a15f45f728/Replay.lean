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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
= 13 0
imp 14 6
all 15
imp 16 6
* 4 2
v n3
= 18 19
imp 20 6
all 21
imp 22 6
= 2 11
imp 24 6
= 2 0
imp 25 26
imp 23 27
all 28
imp 29 6
imp 17 30
imp 31 6
+ 19 2
= 33 11
imp 34 6
all 35
imp 36 6
= 4 10
imp 37 38
= 19 10
imp 40 38
* 11 4
s 42
= 13 43
imp 44 6
all 45
imp 46 6
* 2 43
+ 48 11
= 0 49
imp 50 6
all 51
imp 52 6
imp 53 6
imp 47 54
imp 55 6
v n7
= 3 57
imp 58 6
all 59
imp 60 6
s 4
+ 62 2
* 1 19
s 64
= 63 65
imp 66 6
all 67
imp 68 6
v n4
* 2 65
+ 71 4
= 70 72
imp 73 6
all 74
imp 75 6
imp 76 6
imp 69 77
imp 78 6
v n8
* 4 80
s 81
+ 82 2
s 1
* 84 19
s 85
= 83 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 81
= 70 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 79 99
imp 61 100
all 101
all 102
s 19
+ 104 2
v n5
s 106
* 107 4
s 108
= 105 109
imp 110 6
all 111
imp 112 6
* 2 109
+ 114 19
= 0 115
imp 116 6
all 117
imp 118 6
imp 119 6
imp 113 120
imp 121 6
imp 122 6
imp 103 123
imp 124 6
imp 125 6
imp 56 126
imp 127 6
imp 128 6
all 129
imp 130 6
imp 131 6
all 132
imp 133 6
* 2 4
= 135 70
imp 136 6
imp 134 137
imp 138 6
imp 139 6
all 140
imp 141 6
= 13 19
imp 143 6
all 144
imp 145 6
imp 40 6
* 19 2
= 148 4
imp 149 6
all 150
imp 151 6
imp 152 6
imp 147 153
imp 146 154
imp 155 6
imp 142 156
imp 157 6
imp 158 6
imp 41 159
imp 160 6
imp 161 6
imp 39 162
imp 163 6
imp 164 6
all 165
imp 166 6
imp 32 167
imp 32 6
= 2 10
imp 169 170
imp 171 6
imp 168 172
imp 173 6
imp 174 170
all 175
imp 9 176
all 177
all 178"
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
imp 192 108
imp 912 1659
all 1660
all 1661
imp 1478 89
all 1663
imp 1664 89
imp 1665 191
all 1666
all 1667
imp 1625 1665
imp 1669 1651
imp 1670 89
imp 1671 191
all 1672
all 1673
hyp
= 1 112
imp 1618 1676
imp 569 1677
all 1678
imp 1679 89
imp 1465 1680
imp 1681 89
imp 1209 1573
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1538 1418
imp 1412 1688
imp 1689 89
imp 1687 1690
imp 1691 89
imp 1692 89
imp 1557 1693
imp 1694 89
imp 1695 89
imp 1401 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1682 1701
imp 1682 89
imp 1703 191
imp 1704 89
imp 1702 1705
imp 1706 89
imp 1707 191
= 70 112
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 569 89
= 267 0
imp 1715 1400
= 64 584
imp 1717 89
imp 1042 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1715 89
imp 1724 1467
imp 1465 1725
imp 1726 89
imp 1723 1727
imp 1728 89
imp 1729 89
imp 1716 1730
imp 1731 89
imp 1732 89
imp 1452 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1625 1738
imp 1739 1651
imp 1740 89
imp 1741 191
all 1742
imp 1714 1743
spec 1657 17 1675
spec 1744 5 1745
= 737 112
imp 1747 89
all 1748
imp 1749 89
spec 181 17 1675
= 737 17
imp 1752 89
all 1753
imp 1754 89
= 634 112
imp 1756 89
all 1757
imp 1758 89
= 634 5
imp 1760 89
all 1761
imp 1762 89
imp 121 1763
imp 1759 1764
+ 635 1
= 1766 17
imp 1767 89
all 1768
imp 1769 89
= 1766 5
imp 1771 89
all 1772
imp 1773 89
imp 108 1774
imp 1770 1775
all 1776
spec 125 168 1675
spec 1777 5 1778
spec 1765 17 1779
mp 1755 1780 1675
imp 192 121
imp 916 1782
spec 1661 5 1675
spec 1783 17 1784
mp 1712 1785 1675
mp 1219 1786 1675
mp 447 1781 1787
mp 1750 1751 1788
intro 1789
mp 1713 1746 1790
spec 1708 1 1791
mp 1653 1792 1675
mp 191 1675 1793
intro 1794
imp 1209 1456
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1466 1418
imp 1412 1801
imp 1802 89
imp 1800 1803
imp 1804 89
imp 1805 89
imp 1454 1806
imp 1807 89
imp 1808 89
imp 1401 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1682 1814
imp 1815 1705
imp 1816 89
imp 1817 191
spec 1673 5 1675
spec 1818 1 1819
imp 1399 1218
imp 1400 1218
imp 1168 1352
imp 1823 89
imp 1824 89
imp 247 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
= 64 17
imp 1834 89
imp 1833 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1400 89
imp 1841 1418
imp 1412 1842
imp 1843 89
imp 1840 1844
imp 1845 89
imp 1846 89
imp 1822 1847
imp 1848 89
imp 1849 89
imp 1821 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1682 1855
imp 1703 1400
imp 1857 89
imp 1856 1858
imp 1859 89
subst 1860 17 0 1675 1675
mp 1671 1820 1861
mp 191 1675 1862
intro 1863
mp 1219 1795 1864
intro 1865
dne 1866
intro 1867
gen 1868
intro 1869
gen 1870
gen 1871
intro 1872
mp 1650 1675 1675
intro 1874
intro 1875
mp 1670 1675 1876
intro 1877
dne 1878
mp 1649 1879 1675
mp 191 1675 1880
intro 1881
imp 1814 191
spec 1667 5 1675
spec 1883 1 1884
mp 1669 1675 1675
intro 1886
intro 1887
mp 1670 1675 1888
intro 1889
dne 1890
mp 1625 1891 1675
mp 1665 1885 1892
mp 191 1675 1893
intro 1894
mp 1649 1882 1895
intro 1896
dne 1897
intro 1898
gen 1899
gen 1900
mp 1674 1873 1901
intro 1902
imp 1453 1218
imp 1833 1456
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 1803
imp 1910 89
imp 1911 89
imp 1904 1912
imp 1913 89
imp 1914 89
imp 1821 1915
imp 1916 89
imp 1917 1218
imp 1333 1400
imp 1264 1456
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1466 1273
imp 1233 1925
imp 1926 89
imp 1924 1927
imp 1928 89
imp 1929 89
imp 1454 1930
imp 1931 89
imp 1932 89
imp 1919 1933
imp 1934 89
imp 1935 1400
all 1936
spec 1481 17 1675
spec 1937 5 1938
spec 1918 1 1939
mp 1478 1940 1675
mp 1400 1675 1941
intro 1942
gen 1943
mp 1664 1675 1944
intro 1945
dne 1946
intro 1947
gen 1948
gen 1949
mp 1668 1903 1950
intro 1951
+ 148 1
= 1953 17
imp 1954 89
all 1955
imp 1956 89
= 113 148
imp 1958 89
all 1959
imp 1960 89
= 128 146
imp 1962 89
all 1963
imp 1964 89
= 147 5
imp 1966 89
all 1967
imp 1968 89
imp 1969 707
imp 1965 1970
= 1329 17
imp 1972 89
all 1973
imp 1974 89
= 1329 5
imp 1976 89
all 1977
imp 1978 89
imp 108 1979
imp 1975 1980
all 1981
spec 125 17 1675
spec 1982 70 1983
spec 1971 5 1984
* 127 5
= 128 1986
imp 1987 89
all 1988
imp 1989 89
imp 317 1990
spec 347 17 1675
spec 1991 1 1992
= 0 1
imp 1994 89
imp 1995 317
imp 97 1996
spec 210 0 1675
spec 1997 1 1998
spec 97 1 1675
mp 97 1999 2000
refl 0
law 2002
subst 191 0 1 1675 2003
mp 191 1675 2004
intro 2005
mp 1995 2001 2006
mp 317 1993 2007
mp 1961 1985 2008
= 148 1
imp 2010 1969
spec 110 70 1675
spec 2011 5 2012
mp 909 2013 1675
mp 1957 2009 2014
intro 2015
= 17 1
* 17 0
mul0 17
law 2019
= 148 326
refl 70
law 2022
subst 2021 1 0 1675 2023
subst 2010 2018 0 2020 2024
= 1 148
subst 2026 70 5 1675 2023
subst 2017 70 0 2025 2027
mp 1400 1675 2028
intro 2029
mp 192 2016 2030
mp 117 1675 2031
intro 2032
gen 2033
mp 911 1675 2034
intro 2035
dne 2036
intro 2037
intro 2038
gen 2039
gen 2040
mp 1662 1952 2041
intro 2042
mp 1652 1675 1876
intro 2044
dne 2045
mp 1649 2046 1675
mp 191 1675 2047
intro 2048
imp 1701 191
imp 1264 1403
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 1219 1273
imp 1233 2056
imp 2057 89
imp 2055 2058
imp 2059 89
imp 2060 89
imp 1402 2061
imp 2062 89
imp 2063 89
imp 1919 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 191
all 2070
imp 1467 2071
spec 1611 5 1675
spec 2072 17 2073
mp 1713 2074 1675
spec 2050 1 2075
mp 1648 1675 1675
intro 2077
intro 2078
mp 1652 1675 2079
intro 2080
dne 2081
mp 1625 2082 1675
mp 1647 2076 2083
mp 191 1675 2084
intro 2085
mp 1649 2049 2086
intro 2087
dne 2088
intro 2089
gen 2090
intro 2091
gen 2092
gen 2093
mp 1658 2043 2094
intro 2095
imp 1399 1453
imp 1218 1453
imp 251 1100
all 2099
all 2100
imp 2101 953
imp 2102 89
imp 2103 89
imp 247 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
= 1043 112
imp 2113 89
imp 2112 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
= 1413 112
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 1219 2124
imp 1412 2125
imp 2126 89
imp 2119 2127
imp 2128 89
imp 2129 89
imp 2098 2130
imp 2131 89
imp 2132 89
imp 2097 2133
imp 2134 89
imp 1333 1453
imp 1335 1453
imp 251 1250
all 2138
all 2139
imp 2140 953
imp 2141 89
imp 2142 89
imp 247 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 1628
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 1372 1273
imp 1233 2157
imp 2158 89
imp 2156 2159
imp 2160 89
imp 2161 89
imp 2137 2162
imp 2163 89
imp 2164 89
imp 2136 2165
imp 2166 89
imp 2167 1218
imp 1388 2168
+ 591 1
= 2170 51
imp 2171 89
all 2172
imp 2173 89
imp 2174 1494
imp 1715 1494
= 169 1234
imp 2177 89
all 2178
imp 2179 89
v n12
* 5 2181
s 2182
+ 2183 1
= 2184 273
imp 2185 89
all 2186
imp 2187 89
+ 278 2182
= 127 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2188 2194
imp 2195 89
imp 266 2196
imp 2180 2197
all 2198
all 2199
s 762
* 2201 5
s 2202
= 737 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 112
= 17 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
imp 2216 89
imp 2200 2217
imp 2218 89
imp 2219 89
imp 247 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
= 1043 584
imp 2229 89
imp 2228 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
= 232 591
imp 2236 89
all 2237
imp 2238 89
* 591 1
= 2240 112
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 1724 2245
imp 2239 2246
imp 2247 89
imp 2235 2248
imp 2249 89
imp 2250 89
imp 2176 2251
imp 2252 89
imp 2253 89
imp 2175 2254
imp 2255 89
imp 2174 1400
imp 996 2197
all 2258
all 2259
imp 2260 1031
imp 2261 89
imp 2262 89
imp 247 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 1718
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
= 2240 5
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 1724 2281
imp 2239 2282
imp 2283 89
imp 2276 2284
imp 2285 89
imp 2286 89
imp 1716 2287
imp 2288 89
imp 2289 89
imp 2257 2290
imp 2291 89
= 127 5
imp 2292 2293
imp 2256 2294
all 2295
all 2296
+ 762 1
= 2298 51
imp 2299 89
all 2300
imp 2301 89
imp 2302 1335
= 584 0
imp 2304 1335
v n13
* 5 2306
s 2307
+ 2308 1
= 2309 273
imp 2310 89
all 2311
imp 2312 89
+ 278 2307
= 127 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2313 2319
imp 2320 89
imp 266 2321
imp 1277 2322
all 2323
all 2324
imp 2325 1297
imp 2326 89
imp 2327 89
imp 247 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
= 1043 591
imp 2337 89
imp 2336 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
= 232 762
imp 2344 89
all 2345
imp 2346 89
imp 2304 89
* 762 1
= 2349 112
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2348 2354
imp 2347 2355
imp 2356 89
imp 2343 2357
imp 2358 89
imp 2359 89
imp 2305 2360
imp 2361 89
imp 2362 89
imp 2303 2363
imp 2364 89
imp 2302 1400
imp 2304 1400
imp 996 2322
all 2368
all 2369
imp 2370 1031
imp 2371 89
imp 2372 89
imp 247 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
= 64 591
imp 2382 89
imp 2381 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
= 2349 5
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2348 2393
imp 2347 2394
imp 2395 89
imp 2388 2396
imp 2397 89
imp 2398 89
imp 2367 2399
imp 2400 89
imp 2401 89
imp 2366 2402
imp 2403 89
imp 2404 1595
imp 2365 2405
all 2406
all 2407
all 2408
+ 795 1
= 2410 51
imp 2411 89
all 2412
imp 2413 89
imp 2414 1335
v n14
* 5 2416
s 2417
+ 2418 1
= 2419 273
imp 2420 89
all 2421
imp 2422 89
+ 278 2417
= 127 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 266 2431
imp 1277 2432
all 2433
all 2434
imp 2435 1297
imp 2436 89
imp 2437 89
imp 247 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 1528
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
= 232 795
imp 2452 89
all 2453
imp 2454 89
* 795 1
= 2456 112
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 1538 2461
imp 2455 2462
imp 2463 89
imp 2451 2464
imp 2465 89
imp 2466 89
imp 1495 2467
imp 2468 89
imp 2469 89
imp 2415 2470
imp 2471 89
imp 2414 1400
imp 996 2432
all 2474
all 2475
imp 2476 1031
imp 2477 89
imp 2478 89
imp 247 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 1573
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
= 2456 5
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 1538 2497
imp 2455 2498
imp 2499 89
imp 2492 2500
imp 2501 89
imp 2502 89
imp 1557 2503
imp 2504 89
imp 2505 89
imp 2473 2506
imp 2507 89
imp 2508 1595
imp 2472 2509
all 2510
all 2511
all 2512
all 2513
spec 1602 112 1675
spec 2514 17 2515
spec 2409 5 2516
spec 2297 1 2517
spec 1598 0 2518
spec 2169 17 2519
mp 1429 2520 1675
intro 2003
mp 2097 1675 2522
mp 2098 1675 2522
imp 251 1012
all 2525
all 2526
imp 2527 291
imp 2528 89
imp 2529 89
imp 247 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
* 51 17
= 2539 17
imp 2540 89
imp 2538 2541
imp 2542 89
spec 2117 51 1675
spec 302 112 1675
mp 2538 1675 2545
spec 56 17 1675
mp 2540 2546 2547
intro 2548
mp 2543 2544 2549
intro 2550
mp 2119 1675 2551
intro 1675
intro 2553
mp 2126 2552 2554
intro 2555
mp 2129 2524 2556
intro 2557
mp 2132 2523 2558
intro 2559
mp 2135 2521 2560
mp 1400 1675 2561
intro 2562
gen 2563
mp 1606 1675 2564
intro 2565
dne 2566
intro 2567
gen 2568
intro 2569
gen 2570
gen 2571
mp 1612 2096 2572
intro 2573
imp 1492 89
= 25 127
imp 2576 89
all 2577
imp 2578 89
= 8 267
imp 2580 89
all 2581
imp 2582 89
= 127 1
imp 2583 2584
imp 1979 2585
spec 214 112 1675
spec 2586 5 2587
= 59 584
imp 2589 89
all 2590
imp 2591 89
imp 1526 2592
all 2593
imp 2594 1314
imp 1314 2594
imp 2596 89
imp 2595 2597
imp 1571 1572
all 2599
imp 1165 2197
all 2601
all 2602
imp 2603 1352
imp 2604 89
imp 2605 89
imp 247 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 1717
all 2615
= 59 591
imp 2617 89
all 2618
imp 2619 89
imp 2228 2620
all 2621
= 1329 112
imp 2623 89
all 2624
imp 2625 89
imp 2622 2626
imp 2626 2622
imp 2628 89
imp 2627 2629
imp 2630 89
imp 2281 2631
imp 2616 2632
imp 1724 2633
imp 2239 2634
imp 2381 2382
all 2636
= 169 1496
imp 2638 89
all 2639
imp 2640 89
imp 2641 2322
all 2642
all 2643
s 795
* 2645 5
s 2646
= 737 2647
imp 2648 89
all 2649
imp 2650 89
* 1 2647
+ 2652 112
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2651 2658
imp 2659 89
imp 2660 89
imp 2644 2661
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
= 59 762
imp 2673 89
all 2674
imp 2675 89
imp 2672 2676
all 2677
= 1488 17
imp 2679 89
all 2680
imp 2681 89
imp 2678 2682
imp 2682 2678
imp 2684 89
imp 2683 2685
imp 2686 89
imp 2393 2687
imp 2637 2688
imp 2348 2689
imp 2347 2690
all 2691
imp 2487 1265
all 2693
= 169 2181
imp 2695 89
all 2696
imp 2697 89
imp 2698 2432
all 2699
all 2700
s 1234
* 2702 5
s 2703
= 737 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 112
= 17 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
imp 2717 89
imp 2701 2718
imp 2719 89
imp 2720 89
imp 247 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 569
all 2730
= 2170 17
imp 2732 89
all 2733
imp 2734 89
imp 2731 2735
imp 2735 2731
imp 2737 89
imp 2736 2738
imp 2739 89
imp 2497 2740
imp 2694 2741
imp 1219 2742
imp 2455 2743
all 2744
all 2745
= 232 1234
imp 2747 89
all 2748
imp 2749 89
v n15
* 5 2751
s 2752
+ 2753 1
= 2754 273
imp 2755 89
all 2756
imp 2757 89
+ 278 2752
= 127 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 266 2766
imp 996 2767
all 2768
all 2769
imp 2770 1031
imp 2771 89
imp 2772 89
imp 247 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 1265
all 2782
* 1234 1
= 2784 5
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 1277 2767
all 2790
all 2791
imp 2792 1297
imp 2793 89
imp 2794 89
imp 247 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 569
all 2804
imp 2805 1314
imp 1314 2805
imp 2807 89
imp 2806 2808
imp 2809 89
imp 2789 2810
imp 2783 2811
imp 1219 2812
imp 2750 2813
all 2814
all 2815
all 2816
spec 1327 267 1675
spec 2817 112 2818
spec 2746 127 2819
spec 2692 5 2820
spec 2635 1 2821
= 2170 5
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
= 7 591
imp 2828 89
all 2829
imp 2830 89
imp 2827 2831
spec 631 267 1675
spec 2832 51 2833
mp 2575 2834 1675
mp 1537 2822 2835
mp 1538 2836 1675
imp 2174 1218
imp 1715 1218
imp 2614 1718
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 2284
imp 2845 89
imp 2846 89
imp 2839 2847
imp 2848 89
imp 2849 89
imp 2838 2850
imp 2851 89
imp 2852 2616
imp 2404 2637
all 2854
imp 2487 1403
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 1219 2497
imp 2455 2861
imp 2862 89
imp 2860 2863
imp 2864 89
imp 2865 89
imp 1402 2866
imp 2867 89
imp 2868 89
imp 2473 2869
imp 2870 89
imp 2871 2694
all 2872
all 2873
spec 1434 267 1675
spec 2874 127 2875
spec 2855 5 2876
spec 2853 1 2877
mp 1594 2878 1675
mp 2600 2837 2879
imp 2852 2283
imp 2404 2395
all 2882
imp 2871 2862
all 2884
all 2885
spec 1439 267 1675
spec 2886 127 2887
spec 2883 5 2888
spec 2881 1 2889
mp 1594 2890 1675
mp 1537 2891 2835
mp 1538 2892 1675
mp 1583 2880 2893
mp 2595 1675 1675
intro 2895
intro 2896
mp 2598 2894 2897
intro 2898
dne 2899
imp 2228 1718
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 2284
imp 2906 89
imp 2907 89
imp 2176 2908
imp 2909 89
imp 2910 89
imp 2175 2911
imp 2912 89
imp 2913 2622
imp 2381 2676
all 2915
imp 2404 2916
all 2917
imp 2487 569
all 2919
imp 2871 2920
all 2921
all 2922
spec 1446 267 1675
spec 2923 127 2924
spec 2918 112 2925
spec 2914 17 2926
mp 1555 2927 1675
mp 2594 2900 2928
mp 1314 2588 2929
imp 1571 2592
all 2931
imp 2932 2579
imp 2579 2932
imp 2934 89
imp 2933 2935
imp 1526 1527
all 2937
imp 2228 1717
all 2939
imp 2614 2620
all 2941
= 113 267
imp 2943 89
all 2944
imp 2945 89
imp 2942 2946
imp 2946 2942
imp 2948 89
imp 2947 2949
imp 2950 89
imp 2281 2951
imp 2940 2952
imp 1724 2953
imp 2239 2954
imp 2336 2676
all 2956
imp 2957 1314
imp 1314 2957
imp 2959 89
imp 2958 2960
imp 2961 89
imp 2393 2962
imp 2637 2963
imp 2348 2964
imp 2347 2965
all 2966
imp 2180 2432
all 2968
all 2969
imp 2970 2217
imp 2971 89
imp 2972 89
imp 247 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 569
all 2982
imp 2983 1975
imp 1975 2983
imp 2985 89
imp 2984 2986
imp 2987 89
imp 2497 2988
imp 2694 2989
imp 1219 2990
imp 2455 2991
all 2992
all 2993
spec 2817 5 2818
spec 2994 127 2995
spec 2967 112 2996
spec 2955 17 2997
mp 1537 2998 2835
mp 1538 2999 1675
imp 2913 2940
spec 2855 112 2876
spec 3001 17 3002
mp 1555 3003 1675
mp 2938 3000 3004
imp 2913 2283
spec 2883 112 2888
spec 3006 17 3007
mp 1555 3008 1675
mp 1537 3009 2835
mp 1538 3010 1675
mp 1544 3005 3011
mp 2933 1675 1675
intro 3013
intro 3014
mp 2936 3012 3015
intro 3016
dne 3017
imp 2852 2942
spec 2918 5 2925
spec 3019 1 3020
mp 1594 3021 1675
mp 2932 3018 3022
mp 2579 2930 3023
mp 1595 1675 3024
intro 3025
imp 1571 1456
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 1466 1583
imp 1537 3032
imp 3033 89
imp 3031 3034
imp 3035 89
imp 3036 89
imp 1454 3037
imp 3038 89
imp 3039 89
imp 1556 3040
imp 3041 89
imp 2614 1456
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 1466 2281
imp 2239 3048
imp 3049 89
imp 3047 3050
imp 3051 89
imp 3052 89
imp 1904 3053
imp 3054 89
imp 3055 89
imp 2838 3056
imp 3057 89
imp 3058 1218
imp 2381 1456
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 1466 2393
imp 2347 3065
imp 3066 89
imp 3064 3067
imp 3068 89
imp 3069 89
imp 1454 3070
imp 3071 89
imp 3072 89
imp 2366 3073
imp 3074 89
imp 3075 1400
all 3076
spec 1481 267 1675
spec 3077 5 3078
spec 3059 1 3079
imp 191 1218
= 1364 5
imp 3082 89
imp 2614 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
= 2240 17
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 192 3093
imp 2239 3094
imp 3095 89
imp 3088 3096
imp 3097 89
imp 3098 89
imp 3081 3099
imp 3100 89
imp 3101 89
imp 2838 3102
imp 3103 89
subst 3104 127 0 1675 1675
mp 3042 3080 3105
refl 5
law 3107
subst 1619 5 0 3106 3108
imp 1453 1335
= 1043 0
imp 3111 89
imp 1526 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 1466 1544
imp 1537 3118
imp 3119 89
imp 3117 3120
imp 3121 89
imp 3122 89
imp 3110 3123
imp 3124 89
imp 3125 89
imp 1493 3126
imp 3127 89
imp 1453 1494
imp 2228 1456
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 3050
imp 3135 89
imp 3136 89
imp 3129 3137
imp 3138 89
imp 3139 89
imp 2175 3140
imp 3141 89
imp 3142 1494
spec 3077 112 3078
spec 3143 17 3144
imp 191 1494
* 1 127
= 3147 5
imp 3148 89
imp 2228 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
= 2240 127
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 192 3159
imp 2239 3160
imp 3161 89
imp 3154 3162
imp 3163 89
imp 3164 89
imp 3146 3165
imp 3166 89
imp 3167 89
imp 2175 3168
imp 3169 89
subst 3170 127 0 1675 1675
mp 3128 3145 3171
subst 2584 0 5 3109 3172
mp 1595 1675 3173
intro 3174
mp 1538 3026 3175
intro 3176
dne 3177
mp 1595 1675 3178
intro 3179
imp 2852 2838
imp 2404 2366
all 3182
imp 2871 2473
all 3184
all 3185
spec 1486 267 1675
spec 3186 127 3187
spec 3183 5 3188
spec 3181 1 3189
mp 1594 3190 1675
mp 1492 3191 1675
subst 1619 5 0 3192 3108
imp 2913 2175
spec 3183 112 3188
spec 3194 17 3195
mp 1555 3196 1675
mp 1492 3197 1675
subst 2584 0 5 3193 3198
mp 1595 1675 3199
intro 3200
mp 2575 3180 3201
intro 3202
dne 3203
intro 3204
intro 3205
gen 3206
gen 3207
gen 3208
gen 3209
gen 3210
gen 3211
mp 1603 2574 3212
intro 3213
mp 1399 1675 1675
intro 3215
mp 1420 1675 1675
intro 3217
intro 3218
mp 1422 1675 3219
intro 3220
dne 3221
mp 1420 3216 3222
intro 3223
mp 1408 1675 1675
intro 3225
intro 3226
mp 1422 1675 3227
intro 3228
dne 3229
mp 1408 3224 3230
intro 3231
mp 1423 1675 1675
intro 3233
intro 3234
mp 1425 1675 3235
intro 3236
dne 3237
mp 1423 3232 3238
intro 3239
mp 1402 1675 1675
intro 3241
intro 3242
mp 1425 1675 3243
intro 3244
dne 3245
mp 1402 3240 3246
intro 3247
mp 1426 1675 1675
intro 3249
intro 3250
mp 1428 1675 3251
intro 3252
dne 3253
mp 1426 3248 3254
intro 3255
mp 1401 1675 1675
intro 3257
intro 3258
mp 1428 1675 3259
intro 3260
dne 3261
mp 1401 3256 3262
intro 3263
mp 1429 3264 1675
intro 3265
intro 3266
gen 3267
gen 3268
gen 3269
gen 3270
mp 1487 3214 3271
intro 3272
mp 1453 1675 2003
intro 3274
mp 1469 1675 1675
intro 3276
intro 3277
mp 1471 1675 3278
intro 3279
dne 3280
mp 1469 3275 3281
intro 3282
mp 1461 1675 1675
intro 3284
intro 3285
mp 1471 1675 3286
intro 3287
dne 3288
mp 1461 3283 3289
intro 3290
mp 1472 1675 1675
intro 3292
intro 3293
mp 1474 1675 3294
intro 3295
dne 3296
mp 1472 3291 3297
intro 3298
mp 1454 1675 1675
intro 3300
intro 3301
mp 1474 1675 3302
intro 3303
dne 3304
mp 1454 3299 3305
intro 3306
mp 1475 1675 1675
intro 3308
intro 3309
mp 1477 1675 3310
intro 3311
dne 3312
mp 1475 3307 3313
intro 3314
mp 1452 1675 1675
intro 3316
intro 3317
mp 1477 1675 3318
intro 3319
dne 3320
mp 1452 3315 3321
intro 3322
mp 1478 3323 1675
intro 3324
gen 3325
gen 3326
gen 3327
mp 1482 3273 3328
intro 3329
spec 567 5 1675
imp 1363 1365
imp 1555 3332
= 1364 584
imp 3334 89
imp 2228 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 1724 3093
imp 2239 3341
imp 3342 89
imp 3340 3343
imp 3344 89
imp 3345 89
imp 2176 3346
imp 3347 89
imp 3348 89
imp 2175 3349
imp 3350 89
imp 1526 1572
imp 3351 3352
all 3353
imp 2302 1218
imp 2304 1218
imp 1165 2322
all 3357
all 3358
imp 3359 1352
imp 3360 89
imp 3361 89
imp 247 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
= 1364 591
imp 3371 89
imp 3370 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
= 2349 17
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 2348 3382
imp 2347 3383
imp 3384 89
imp 3377 3385
imp 3386 89
imp 3387 89
imp 3356 3388
imp 3389 89
imp 3390 89
imp 3355 3391
imp 3392 89
imp 2271 1717
imp 3393 3394
all 3395
all 3396
imp 2414 1218
imp 1165 2432
all 3399
all 3400
imp 3401 1352
imp 3402 89
imp 3403 89
imp 247 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 1366
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
= 2456 17
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 1372 3422
imp 2455 3423
imp 3424 89
imp 3417 3425
imp 3426 89
imp 3427 89
imp 1336 3428
imp 3429 89
imp 3430 89
imp 3398 3431
imp 3432 89
imp 2381 1265
imp 3433 3434
all 3435
all 3436
all 3437
spec 1394 127 1675
spec 3438 112 3439
spec 3397 17 3440
spec 3354 5 3441
spec 3333 1 3442
mp 1388 3443 1675
mp 1209 3444 1675
mp 1265 3331 3445
intro 3446
intro 3447
gen 3448
intro 3449
gen 3450
gen 3451
gen 3452
gen 3453
mp 1447 3330 3454
intro 3455
mp 1412 1675 1675
mp 1219 3457 1675
intro 3458
mp 1420 3459 3222
intro 3460
mp 1408 3461 3230
intro 3462
mp 1423 3463 3238
intro 3464
mp 1402 3465 3246
intro 3466
mp 1426 3467 3254
intro 3468
mp 1401 3469 3262
intro 3470
mp 1429 3471 1675
intro 3472
intro 3473
intro 3474
gen 3475
gen 3476
gen 3477
gen 3478
mp 1440 3456 3479
intro 3480
intro 3445
gen 3482
intro 3483
gen 3484
gen 3485
gen 3486
gen 3487
mp 1435 3481 3488
intro 3489
* 5 17
= 3491 127
imp 1339 1184
imp 3493 89
imp 3494 89
imp 247 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
= 634 1283
imp 3504 89
all 3505
imp 3506 89
+ 1288 127
= 17 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3507 3513
imp 3514 89
imp 3515 89
imp 1515 3516
imp 3517 89
imp 3518 89
imp 247 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 1526 104
imp 3527 3528
= 634 2203
imp 3530 89
all 3531
imp 3532 89
+ 2208 127
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3533 3539
imp 3540 89
imp 3541 89
imp 2200 3542
imp 3543 89
imp 3544 89
imp 247 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 2228 104
imp 3553 3554
all 3555
imp 2370 1067
imp 3557 89
imp 3558 89
imp 247 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 2381 104
imp 3567 3568
all 3569
all 3570
spec 1083 267 1675
spec 3571 112 3572
spec 3556 1 3573
spec 3529 5 3574
mp 1363 3575 1675
mp 3503 3576 1675
subst 1527 1 5 3577 1675
intro 3578
mp 1365 1675 1675
intro 3580
intro 3581
mp 1367 1675 3582
intro 3583
dne 3584
mp 1365 3579 3585
intro 3586
mp 1363 1675 1675
intro 3588
intro 3589
mp 1367 1675 3590
intro 3591
dne 3592
mp 1363 3587 3593
intro 3594
mp 1368 3595 1675
mp 3492 1675 3596
intro 3597
gen 3598
mp 1370 1675 3599
intro 3600
dne 3601
intro 3602
mp 1379 1675 1675
intro 3604
intro 3605
mp 1381 1675 3606
intro 3607
dne 3608
mp 1379 3603 3609
intro 3610
mp 1371 1675 1675
intro 3612
intro 3613
mp 1381 1675 3614
intro 3615
dne 3616
mp 1371 3611 3617
intro 3618
mp 1382 1675 1675
intro 3620
intro 3621
mp 1384 1675 3622
intro 3623
dne 3624
mp 1382 3619 3625
intro 3626
mp 1336 1675 1675
intro 3628
intro 3629
mp 1384 1675 3630
intro 3631
dne 3632
mp 1336 3627 3633
intro 3634
mp 1385 1675 1675
intro 3636
intro 3637
mp 1387 1675 3638
intro 3639
dne 3640
mp 1385 3635 3641
intro 3642
mp 1334 1675 1675
intro 3644
intro 3645
mp 1387 1675 3646
intro 3647
dne 3648
mp 1334 3643 3649
intro 3650
mp 1388 3651 1675
intro 3652
intro 3653
gen 3654
gen 3655
gen 3656
gen 3657
gen 3658
mp 1395 3490 3659
intro 3660
imp 1264 89
all 3662
imp 755 1512
all 3664
all 3665
imp 3666 849
imp 3667 89
imp 3668 89
imp 247 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
spec 907 127 1675
spec 3680 5 3681
imp 2180 1512
all 3683
all 3684
imp 3685 2217
imp 3686 89
imp 3687 89
imp 247 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 755 2197
all 3699
all 3700
imp 3701 849
imp 3702 89
imp 3703 89
imp 247 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
spec 907 267 1675
spec 3715 127 3716
* 17 591
* 3718 1
= 3719 267
imp 3720 89
all 3721
imp 3722 89
* 17 112
= 3719 3724
imp 3725 89
all 3726
imp 3727 89
* 112 762
* 3729 1
= 3730 148
imp 3731 89
all 3732
imp 3733 89
imp 3734 2392
imp 1219 3735
* 146 1
= 3737 1986
imp 3738 89
all 3739
imp 3740 89
imp 3741 912
imp 1372 3742
all 3743
spec 1228 5 1675
spec 3744 584 3745
spec 3736 17 3746
= 267 1
subst 1619 5 0 1675 3108
spec 49 17 1675
subst 3111 0 5 3749 3750
= 1 3724
refl 3491
law 3753
subst 3752 3491 127 1675 3754
subst 3748 3491 0 3751 3755
mp 1494 1675 3756
intro 3757
mp 1841 3747 3758
= 3730 5
imp 3760 89
all 3761
imp 3762 89
subst 3763 127 3491 3755 1675
mp 3728 3759 3764
mp 2244 1675 3765
intro 3766
= 3719 5
imp 3768 89
all 3769
imp 3770 89
= 3730 17
imp 3772 89
all 3773
imp 3774 89
imp 912 3763
imp 3775 3776
* 127 795
* 3778 1
= 3779 17
imp 3780 89
all 3781
imp 3782 89
= 3779 5
imp 3784 89
all 3785
imp 3786 89
imp 912 3787
imp 3783 3788
all 3789
spec 920 922 1675
spec 3790 1 3791
spec 3777 127 3792
= 169 2201
imp 3794 89
all 3795
imp 3796 89
imp 3797 1512
all 3798
all 3799
s 3778
+ 3801 1
s 861
* 3803 5
s 3804
= 3802 3805
imp 3806 89
all 3807
imp 3808 89
* 1 3805
+ 3810 3778
= 17 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3809 3816
imp 3817 89
imp 3818 89
imp 3800 3819
imp 3820 89
imp 3821 89
imp 247 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
= 634 584
imp 3831 89
all 3832
imp 3833 89
= 1766 591
imp 3835 89
all 3836
imp 3837 89
= 169 2645
imp 3839 89
all 3840
imp 3841 89
imp 3842 2197
all 3843
all 3844
* 267 1234
s 3846
+ 3847 1
s 1281
* 3849 5
s 3850
= 3848 3851
imp 3852 89
all 3853
imp 3854 89
* 1 3851
+ 3856 3846
= 17 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3855 3862
imp 3863 89
imp 3864 89
imp 3845 3865
imp 3866 89
imp 3867 89
imp 247 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 2641 2197
all 3877
all 3878
imp 3879 2661
imp 3880 89
imp 3881 89
imp 247 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 3763
imp 3876 3891
imp 3838 3892
+ 861 1
= 3894 762
imp 3895 89
all 3896
imp 3897 89
= 169 2702
imp 3899 89
all 3900
imp 3901 89
imp 3902 2322
all 3903
all 3904
s 2201
* 3906 5
s 3907
= 634 3908
imp 3909 89
all 3910
imp 3911 89
* 1 3908
+ 3913 127
= 17 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3912 3919
imp 3920 89
imp 3921 89
imp 3905 3922
imp 3923 89
imp 3924 89
imp 247 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 2698 2322
all 3934
all 3935
imp 3936 2718
imp 3937 89
imp 3938 89
imp 247 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 912
imp 3933 3948
imp 3898 3949
all 3950
+ 1281 1
= 3952 112
imp 3953 89
all 3954
imp 3955 89
s 1496
= 169 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 2432
all 3962
all 3963
s 2645
* 3965 5
s 3966
= 634 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 127
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 89
imp 3964 3981
imp 3982 89
imp 3983 89
imp 247 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 2487 912
imp 3992 3993
imp 3956 3994
all 3995
all 3996
imp 1165 2767
all 3998
all 3999
imp 4000 1184
imp 4001 89
imp 4002 89
imp 247 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 2781 912
imp 4011 4012
imp 132 4013
all 4014
all 4015
all 4016
spec 1216 584 1675
spec 4017 371 4018
spec 3997 267 4019
spec 3951 922 4020
spec 3893 1 4021
= 1488 127
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
spec 2832 112 2833
mp 4027 4028 1675
mp 3834 4022 4029
imp 1165 1512
all 4031
all 4032
imp 4033 1184
imp 4034 89
imp 4035 89
imp 247 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 1277 2197
all 4045
all 4046
imp 4047 1297
imp 4048 89
imp 4049 89
imp 247 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
* 112 1234
s 4059
+ 4060 1
= 4061 3851
imp 4062 89
all 4063
imp 4064 89
+ 3856 4059
= 17 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4065 4071
imp 4072 89
imp 4073 89
imp 3845 4074
imp 4075 89
imp 4076 89
imp 247 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4058 4085
imp 755 2322
all 4087
all 4088
imp 4089 849
imp 4090 89
imp 4091 89
imp 247 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 865 2322
all 4101
all 4102
* 112 1496
s 4104
+ 4105 1
= 4106 874
imp 4107 89
all 4108
imp 4109 89
+ 879 4104
= 17 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4110 4116
imp 4117 89
imp 4118 89
imp 4103 4119
imp 4120 89
imp 4121 89
imp 247 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4100 4130
all 4131
spec 902 584 1675
spec 4132 112 4133
spec 4086 5 4134
mp 4044 4135 1675
mp 3830 4030 4136
mp 3696 4137 1675
mp 3771 3793 4138
imp 3890 2592
spec 4140 1 1675
mp 3696 4141 1675
mp 440 4139 4142
mp 3723 3767 4143
intro 4144
imp 4058 1527
spec 4146 5 1675
mp 4044 4147 1675
mp 3492 4145 4148
mp 89 1675 4149
intro 4150
gen 4151
mp 3698 3717 4152
intro 4153
dne 4154
mp 89 1675 4155
intro 4156
gen 4157
mp 3663 3682 4158
intro 4159
dne 4160
intro 4161
dne 4162
intro 4163
mp 1315 1675 4164
imp 4033 1352
imp 4166 89
imp 4167 89
imp 247 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
spec 3715 17 3716
= 70 267
imp 4180 89
all 4181
imp 4182 89
= 1413 17
imp 4184 89
all 4185
imp 4186 89
imp 912 1417
imp 4187 4188
all 4189
spec 920 5 1675
spec 4190 1 4191
spec 918 127 4192
imp 3685 3542
imp 4194 89
imp 4195 89
imp 247 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
= 2170 267
imp 4205 89
all 4206
imp 4207 89
= 1766 2647
imp 4209 89
all 4210
imp 4211 89
+ 2652 267
= 17 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
imp 4220 89
imp 3879 4221
imp 4222 89
imp 4223 89
imp 247 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4058 916
imp 4232 4233
imp 4208 4234
= 2298 584
imp 4236 89
all 4237
imp 4238 89
= 634 2704
imp 4240 89
all 4241
imp 4242 89
+ 2709 127
= 17 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
imp 4251 89
imp 3936 4252
imp 4253 89
imp 4254 89
imp 247 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 2180 2322
all 4264
all 4265
imp 4266 2217
imp 4267 89
imp 4268 89
imp 247 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 912
imp 4263 4278
imp 4239 4279
all 4280
= 2410 112
imp 4282 89
all 4283
imp 4284 89
= 169 2306
imp 4286 89
all 4287
imp 4288 89
imp 4289 2432
all 4290
all 4291
* 3957 5
s 4293
= 634 4294
imp 4295 89
all 4296
imp 4297 89
* 1 4294
+ 4299 127
= 17 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 4298 4305
imp 4306 89
imp 4307 89
imp 4292 4308
imp 4309 89
imp 4310 89
imp 247 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 3993
imp 4285 4320
all 4321
all 4322
spec 4017 267 4018
spec 4323 112 4324
spec 4281 5 4325
spec 4235 1 4326
mp 4026 4327 1675
mp 4204 4328 1675
mp 4176 4329 1675
mp 912 4193 4330
spec 438 17 1675
spec 4146 1 1675
mp 4176 4333 1675
mp 1365 4332 4334
intro 4335
mp 440 4331 4336
mp 4183 1675 4337
intro 4338
gen 4339
mp 4178 4179 4340
intro 4341
dne 4342
intro 4343
gen 4344
intro 4345
mp 1316 4165 4346
intro 4347
intro 4348
intro 4349
intro 4350
intro 4351
gen 4352
gen 4353
gen 4354
gen 4355
gen 4356
mp 1328 3661 4357
intro 4358
spec 328 1 1675
= 127 193
imp 4361 89
all 4362
spec 198 112 1675
mp 1372 4364 1675
= 148 17
* 148 193
= 4367 220
* 146 193
* 112 193
= 4369 4370
= 146 112
imp 4371 4372
* 1123 193
= 4374 221
= 1123 5
imp 4375 4376
all 4377
spec 229 148 1675
spec 4378 17 4379
spec 4373 1 4380
= 3737 326
* 146 267
= 4383 1
* 127 112
* 4385 5
* 17 127
* 267 127
* 4388 17
= 4389 1
* 1 267
= 1268 4391
spec 66 127 1675
spec 4392 17 4393
subst 4390 146 4387 4394 1675
* 112 127
* 5 4396
= 1 4389
* 4396 5
* 127 267
* 4400 17
= 4401 1
* 5 127
* 112 4403
* 17 267
* 127 4405
= 4406 1
* 5 112
* 4408 127
* 4387 1
* 17 1413
= 4410 4411
* 148 1
* 112 59
= 4413 4414
all 4415
spec 86 5 1675
spec 4416 112 4417
spec 4412 127 4418
* 148 127
= 4383 4391
= 1413 3147
spec 66 112 1675
spec 4422 5 4423
refl 4420
law 4425
subst 4421 148 4408 4424 4426
= 1 4383
* 127 70
= 3737 4429
* 267 5
* 4431 1
* 267 59
= 4432 4433
all 4434
spec 86 112 1675
spec 4435 5 4436
spec 4430 127 4437
subst 4428 4420 4404 4438 4426
subst 4407 4420 4409 4427 4439
subst 4407 4409 4397 4419 4440
* 112 1986
* 267 17
* 127 4443
= 4444 1413
spec 4392 5 4393
refl 4442
law 4447
subst 4445 1986 4403 4446 4448
* 4400 1
* 127 1268
= 4450 4451
spec 4435 127 4436
spec 4452 5 4453
subst 4402 4442 4404 4449 4454
subst 4402 4404 4397 4441 4455
= 4389 1364
spec 4392 112 4393
refl 4386
law 4459
subst 4457 4385 4396 4458 4460
subst 4390 4399 4397 4456 4461
subst 4398 4386 4397 4462 4460
subst 4384 4409 4397 4419 4427
subst 4384 4397 4386 4463 4464
subst 4384 4386 4387 4395 4465
subst 4382 127 193 1675 4466
mp 4368 4381 4467
mp 4366 1675 4468
intro 4469
gen 4470
mp 4363 4365 4471
intro 4472
dne 4473
mp 909 4360 4474
intro 4475
mp 330 1675 4476
intro 4477
gen 4478
mp 1223 1675 4479
intro 4480
dne 4481
intro 4482
intro 4483
gen 4484
gen 4485
gen 4486
mp 1229 4359 4487
intro 4488
spec 3715 1 3716
= 1766 1283
imp 4491 89
all 4492
imp 4493 89
+ 1288 267
= 17 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
imp 4502 89
imp 1515 4503
imp 4504 89
imp 4505 89
imp 247 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
* 584 112
s 4515
+ 4516 1
= 4517 1283
imp 4518 89
all 4519
imp 4520 89
+ 1288 4515
= 17 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4521 4527
imp 4528 89
imp 4529 89
imp 1515 4530
imp 4531 89
imp 4532 89
imp 247 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
* 591 127
s 4542
+ 4543 1
= 4544 2203
imp 4545 89
all 4546
imp 4547 89
+ 2208 4542
= 17 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4548 4554
imp 4555 89
imp 4556 89
imp 2200 4557
imp 4558 89
imp 4559 89
imp 247 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
= 1986 1
imp 2228 4569
imp 4568 4570
= 634 2647
imp 4572 89
all 4573
imp 4574 89
+ 2652 127
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4575 4581
imp 4582 89
imp 4583 89
imp 2644 4584
imp 4585 89
imp 4586 89
imp 247 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 2672 104
imp 4595 4596
all 4597
imp 2476 1067
imp 4599 89
imp 4600 89
imp 247 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 2487 104
imp 4609 4610
all 4611
all 4612
spec 1083 584 1675
spec 4613 127 4614
spec 4598 326 4615
spec 4571 17 4616
imp 583 2197
all 4618
all 4619
* 371 5
s 4621
= 4544 4622
imp 4623 89
all 4624
imp 4625 89
* 1 4622
+ 4627 4542
= 17 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4626 4633
imp 4634 89
imp 4635 89
imp 4620 4636
imp 4637 89
imp 4638 89
imp 247 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
+ 1496 591
= 169 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 2197
all 4653
all 4654
* 591 112
s 4656
+ 4657 1
+ 795 267
s 4659
* 4660 5
s 4661
= 4658 4662
imp 4663 89
all 4664
imp 4665 89
* 1 4662
+ 4667 4656
= 17 4668
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 4666 4673
imp 4674 89
imp 4675 89
imp 4655 4676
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
imp 2271 4687
+ 2181 584
= 169 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 2322
all 4694
all 4695
* 762 112
s 4697
+ 4698 1
+ 1234 127
s 4700
* 4701 5
s 4702
= 4699 4703
imp 4704 89
all 4705
imp 4706 89
* 1 4703
+ 4708 4697
= 17 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4707 4714
imp 4715 89
imp 4716 89
imp 4696 4717
imp 4718 89
imp 4719 89
imp 247 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4100 4728
all 4729
= 3894 2203
imp 4731 89
all 4732
imp 4733 89
+ 2208 584
= 17 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4734 4740
imp 4741 89
imp 4742 89
imp 3685 4743
imp 4744 89
imp 4745 89
imp 247 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 755 2432
all 4755
all 4756
imp 4757 849
imp 4758 89
imp 4759 89
imp 247 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
+ 2306 584
= 169 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 2432
all 4774
all 4775
+ 1496 127
s 4777
* 4778 5
s 4779
= 1125 4780
imp 4781 89
all 4782
imp 4783 89
* 1 4780
+ 4785 1123
= 17 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4784 4791
imp 4792 89
imp 4793 89
imp 4776 4794
imp 4795 89
imp 4796 89
imp 247 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4768 4805
all 4806
all 4807
imp 3890 4808
imp 755 2767
all 4810
all 4811
imp 4812 849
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
imp 1119 2767
all 4824
all 4825
imp 4826 1143
imp 4827 89
imp 4828 89
imp 247 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4823 4837
all 4838
all 4839
imp 4100 4840
all 4841
spec 1160 584 1675
spec 4842 267 4843
spec 4809 112 4844
mp 4754 4845 1675
spec 4730 5 4846
spec 4688 1 4847
mp 3677 4848 1675
subst 4647 547 127 1675 4849
mp 4541 4617 4850
mp 4514 4851 1675
= 326 326
= 1413 1986
imp 4854 89
spec 4855 1 1675
refl 326
law 4857
mp 4853 4856 4858
intro 4859
subst 1272 326 17 4852 4860
mp 2123 1675 4861
intro 4862
gen 4863
mp 3679 4490 4864
intro 4865
dne 4866
mp 330 1675 4867
intro 4868
gen 4869
mp 131 1675 4870
intro 4871
dne 4872
intro 4873
intro 4874
intro 4875
gen 4876
gen 4877
gen 4878
gen 4879
gen 4880
mp 1217 4489 4881
intro 4882
imp 865 1100
all 4884
all 4885
imp 4886 981
imp 4887 89
imp 4888 89
imp 247 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
+ 762 861
= 169 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 1100
all 4903
all 4904
+ 584 633
s 4906
* 4907 5
s 4908
= 1125 4909
imp 4910 89
all 4911
imp 4912 89
* 1 4909
+ 4914 1123
= 17 4915
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 4913 4920
imp 4921 89
imp 4922 89
imp 4905 4923
imp 4924 89
imp 4925 89
imp 247 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4897 4934
all 4935
imp 1156 4936
all 4937
imp 2527 953
imp 4939 89
imp 4940 89
imp 247 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
+ 591 0
= 169 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 1012
all 4955
all 4956
s 4385
+ 4958 1
+ 267 0
s 4960
* 4961 5
s 4962
= 4959 4963
imp 4964 89
all 4965
imp 4966 89
* 1 4963
+ 4968 4385
= 17 4969
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 4967 4974
imp 4975 89
imp 4976 89
imp 4957 4977
imp 4978 89
imp 4979 89
imp 247 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4949 4988
all 4989
ind 1156
+ 762 0
= 169 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 1100
all 4997
all 4998
+ 584 0
s 5000
* 5001 5
s 5002
= 737 5003
imp 5004 89
all 5005
imp 5006 89
* 1 5003
+ 5008 112
= 17 5009
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 5007 5014
imp 5015 89
imp 5016 89
imp 4999 5017
imp 5018 89
imp 5019 89
imp 247 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
= 1 69
= 70 17
= 1 5
imp 2112 965
spec 967 112 1675
spec 5032 1 5033
mp 4949 5034 1675
refl 1
law 5036
subst 5031 1 51 5035 5037
spec 53 5 1675
subst 5030 51 1 5038 5039
refl 59
law 5041
subst 5029 59 5 5040 5042
imp 583 1100
all 5044
all 5045
= 1766 4622
imp 5047 89
all 5048
imp 5049 89
+ 4627 267
= 17 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5050 5056
imp 5057 89
imp 5058 89
imp 5046 5059
imp 5060 89
imp 5061 89
imp 247 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
+ 17 0
+ 112 0
= 1 5072
add0 17
law 5074
refl 5071
law 5076
subst 5073 5071 17 5075 5077
subst 5070 17 5071 5078 1675
subst 5028 5 59 5043 5079
intro 5080
gen 5081
mp 4990 4991 5082
= 5 4391
imp 5084 89
imp 1264 5085
imp 5086 89
imp 5087 89
all 5088
= 169 1281
imp 5090 89
all 5091
imp 5092 89
imp 5093 1250
all 5094
all 5095
s 635
* 5097 5
s 5098
= 737 5099
imp 5100 89
all 5101
imp 5102 89
* 1 5099
+ 5104 112
= 17 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5103 5110
imp 5111 89
imp 5112 89
imp 5096 5113
imp 5114 89
imp 5115 89
imp 247 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
* 1 584
= 5 5125
imp 5126 89
imp 4176 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5124 5132
imp 865 1512
all 5134
all 5135
imp 5136 981
imp 5137 89
imp 5138 89
imp 247 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
* 1 591
= 5 5148
imp 5149 89
imp 2271 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5147 5155
all 5156
spec 1053 127 1675
spec 5157 5 5158
spec 5133 1 5159
mp 4897 5160 1675
+ 795 1281
= 169 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 1250
all 5167
all 5168
* 584 127
s 5170
+ 5171 1
+ 591 635
s 5173
* 5174 5
s 5175
= 5172 5176
imp 5177 89
all 5178
imp 5179 89
* 1 5176
+ 5181 5170
= 17 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5180 5187
imp 5188 89
imp 5189 89
imp 5169 5190
imp 5191 89
imp 5192 89
imp 247 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
+ 1234 2201
= 169 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 1512
all 5207
all 5208
s 4898
* 5210 5
s 5211
= 737 5212
imp 5213 89
all 5214
imp 5215 89
* 1 5212
+ 5217 112
= 17 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 5216 5223
imp 5224 89
imp 5225 89
imp 5209 5226
imp 5227 89
imp 5228 89
imp 247 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
* 326 267
* 1986 584
= 5239 1
* 112 4391
* 127 922
= 5242 1413
subst 1619 5 4391 1675 3108
refl 5241
law 5245
subst 5243 4391 5 5244 5246
* 1 869
= 1 5242
= 5242 1
* 1043 267
* 4403 1
* 5 1413
= 5252 5253
spec 86 1 1675
spec 85 112 5255
spec 5254 267 5256
= 5239 5125
spec 4422 1 4423
refl 5238
law 5260
subst 5258 326 1043 5259 5261
= 1 5239
* 1986 1
* 127 59
= 5264 5265
spec 4435 1 4436
spec 5266 267 5267
subst 5263 5238 5241 5268 5261
subst 5250 5238 5251 5262 5269
subst 5250 5251 5248 5257 5270
subst 5249 5241 5248 5271 5246
subst 5240 5251 5248 5257 5262
subst 5240 5248 5241 5272 5273
subst 5240 5241 148 5247 5274
imp 583 1512
all 5276
all 5277
* 4542 795
s 5279
+ 5280 1
= 5281 4622
imp 5282 89
all 5283
imp 5284 89
+ 4627 5279
= 17 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5285 5291
imp 5292 89
imp 5293 89
imp 5278 5294
imp 5295 89
imp 5296 89
imp 247 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
s 133
+ 127 168
+ 267 112
s 5308
= 5309 1
+ 17 127
+ 51 5311
+ 267 371
= 1 5313
= 5313 1
+ 51 17
+ 127 5316
+ 51 112
+ 267 5318
= 5319 1
+ 51 133
+ 51 5308
= 5322 304
+ 1 267
= 1329 5324
spec 15 127 1675
spec 5325 17 5326
refl 5321
law 5328
subst 5323 133 5311 5327 5329
+ 267 304
+ 51 1329
= 5331 5332
+ 584 8
+ 5 1488
= 5334 5335
all 5336
spec 34 127 1675
spec 5337 51 5338
spec 5333 17 5339
subst 5320 5321 5312 5330 5340
= 5313 1329
= 371 1
+ 17 51
+ 1 112
= 113 5345
spec 15 17 1675
spec 5346 51 5347
+ 112 51
= 1 5349
= 5349 1
s 5071
s 5072
= 5353 193
refl 5352
law 5355
subst 5354 5071 17 5075 5356
addS 17 0
law 5358
subst 5351 5352 168 5357 5359
refl 5344
law 5361
subst 5350 5344 168 5360 5362
subst 5343 5344 5316 5348 5363
refl 5307
law 5365
subst 5342 168 5316 5364 5366
subst 5315 5317 5312 5341 5367
subst 5314 5307 5312 5368 5366
+ 5311 51
+ 112 267
+ 5371 51
= 5372 1
+ 51 127
+ 17 5374
+ 112 304
+ 51 113
= 5376 5377
+ 127 8
+ 5 128
= 5379 5380
all 5381
spec 34 17 1675
spec 5382 51 5383
spec 5378 127 5384
+ 127 51
+ 17 5386
+ 267 51
+ 112 5388
= 5389 113
spec 5325 51 5326
refl 5387
law 5392
subst 5390 5386 5374 5391 5393
+ 5371 1
+ 112 1329
= 5395 5396
+ 127 5
+ 5398 1
= 5399 5379
all 5400
spec 23 17 1675
spec 5401 127 5402
spec 5397 51 5403
subst 5373 5387 5375 5394 5404
subst 5373 5375 5312 5385 5405
s 5311
= 1 5372
+ 5311 0
s 5409
+ 5371 0
s 5411
= 5412 193
add0 5311
law 5414
refl 5410
law 5416
subst 5413 5409 5311 5415 5417
addS 5311 0
law 5419
subst 5373 5410 5407 5418 5420
refl 5370
law 5422
subst 5408 5370 5407 5421 5423
= 5309 193
refl 5306
law 5426
subst 5425 133 5311 5327 5427
subst 5310 5407 5370 5424 5428
subst 5310 5370 5312 5406 5429
subst 5310 5312 5307 5369 5430
+ 795 591
= 169 5432
imp 5433 89
all 5434
imp 5435 89
imp 5436 1250
all 5437
all 5438
+ 591 267
s 5440
* 5441 5
s 5442
= 4517 5443
imp 5444 89
all 5445
imp 5446 89
* 1 5443
+ 5448 4515
= 17 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 5447 5454
imp 5455 89
imp 5456 89
imp 5439 5457
imp 5458 89
imp 5459 89
imp 247 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
+ 1234 762
= 169 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 1512
all 5474
all 5475
s 1115
* 5477 5
s 5478
= 737 5479
imp 5480 89
all 5481
imp 5482 89
* 1 5479
+ 5484 112
= 17 5485
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 5483 5490
imp 5491 89
imp 5492 89
imp 5476 5493
imp 5494 89
imp 5495 89
imp 247 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
s 5469
= 169 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 1512
all 5510
all 5511
* 112 795
s 5513
+ 5514 1
s 5477
* 5516 5
s 5517
= 5515 5518
imp 5519 89
all 5520
imp 5521 89
* 1 5518
+ 5523 5513
= 17 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5522 5529
imp 5530 89
imp 5531 89
imp 5512 5532
imp 5533 89
imp 5534 89
imp 247 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5504 5543
imp 865 2197
all 5545
all 5546
= 4061 874
imp 5548 89
all 5549
imp 5550 89
+ 879 4059
= 17 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5551 5557
imp 5558 89
imp 5559 89
imp 5547 5560
imp 5561 89
imp 5562 89
imp 247 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 3712 5571
all 5572
spec 902 267 1675
spec 5573 133 5574
spec 5544 326 5575
= 4658 5479
imp 5577 89
all 5578
imp 5579 89
+ 5484 4656
= 17 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5580 5586
imp 5587 89
imp 5588 89
imp 5476 5589
imp 5590 89
imp 5591 89
imp 247 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 4176 5600
spec 5601 1 1675
mp 1264 5602 1675
mp 5468 5576 5603
subst 5305 5306 5307 5431 5604
subst 5237 5238 148 5275 5605
intro 5606
mp 5084 1675 1675
intro 5608
intro 5609
mp 5086 1675 5610
intro 5611
dne 5612
mp 5084 5607 5613
intro 5614
mp 1264 1675 1675
intro 5616
intro 5617
mp 5086 1675 5618
intro 5619
dne 5620
mp 1264 5615 5621
intro 5622
mp 5087 5623 1675
mp 5201 1675 5624
intro 5625
gen 5626
mp 5089 5161 5627
intro 5628
dne 5629
intro 5630
gen 5631
intro 5632
gen 5633
mp 4938 5083 5634
intro 5635
gen 5636
gen 5637
gen 5638
mp 1161 4883 5639
intro 5640
imp 5093 1012
all 5642
all 5643
= 634 5099
imp 5645 89
all 5646
imp 5647 89
+ 5104 127
= 17 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5648 5654
imp 5655 89
imp 5656 89
imp 5644 5657
imp 5658 89
imp 5659 89
imp 247 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5644 5113
imp 5669 89
imp 5670 89
imp 247 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 104
imp 5668 5680
all 5681
all 5682
imp 1082 5683
all 5684
imp 251 845
all 5686
all 5687
= 634 234
imp 5689 89
all 5690
imp 5691 89
+ 239 127
= 17 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 5692 5698
imp 5699 89
imp 5700 89
imp 5688 5701
imp 5702 89
imp 5703 89
imp 247 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5688 953
imp 5713 89
imp 5714 89
imp 247 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 104
imp 5712 5724
all 5725
all 5726
ind 1082
imp 4949 965
spec 967 17 1675
spec 5729 1 5730
mp 5723 5731 1675
subst 5031 1 51 5732 5037
spec 5729 5 5730
mp 5712 5734 1675
subst 2017 51 1 5733 5735
intro 5736
intro 5737
gen 5738
gen 5739
mp 5727 5728 5740
= 17 3147
imp 5742 89
imp 1833 5743
imp 5744 89
imp 5745 89
all 5746
imp 3797 1100
all 5748
all 5749
= 737 3805
imp 5751 89
all 5752
imp 5753 89
+ 3810 112
= 17 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
imp 5762 89
imp 5750 5763
imp 5764 89
imp 5765 89
imp 247 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 1308 5085
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5774 5779
imp 865 1250
all 5781
all 5782
imp 5783 981
imp 5784 89
imp 5785 89
imp 247 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 1571 5127
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5794 5799
all 5800
spec 1053 112 1675
spec 5801 17 5802
spec 5780 5 5803
mp 5668 5804 1675
= 17 4391
imp 5806 89
imp 1308 5807
imp 5808 89
imp 5809 89
all 5810
= 634 3805
imp 5812 89
all 5813
imp 5814 89
+ 3810 127
= 17 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5815 5821
imp 5822 89
imp 5823 89
imp 5750 5824
imp 5825 89
imp 5826 89
imp 247 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 3842 1250
all 5836
all 5837
= 737 3851
imp 5839 89
all 5840
imp 5841 89
+ 3856 112
= 17 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5842 5848
imp 5849 89
imp 5850 89
imp 5838 5851
imp 5852 89
imp 5853 89
imp 247 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 3696 5127
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5862 5867
spec 5157 112 5158
spec 5868 5 5869
mp 5835 5870 1675
= 112 17
* 17 584
= 5873 1
mp 5806 1675 1675
intro 5875
intro 5876
mp 5808 1675 5877
intro 5878
dne 5879
refl 17
law 5881
subst 1676 17 4391 5880 5882
= 5873 5125
imp 1280 3516
imp 5885 89
imp 5886 89
imp 247 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
= 1766 2203
imp 5896 89
all 5897
imp 5898 89
+ 2208 267
= 17 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5907 89
imp 3685 5908
imp 5909 89
imp 5910 89
imp 247 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 3696 2017
imp 5919 5920
imp 3879 4584
imp 5922 89
imp 5923 89
imp 247 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 3890 104
imp 5932 5933
all 5934
spec 5935 5 1675
spec 5921 1 5936
= 112 268
imp 5938 89
imp 5895 5939
mp 5895 1675 1675
intro 5941
intro 5942
mp 5940 1675 5943
intro 5944
dne 5945
mp 5895 5937 5946
mp 1308 1675 1675
intro 5948
intro 5949
mp 5808 1675 5950
intro 5951
dne 5952
mp 1308 5947 5953
refl 268
law 5955
subst 5884 5 1 5954 5956
subst 5874 4391 17 5883 5957
mp 5938 1675 1675
intro 5959
intro 5960
mp 5940 1675 5961
intro 5962
dne 5963
subst 2584 268 17 5958 5964
mp 5872 1675 5965
intro 5966
gen 5967
mp 5811 5871 5968
intro 5969
dne 5970
mp 37 1675 5971
intro 5972
gen 5973
mp 5747 5805 5974
intro 5975
dne 5976
intro 5977
intro 5978
gen 5979
gen 5980
intro 5981
gen 5982
mp 5685 5741 5983
gen 5984
mp 1084 5641 5985
intro 5986
imp 5747 89
= 112 4391
imp 5989 89
imp 1308 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
* 635 17
s 5996
= 7 5997
imp 5998 89
all 5999
imp 6000 89
* 1 5997
+ 6002 5
= 112 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6001 6008
imp 6009 89
imp 6010 89
all 6011
= 267 259
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 257 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
all 6022
spec 408 5 1675
spec 6023 1 6024
spec 406 112 6025
= 127 5125
imp 6027 89
imp 3696 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
spec 6031 1 1675
= 127 240
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
imp 238 6039
imp 6040 89
= 584 259
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 257 6046
imp 6047 89
= 584 1092
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 1091 6053
imp 6054 89
imp 6048 6055
imp 1165 6056
all 6057
all 6058
= 169 1170
imp 6060 89
all 6061
imp 6062 89
+ 1175 17
= 127 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6063 6069
imp 6070 89
imp 6071 89
imp 6059 6072
imp 6073 89
imp 6074 89
imp 6041 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
spec 1306 17 1675
s 2539
= 232 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 51
= 112 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
* 271 127
s 6096
= 999 6097
imp 6098 89
all 6099
imp 6100 89
* 1 6097
+ 6102 997
= 267 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6101 6108
imp 6109 89
imp 819 6110
imp 996 6111
all 6112
all 6113
imp 6114 6011
imp 6115 89
imp 6116 89
imp 6095 6117
imp 6118 89
spec 6078 5 1675
mp 6095 1675 1675
= 737 2201
imp 6122 89
all 6123
imp 6124 89
= 7 456
imp 6126 89
all 6127
imp 6128 89
* 1 456
+ 6130 5
= 584 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6129 6136
imp 6137 89
s 371
* 6139 267
s 6140
= 1087 6141
imp 6142 89
all 6143
imp 6144 89
* 1 6141
+ 6146 1085
= 584 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6145 6152
imp 6153 89
imp 6138 6154
imp 6125 6155
* 271 584
s 6157
= 1237 6158
imp 6159 89
all 6160
imp 6161 89
* 1 6158
+ 6163 1235
= 591 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6162 6169
imp 6170 89
imp 600 6171
imp 3842 6172
all 6173
spec 6174 5 1675
spec 6156 1 6175
= 2170 1281
imp 6177 89
all 6178
imp 6179 89
= 737 762
imp 6181 89
all 6182
imp 6183 89
= 2298 5
imp 6185 89
all 6186
imp 6187 89
= 737 5
imp 6189 89
all 6190
imp 6191 89
imp 6188 6192
imp 6184 6193
= 634 17
imp 6195 89
all 6196
imp 6197 89
imp 108 1763
imp 6198 6199
all 6200
spec 125 6 1675
spec 6201 584 6202
spec 6194 861 6203
mp 996 6204 1675
spec 102 584 1675
mp 6180 6205 6206
mp 5093 6176 6207
mp 819 6208 1675
intro 6209
intro 6210
gen 6211
gen 6212
mp 6114 1675 6213
mp 6010 6214 1675
intro 6215
mp 6116 6121 6216
intro 6217
mp 6119 6120 6218
intro 6219
mp 6080 6081 6220
intro 6221
mp 1308 1675 6222
* 5097 17
s 6224
= 924 6225
imp 6226 89
all 6227
imp 6228 89
* 1 6225
+ 6230 922
= 112 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6229 6236
imp 6237 89
= 634 6225
imp 6239 89
all 6240
imp 6241 89
+ 6230 127
= 112 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6242 6248
imp 6249 89
* 3803 112
s 6251
= 1766 6252
imp 6253 89
all 6254
imp 6255 89
* 1 6252
+ 6257 267
= 127 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6256 6263
imp 6264 89
= 7 6252
imp 6266 89
all 6267
imp 6268 89
+ 6257 5
= 127 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 6269 6275
imp 6276 89
imp 6277 2584
imp 6265 6278
* 3849 127
s 6280
= 169 6281
imp 6282 89
all 6283
imp 6284 89
* 1 6281
+ 6286 17
= 267 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6285 6292
imp 6293 89
= 7 6281
imp 6295 89
all 6296
imp 6297 89
+ 6286 5
= 267 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6298 6304
imp 6305 89
imp 6306 104
imp 6294 6307
all 6308
= 169 456
imp 6310 89
all 6311
imp 6312 89
+ 6130 17
= 584 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6313 6319
imp 6320 89
imp 6138 104
imp 6321 6322
all 6323
all 6324
= 591 534
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 532 6330
imp 6331 89
= 591 689
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 688 6337
imp 6338 89
imp 6339 104
imp 6332 6340
all 6341
all 6342
all 6343
spec 702 17 1675
spec 6344 5 6345
spec 6325 633 6346
spec 6309 112 6347
spec 6279 4391 6348
mp 6250 6349 1675
= 1766 635
imp 6351 89
all 6352
imp 6353 89
= 3894 861
imp 6355 89
all 6356
imp 6357 89
* 861 112
s 6359
= 7 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 5
= 127 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
= 832 6252
imp 6374 89
all 6375
imp 6376 89
+ 6257 830
= 127 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6377 6383
imp 6384 89
imp 6373 6385
imp 6358 6386
imp 5093 6111
all 6388
spec 6389 127 1675
spec 6387 1 6390
spec 92 633 1675
mp 6354 6391 6392
mp 6010 6393 1675
mp 6238 6350 6394
mp 5989 6223 6395
intro 6396
mp 5992 6034 6397
intro 6398
mp 6033 1675 6399
intro 6400
gen 6401
mp 6012 6026 6402
intro 6403
dne 6404
intro 6405
mp 980 1675 1675
intro 6407
intro 6408
mp 982 1675 6409
intro 6410
dne 6411
mp 980 6406 6412
intro 6413
mp 868 1675 1675
intro 6415
intro 6416
mp 982 1675 6417
intro 6418
dne 6419
mp 868 6414 6420
intro 6421
mp 983 1675 1675
intro 6423
intro 6424
mp 985 1675 6425
intro 6426
dne 6427
mp 983 6422 6428
intro 6429
mp 247 1675 1675
intro 6431
intro 6432
mp 985 1675 6433
intro 6434
dne 6435
mp 247 6430 6436
intro 6437
mp 986 6438 1675
mp 5995 1675 6439
intro 6440
gen 6441
mp 988 1675 6442
intro 6443
dne 6444
mp 5988 1675 6445
intro 6446
gen 6447
mp 991 1675 6448
intro 6449
dne 6450
intro 6451
gen 6452
gen 6453
gen 6454
mp 1054 5987 6455
intro 6456
= 5 51
= 17 51
= 634 6082
imp 6460 89
all 6461
imp 6462 89
+ 6087 127
= 112 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6463 6469
imp 6470 89
= 7 6082
imp 6472 89
all 6473
imp 6474 89
+ 6087 5
= 112 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6475 6481
imp 6482 89
= 112 1
imp 6483 6484
imp 6471 6485
* 51 112
s 6487
= 169 6488
imp 6489 89
all 6490
imp 6491 89
* 1 6488
+ 6493 17
= 127 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6492 6499
imp 6500 89
= 7 6488
imp 6502 89
all 6503
imp 6504 89
+ 6493 5
= 127 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6505 6511
imp 6512 89
imp 6513 104
imp 6501 6514
all 6515
= 584 534
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 532 6521
imp 6522 89
= 584 689
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 688 6528
imp 6529 89
imp 6530 104
imp 6523 6531
all 6532
all 6533
all 6534
spec 702 5 1675
spec 6535 1 6536
spec 700 0 6537
spec 6516 17 6538
spec 6486 51 6539
mp 952 6540 1675
mp 247 6541 1675
intro 6542
mp 952 1675 1675
intro 6544
intro 6545
mp 954 1675 6546
intro 6547
dne 6548
mp 952 6543 6549
intro 6550
mp 940 1675 1675
intro 6552
intro 6553
mp 954 1675 6554
intro 6555
dne 6556
mp 940 6551 6557
intro 6558
mp 955 1675 1675
intro 6560
intro 6561
mp 957 1675 6562
intro 6563
dne 6564
mp 955 6559 6565
intro 6566
mp 957 1675 6433
intro 6568
dne 6569
mp 247 6567 6570
intro 6571
mp 958 6572 1675
mp 6459 1675 6573
intro 6574
gen 6575
mp 960 1675 6576
intro 6577
dne 6578
mp 6458 1675 6579
intro 6580
gen 6581
mp 963 1675 6582
intro 6583
dne 6584
intro 6585
gen 6586
gen 6587
mp 968 6457 6588
intro 6589
= 1268 112
imp 6591 89
all 6592
imp 6593 89
= 5265 17
spec 6592 59 1675
* 267 69
= 6597 1
* 4443 5
= 6599 1
= 6599 64
refl 5264
law 6602
subst 6601 1986 112 1675 6603
subst 6600 326 17 1675 6604
= 1 6599
* 4443 1
* 267 70
= 6607 6608
* 584 5
* 6610 1
* 584 59
= 6611 6612
all 6613
spec 86 127 1675
spec 6614 5 6615
spec 6609 1 6616
subst 6606 5264 5265 6617 6603
subst 6598 5264 17 6605 6618
mp 6595 6596 6619
intro 6620
mp 6594 1675 6621
intro 6622
gen 6623
mp 329 1675 6624
intro 6625
dne 6626
mp 4187 1675 6627
intro 6628
gen 6629
mp 329 1675 6630
intro 6631
dne 6632
intro 6633
intro 6634
gen 6635
gen 6636
gen 6637
mp 921 6590 6638
intro 6639
imp 992 89
all 6641
imp 6642 89
imp 906 6643
all 6644
imp 964 89
all 6646
imp 6647 89
ind 906
spec 6646 51 1675
spec 302 1 1675
mp 302 6650 6651
intro 6652
mp 6648 6649 6653
imp 5679 89
all 6655
imp 6656 89
spec 6655 1364 1675
* 112 584
s 6659
+ 6660 1
= 6661 5099
imp 6662 89
all 6663
imp 6664 89
+ 5104 6659
= 17 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6665 6671
imp 6672 89
imp 6673 89
imp 5644 6674
imp 6675 89
imp 6676 89
imp 247 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 1042 6685
* 112 591
s 6687
+ 6688 1
= 6689 874
imp 6690 89
all 6691
imp 6692 89
+ 879 6687
= 17 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6693 6699
imp 6700 89
imp 6701 89
imp 4886 6702
imp 6703 89
imp 6704 89
imp 247 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 1114 6713
all 6714
spec 902 17 1675
spec 6715 5 6716
spec 6686 1 6717
mp 860 6718 1675
mp 899 6658 6719
intro 6720
mp 6657 1675 6721
intro 6722
gen 6723
mp 905 1675 6724
intro 6725
dne 6726
intro 6727
gen 6728
mp 6645 6654 6729
gen 6730
mp 908 6640 6731
intro 6732
* 127 584
s 6734
+ 6735 1
= 6736 5099
imp 6737 89
all 6738
imp 6739 89
+ 5104 6734
= 17 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 6740 6746
imp 6747 89
imp 6748 89
imp 5644 6749
imp 6750 89
imp 6751 89
imp 247 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
* 267 591
s 6761
+ 6762 1
= 6763 3805
imp 6764 89
all 6765
imp 6766 89
+ 3810 6761
= 17 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 6767 6773
imp 6774 89
imp 6775 89
imp 5750 6776
imp 6777 89
imp 6778 89
imp 247 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
= 7 453
imp 6788 89
all 6789
imp 6790 89
* 1 453
+ 6792 5
= 584 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6791 6798
imp 6799 89
imp 6800 266
imp 3797 6801
all 6802
all 6803
imp 6804 89
imp 6775 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 600 266
imp 3842 6813
all 6814
all 6815
imp 6816 89
imp 5850 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
= 795 764
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 761 6830
imp 6831 89
imp 6832 266
imp 755 6833
all 6834
all 6835
imp 6836 89
imp 751 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
all 6845
all 6846
spec 787 5 1675
spec 6847 1 6848
spec 785 371 6849
spec 6825 4387 6850
* 584 762
s 6852
+ 6853 1
= 6854 3851
imp 6855 89
all 6856
imp 6857 89
+ 3856 6852
= 17 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 6858 6864
imp 6865 89
imp 6866 89
imp 5838 6867
imp 6868 89
imp 6869 89
imp 247 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 3902 1512
all 6879
all 6880
* 591 795
s 6882
+ 6883 1
= 6884 3908
imp 6885 89
all 6886
imp 6887 89
+ 3913 6882
= 17 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6888 6894
imp 6895 89
imp 6896 89
imp 6881 6897
imp 6898 89
imp 6899 89
imp 247 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
= 112 240
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 238 6913
imp 6914 89
= 267 1242
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 1241 6920
imp 6921 89
imp 6019 6922
imp 3842 6923
all 6924
all 6925
= 112 6859
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6858 6931
imp 6932 89
imp 6933 89
imp 6926 6934
imp 6935 89
imp 6936 89
imp 6915 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
spec 6906 5 1675
spec 6940 1 1675
= 232 6488
imp 6945 89
all 6946
imp 6947 89
+ 6493 51
= 127 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6948 6954
imp 6955 89
= 304 861
imp 6957 89
all 6958
imp 6959 89
= 304 1281
imp 6961 89
all 6962
imp 6963 89
* 51 127
s 6965
= 7 6966
imp 6967 89
all 6968
imp 6969 89
* 1 6966
+ 6971 5
= 267 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6970 6977
imp 6978 89
imp 6979 6483
imp 6964 6980
spec 6803 0 1675
spec 6981 51 6982
spec 308 267 1675
mp 6960 6983 6984
mp 6956 6985 1675
mp 247 1675 6986
= 5 591
imp 6988 89
* 271 267
s 6990
= 1087 6991
imp 6992 89
all 6993
imp 6994 89
* 1 6991
+ 6996 1085
= 584 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6995 7002
imp 7003 89
+ 271 1
= 7005 2201
imp 7006 89
all 7007
imp 7008 89
+ 6139 1
= 7010 2645
imp 7011 89
all 7012
imp 7013 89
* 6139 584
s 7015
= 7 7016
imp 7017 89
all 7018
imp 7019 89
* 1 7016
+ 7021 5
= 591 7022
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 7020 7027
imp 7028 89
* 6139 127
s 7030
= 7 7031
imp 7032 89
all 7033
imp 7034 89
* 1 7031
+ 7036 5
= 267 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 7035 7042
imp 7043 89
imp 7029 7044
imp 7014 7045
* 1 762
imp 771 6800
imp 3902 7048
all 7049
spec 7050 6 1675
spec 7046 7047 7051
= 7010 6
imp 7053 89
all 7054
imp 7055 89
imp 6192 7056
spec 175 6 1675
spec 7057 591 7058
mp 1165 7059 1675
mp 7009 7052 7060
= 737 795
imp 7062 89
all 7063
imp 7064 89
* 371 584
s 7066
= 7 7067
imp 7068 89
all 7069
imp 7070 89
* 1 7067
+ 7072 5
= 591 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7071 7078
imp 7079 89
= 1237 7016
imp 7081 89
all 7082
imp 7083 89
+ 7021 1235
= 591 7085
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 7084 7090
imp 7091 89
imp 7080 7092
imp 7065 7093
* 271 591
s 7095
= 1499 7096
imp 7097 89
all 7098
imp 7099 89
* 1 7096
+ 7101 1497
= 762 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7100 7107
imp 7108 89
imp 771 7109
imp 2180 7110
all 7111
spec 7112 5 1675
spec 7094 1 7113
mp 1165 7114 1675
all 7050
imp 3961 805
all 7117
all 7118
= 737 2645
imp 7120 89
all 7121
imp 7122 89
imp 696 7080
imp 7123 7124
imp 7119 7125
s 2181
= 169 7127
imp 7128 89
all 7129
imp 7130 89
* 168 795
s 7132
= 7 7133
imp 7134 89
all 7135
imp 7136 89
* 1 7133
+ 7138 5
= 1234 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7137 7144
imp 7145 89
imp 7146 771
imp 7131 7147
all 7148
all 7149
imp 6800 771
imp 3902 7151
imp 7150 7152
all 7153
* 168 1234
s 7155
= 7 7156
imp 7157 89
all 7158
imp 7159 89
* 1 7156
+ 7161 5
= 1496 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7160 7167
imp 7168 89
imp 7169 804
imp 583 7170
all 7171
all 7172
imp 600 804
imp 812 7174
imp 7173 7175
all 7176
all 7177
* 168 1496
s 7179
= 7 7180
imp 7181 89
all 7182
imp 7183 89
* 1 7180
+ 7185 5
= 2181 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7184 7191
imp 7192 89
= 1234 593
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 590 7198
imp 7199 89
imp 7193 7200
imp 583 7201
all 7202
all 7203
= 762 715
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 713 7209
imp 7210 89
imp 7211 7146
imp 812 7212
imp 7204 7213
all 7214
all 7215
all 7216
* 168 2181
s 7218
= 7 7219
imp 7220 89
all 7221
imp 7222 89
* 1 7219
+ 7224 5
= 2306 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 7223 7230
imp 7231 89
imp 7232 600
imp 583 7233
all 7234
all 7235
imp 819 7169
imp 812 7237
imp 7236 7238
all 7239
all 7240
all 7241
all 7242
= 2416 797
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 794 7248
imp 7249 89
imp 7250 600
imp 583 7251
all 7252
all 7253
= 2181 593
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 590 7259
imp 7260 89
imp 819 7261
imp 812 7262
imp 7254 7263
all 7264
all 7265
all 7266
all 7267
all 7268
spec 828 267 1675
spec 7269 127 7270
spec 7243 112 7271
spec 7217 17 7272
spec 7178 1281 7273
spec 7154 5 7274
spec 7126 1 7275
mp 7116 7276 1675
mp 3797 7277 1675
mp 266 7278 1675
mp 6800 7115 7279
mp 7004 7061 7280
intro 7281
= 25 762
imp 7283 89
all 7284
imp 7285 89
imp 2017 89
imp 7287 6192
imp 121 7288
spec 210 5 1675
spec 7289 591 7290
= 737 6
imp 7292 89
all 7293
imp 7294 89
imp 7295 121
spec 340 5 1675
spec 7296 591 7297
mp 3797 7298 1675
mp 7286 7291 7299
mp 6989 7300 1675
mp 1165 7282 7301
mp 1099 1675 7302
intro 7303
* 17 1234
s 7305
+ 7306 1
s 6
* 7308 127
s 7309
= 7307 7310
imp 7311 89
all 7312
imp 7313 89
* 1 7310
+ 7315 7305
= 267 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7314 7321
imp 7322 89
subst 1619 5 591 1675 3108
* 3965 127
s 7325
= 1237 7326
imp 7327 89
all 7328
imp 7329 89
* 1 7326
+ 7331 1235
= 267 7332
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 7330 7337
imp 7338 89
* 2201 112
s 7340
= 7 7341
imp 7342 89
all 7343
imp 7344 89
* 1 7341
+ 7346 5
= 127 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 7345 7352
imp 7353 89
= 3952 7341
imp 7355 89
all 7356
imp 7357 89
+ 7346 591
= 127 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7358 7364
imp 7365 89
+ 2201 1
* 2645 127
s 7368
= 7367 7369
imp 7370 89
all 7371
imp 7372 89
* 1 7369
+ 7374 762
= 267 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7373 7380
imp 7381 89
= 7 7369
imp 7383 89
all 7384
imp 7385 89
+ 7374 5
= 267 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7386 7392
imp 7393 89
= 591 1
imp 7394 7395
imp 7382 7396
* 2702 267
s 7398
= 169 7399
imp 7400 89
all 7401
imp 7402 89
* 1 7399
+ 7404 17
= 584 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7403 7410
imp 7411 89
= 7 7399
imp 7413 89
all 7414
imp 7415 89
+ 7404 5
= 584 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7416 7422
imp 7423 89
imp 7424 104
imp 7412 7425
all 7426
= 169 7067
imp 7428 89
all 7429
imp 7430 89
+ 7072 17
= 591 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7431 7437
imp 7438 89
imp 7080 104
imp 7439 7440
all 7441
all 7442
= 762 534
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 532 7448
imp 7449 89
= 762 689
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 688 7455
imp 7456 89
imp 7457 104
imp 7450 7458
all 7459
all 7460
all 7461
spec 702 112 1675
spec 7462 17 7463
spec 7443 591 7464
spec 7427 584 7465
spec 7397 1 7466
* 2201 267
s 7468
= 3952 7469
imp 7470 89
all 7471
imp 7472 89
* 1 7469
+ 7474 591
= 584 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7473 7480
imp 7481 89
= 7367 2201
imp 7483 89
all 7484
imp 7485 89
+ 2645 1
= 7487 2645
imp 7488 89
all 7489
imp 7490 89
* 2645 584
s 7492
= 7 7493
imp 7494 89
all 7495
imp 7496 89
* 1 7493
+ 7498 5
= 591 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7497 7504
imp 7505 89
imp 7506 7394
imp 7491 7507
spec 7050 591 1675
spec 7508 584 7509
spec 92 1281 1675
mp 7486 7510 7511
mp 7482 7512 1675
mp 7366 7467 7513
= 169 497
imp 7515 89
all 7516
imp 7517 89
* 1 497
+ 7519 17
= 267 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7518 7525
imp 7526 89
subst 7527 5 591 1675 1675
mp 7354 7514 7528
subst 7339 584 1 7529 1675
subst 7323 591 5 7324 7530
mp 1099 1675 7531
intro 7532
mp 6989 7304 7533
intro 7534
dne 7535
intro 7536
intro 7537
gen 7538
gen 7539
mp 5750 1675 7540
mp 6775 7541 1675
intro 7542
mp 6778 6987 7543
intro 7544
mp 6781 6944 7545
intro 7546
mp 6942 6943 7547
intro 7548
intro 7549
mp 6804 1675 1675
intro 7551
intro 7552
mp 6806 1675 7553
intro 7554
dne 7555
mp 6804 7550 7556
intro 7557
mp 6775 1675 1675
intro 7559
intro 7560
mp 6806 1675 7561
intro 7562
dne 7563
mp 6775 7558 7564
intro 7565
mp 6807 7566 1675
mp 6908 1675 7567
intro 7568
gen 7569
mp 6809 1675 7570
intro 7571
dne 7572
mp 6878 1675 7573
intro 7574
gen 7575
mp 6812 6851 7576
intro 7577
dne 7578
intro 7579
mp 751 1675 1675
intro 7581
intro 7582
mp 850 1675 7583
intro 7584
dne 7585
mp 751 7580 7586
intro 7587
mp 848 1675 1675
intro 7589
intro 7590
mp 850 1675 7591
intro 7592
dne 7593
mp 848 7588 7594
intro 7595
mp 851 1675 1675
intro 7597
intro 7598
mp 853 1675 7599
intro 7600
dne 7601
mp 851 7596 7602
intro 7603
mp 853 1675 6433
intro 7605
dne 7606
mp 247 7604 7607
intro 7608
mp 854 7609 1675
mp 6787 1675 7610
intro 7611
gen 7612
mp 856 1675 7613
intro 7614
dne 7615
mp 6760 1675 7616
intro 7617
gen 7618
mp 859 1675 7619
intro 7620
dne 7621
intro 7622
gen 7623
gen 7624
gen 7625
mp 903 6733 7626
intro 7627
* 371 591
s 7629
= 7 7630
imp 7631 89
all 7632
imp 7633 89
* 1 7630
+ 7635 5
= 762 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7634 7641
imp 7642 89
imp 7643 89
all 7644
imp 804 89
all 7646
imp 7647 89
= 1234 259
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 257 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
all 7658
spec 408 584 1675
spec 7659 267 7660
spec 7648 5 7661
= 169 7630
imp 7663 89
all 7664
imp 7665 89
+ 7635 17
= 762 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7666 7672
imp 7673 89
* 633 762
s 7675
= 7 7676
imp 7677 89
all 7678
imp 7679 89
* 1 7676
+ 7681 5
= 795 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7680 7687
imp 7688 89
* 633 584
s 7690
= 169 7691
imp 7692 89
all 7693
imp 7694 89
* 1 7691
+ 7696 17
= 591 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
= 7 7691
imp 7705 89
all 7706
imp 7707 89
+ 7696 5
= 591 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 7708 7714
imp 7715 89
imp 7716 104
imp 7704 7717
* 635 591
s 7719
= 169 7720
imp 7721 89
all 7722
imp 7723 89
* 1 7720
+ 7725 17
= 762 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7724 7731
imp 7732 89
= 7 7720
imp 7734 89
all 7735
imp 7736 89
+ 7725 5
= 762 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
imp 7745 104
imp 7733 7746
all 7747
* 371 762
s 7749
= 169 7750
imp 7751 89
all 7752
imp 7753 89
* 1 7750
+ 7755 17
= 795 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 7754 7761
imp 7762 89
= 7 7750
imp 7764 89
all 7765
imp 7766 89
+ 7755 5
= 795 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7767 7773
imp 7774 89
imp 7775 104
imp 7763 7776
all 7777
all 7778
= 1234 534
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 532 7784
imp 7785 89
= 1234 689
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 688 7791
imp 7792 89
imp 7793 104
imp 7786 7794
all 7795
all 7796
all 7797
spec 702 267 1675
spec 7798 127 7799
spec 7779 17 7800
spec 7748 1 7801
spec 7718 5 7802
= 737 127
imp 7804 89
all 7805
imp 7806 89
= 634 267
imp 7808 89
all 7809
imp 7810 89
imp 7689 7716
imp 7811 7812
imp 755 7147
all 7814
spec 7815 17 1675
spec 7813 1 7816
mp 7807 7817 1675
mp 7643 7818 1675
mp 6138 7803 7819
mp 6321 7820 1675
subst 7689 1 5 7821 1675
mp 7674 1675 7822
intro 7823
gen 7824
mp 7645 7662 7825
intro 7826
dne 7827
intro 7828
intro 7829
intro 7830
gen 7831
gen 7832
gen 7833
gen 7834
gen 7835
gen 7836
gen 7837
mp 829 7628 7838
intro 7839
imp 436 356
imp 317 7841
all 7842
+ 267 17
+ 7844 1
= 7845 5
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7843 7850
imp 7851 89
imp 7852 89
imp 317 7853
imp 7854 89
imp 7855 89
all 7856
+ 584 112
+ 7858 1
= 7859 5
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 359 7864
imp 7865 89
imp 7866 89
imp 317 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
spec 369 113 1675
spec 7872 5 7873
imp 804 266
imp 996 7875
all 7876
all 7877
imp 7878 89
imp 1066 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 771 722
imp 755 7888
all 7889
all 7890
imp 7891 89
all 7892
imp 2583 356
imp 317 7894
all 7895
= 1488 5
imp 7897 89
all 7898
imp 7899 89
imp 804 722
imp 996 7901
all 7902
all 7903
imp 7904 89
all 7905
imp 7906 89
imp 7900 7907
imp 7896 7908
imp 317 7909
imp 7146 722
imp 583 7911
all 7912
all 7913
imp 7914 89
all 7915
imp 7916 89
imp 2826 7917
imp 359 7918
imp 317 7919
all 7920
= 1496 593
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 590 7926
imp 7927 89
imp 7928 722
imp 583 7929
all 7930
all 7931
imp 7932 89
all 7933
imp 7934 89
imp 6188 7935
imp 359 7936
imp 317 7937
all 7938
all 7939
spec 735 127 1675
spec 7940 112 7941
spec 7921 17 7942
spec 7910 1 7943
mp 317 7944 1675
mp 7843 7945 1675
= 1329 7844
imp 7947 89
all 7948
imp 7949 89
= 1488 7858
imp 7951 89
all 7952
imp 7953 89
imp 7863 7900
imp 7954 7955
imp 108 2826
imp 2735 7957
all 7958
spec 125 127 1675
spec 7959 5398 7960
spec 7956 1 7961
= 5398 5398
spec 7948 5 1675
refl 5398
law 7965
mp 7963 7964 7966
intro 7967
mp 7950 7962 7968
mp 7849 7969 1675
mp 1979 7946 7970
= 1766 1170
imp 7972 89
all 7973
imp 7974 89
+ 1175 267
= 17 7976
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
imp 7975 7981
imp 7982 89
imp 7146 266
imp 1165 7984
all 7985
all 7986
imp 7987 89
imp 7983 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
* 635 112
s 7997
= 634 7998
imp 7999 89
all 8000
imp 8001 89
* 1 7998
+ 8003 127
= 5 8004
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 8002 8009
imp 8010 89
= 127 6793
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 6791 8016
imp 8017 89
= 112 6793
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 6791 8023
imp 8024 89
imp 8018 8025
imp 996 8026
all 8027
all 8028
imp 8029 89
imp 8011 8030
imp 8031 89
imp 8032 89
all 8033
imp 2583 488
imp 317 8035
all 8036
= 8 584
imp 8038 89
all 8039
imp 8040 89
imp 8041 569
imp 317 8042
all 8043
* 861 127
s 8045
= 169 8046
imp 8047 89
all 8048
imp 8049 89
* 1 8046
+ 8051 17
= 5 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8050 8057
imp 8058 89
= 267 593
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 590 8064
imp 8065 89
imp 8066 607
imp 1165 8067
all 8068
all 8069
imp 8070 89
imp 8059 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 352 8076
imp 8044 8077
imp 565 8078
imp 352 440
imp 317 8080
all 8081
= 5 6314
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 6313 8087
imp 8088 89
= 584 764
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 761 8094
imp 8095 89
= 112 764
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
imp 761 8101
imp 8102 89
imp 8096 8103
imp 583 8104
all 8105
all 8106
imp 8107 89
imp 8089 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 436 8113
imp 8082 8114
imp 432 8115
all 8116
spec 623 1 1675
spec 622 5 8118
spec 8117 112 8119
spec 8079 17 8120
mp 313 8121 1675
mp 8037 8122 1675
= 7859 17
imp 8124 89
all 8125
imp 8126 89
= 113 7858
imp 8128 89
all 8129
imp 8130 89
+ 591 127
= 128 8132
imp 8133 89
all 8134
imp 8135 89
+ 8132 1
= 8137 5
imp 8138 89
all 8139
imp 8140 89
imp 8141 707
imp 8136 8142
spec 1982 7844 1983
spec 8143 5 8144
+ 17 267
= 8146 7844
spec 8129 267 1675
spec 5346 267 5347
mp 8147 8148 8149
intro 8150
mp 8131 8145 8151
mp 8127 8152 1675
mp 117 8123 8153
= 3894 1283
imp 8155 89
all 8156
imp 8157 89
+ 1288 584
= 17 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 8158 8164
imp 8165 89
imp 7169 266
imp 1277 8167
all 8168
all 8169
imp 8170 89
imp 8166 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
spec 8177 1 1675
imp 804 8025
imp 996 8181
all 8182
all 8183
imp 8184 89
imp 8011 8185
imp 8186 89
spec 7991 17 1675
mp 8011 1675 1675
= 267 7073
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 7071 8194
imp 8195 89
= 127 7073
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 7071 8201
imp 8202 89
imp 8196 8203
imp 6184 8204
= 267 764
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 761 8210
imp 8211 89
imp 8096 8212
imp 1277 8213
all 8214
spec 8215 5 1675
spec 8205 1 8216
mp 996 8217 1675
* 371 795
s 8219
= 7 8220
imp 8221 89
all 8222
imp 8223 89
* 1 8220
+ 8225 5
= 1234 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8224 8231
imp 8232 89
imp 8233 8196
imp 6184 8234
imp 7169 8096
imp 1277 8236
all 8237
spec 8238 5 1675
spec 8235 1 8239
mp 996 8240 1675
mp 804 8241 1675
mp 8018 8218 8242
intro 8243
intro 8244
gen 8245
gen 8246
mp 8184 8189 8247
intro 8248
mp 8187 8188 8249
intro 8250
mp 7993 8180 8251
intro 8252
intro 8253
mp 8029 1675 1675
intro 8255
intro 8256
mp 8031 1675 8257
intro 8258
dne 8259
mp 8029 8254 8260
intro 8261
intro 8189
intro 8263
mp 8031 1675 8264
intro 8265
dne 8266
mp 8011 8262 8267
intro 8268
mp 8032 8269 1675
mp 8179 1675 8270
intro 8271
gen 8272
mp 8034 8154 8273
intro 8274
dne 8275
mp 7996 1675 8276
intro 8277
gen 8278
mp 7893 7971 8279
intro 8280
dne 8281
intro 8282
mp 7849 1675 1675
intro 8284
intro 8285
mp 7851 1675 8286
intro 8287
dne 8288
mp 7849 8283 8289
intro 8290
mp 7843 1675 1675
intro 8292
intro 8293
mp 7851 1675 8294
intro 8295
dne 8296
mp 7843 8291 8297
intro 8298
mp 7852 1675 1675
intro 8300
intro 8301
mp 7854 1675 8302
intro 8303
dne 8304
mp 7852 8299 8305
intro 8306
mp 317 1675 1675
intro 8308
intro 8309
mp 7854 1675 8310
intro 8311
dne 8312
mp 317 8307 8313
intro 8314
mp 7855 8315 1675
mp 7887 1675 8316
intro 8317
gen 8318
mp 7857 7874 8319
intro 8320
dne 8321
gen 8322
gen 8323
gen 8324
gen 8325
mp 788 7840 8326
intro 8327
= 169 127
imp 8329 89
all 8330
imp 8331 89
imp 771 8025
imp 8332 8333
all 8334
all 8335
imp 8336 89
all 8337
imp 8338 89
imp 352 8339
all 8340
= 25 17
imp 8342 89
all 8343
imp 8344 89
spec 8340 5 1675
spec 92 5 1675
mp 8345 8346 8347
intro 8348
= 169 633
imp 8350 89
all 8351
imp 8352 89
imp 8353 8333
all 8354
all 8355
imp 8356 89
all 8357
imp 8358 89
imp 495 8359
imp 8340 8360
all 8361
= 2 17
imp 8363 89
all 8364
imp 8365 89
imp 251 723
all 8367
all 8368
imp 8369 89
all 8370
imp 8371 89
imp 8366 8372
ind 8340
= 0 259
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 257 8379
imp 8380 89
imp 6800 8381
imp 251 8382
all 8383
all 8384
spec 8370 0 1675
= 169 17
imp 8387 89
all 8388
imp 8389 89
spec 181 5 1675
= 737 0
imp 8392 89
all 8393
imp 8394 89
imp 97 6192
imp 8395 8396
spec 6201 0 6202
spec 8397 5 8398
mp 251 8399 1675
spec 97 5 1675
mp 8366 8400 8401
mp 8390 8391 8402
intro 8403
dne 8404
intro 8405
intro 8406
gen 8407
gen 8408
mp 8385 8386 8409
intro 8410
intro 8411
mp 8373 8374 8412
mp 352 1675 1675
= 169 635
imp 8415 89
all 8416
imp 8417 89
imp 804 607
imp 8418 8419
all 8420
all 8421
imp 8422 89
all 8423
imp 8424 89
imp 7080 89
all 8426
imp 771 89
all 8428
imp 8429 89
= 795 259
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 257 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
all 8440
spec 408 267 1675
spec 8441 127 8442
spec 8430 5 8443
imp 7146 8103
imp 865 8445
all 8446
all 8447
imp 8448 89
all 8449
imp 8450 89
* 633 267
s 8452
= 169 8453
imp 8454 89
all 8455
imp 8456 89
* 1 8453
+ 8458 17
= 5 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 8457 8464
imp 8465 89
imp 8212 8103
imp 755 8467
all 8468
all 8469
imp 8470 89
imp 8466 8471
imp 8472 89
imp 8473 89
all 8474
= 304 267
imp 8476 89
all 8477
imp 8478 89
imp 2583 2592
imp 317 8480
all 8481
* 635 584
s 8483
= 169 8484
imp 8485 89
all 8486
imp 8487 89
* 1 8484
+ 8489 17
= 5 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8488 8495
imp 8496 89
= 584 797
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 794 8502
imp 8503 89
= 112 797
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 794 8509
imp 8510 89
imp 8504 8511
imp 996 8512
all 8513
all 8514
imp 8515 89
imp 8497 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 2583 8521
imp 8482 8522
imp 8479 8523
= 304 584
imp 8525 89
all 8526
imp 8527 89
imp 352 2620
imp 317 8529
all 8530
= 5 7667
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 7666 8536
imp 8537 89
= 591 7139
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 7137 8543
imp 8544 89
= 112 7139
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 7137 8550
imp 8551 89
imp 8545 8552
imp 583 8553
all 8554
all 8555
imp 8556 89
imp 8538 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8041 8562
imp 8531 8563
imp 8528 8564
all 8565
= 762 593
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 590 8571
imp 8572 89
imp 8573 607
imp 583 8574
all 8575
all 8576
imp 8577 89
imp 579 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 352 8583
imp 572 8584
imp 565 8585
all 8586
all 8587
spec 623 5 1675
spec 8588 112 8589
spec 8566 17 8590
spec 8524 1 8591
mp 432 8592 1675
= 8 591
imp 8594 89
all 8595
imp 8596 89
imp 8597 2592
imp 317 8598
spec 8599 1 1675
mp 317 8600 1675
= 128 584
imp 8602 89
all 8603
imp 8604 89
= 25 267
imp 8606 89
all 8607
imp 8608 89
imp 1979 108
imp 8609 8610
spec 125 1 1675
spec 124 112 8612
spec 8611 267 8613
mp 436 8614 1675
mp 8605 8615 1675
mp 8041 8601 8616
intro 8617
intro 8618
gen 8619
mp 443 8593 8620
= 2170 127
imp 8622 89
all 8623
imp 8624 89
imp 6188 108
imp 7286 8626
spec 124 584 8612
spec 8627 112 8628
* 633 591
s 8630
= 7 8631
imp 8632 89
all 8633
imp 8634 89
* 1 8631
+ 8636 5
= 762 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8635 8642
imp 8643 89
= 8 762
imp 8645 89
all 8646
imp 8647 89
imp 8644 8648
= 8 795
imp 8650 89
all 8651
imp 8652 89
imp 804 8653
all 8654
= 8 1234
imp 8656 89
all 8657
imp 8658 89
imp 7655 8659
all 8660
all 8661
spec 628 584 1675
spec 8662 267 8663
spec 8655 17 8664
spec 8649 1 8665
mp 7080 8666 1675
mp 8597 8629 8667
mp 8625 8668 1675
mp 436 8621 8669
imp 7169 8511
imp 5093 8671
all 8672
all 8673
imp 8674 89
all 8675
imp 8676 89
spec 8675 1 1675
= 5 267
imp 8679 89
= 737 591
imp 8681 89
all 8682
imp 8683 89
= 584 7768
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 7767 8689
imp 8690 89
= 127 7768
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 7767 8696
imp 8697 89
imp 8691 8698
imp 8684 8699
= 267 7139
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 7137 8705
imp 8706 89
imp 8545 8707
imp 1165 8708
all 8709
spec 8710 5 1675
spec 8700 1 8711
mp 755 8712 1675
* 371 1234
s 8714
= 7 8715
imp 8716 89
all 8717
imp 8718 89
* 1 8715
+ 8720 5
= 1496 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8719 8726
imp 8727 89
imp 8728 8691
imp 8684 8729
imp 7193 8545
imp 1165 8731
all 8732
spec 8733 5 1675
spec 8730 1 8734
mp 755 8735 1675
mp 7146 8736 1675
mp 8212 8713 8737
intro 8738
= 25 584
imp 8740 89
all 8741
imp 8742 89
spec 7289 267 7290
spec 7296 267 7297
mp 865 8745 1675
mp 8743 8744 8746
mp 8680 8747 1675
mp 755 8739 8748
mp 8103 1675 8749
intro 8750
* 6 762
s 8752
= 169 8753
imp 8754 89
all 8755
imp 8756 89
* 1 8753
+ 8758 17
= 127 8759
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 8757 8764
imp 8765 89
subst 1619 5 267 1675 3108
* 861 795
s 8768
= 7 8769
imp 8770 89
all 8771
imp 8772 89
* 1 8769
+ 8774 5
= 1234 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 8773 8780
imp 8781 89
* 1281 762
s 8783
= 7 8784
imp 8785 89
all 8786
imp 8787 89
* 1 8784
+ 8789 5
= 127 8790
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 8788 8795
imp 8796 89
= 634 8769
imp 8798 89
all 8799
imp 8800 89
+ 8774 127
= 1234 8802
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 8801 8807
imp 8808 89
* 1281 1234
s 8810
= 1766 8811
imp 8812 89
all 8813
imp 8814 89
* 1 8811
+ 8816 267
= 1496 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8815 8822
imp 8823 89
= 7 8811
imp 8825 89
all 8826
imp 8827 89
+ 8816 5
= 1496 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 8828 8834
imp 8835 89
imp 8836 2584
imp 8824 8837
* 2201 1496
s 8839
= 169 8840
imp 8841 89
all 8842
imp 8843 89
* 1 8840
+ 8845 17
= 2181 8846
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 8844 8851
imp 8852 89
= 7 8840
imp 8854 89
all 8855
imp 8856 89
+ 8845 5
= 2181 8858
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
imp 8857 8863
imp 8864 89
imp 8865 104
imp 8853 8866
all 8867
* 371 2181
s 8869
= 169 8870
imp 8871 89
all 8872
imp 8873 89
* 1 8870
+ 8875 17
= 2306 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
= 7 8870
imp 8884 89
all 8885
imp 8886 89
+ 8875 5
= 2306 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8887 8893
imp 8894 89
imp 8895 104
imp 8883 8896
all 8897
all 8898
= 2416 534
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
imp 532 8904
imp 8905 89
= 2416 689
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 688 8911
imp 8912 89
imp 8913 104
imp 8906 8914
all 8915
all 8916
all 8917
spec 702 795 1675
spec 8918 762 8919
spec 8899 267 8920
spec 8868 112 8921
spec 8838 1 8922
mp 8809 8923 1675
mp 8782 8924 1675
subst 8797 112 1 8925 1675
intro 8926
* 6 1234
s 8928
= 169 8929
imp 8930 89
all 8931
imp 8932 89
* 1 8929
+ 8934 17
= 1496 8935
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
imp 8933 8940
imp 8941 89
= 1 584
refl 267
law 8944
subst 8943 267 5 8767 8945
subst 8942 5 267 8946 1675
mp 8782 8927 8947
subst 8766 267 5 8767 8948
mp 8103 1675 8949
intro 8950
mp 8680 8751 8951
intro 8952
dne 8953
intro 8954
intro 8955
gen 8956
gen 8957
mp 8448 8678 8958
intro 8959
intro 8960
mp 8470 1675 1675
intro 8962
intro 8963
mp 8472 1675 8964
intro 8965
dne 8966
mp 8470 8961 8967
intro 8968
mp 8466 1675 1675
intro 8970
intro 8971
mp 8472 1675 8972
intro 8973
dne 8974
mp 8466 8969 8975
intro 8976
mp 8473 8977 1675
mp 8677 1675 8978
intro 8979
gen 8980
mp 8475 8670 8981
intro 8982
dne 8983
mp 8451 1675 8984
intro 8985
gen 8986
mp 8427 8444 8987
intro 8988
dne 8989
mp 8425 1675 8990
intro 8991
gen 8992
mp 8338 8414 8993
intro 8994
dne 8995
intro 8996
= 25 168
imp 8998 89
all 8999
imp 9000 89
imp 186 108
imp 9001 9002
spec 124 193 8612
spec 9003 17 9004
spec 102 1 1675
mp 102 9005 9006
mp 495 9007 1675
mp 352 8997 9008
intro 9009
intro 9010
gen 9011
mp 8362 8413 9012
mp 8341 8349 9013
intro 9014
intro 9015
intro 9016
gen 9017
gen 9018
gen 9019
gen 9020
mp 736 8328 9021
intro 9022
+ 542 5
= 9024 267
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 688 9029
imp 9030 89
+ 542 17
= 9032 267
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 532 9037
imp 9038 89
= 737 8453
imp 9040 89
all 9041
imp 9042 89
* 8453 1
+ 9044 112
= 9045 584
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
imp 9043 9050
imp 9051 89
= 7 8453
imp 9053 89
all 9054
imp 9055 89
+ 9044 5
= 9057 584
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 9056 9062
imp 9063 89
imp 9064 2017
imp 9052 9065
* 8484 1
+ 9067 17
= 9068 591
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 8488 9073
imp 9074 89
= 7 8484
imp 9076 89
all 9077
imp 9078 89
+ 9067 5
= 9080 591
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9079 9085
imp 9086 89
imp 9087 104
imp 9075 9088
all 9089
= 659 762
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 658 9095
imp 9096 89
= 377 762
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 375 9102
imp 9103 89
imp 9104 104
imp 9097 9105
all 9106
all 9107
spec 678 127 1675
spec 9108 252 9109
spec 9090 5 9110
spec 9066 1 9111
+ 8458 5
= 584 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 9056 9118
imp 9119 89
imp 9120 9064
* 586 1
+ 9122 5
= 9123 591
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 590 9128
imp 9129 89
imp 600 9130
all 9131
= 762 259
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 257 9137
imp 9138 89
= 391 762
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 257 9144
imp 9145 89
imp 9139 9146
all 9147
all 9148
spec 683 127 1675
spec 9149 112 9150
spec 9132 17 9151
spec 9121 5 9152
mp 541 9153 1675
mp 9039 9112 9154
spec 9121 1 9152
mp 696 9156 1675
mp 9031 9155 9157
intro 9158
intro 9159
gen 9160
gen 9161
gen 9162
gen 9163
gen 9164
mp 703 9023 9165
intro 9166
mp 257 1675 1675
intro 9168
intro 9169
mp 265 1675 9170
intro 9171
dne 9172
mp 257 1675 9173
mp 263 1675 1675
intro 9175
intro 9176
mp 265 1675 9177
intro 9178
dne 9179
spec 9034 1 1675
* 500 5
+ 9182 17
= 9183 1
= 1 267
refl 127
law 9186
subst 9185 127 259 1675 9187
= 9183 42
= 542 533
spec 66 253 1675
spec 9190 1 9191
refl 391
law 9193
subst 9189 390 258 9192 9194
subst 9184 259 127 9188 9195
mp 392 9181 9196
intro 9197
mp 9036 1675 9198
intro 9199
gen 9200
mp 262 9180 9201
intro 9202
dne 9203
mp 395 9174 9204
intro 9205
intro 9206
gen 9207
gen 9208
gen 9209
gen 9210
mp 684 9167 9211
intro 9212
imp 645 89
all 9214
+ 640 17
= 641 9216
+ 1 127
= 9218 5345
= 127 112
imp 9219 9220
= 5324 13
= 267 5
imp 9222 9223
all 9224
spec 46 112 1675
spec 9225 17 9226
spec 9221 640 9227
+ 5996 127
= 9229 1
= 584 1
* 635 1
+ 9232 112
+ 5996 112
= 9233 9234
imp 352 2017
imp 121 9236
spec 214 5 1675
spec 9237 1 9238
= 737 635
imp 9240 89
all 9241
imp 9242 89
= 634 861
imp 9244 89
all 9245
imp 9246 89
+ 1016 112
= 9248 584
+ 9232 127
= 9250 584
imp 9251 204
imp 9249 9252
imp 9247 9253
= 1766 1281
imp 9255 89
all 9256
imp 9257 89
+ 1169 127
= 9259 591
* 861 1
+ 9261 267
= 9262 591
imp 9263 204
imp 9260 9264
imp 9258 9265
all 9266
= 3894 2201
imp 9268 89
all 9269
imp 9270 89
+ 1282 267
= 9272 762
* 1281 1
+ 9274 17
= 9275 762
imp 9276 204
imp 9273 9277
imp 9271 9278
all 9279
all 9280
= 634 2645
imp 9282 89
all 9283
imp 9284 89
+ 2202 112
= 9286 795
* 2201 1
+ 9288 17
= 9289 795
imp 9290 204
imp 9287 9291
imp 9285 9292
all 9293
all 9294
all 9295
= 641 1234
= 644 1234
imp 9298 204
imp 9297 9299
imp 639 9300
all 9301
all 9302
all 9303
all 9304
spec 653 267 1675
spec 9305 127 9306
spec 9296 17 9307
spec 9281 112 9308
spec 9267 1 9309
spec 9254 5 9310
mp 9243 9311 1675
mp 645 9312 1675
mp 642 9313 1675
mp 108 9239 9314
= 1766 861
imp 9316 89
all 9317
imp 9318 89
= 9229 584
= 9233 584
imp 9321 352
imp 9320 9322
imp 9319 9323
= 3894 1281
imp 9325 89
all 9326
imp 9327 89
+ 1169 267
= 9329 591
+ 9261 127
= 9331 591
imp 9332 204
imp 9330 9333
imp 9328 9334
all 9335
= 3952 2201
imp 9337 89
all 9338
imp 9339 89
+ 1282 584
= 9341 762
imp 9342 9277
imp 9340 9343
all 9344
all 9345
spec 9296 112 9307
spec 9346 17 9347
spec 9336 5 9348
spec 9324 1 9349
mp 639 9350 1675
mp 642 9351 1675
mp 645 9352 1675
mp 204 9315 9353
subst 1619 5 1 9354 3108
subst 5031 1 5 9355 5037
refl 9216
law 9357
subst 9235 5 1 9356 9358
= 1 9248
refl 644
law 9361
subst 9360 644 267 1675 9362
subst 9231 644 9216 9359 9363
subst 9230 267 9216 9364 1675
mp 9217 9228 9365
mp 5872 1675 9366
intro 9367
gen 9368
mp 9215 1675 9369
intro 9370
dne 9371
mp 37 1675 9372
intro 9373
gen 9374
mp 662 1675 9375
intro 9376
dne 9377
intro 9378
mp 670 1675 1675
intro 9380
intro 9381
mp 672 1675 9382
intro 9383
dne 9384
mp 670 9379 9385
intro 9386
mp 375 1675 1675
intro 9388
intro 9389
mp 672 1675 9390
intro 9391
dne 9392
mp 375 9387 9393
intro 9394
mp 673 9395 1675
intro 9396
mp 663 1675 1675
intro 9398
intro 9399
mp 665 1675 9400
intro 9401
dne 9402
mp 663 9397 9403
intro 9404
mp 658 1675 1675
intro 9406
intro 9407
mp 665 1675 9408
intro 9409
dne 9410
mp 658 9405 9411
intro 9412
mp 666 9413 1675
intro 9414
intro 9415
gen 9416
gen 9417
gen 9418
gen 9419
mp 679 9213 9420
intro 9421
s 9229
+ 9423 1
= 9424 9229
imp 9425 89
all 9426
imp 9427 89
spec 181 641 1675
+ 9248 1
= 9430 9229
imp 9431 89
all 9432
imp 9433 89
= 9424 9248
imp 9435 89
all 9436
imp 9437 89
+ 6359 267
s 9439
+ 9440 1
* 861 17
+ 9442 127
= 9441 9443
imp 9444 89
all 9445
imp 9446 89
+ 9443 1
= 9448 5
imp 9449 89
all 9450
imp 9451 89
= 9441 5
imp 9453 89
all 9454
imp 9455 89
imp 9452 9456
imp 9447 9457
* 1281 127
+ 9459 584
s 9460
+ 9461 1
= 9462 17
imp 9463 89
all 9464
imp 9465 89
= 9462 5
imp 9467 89
all 9468
imp 9469 89
imp 108 9470
imp 9466 9471
all 9472
s 641
spec 125 9474 1675
spec 9473 644 9475
spec 9458 641 9476
+ 5996 635
+ 9478 1
= 9479 9248
imp 9480 89
all 9481
imp 9482 89
= 9424 9478
imp 9484 89
all 9485
imp 9486 89
+ 6359 861
= 9441 9488
imp 9489 89
all 9490
imp 9491 89
+ 9488 1
= 9493 5
imp 9494 89
all 9495
imp 9496 89
imp 9497 9456
imp 9492 9498
+ 640 633
spec 9473 9500 9475
spec 9499 644 9501
+ 5996 633
+ 9503 1
= 9504 9478
imp 9505 89
all 9506
imp 9507 89
= 9424 9503
imp 9509 89
all 9510
imp 9511 89
+ 6359 635
= 9441 9513
imp 9514 89
all 9515
imp 9516 89
+ 9513 1
= 9518 5
imp 9519 89
all 9520
imp 9521 89
imp 9522 9456
imp 9517 9523
+ 640 371
spec 9473 9525 9475
spec 9524 9500 9526
= 9474 9525
= 9423 1
imp 9529 9456
spec 110 9474 1675
spec 9530 9525 9531
= 1 9503
addS 640 112
law 9534
refl 9525
law 9536
subst 9533 9525 9474 9535 9537
mp 9528 9532 9538
mp 9512 9527 9539
+ 5996 1
= 9541 5996
imp 9542 89
all 9543
imp 9544 89
+ 6359 1
= 9546 6359
imp 9547 89
all 9548
imp 9549 89
+ 6359 5
= 9518 9551
imp 9552 89
all 9553
imp 9554 89
imp 1774 9555
imp 9550 9556
+ 9459 1
= 9558 9459
imp 9559 89
all 9560
imp 9561 89
+ 9459 17
+ 9563 1
+ 9459 5
= 9564 9565
imp 9566 89
all 9567
imp 9568 89
imp 108 9569
imp 9562 9570
all 9571
+ 7468 1
= 9573 112
imp 9574 89
all 9575
imp 9576 89
+ 7468 17
+ 9578 1
= 9579 135
imp 9580 89
all 9581
imp 9582 89
imp 108 9583
imp 9577 9584
all 9585
all 9586
spec 144 640 1675
spec 9587 640 9588
spec 9572 371 9589
spec 9557 633 9590
spec 92 640 1675
mp 9545 9591 9592
mp 639 9593 1675
mp 9508 9540 9594
mp 9487 9502 9595
+ 1016 1
= 9597 9248
imp 9598 89
all 9599
imp 9600 89
= 9479 1016
imp 9602 89
all 9603
imp 9604 89
= 9493 9442
imp 9606 89
all 9607
imp 9608 89
+ 9442 1
= 9610 5
imp 9611 89
all 9612
imp 9613 89
imp 9614 9497
imp 9609 9615
+ 9459 1281
+ 9617 1
= 9618 17
imp 9619 89
all 9620
imp 9621 89
= 9618 5
imp 9623 89
all 9624
imp 9625 89
imp 108 9626
imp 9622 9627
all 9628
spec 125 9500 1675
spec 9629 643 9630
spec 9616 644 9631
* 635 168
+ 9633 1
= 9634 1016
imp 9635 89
all 9636
imp 9637 89
= 9479 9633
imp 9639 89
all 9640
imp 9641 89
* 861 371
= 9493 9643
imp 9644 89
all 9645
imp 9646 89
+ 9643 1
= 9648 5
imp 9649 89
all 9650
imp 9651 89
imp 9652 9497
imp 9647 9653
* 633 6
spec 9629 9655 9630
spec 9654 643 9656
= 9500 9655
= 9478 1
imp 9659 9497
spec 110 9500 1675
spec 9660 9655 9661
= 1 9633
mulS 633 5
law 9664
refl 9655
law 9666
subst 9663 9655 9500 9665 9667
mp 9658 9662 9668
mp 9642 9657 9669
= 9648 1169
imp 9671 89
all 9672
imp 9673 89
imp 6192 9674
imp 6358 9675
= 3952 1281
imp 9677 89
all 9678
imp 9679 89
* 1281 17
+ 9681 1
= 9682 1282
imp 9683 89
all 9684
imp 9685 89
imp 108 9686
imp 9680 9687
all 9688
= 7367 112
imp 9690 89
all 9691
imp 9692 89
* 2201 17
+ 9694 1
= 9695 148
imp 9696 89
all 9697
imp 9698 89
imp 108 9699
imp 9693 9700
all 9701
all 9702
spec 157 633 1675
spec 9703 633 9704
spec 9689 6 9705
spec 9676 1 9706
mp 6354 9707 6392
mp 186 9708 1675
mp 9638 9670 9709
mp 9605 9632 9710
= 644 644
spec 9599 17 1675
mp 9712 9713 9362
intro 9714
mp 9601 9711 9715
mp 9483 9596 9716
mp 9438 9477 9717
= 644 641
= 9248 1
imp 9720 9452
spec 110 644 1675
spec 9721 641 9722
= 1 9229
refl 641
law 9725
subst 9724 641 267 1675 9726
subst 9720 267 641 9727 1675
mp 9719 9723 9728
mp 9434 9718 9729
mp 9428 9429 9730
intro 9731
imp 204 89
spec 631 1 1675
spec 630 5 9734
mp 9733 9735 1675
mp 186 9732 9736
intro 9737
dne 9738
intro 9739
intro 9740
intro 9741
gen 9742
gen 9743
gen 9744
gen 9745
gen 9746
gen 9747
mp 654 9422 9748
intro 9749
imp 5031 89
spec 210 1 1675
spec 209 5 9752
imp 360 352
spec 206 5 1675
spec 9754 1 9755
mp 200 9756 1675
mp 204 9753 9757
imp 2017 121
spec 110 5 1675
spec 9759 1 9760
subst 5031 1 5 1675 5037
mp 104 9761 9762
mp 108 1675 9763
intro 9764
mp 9751 9758 9765
intro 9766
gen 9767
gen 9768
mp 632 9750 9769
intro 9770
+ 5 258
= 9772 127
spec 8607 258 1675
* 5 500
+ 17 9775
= 9776 1
= 25 42
spec 15 5 1675
spec 9778 258 9779
subst 9777 259 127 9188 9780
mp 9773 9774 9781
intro 9782
mp 8609 1675 9783
intro 9784
gen 9785
mp 262 9180 9786
intro 9787
dne 9788
intro 9789
gen 9790
gen 9791
gen 9792
gen 9793
mp 629 9771 9794
intro 9795
= 7 127
imp 9797 89
all 9798
imp 9799 89
* 6 267
s 9801
* 9802 1
* 8453 17
s 9804
= 9803 9805
imp 9806 89
all 9807
imp 9808 89
imp 9800 9809
all 9810
imp 9811 89
all 9812
imp 204 440
imp 317 9814
all 9815
* 6 584
s 9817
* 9818 1
* 7067 17
s 9820
= 9819 9821
imp 9822 89
all 9823
imp 9824 89
imp 495 9825
all 9826
imp 9827 89
all 9828
imp 9829 89
imp 9816 9830
imp 432 9831
spec 514 17 1675
spec 9832 5 9833
mp 565 9834 1675
mp 572 9835 1675
+ 8458 112
= 5 9837
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 9043 9842
imp 9843 89
imp 771 8103
imp 755 9845
all 9846
all 9847
imp 9848 89
imp 9844 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
s 9182
* 499 267
+ 9856 17
* 9855 9857
+ 267 9858
= 9859 534
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 532 9864
imp 9865 89
* 8484 112
s 9867
* 8483 591
+ 9869 127
* 9868 9870
+ 591 9871
= 9872 593
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
imp 590 9877
imp 9878 89
imp 600 9879
imp 583 9880
all 9881
all 9882
imp 9883 89
imp 9866 9884
imp 9885 89
s 390
* 252 127
+ 9888 5
* 9887 9889
+ 127 9890
spec 9852 9891 1675
= 25 499
imp 9893 89
all 9894
imp 9895 89
imp 121 7295
spec 175 5 1675
spec 9897 252 9898
= 128 499
imp 9900 89
all 9901
imp 9902 89
imp 1979 121
imp 2946 9904
imp 108 707
imp 1314 9906
all 9907
spec 125 5 1675
spec 9908 112 9909
spec 9905 252 9910
mp 2579 9911 1675
+ 6965 1
= 9913 499
imp 9914 89
all 9915
imp 9916 89
= 128 6965
imp 9918 89
all 9919
imp 9920 89
* 51 267
= 1329 9922
imp 9923 89
all 9924
imp 9925 89
+ 9922 1
= 9927 5
imp 9928 89
all 9929
imp 9930 89
imp 9931 1979
imp 9926 9932
imp 108 7900
imp 2682 9934
all 9935
spec 125 112 1675
spec 9936 6487 9937
spec 9933 252 9938
= 112 6487
imp 2584 1979
spec 110 112 1675
spec 9941 6487 9942
= 1 6965
spec 56 112 1675
refl 6487
law 9946
subst 9944 6487 112 9945 9947
mp 9940 9943 9948
mp 9921 9939 9949
= 128 127
imp 9951 89
all 9952
imp 9953 89
= 304 371
imp 9955 89
all 9956
imp 9957 89
= 304 633
imp 9959 89
all 9960
imp 9961 89
= 9927 640
imp 9963 89
all 9964
imp 9965 89
imp 1979 9966
imp 9962 9967
= 304 635
imp 9969 89
all 9970
imp 9971 89
+ 2539 1
= 9973 1016
imp 9974 89
all 9975
imp 9976 89
imp 108 9977
imp 9972 9978
all 9979
= 9973 148
imp 9981 89
all 9982
imp 9983 89
imp 108 9984
imp 565 9985
all 9986
all 9987
spec 157 51 1675
spec 9988 168 9989
spec 9980 112 9990
spec 9968 112 9991
spec 308 17 1675
mp 9958 9992 9993
spec 92 112 1675
mp 9954 9994 9995
mp 9917 9950 9996
mp 9903 9912 9997
mp 9896 9899 9998
mp 532 1675 9999
* 1 9889
+ 10001 127
* 10002 253
+ 10003 5
= 9891 10004
spec 9861 10002 1675
s 542
* 10007 9857
+ 267 10008
* 1 9857
+ 10010 267
* 10011 500
+ 10012 17
= 10009 10013
s 9044
* 8452 584
+ 10016 5
* 10015 10017
+ 584 10018
* 1 10017
+ 10020 584
* 10021 8453
+ 10022 5
= 10019 10023
all 10024
s 9067
* 8483 17
+ 10027 5
* 10026 10028
+ 17 10029
* 1 10028
+ 10031 17
* 10032 8484
+ 10033 5
= 10030 10034
all 10035
all 10036
spec 527 252 1675
spec 10037 127 10038
spec 10025 5 10039
spec 10014 1 10040
mp 10005 10006 10041
intro 10042
mp 9863 10000 10043
intro 10044
mp 9866 1675 10045
= 9122 9871
imp 10047 89
all 10048
imp 10049 89
* 7630 1
= 10051 5
imp 10052 89
all 10053
imp 10054 89
+ 762 5
= 10056 7667
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 7666 10061
imp 10062 89
imp 10055 10063
imp 7674 10064
+ 10016 112
* 9805 10066
= 169 7676
imp 10068 89
all 10069
imp 10070 89
+ 7681 17
= 795 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10071 10077
imp 10078 89
* 7676 1
= 10080 5
imp 10081 89
all 10082
imp 10083 89
+ 795 5
= 10085 10072
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
imp 10071 10090
imp 10091 89
imp 10084 10092
imp 10079 10093
all 10094
= 169 8220
imp 10096 89
all 10097
imp 10098 89
+ 8225 17
= 1234 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
imp 10099 10105
imp 10106 89
* 8220 1
= 10108 5
imp 10109 89
all 10110
imp 10111 89
+ 1234 5
= 10113 10100
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 10099 10118
imp 10119 89
imp 10112 10120
imp 10107 10121
all 10122
all 10123
= 1496 534
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
imp 532 10129
imp 10130 89
+ 1496 5
= 10132 534
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
imp 532 10137
imp 10138 89
imp 546 10139
imp 10131 10140
all 10141
all 10142
all 10143
spec 560 584 1675
spec 10144 267 10145
spec 10124 5 10146
spec 10095 1 10147
spec 10065 10067 10148
mp 600 10149 1675
= 9122 9868
imp 10151 89
all 10152
imp 10153 89
* 861 591
s 10155
* 10156 127
s 10157
= 10051 10158
imp 10159 89
all 10160
imp 10161 89
* 10158 5
= 10051 10163
imp 10164 89
all 10165
imp 10166 89
imp 10162 10167
= 10080 17
imp 10169 89
all 10170
imp 10171 89
= 10080 69
imp 10173 89
all 10174
imp 10175 89
imp 10172 10176
all 10177
spec 337 9802 1675
spec 10178 9805 10179
spec 10168 10066 10180
= 7 584
imp 10182 89
all 10183
imp 10184 89
* 6 591
s 10186
* 10187 1
= 10188 10158
imp 10189 89
all 10190
imp 10191 89
imp 10185 10192
spec 10193 5 1675
mp 583 10194 1675
mp 10154 10181 10195
mp 10050 10150 10196
intro 10197
intro 10198
gen 10199
gen 10200
mp 9883 10046 10201
intro 10202
mp 9886 9892 10203
intro 10204
mp 9854 1675 10205
intro 10206
gen 10207
mp 9813 9836 10208
intro 10209
dne 10210
intro 10211
intro 10212
intro 10213
gen 10214
gen 10215
gen 10216
gen 10217
mp 624 9796 10218
intro 10219
mp 532 1675 1675
intro 10221
intro 10222
mp 540 1675 10223
intro 10224
dne 10225
mp 532 1675 10226
mp 538 1675 1675
intro 10228
intro 10229
mp 540 1675 10230
intro 10231
dne 10232
+ 584 17
= 10234 9837
imp 10235 89
all 10236
imp 10237 89
= 9044 17
imp 10239 89
all 10240
+ 591 112
+ 8489 127
= 10242 10243
imp 10244 89
all 10245
imp 10246 89
* 8 8453
+ 10248 112
= 10234 10249
spec 10245 8 1675
* 18 8484
+ 10252 127
= 5345 10253
* 5 8453
+ 10255 112
= 1 591
refl 584
law 10258
subst 10257 584 10256 1675 10259
* 17 8484
+ 10261 127
+ 10262 1
= 10263 10253
* 8484 5
= 1 10265
refl 9044
law 10267
subst 10266 9044 17 1675 10268
subst 1676 17 9044 10269 5882
+ 10262 10265
= 10271 1
* 1 4400
* 5 4400
+ 268 112
+ 10274 10275
+ 5 10276
+ 4391 10277
+ 10273 10278
+ 1 10279
= 1 10253
= 10253 1
+ 10274 268
+ 5 10283
+ 4391 10284
+ 10273 10285
+ 1 10286
+ 10287 112
* 267 584
* 5 10289
* 17 10289
+ 10291 5873
+ 17 10292
+ 922 10293
+ 10290 10294
+ 5 10295
+ 10296 127
= 10297 1
+ 10286 112
+ 1 10299
+ 10295 127
+ 5 10301
= 10302 8
= 10301 1
+ 10285 112
+ 10273 10305
+ 10294 127
+ 10290 10307
+ 10290 1
= 10308 10309
= 10307 1
+ 10284 112
+ 4391 10312
+ 10293 127
+ 922 10314
+ 922 1
= 10315 10316
= 10314 1
+ 10283 112
+ 5 10319
+ 10292 127
+ 17 10321
= 10322 25
+ 10292 1
+ 5873 1
+ 10291 10325
= 10324 10326
* 584 591
* 112 10328
+ 10329 5
+ 10330 1
+ 10329 8
= 10331 10332
all 10333
spec 23 10274 1675
spec 10334 268 10335
spec 10327 112 10336
refl 10320
law 10338
subst 10323 10319 10276 10337 10339
+ 10293 1
+ 17 10324
= 10341 10342
+ 112 8
= 159 10344
all 10345
spec 23 5 1675
spec 10346 10283 10347
spec 10343 112 10348
subst 10318 10320 10277 10340 10349
refl 10313
law 10351
subst 10317 10312 10277 10350 10352
+ 10294 1
+ 922 10341
= 10354 10355
+ 3718 5
+ 10357 1
+ 3718 8
= 10358 10359
all 10360
spec 23 4391 1675
spec 10361 10284 10362
spec 10356 112 10363
subst 10311 10313 10278 10353 10364
refl 10306
law 10366
subst 10310 10305 10278 10365 10367
+ 10295 1
+ 10290 10354
= 10369 10370
* 17 10328
+ 10372 5
+ 10373 1
+ 10372 8
= 10374 10375
all 10376
spec 23 10273 1675
spec 10377 10285 10378
spec 10371 112 10379
subst 10304 10306 10279 10368 10380
refl 10300
law 10382
subst 10303 10299 10279 10381 10383
+ 10296 1
+ 5 10369
= 10385 10386
spec 23 1 1675
spec 22 10286 10388
spec 10387 112 10389
subst 10298 10300 10280 10384 10390
= 10253 9218
= 10252 1
+ 4400 267
+ 51 10394
* 13 10395
+ 5 17
+ 10289 584
+ 51 10398
* 10397 10399
= 10400 1
+ 10273 4391
+ 1 10402
+ 10403 10284
+ 10290 922
+ 5 10405
+ 10406 10293
= 10407 1
+ 10402 10284
+ 1 10409
+ 10405 10293
+ 5 10411
= 10412 8
+ 10405 1
+ 10290 10316
= 10414 10415
spec 10377 4391 10378
spec 10416 10284 10417
refl 10410
law 10419
subst 10413 10409 10286 10418 10420
+ 10406 1
+ 5 10414
= 10422 10423
spec 22 10402 10388
spec 10424 10284 10425
subst 10408 10410 10287 10421 10426
* 1 10395
* 5 10395
+ 10428 10429
* 5 10399
* 17 10399
+ 10431 10432
= 10433 1
+ 10403 10429
+ 10406 10432
= 10436 10422
= 10432 1
* 5 51
* 5 10394
+ 10439 10440
* 17 51
* 17 10398
+ 10442 10443
= 10444 1
+ 5 10440
+ 17 10443
= 10447 25
+ 10289 1
* 17 10449
+ 10291 70
= 10450 10451
* 112 8
+ 148 326
= 10453 10454
all 10455
spec 74 5 1675
spec 10456 4400 10457
spec 10452 267 10458
refl 10446
law 10460
subst 10448 10440 10283 10459 10461
+ 1 10443
= 10444 10463
refl 10441
law 10465
subst 10464 10439 5 5039 10466
subst 10445 10446 10284 10462 10467
* 17 304
+ 10442 70
= 10469 10470
spec 10456 51 10457
spec 10471 10394 10472
subst 10438 10441 10284 10468 10473
refl 10435
law 10475
subst 10437 10429 10284 10474 10476
+ 1 10432
= 10433 10478
= 10431 1
* 1 10394
+ 52 10481
* 5 10398
+ 10439 10483
= 10484 1
+ 1 10481
+ 5 10483
= 10487 8
* 5 10449
+ 10290 59
= 10489 10490
spec 74 1 1675
spec 73 4400 10492
spec 10491 267 10493
refl 10486
law 10495
subst 10488 10481 10402 10494 10496
+ 1 10483
= 10484 10498
spec 53 1 1675
refl 10482
law 10501
subst 10499 52 1 10500 10502
subst 10485 10486 10403 10497 10503
* 5 304
+ 10439 59
= 10505 10506
spec 73 51 10492
spec 10507 10394 10508
subst 10480 10482 10403 10504 10509
refl 10430
law 10511
subst 10479 10428 10403 10510 10512
subst 10434 10435 10404 10477 10513
* 10397 1
+ 59 70
= 10515 10516
spec 80 1 1675
spec 79 5 10518
spec 10517 10395 10519
subst 10401 10430 10404 10514 10520
subst 10401 10404 10287 10427 10521
* 13 8453
* 10397 8484
= 10524 10515
= 8484 1
+ 10394 51
+ 10398 51
= 10528 1
+ 51 267
+ 4400 10530
+ 10289 304
+ 51 10449
= 10532 10533
+ 10328 8
+ 10328 1
+ 5 10536
= 10535 10537
all 10538
spec 34 4400 1675
spec 10539 51 10540
spec 10534 267 10541
+ 4400 5388
+ 584 51
+ 10289 10544
= 10545 10449
+ 1 584
= 1488 10547
spec 15 267 1675
spec 10548 51 10549
refl 10543
law 10551
subst 10546 5388 10530 10550 10552
+ 10398 1
+ 10289 1488
= 10554 10555
+ 10328 5
+ 10557 1
= 10558 10535
all 10559
spec 23 4400 1675
spec 10560 267 10561
spec 10556 51 10562
subst 10529 10543 10531 10553 10563
subst 10529 10531 10395 10542 10564
s 10394
= 1 10528
+ 10394 0
s 10568
+ 10398 0
s 10570
= 10571 193
add0 10394
law 10573
refl 10569
law 10575
subst 10572 10568 10394 10574 10576
addS 10394 0
law 10578
subst 10529 10569 10566 10577 10579
refl 10527
law 10581
subst 10567 10527 10566 10580 10582
= 8484 193
= 8483 1
* 5374 267
* 10530 584
= 10587 1
+ 267 4400
spec 10548 4400 10549
+ 9922 4400
* 51 584
+ 10592 10289
+ 1 10289
= 10593 10594
spec 56 267 1675
refl 10591
law 10597
subst 10595 9922 267 10596 10598
* 10530 1
+ 55 1268
= 10600 10601
+ 51 5
* 10603 1
+ 55 59
= 10604 10605
all 10606
spec 80 51 1675
spec 10607 127 10608
spec 10602 267 10609
subst 10588 10591 10589 10599 10610
subst 10588 10589 10394 10590 10611
= 8483 5125
= 635 1
= 1 5388
= 5388 1
+ 127 0
s 10617
= 4961 193
add0 127
law 10620
refl 10618
law 10622
subst 10619 10617 127 10621 10623
addS 127 0
law 10625
subst 10616 10618 633 10624 10626
refl 5386
law 10628
subst 10615 5386 633 10627 10629
subst 10614 5386 5374 5391 10630
refl 8452
law 10632
subst 10613 633 5374 10631 10633
subst 10585 10586 10394 10612 10634
refl 8453
law 10636
subst 10584 8452 10394 10635 10637
subst 10526 10566 10527 10583 10638
subst 10526 10527 10395 10565 10639
refl 10523
law 10641
subst 10525 8453 10395 10640 10642
= 10252 8489
spec 9778 1 9779
refl 10248
law 10646
subst 10644 8 13 10645 10647
subst 10393 10523 10396 10643 10648
subst 10393 10396 10287 10522 10649
refl 10249
law 10651
subst 10392 10248 10287 10650 10652
subst 10282 10288 10280 10391 10653
subst 10281 10249 10280 10654 10652
+ 10277 10403
+ 5873 127
+ 10291 10657
+ 17 10658
+ 10659 10406
= 10660 1
+ 4391 10276
+ 10273 10662
+ 1 10663
+ 5 10664
+ 922 10658
+ 10290 10666
+ 5 10667
+ 17 10668
= 10669 1
+ 5 10663
+ 1 10671
+ 17 10667
+ 5 10673
= 10674 8
= 10673 1
+ 5 10662
+ 10273 10677
+ 17 10666
+ 10290 10679
= 10680 10309
+ 17 10316
+ 922 25
= 10682 10683
+ 5 113
= 10344 10685
all 10686
spec 34 5 1675
spec 10687 4391 10688
spec 10684 10276 10689
refl 10678
law 10691
subst 10681 10677 10278 10690 10692
+ 17 10309
+ 10290 25
= 10694 10695
spec 10687 10273 10688
spec 10696 10662 10697
subst 10676 10678 10279 10693 10698
refl 10672
law 10700
subst 10675 10671 10279 10699 10701
spec 10687 1 10688
spec 32 10663 10703
subst 10670 10672 10280 10702 10704
+ 10276 10403
+ 5 10706
+ 10658 10406
+ 17 10708
= 10709 25
= 10708 1
+ 4391 10275
+ 10273 10712
+ 1 10713
+ 10274 10714
+ 922 10657
+ 10290 10716
+ 5 10717
+ 10291 10718
= 10719 1
+ 10274 10713
+ 1 10721
+ 10291 10717
+ 5 10723
= 10724 8
= 10723 1
+ 10274 10712
+ 10273 10727
+ 10291 10716
+ 10290 10729
= 10730 10309
+ 10291 10316
+ 10291 1
+ 922 10733
= 10732 10734
+ 10329 1
+ 5 10736
= 10332 10737
all 10738
spec 34 10274 1675
spec 10739 4391 10740
spec 10735 10275 10741
refl 10728
law 10743
subst 10731 10727 10662 10742 10744
+ 10291 10309
+ 10290 10733
= 10746 10747
spec 10739 10273 10740
spec 10748 10712 10749
subst 10726 10728 10663 10745 10750
refl 10722
law 10752
subst 10725 10721 10663 10751 10753
+ 10291 8
+ 5 10733
= 10755 10756
spec 10739 1 10740
spec 10757 10713 10758
subst 10720 10722 10664 10754 10759
+ 10275 10403
+ 10274 10761
+ 10657 10406
+ 10291 10763
= 10764 10733
= 10763 1
+ 4391 112
+ 10273 10767
+ 1 10768
+ 268 10769
+ 922 127
+ 10290 10771
+ 5 10772
+ 5873 10773
= 10774 1
+ 268 10768
+ 1 10776
+ 5873 10772
+ 5 10778
= 10779 8
= 10778 1
+ 268 10767
+ 10273 10782
+ 5873 10771
+ 10290 10784
= 10785 10309
+ 5873 10316
+ 922 10325
= 10787 10788
+ 6687 8
+ 6687 1
+ 5 10791
= 10790 10792
all 10793
spec 34 268 1675
spec 10794 4391 10795
spec 10789 112 10796
refl 10783
law 10798
subst 10786 10782 10712 10797 10799
+ 5873 10309
+ 10290 10325
= 10801 10802
spec 10794 10273 10795
spec 10803 10767 10804
subst 10781 10783 10713 10800 10805
refl 10777
law 10807
subst 10780 10776 10713 10806 10808
+ 5873 8
+ 5 10325
= 10810 10811
spec 10794 1 10795
spec 10812 10768 10813
subst 10775 10777 10714 10809 10814
+ 112 10403
+ 268 10816
+ 127 10406
+ 5873 10818
= 10819 10325
= 10818 1
+ 112 10402
+ 1 10822
+ 127 10405
+ 5 10824
= 10825 8
= 10824 1
+ 112 4391
+ 10273 10828
+ 127 922
+ 10290 10830
= 10831 10309
= 128 9218
spec 15 112 1675
spec 10833 4391 10834
refl 10829
law 10836
subst 10832 10828 10767 10835 10837
+ 127 10309
+ 10290 128
= 10839 10840
+ 267 8
+ 5 1329
= 10842 10843
all 10844
spec 34 112 1675
spec 10845 10273 10846
spec 10841 4391 10847
subst 10827 10829 10768 10838 10848
refl 10823
law 10850
subst 10826 10822 10768 10849 10851
spec 10845 1 10846
spec 5381 10402 10853
subst 10821 10823 10769 10852 10854
refl 10817
law 10856
subst 10820 10816 10769 10855 10857
+ 10657 1
+ 5873 128
= 10859 10860
+ 6687 5
+ 10862 1
= 10863 10790
all 10864
spec 23 268 1675
spec 10865 112 10866
spec 10861 10403 10867
subst 10766 10817 10770 10858 10868
subst 10766 10770 10714 10815 10869
refl 10762
law 10871
subst 10765 10761 10714 10870 10872
+ 10658 1
+ 10291 10859
= 10874 10875
spec 10334 10275 10335
spec 10876 10403 10877
subst 10711 10762 10715 10873 10878
subst 10711 10715 10664 10760 10879
refl 10707
law 10881
subst 10710 10706 10664 10880 10882
+ 10659 1
+ 17 10874
= 10884 10885
spec 10346 10276 10347
spec 10886 10403 10887
subst 10661 10707 10665 10883 10888
subst 10661 10665 10280 10705 10889
+ 10277 9044
+ 10659 10265
= 10892 10884
= 10265 1
* 10395 1
* 10399 5
= 10896 1
* 10394 1
+ 55 10898
* 10398 5
+ 233 10900
= 10901 1
+ 1 10898
+ 5 10900
= 10904 8
= 10900 1
+ 4450 1268
* 10289 5
+ 10908 6610
= 10909 1
+ 10273 1268
+ 10290 6610
= 10912 10309
= 1539 5125
spec 66 267 1675
spec 10914 1 10915
refl 10911
law 10917
subst 10913 1268 4391 10916 10918
+ 1 6610
= 10909 10920
= 10908 1
* 127 4391
* 267 922
= 10924 1
* 3147 267
* 268 1
* 5 1268
= 10927 10928
spec 85 127 5255
spec 10929 267 10930
* 1413 267
* 4431 584
= 10933 5125
spec 4392 1 4393
refl 10932
law 10936
subst 10934 1413 3147 10935 10937
= 1 10933
spec 6614 1 6615
spec 4434 267 10940
subst 10939 10932 10923 10941 10937
subst 10925 10932 10926 10938 10942
subst 10925 10926 10273 10931 10943
* 267 6610
= 10945 1268
refl 4451
law 10947
subst 10946 1268 4391 10916 10948
* 10289 1
* 267 1539
= 10950 10951
spec 6614 267 6615
spec 10952 1 10953
subst 10922 4451 10923 10949 10954
subst 10922 10923 10273 10944 10955
refl 10907
law 10957
subst 10921 4450 10273 10956 10958
subst 10910 10911 10402 10919 10959
* 10398 1
+ 10950 1539
= 10961 10962
* 10557 1
* 10328 1
+ 10965 59
= 10964 10966
all 10967
spec 80 4400 1675
spec 10968 267 10969
spec 10963 1 10970
subst 10906 10907 10402 10960 10971
refl 10903
law 10973
subst 10905 10898 10402 10972 10974
+ 1 10900
= 10901 10976
spec 56 1 1675
refl 10899
law 10979
subst 10977 55 1 10978 10980
subst 10902 10903 10403 10975 10981
* 10399 1
+ 55 10961
= 10983 10984
spec 10607 10394 10608
spec 10985 1 10986
subst 10897 10899 10403 10982 10987
= 10265 64
subst 10989 8453 10395 10640 10268
subst 10894 10895 10403 10988 10990
refl 10891
law 10992
subst 10893 9044 10403 10991 10993
+ 1 10265
= 10271 10995
= 10262 1
= 10262 9218
= 10261 1
= 10261 70
refl 10255
law 11001
subst 11000 8453 10395 10640 11002
subst 10999 10429 10284 10474 11003
refl 10256
law 11005
subst 10998 10255 10284 11004 11006
subst 10997 10312 10277 10350 11007
+ 10256 9044
refl 11009
law 11010
subst 10996 10256 10277 11008 11011
subst 10272 10891 10656 10994 11012
subst 10272 10656 10280 10890 11013
subst 10272 10280 10249 10655 11014
subst 10264 9044 17 10270 11015
subst 10254 10256 584 10260 11016
mp 10250 10251 11017
intro 11018
mp 10247 1675 11019
intro 11020
gen 11021
mp 10241 1675 11022
intro 11023
dne 11024
mp 10238 1675 11025
intro 11026
gen 11027
mp 537 10233 11028
intro 11029
dne 11030
mp 551 10227 11031
intro 11032
intro 11033
intro 11034
gen 11035
gen 11036
gen 11037
gen 11038
gen 11039
mp 561 10220 11040
intro 11041
+ 4385 17
* 738 11043
+ 112 11044
= 11045 1
* 1 4408
* 1 3724
* 112 112
* 17 11049
* 1 11050
+ 17 3724
+ 5 11052
+ 11051 11053
+ 11048 11054
+ 11047 11055
+ 64 11056
* 5 11043
+ 11058 112
* 11059 633
+ 11060 17
= 1 11061
= 11061 1
+ 11051 11052
+ 11048 11064
+ 11047 11065
+ 64 11066
+ 11067 5
* 5 4387
* 127 127
* 112 11070
* 5 11071
+ 112 4396
+ 11072 11073
+ 4397 11074
+ 11069 11075
+ 3491 11076
+ 11077 17
= 11078 1
+ 11066 5
+ 64 11080
+ 11076 17
+ 3491 11082
+ 3491 1
= 11083 11084
= 11082 1
+ 11065 5
+ 11047 11087
+ 11075 17
+ 11069 11089
+ 11069 1
= 11090 11091
= 11089 1
+ 11064 5
+ 11048 11094
+ 11074 17
+ 4397 11096
+ 4397 1
= 11097 11098
= 11096 1
+ 11052 5
+ 11051 11101
+ 11073 17
+ 11072 11103
+ 11072 1
= 11104 11105
= 11103 1
+ 5 3724
+ 17 11108
+ 112 25
+ 17 113
= 11110 11111
spec 5382 5 5383
spec 11112 3724 11113
+ 3724 5
+ 17 11115
+ 4396 17
+ 112 11117
= 11118 113
+ 4396 1
+ 1 4396
= 11120 11121
spec 15 3724 1675
spec 11122 5 11123
refl 11116
law 11125
subst 11119 11115 11108 11124 11126
+ 11073 1
+ 112 11120
= 11128 11129
spec 5401 3724 5402
spec 11130 5 11131
subst 11107 11116 11109 11127 11132
subst 11107 11109 11053 11114 11133
refl 11102
law 11135
subst 11106 11101 11053 11134 11136
+ 11074 1
+ 11072 11128
= 11138 11139
* 267 267
* 127 11141
* 17 11142
+ 11143 5
+ 11144 1
+ 11143 8
= 11145 11146
all 11147
spec 23 11051 1675
spec 11148 11052 11149
spec 11140 5 11150
subst 11100 11102 11054 11137 11151
refl 11095
law 11153
subst 11099 11094 11054 11152 11154
+ 11075 1
+ 4397 11138
= 11156 11157
* 17 4400
+ 11159 5
+ 11160 1
+ 11159 8
= 11161 11162
all 11163
spec 23 11048 1675
spec 11164 11064 11165
spec 11158 5 11166
subst 11093 11095 11055 11155 11167
refl 11088
law 11169
subst 11092 11087 11055 11168 11170
+ 11076 1
+ 11069 11156
= 11172 11173
* 17 869
+ 11175 5
+ 11176 1
+ 11175 8
= 11177 11178
all 11179
spec 23 11047 1675
spec 11180 11065 11181
spec 11174 5 11182
subst 11086 11088 11056 11171 11183
refl 11081
law 11185
subst 11085 11080 11056 11184 11186
+ 11077 1
+ 3491 11172
= 11188 11189
+ 11115 1
+ 3724 8
= 11191 11192
all 11193
spec 23 64 1675
spec 11194 11066 11195
spec 11190 5 11196
subst 11079 11081 11057 11187 11197
= 11061 42
= 11060 1
+ 11048 17
+ 64 11201
* 11202 5318
+ 4397 112
+ 3491 11204
* 11205 5374
= 11206 1
+ 64 11047
+ 11208 11065
+ 3491 11069
+ 11210 1
+ 3491 11091
= 11211 11212
spec 11194 11047 11195
spec 11213 11065 11214
* 64 5318
* 11201 5318
+ 11216 11217
* 3491 5374
* 11204 5374
+ 11219 11220
= 11221 1
+ 11208 11217
+ 11210 11220
= 11224 11211
= 11220 1
+ 11048 11051
+ 11227 11052
+ 4397 11072
+ 11229 1
+ 4397 11105
= 11230 11231
spec 11164 11051 11165
spec 11232 11052 11233
* 11048 5318
* 17 5318
+ 11235 11236
* 4397 5374
* 112 5374
+ 11238 11239
= 11240 1
+ 11227 11236
+ 11229 11239
= 11243 11230
= 11239 1
+ 10442 3724
* 112 51
+ 11247 4396
= 11248 11121
spec 53 17 1675
refl 11246
law 11251
subst 11249 10442 17 11250 11252
* 112 304
+ 11247 326
= 11254 11255
* 127 8
+ 1986 1413
= 11257 11258
all 11259
spec 74 17 1675
spec 11260 51 11261
spec 11256 112 11262
subst 11245 11246 11052 11253 11263
refl 11242
law 11265
subst 11244 11236 11052 11264 11266
+ 1 11239
= 11240 11268
= 11238 1
* 11048 51
* 11048 112
+ 11271 11272
* 4397 51
* 4397 127
+ 11274 11275
= 11276 1
+ 11048 11272
+ 4397 11275
= 11279 11098
= 11275 1
* 3724 112
* 1 11282
* 4396 127
* 5 11284
= 11285 59
* 4396 1
* 112 1413
= 11287 11288
all 5266
spec 86 17 1675
spec 11290 112 11291
spec 11289 112 11292
refl 11283
law 11294
subst 11286 11282 11050 11293 11295
* 4397 1
* 5 11287
= 11297 11298
spec 85 3724 5255
spec 11299 112 11300
subst 11281 11283 11051 11296 11301
refl 11278
law 11303
subst 11280 11272 11051 11302 11304
+ 1 11275
= 11276 11306
spec 53 11048 1675
refl 11273
law 11309
subst 11307 11271 11048 11308 11310
subst 11277 11278 11227 11305 11311
* 4397 304
+ 11274 11297
= 11313 11314
* 11159 8
* 11159 5
* 11159 1
+ 11317 11318
= 11316 11319
all 11320
spec 74 11048 1675
spec 11321 51 11322
spec 11315 112 11323
subst 11270 11273 11227 11312 11324
refl 11237
law 11326
subst 11269 11235 11227 11325 11327
subst 11241 11242 11228 11267 11328
* 11204 1
+ 11297 326
= 11330 11331
* 11160 1
+ 11318 59
= 11333 11334
all 11335
spec 80 11048 1675
spec 11336 17 11337
spec 11332 5318 11338
subst 11226 11237 11228 11329 11339
subst 11226 11228 11065 11234 11340
refl 11223
law 11342
subst 11225 11217 11065 11341 11343
+ 1 11220
= 11221 11345
= 11219 1
* 64 51
* 64 112
+ 11348 11349
* 3491 51
* 3491 127
+ 11351 11352
= 11353 1
+ 64 11349
+ 3491 11352
= 11356 11084
* 3491 1
* 5 70
= 11358 11359
spec 85 5 5255
spec 11360 112 11361
refl 11355
law 11363
subst 11357 11349 11047 11362 11364
+ 1 11352
= 11353 11366
spec 53 64 1675
refl 11350
law 11369
subst 11367 11348 64 11368 11370
subst 11354 11355 11208 11365 11371
* 3491 304
+ 11351 11358
= 11373 11374
* 3724 8
* 3724 5
* 3724 1
+ 11377 11378
= 11376 11379
all 11380
spec 74 64 1675
spec 11381 51 11382
spec 11375 112 11383
subst 11347 11350 11208 11372 11384
refl 11218
law 11386
subst 11346 11216 11208 11385 11387
subst 11222 11223 11209 11344 11388
* 11205 1
+ 11358 11330
= 11390 11391
* 11115 1
+ 11378 59
= 11393 11394
all 11395
spec 80 64 1675
spec 11396 11201 11397
spec 11392 5318 11398
subst 11207 11218 11209 11389 11399
subst 11207 11209 11067 11215 11400
* 11202 371
* 11205 633
= 11403 11390
= 633 1
spec 10833 51 10834
= 1 5386
= 5386 1
= 10618 193
add0 112
law 11410
refl 5353
law 11412
subst 11409 5072 112 11411 11413
addS 112 0
law 11415
subst 11408 5353 371 11414 11416
refl 5349
law 11418
subst 11407 5349 371 11417 11419
subst 11405 5349 5318 11406 11420
refl 11402
law 11422
subst 11404 371 5318 11421 11423
* 1 633
= 11060 11425
= 11059 1
+ 64 11048
+ 11428 17
+ 3491 4397
+ 11430 1
+ 3491 11098
= 11431 11432
spec 11194 11048 11195
spec 11433 17 11434
= 11059 5345
= 11058 1
* 1 11108
* 5 25
+ 3491 59
= 11439 11440
spec 73 5 10492
spec 11441 3724 11442
= 11058 59
= 11043 1
= 11043 42
spec 4422 17 4423
refl 517
law 11448
subst 11446 421 3724 11447 11449
subst 11445 11115 11108 11124 11450
refl 520
law 11452
subst 11444 517 11108 11451 11453
subst 11437 11438 11428 11443 11454
refl 521
law 11456
subst 11436 520 11428 11455 11457
subst 11427 11429 11202 11435 11458
refl 522
law 11460
subst 11426 521 11202 11459 11461
subst 11200 11402 11203 11424 11462
subst 11200 11203 11067 11401 11463
refl 523
law 11465
subst 11199 522 11067 11464 11466
subst 11063 11068 11057 11198 11467
subst 11062 523 11057 11468 11466
+ 11051 11108
+ 11048 11470
+ 11047 11471
+ 64 11472
+ 17 11473
+ 17 4396
+ 11072 11475
+ 4397 11476
+ 11069 11477
+ 3491 11478
+ 112 11479
= 11480 1
+ 17 11472
+ 64 11482
+ 112 11478
+ 3491 11484
= 11485 11084
= 11484 1
+ 17 11471
+ 11047 11488
+ 112 11477
+ 11069 11490
= 11491 11091
= 11490 1
+ 17 11470
+ 11048 11494
+ 112 11476
+ 4397 11496
= 11497 11098
= 11496 1
+ 11051 11109
+ 112 11475
+ 11072 11501
= 11502 11105
refl 11500
law 11504
subst 11503 11109 11053 11114 11505
+ 112 11105
+ 11072 113
= 11507 11508
spec 5382 11051 5383
spec 11509 11108 11510
subst 11499 11500 11054 11506 11511
refl 11495
law 11513
subst 11498 11494 11054 11512 11514
+ 112 11098
+ 4397 113
= 11516 11517
spec 5382 11048 5383
spec 11518 11470 11519
subst 11493 11495 11055 11515 11520
refl 11489
law 11522
subst 11492 11488 11055 11521 11523
+ 112 11091
+ 11069 113
= 11525 11526
spec 5382 11047 5383
spec 11527 11471 11528
subst 11487 11489 11056 11524 11529
refl 11483
law 11531
subst 11486 11482 11056 11530 11532
+ 112 11084
+ 3491 113
= 11534 11535
spec 5382 64 5383
spec 11536 11472 11537
subst 11481 11483 11057 11533 11538
= 11045 113
= 11044 1
+ 1 1043
+ 51 11542
* 11543 11108
+ 5 4403
+ 51 11545
* 11546 11475
= 11547 1
+ 11047 11227
+ 64 11549
+ 11108 11550
+ 11069 11229
+ 3491 11552
+ 11475 11553
= 11554 1
+ 11051 3724
+ 11048 11556
+ 11047 11557
+ 64 11558
+ 5 11559
+ 11072 4396
+ 4397 11561
+ 11069 11562
+ 3491 11563
+ 17 11564
= 11565 1
+ 5 11558
+ 64 11567
+ 17 11563
+ 3491 11569
= 11570 11084
= 11569 1
+ 5 11557
+ 11047 11573
+ 17 11562
+ 11069 11575
= 11576 11091
= 11575 1
+ 5 11556
+ 11048 11579
+ 17 11561
+ 4397 11581
= 11582 11098
+ 17 11105
+ 11072 25
= 11584 11585
spec 10687 11051 10688
spec 11586 3724 11587
refl 11580
law 11589
subst 11583 11579 11470 11588 11590
+ 17 11098
+ 4397 25
= 11592 11593
spec 10687 11048 10688
spec 11594 11556 11595
subst 11578 11580 11471 11591 11596
refl 11574
law 11598
subst 11577 11573 11471 11597 11599
+ 17 11091
+ 11069 25
= 11601 11602
spec 10687 11047 10688
spec 11603 11557 11604
subst 11572 11574 11472 11600 11605
refl 11568
law 11607
subst 11571 11567 11472 11606 11608
+ 17 11084
+ 3491 25
= 11610 11611
spec 10687 64 10688
spec 11612 11558 11613
subst 11566 11568 11473 11609 11614
+ 3724 11550
+ 5 11616
+ 4396 11553
+ 17 11618
= 11619 25
= 11618 1
+ 3724 11549
+ 64 11622
+ 4396 11552
+ 3491 11624
= 11625 11084
= 11624 1
+ 3724 11227
+ 11047 11628
+ 4396 11229
+ 11069 11630
= 11631 11091
= 11630 1
+ 3724 11051
+ 11048 11634
+ 4396 11072
+ 4397 11636
= 11637 11098
spec 11122 11051 11123
refl 11635
law 11640
subst 11638 11634 11556 11639 11641
+ 4396 11098
+ 4397 11120
= 11643 11644
+ 4400 8
+ 4400 1
+ 5 11647
= 11646 11648
all 11649
spec 34 3724 1675
spec 11650 11048 11651
spec 11645 11051 11652
subst 11633 11635 11557 11642 11653
refl 11629
law 11655
subst 11632 11628 11557 11654 11656
+ 4396 11091
+ 11069 11120
= 11658 11659
spec 11650 11047 11651
spec 11660 11227 11661
subst 11627 11629 11558 11657 11662
refl 11623
law 11664
subst 11626 11622 11558 11663 11665
+ 4396 11084
+ 3491 11120
= 11667 11668
spec 11650 64 11651
spec 11669 11549 11670
subst 11621 11623 11559 11666 11671
refl 11617
law 11673
subst 11620 11616 11559 11672 11674
+ 11475 1
+ 17 11120
= 11676 11677
spec 10346 3724 10347
spec 11678 11550 11679
subst 11555 11617 11560 11675 11680
subst 11555 11560 11473 11615 11681
* 51 11108
* 11542 11108
+ 11683 11684
* 51 11475
* 11545 11475
+ 11686 11687
= 11688 1
+ 11108 11684
+ 11475 11687
= 11691 11676
= 11687 1
+ 11047 11051
+ 11428 11694
+ 11069 11072
+ 11430 11696
= 11697 1
+ 11048 11694
+ 64 11699
+ 4397 11696
+ 3491 11701
= 11702 11084
+ 4397 11091
+ 11069 11098
= 11704 11705
+ 11159 1
+ 5 11707
= 11162 11708
all 11709
spec 34 11048 1675
spec 11710 11047 11711
spec 11706 11051 11712
refl 11700
law 11714
subst 11703 11699 11549 11713 11715
spec 11433 11694 11434
subst 11698 11700 11550 11716 11717
* 1043 11108
+ 11438 11719
* 5 11475
* 4403 11475
+ 11721 11722
= 11723 1
+ 11428 11719
+ 11430 11722
= 11726 11431
= 11722 1
* 1043 5
* 1043 3724
+ 11729 11730
* 4403 17
* 4403 4396
+ 11732 11733
= 11734 1
+ 11047 11730
+ 11069 11733
= 11737 11091
= 11733 1
* 112 3724
* 1 11740
* 127 4396
* 5 11742
= 11743 59
= 11742 1
* 421 112
* 4385 127
= 11747 3147
refl 11746
law 11749
subst 11748 421 3724 11447 11750
= 1 11747
* 4385 1
* 127 326
= 11753 11754
spec 4435 17 4436
spec 11755 112 11756
subst 11752 11746 11740 11757 11750
subst 11745 11746 11282 11751 11758
subst 11745 11282 11050 11293 11759
refl 11741
law 11761
subst 11744 11740 11050 11760 11762
spec 5254 3724 5256
subst 11739 11741 11051 11763 11764
refl 11736
law 11766
subst 11738 11730 11051 11765 11767
+ 1 11733
= 11734 11769
= 11732 1
* 1 148
* 5 146
= 11773 59
refl 11772
law 11775
subst 11774 148 4408 4424 11776
spec 5254 5 5256
subst 11771 11772 11047 11777 11778
refl 11731
law 11780
subst 11770 11729 11047 11779 11781
subst 11735 11736 11694 11768 11782
* 4403 25
+ 11732 5252
= 11784 11785
* 4405 8
* 4405 5
* 4405 1
+ 11788 11789
= 11787 11790
all 11791
spec 74 1043 1675
spec 11792 5 11793
spec 11786 3724 11794
subst 11728 11731 11694 11783 11795
refl 11725
law 11797
subst 11727 11719 11694 11796 11798
+ 1 11722
= 11723 11800
refl 11720
law 11802
subst 11801 11438 11428 11443 11803
subst 11724 11725 11695 11799 11804
* 11545 1
+ 59 5252
= 11806 11807
spec 79 1043 10518
spec 11808 11108 11809
subst 11693 11720 11695 11805 11810
subst 11693 11695 11550 11718 11811
refl 11690
law 11813
subst 11692 11684 11550 11812 11814
+ 1 11687
= 11688 11816
= 11686 1
* 51 3724
+ 233 11819
* 51 4396
+ 2539 11821
= 11822 1
+ 5 11819
+ 17 11821
= 11825 25
spec 56 3724 1675
refl 11824
law 11828
subst 11826 11819 3724 11827 11829
+ 1 11821
= 11822 11831
spec 56 5 1675
refl 11820
law 11834
subst 11832 233 5 11833 11835
subst 11823 11824 11108 11830 11836
* 51 25
+ 2539 55
= 11838 11839
* 51 8
+ 233 55
= 11841 11842
all 11843
spec 74 51 1675
spec 11844 5 11845
spec 11840 3724 11846
subst 11818 11820 11108 11837 11847
refl 11685
law 11849
subst 11817 11683 11108 11848 11850
subst 11689 11690 11551 11815 11851
* 11546 1
+ 55 11806
= 11853 11854
spec 10607 11542 10608
spec 11855 11108 11856
subst 11548 11685 11551 11852 11857
subst 11548 11551 11473 11682 11858
* 11543 517
* 11546 11043
= 11861 11853
refl 11860
law 11863
subst 11862 517 11108 11451 11864
* 1 11043
= 11044 11866
= 738 1
+ 11542 51
+ 11545 51
= 11870 1
+ 51 1043
+ 1 11872
+ 5 304
+ 51 8
= 11874 11875
spec 34 1 1675
spec 33 51 11877
spec 11876 1043 11878
+ 1043 51
+ 1 11880
+ 4403 51
+ 5 11882
= 11883 8
+ 4403 1
+ 1 4403
= 11885 11886
spec 15 1043 1675
spec 11887 51 11888
refl 11881
law 11890
subst 11884 11880 11872 11889 11891
+ 11545 1
+ 5 11885
= 11893 11894
spec 22 1043 10388
spec 11895 51 11896
subst 11871 11881 11873 11892 11897
subst 11871 11873 11543 11879 11898
s 11542
= 1 11870
+ 11542 0
s 11902
+ 11545 0
s 11904
= 11905 193
add0 11542
law 11907
refl 11903
law 11909
subst 11906 11902 11542 11908 11910
addS 11542 0
law 11912
subst 11871 11903 11900 11911 11913
refl 11869
law 11915
subst 11901 11869 11900 11914 11916
= 738 193
= 640 1
* 5318 1
* 5374 5
= 11921 1
+ 55 326
+ 233 1986
= 11924 1
+ 1 326
+ 5 1986
= 11927 8
refl 11926
law 11929
subst 11928 326 1043 5259 11930
+ 1 1986
= 11924 11932
refl 11923
law 11934
subst 11933 55 1 10978 11935
subst 11925 11926 11542 11931 11936
* 5374 1
+ 55 1413
= 11938 11939
spec 10607 112 10608
spec 11940 1 11941
subst 11922 11923 11542 11937 11942
= 640 64
refl 376
law 11945
subst 11944 371 5318 11421 11946
subst 11919 11920 11542 11943 11947
refl 516
law 11949
subst 11918 376 11542 11948 11950
subst 11868 11900 11869 11917 11951
subst 11868 11869 11543 11899 11952
refl 518
law 11954
subst 11867 516 11543 11953 11955
subst 11541 11860 11544 11865 11956
subst 11541 11544 11473 11859 11957
refl 519
law 11959
subst 11540 518 11473 11958 11960
subst 11046 11474 11057 11539 11961
subst 11046 11057 523 11469 11962
gen 11963
gen 11964
gen 11965
gen 11966
mp 528 11042 11967
intro 11968
imp 495 9809
all 11970
imp 11971 89
all 11972
imp 11973 89
imp 204 11974
all 11975
spec 11975 1 1675
spec 92 1 1675
mp 92 11977 11978
intro 11979
imp 375 9809
all 11981
imp 11982 89
all 11983
imp 11984 89
imp 451 11985
imp 11975 11986
all 11987
= 7 0
imp 11989 89
all 11990
imp 11991 89
imp 11992 506
all 11993
imp 11994 89
all 11995
imp 11996 89
imp 97 11997
ind 11975
* 6 112
s 12000
* 12001 1
* 253 0
s 12003
= 12002 12004
imp 12005 89
all 12006
imp 12007 89
imp 11992 12008
all 12009
spec 11995 0 1675
spec 181 1 1675
imp 97 186
imp 251 12013
imp 108 6192
imp 1755 12015
all 12016
spec 125 193 1675
spec 12017 0 12018
spec 12014 1 12019
mp 11992 12020 1675
mp 97 12021 2000
mp 180 12012 12022
intro 12023
dne 12024
intro 12025
gen 12026
mp 12010 12011 12027
intro 12028
intro 12029
mp 11998 11999 12030
spec 9003 5 9004
mp 102 12032 9006
mp 451 12033 1675
mp 204 1675 12034
= 7 633
imp 12036 89
all 12037
imp 12038 89
* 8484 17
s 12040
= 9819 12041
imp 12042 89
all 12043
imp 12044 89
imp 12039 12045
all 12046
imp 12047 89
all 12048
imp 12049 89
* 456 5
= 12051 10015
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
all 12056
= 113 112
imp 12058 89
all 12059
imp 12060 89
* 586 5
= 12062 10026
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 9800 12069
imp 9954 12070
imp 8482 12071
imp 8479 12072
imp 8041 2620
imp 317 12074
all 12075
* 757 5
s 10051
= 12077 12078
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 451 12085
imp 8609 12086
imp 12076 12087
imp 8528 12088
all 12089
= 304 591
imp 12091 89
all 12092
imp 12093 89
imp 436 2676
imp 317 12095
all 12096
* 790 5
* 7750 1
s 12099
= 12098 12100
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 451 12107
imp 447 12108
imp 12097 12109
imp 12094 12110
all 12111
all 12112
spec 472 112 1675
spec 12113 17 12114
spec 12090 17 12115
spec 12073 5 12116
mp 432 12117 1675
mp 443 12118 1675
spec 92 17 1675
mp 12061 12119 12120
mp 812 12121 1675
= 7 635
imp 12123 89
all 12124
imp 12125 89
* 10156 17
s 12127
= 10188 12128
imp 12129 89
all 12130
imp 12131 89
imp 12126 12132
all 12133
imp 12134 89
all 12135
imp 12136 89
= 7 861
imp 12138 89
all 12139
imp 12140 89
* 8753 1
* 8784 17
s 12143
= 12142 12144
imp 12145 89
all 12146
imp 12147 89
imp 12141 12148
all 12149
imp 12150 89
all 12151
imp 12152 89
* 127 12128
+ 12154 17
* 10156 12155
s 12156
= 10188 12157
imp 12158 89
all 12159
imp 12160 89
imp 12126 12161
all 12162
* 17 10015
+ 12164 1
spec 12151 12165 1675
* 790 1
= 12167 5
imp 12168 89
all 12169
imp 12170 89
s 10265
* 9868 12172
* 112 12172
+ 12174 5
* 8484 12175
s 12176
= 1 12157
* 10156 1
s 12179
* 127 12180
+ 12181 1
* 10156 12182
s 12183
* 10158 12180
= 12184 12185
* 8784 1
s 12187
* 5 12188
+ 12189 1
* 8784 12190
s 12191
* 8784 5
s 12193
* 12194 12188
= 12192 12195
all 12196
spec 483 8484 1675
spec 12197 112 12198
spec 12186 5 12199
refl 12177
law 12201
subst 12178 12177 12173 12200 12202
= 1 127
imp 12204 89
* 10158 12128
= 10188 12206
imp 12207 89
all 12208
imp 12209 89
* 8784 267
s 12211
= 12167 12212
imp 12213 89
all 12214
imp 12215 89
* 12212 5
= 12167 12217
imp 12218 89
all 12219
imp 12220 89
imp 12216 12221
= 10108 17
imp 12223 89
all 12224
imp 12225 89
= 10108 69
imp 12227 89
all 12228
imp 12229 89
imp 12226 12230
all 12231
* 193 584
s 12233
spec 337 12234 1675
spec 12232 9868 12235
spec 12222 12172 12236
= 7 267
imp 12238 89
all 12239
imp 12240 89
= 12142 12212
imp 12242 89
all 12243
imp 12244 89
imp 10185 12245
spec 12246 1 1675
spec 209 127 9752
spec 340 1 1675
spec 339 127 12249
mp 12126 12250 1675
mp 2583 12248 12251
mp 12205 12252 1675
mp 12241 12247 12253
mp 10192 12237 12254
mp 12210 1675 12255
intro 12256
* 8784 112
s 12258
* 12212 12259
= 12142 12260
imp 12261 89
all 12262
imp 12263 89
subst 5031 1 127 1675 5037
* 861 762
s 12266
* 12267 1
= 12268 5
imp 12269 89
all 12270
imp 12271 89
* 12172 9868
= 1 12206
* 10158 1
* 1 10158
= 12275 12276
spec 66 9868 1675
spec 12277 12172 12278
refl 12173
law 12280
subst 12274 12173 12273 12279 12281
* 7720 1
= 12283 12128
imp 12284 89
all 12285
imp 12286 89
= 12268 12259
imp 12288 89
all 12289
imp 12290 89
* 12259 5
= 12268 12292
imp 12293 89
all 12294
imp 12295 89
imp 12291 12296
* 1281 795
s 12298
* 12299 1
= 12300 17
imp 12301 89
all 12302
imp 12303 89
= 12300 69
imp 12305 89
all 12306
imp 12307 89
imp 12304 12308
all 12309
spec 337 7691 1675
spec 12310 12172 12311
spec 12297 9868 12312
* 7691 17
= 12314 12172
spec 12285 17 1675
mp 12315 12316 1675
intro 12317
mp 12287 12313 12318
subst 12272 12273 12173 12282 12319
subst 12264 127 1 12265 12320
mp 12210 1675 12321
intro 12322
mp 12205 12257 12323
intro 12324
dne 12325
subst 12171 12173 12177 12203 12326
intro 12327
gen 12328
mp 12163 12166 12329
intro 12330
mp 12153 1675 12331
intro 12332
gen 12333
mp 12054 1675 12334
intro 12335
dne 12336
mp 12137 1675 12337
intro 12338
gen 12339
mp 12057 12122 12340
intro 12341
dne 12342
mp 12050 1675 12343
intro 12344
gen 12345
mp 11973 12035 12346
intro 12347
dne 12348
intro 12349
intro 12350
gen 12351
mp 11988 12031 12352
mp 11976 11980 12353
intro 12354
intro 12355
gen 12356
gen 12357
mp 515 11969 12358
intro 12359
s 148
* 17 12361
+ 12362 5
* 112 12363
s 12364
= 12365 1
* 17 17
* 5 12367
* 1 12368
+ 1364 3491
+ 12369 12370
+ 51 12371
s 421
* 12373 12361
= 1 12374
= 12374 1
+ 51 3491
+ 51 1364
* 12377 12378
+ 51 3724
+ 51 4408
* 12380 12381
= 12382 1
+ 12369 3491
+ 12378 12384
* 5 11050
+ 12386 3724
+ 12381 12387
= 12388 1
+ 1364 12384
+ 51 12390
+ 4408 12387
+ 51 12392
= 12393 304
+ 12386 1
+ 4408 12395
+ 4408 1
+ 12386 12397
= 12396 12398
+ 4387 8
+ 4387 1
+ 5 12401
= 12400 12402
all 12403
spec 34 1364 1675
spec 12404 12369 12405
spec 12399 3491 12406
refl 12391
law 12408
subst 12394 12390 12371 12407 12409
+ 12381 1
+ 51 12397
= 12411 12412
+ 10603 1
= 12414 11875
all 12415
spec 23 51 1675
spec 12416 1364 12417
spec 12413 12384 12418
subst 12389 12391 12372 12410 12419
* 51 12378
* 3491 12378
+ 12421 12422
* 51 12381
* 3724 12381
+ 12424 12425
= 12426 1
+ 12378 12422
+ 12381 12425
= 12429 12411
= 12425 1
+ 3491 12369
+ 3724 1
+ 1 3724
= 12433 12434
spec 15 3491 1675
spec 12435 12369 12436
* 3491 1364
+ 11351 12438
* 3724 51
* 3724 4408
+ 12440 12441
= 12442 1
+ 3491 12438
+ 3724 12441
= 12445 12433
= 12441 1
* 1 12367
* 5 12448
* 5 11049
* 17 12450
= 12451 1
* 64 12367
spec 11360 12367 11361
* 59 12367
* 69 11049
* 1 11049
= 12456 12457
= 70 1364
spec 66 5 1675
spec 12459 1 12460
refl 12455
law 12462
subst 12458 59 64 12461 12463
= 1 12456
spec 4416 1 4417
spec 84 12367 12466
subst 12465 12455 12449 12467 12463
subst 12452 12455 12453 12464 12468
subst 12452 12453 12369 12454 12469
* 17 1364
* 5 12471
* 112 4408
* 17 12473
= 12474 70
= 12473 1
* 1364 17
* 4408 1
* 5 326
= 12478 12479
spec 85 17 5255
spec 12480 17 12481
* 70 17
* 148 112
= 12484 1043
= 326 1043
spec 66 17 1675
spec 12486 1 12487
refl 12483
law 12489
subst 12485 70 1364 12488 12490
= 1 12484
spec 11290 1 11291
spec 4415 17 12493
subst 12492 12483 12471 12494 12490
subst 12476 12483 12477 12491 12495
subst 12476 12477 12448 12482 12496
refl 12472
law 12498
subst 12475 12471 12448 12497 12499
* 17 326
= 11378 12501
spec 4416 17 4417
spec 12502 1364 12503
subst 12447 12472 12449 12500 12504
subst 12447 12449 12369 12470 12505
refl 12444
law 12507
subst 12446 12438 12369 12506 12508
+ 1 12441
= 12442 12510
spec 53 3491 1675
refl 12439
law 12513
subst 12511 11351 3491 12512 12514
subst 12443 12444 12432 12509 12515
* 3724 304
+ 12440 11378
= 12517 12518
* 4396 8
+ 4399 11287
= 12520 12521
all 12522
spec 74 3491 1675
spec 12523 51 12524
spec 12519 1364 12525
subst 12431 12439 12432 12516 12526
subst 12431 12432 12384 12437 12527
refl 12428
law 12529
subst 12430 12422 12384 12528 12530
+ 1 12425
= 12426 12532
= 12424 1
* 51 51
* 51 1364
+ 12535 12536
* 51 4408
+ 12535 12538
= 12539 1
+ 51 12536
+ 51 12538
= 12542 304
spec 56 1364 1675
refl 12541
law 12545
subst 12543 12536 1364 12544 12546
+ 1 12538
= 12539 12548
spec 56 51 1675
refl 12537
law 12551
subst 12549 12535 51 12550 12552
subst 12540 12541 12378 12547 12553
* 51 304
+ 12535 55
= 12555 12556
spec 11844 51 11845
spec 12557 1364 12558
subst 12534 12537 12378 12554 12559
refl 12423
law 12561
subst 12533 12421 12378 12560 12562
subst 12427 12428 12385 12531 12563
* 12380 1
+ 55 11378
= 12565 12566
spec 10607 3491 10608
spec 12567 12378 12568
subst 12383 12423 12385 12564 12569
subst 12383 12385 12372 12420 12570
* 12377 474
* 12380 12361
= 12573 12565
= 12361 1
+ 1364 51
+ 1 4408
= 12397 12577
spec 15 1364 1675
spec 12578 51 12579
s 1364
+ 4408 51
= 1 12582
= 12582 1
+ 1364 0
s 12585
+ 4408 0
s 12587
= 12588 193
add0 1364
law 12590
refl 12586
law 12592
subst 12589 12585 1364 12591 12593
addS 1364 0
law 12595
subst 12584 12586 12581 12594 12596
refl 12576
law 12598
subst 12583 12576 12581 12597 12599
= 12361 193
refl 474
law 12602
subst 12601 70 1364 12488 12603
subst 12575 12581 12576 12600 12604
subst 12575 12576 12378 12580 12605
refl 12572
law 12607
subst 12574 474 12378 12606 12608
* 1 12361
= 12374 12610
= 12373 1
+ 3491 51
spec 12435 51 12436
s 3491
+ 3724 51
= 1 12616
= 12616 1
+ 3491 0
s 12619
+ 3724 0
s 12621
= 12622 193
add0 3491
law 12624
refl 12620
law 12626
subst 12623 12619 3491 12625 12627
addS 3491 0
law 12629
subst 12618 12620 12615 12628 12630
refl 12613
law 12632
subst 12617 12613 12615 12631 12633
= 12373 193
spec 12486 5 12487
refl 479
law 12637
subst 12635 69 3491 12636 12638
subst 12612 12615 12613 12634 12639
subst 12612 12613 12377 12614 12640
refl 480
law 12642
subst 12611 479 12377 12641 12643
subst 12376 12572 12379 12609 12644
subst 12376 12379 12372 12571 12645
subst 12375 480 12372 12646 12643
+ 12371 51
+ 4408 3724
+ 12386 12649
+ 12650 51
= 12651 1
+ 51 12370
+ 12369 12653
+ 12386 304
+ 51 12395
= 12655 12656
* 17 11071
+ 12658 8
+ 12658 1
+ 5 12660
= 12659 12661
all 12662
spec 34 12369 1675
spec 12663 51 12664
spec 12657 12370 12665
+ 12370 51
+ 12369 12667
+ 12649 51
+ 12386 12669
= 12670 12395
= 12669 1
+ 1364 12377
+ 4408 304
= 12674 12412
spec 12404 51 12405
spec 12675 3491 12676
+ 1364 12613
+ 4408 12616
= 12679 12397
refl 12678
law 12681
subst 12680 12613 12377 12614 12682
+ 12649 1
+ 4408 12433
= 12684 12685
+ 4387 5
+ 12687 1
= 12688 12400
all 12689
spec 23 1364 1675
spec 12690 3491 12691
spec 12686 51 12692
subst 12672 12678 12673 12683 12693
subst 12672 12673 12653 12677 12694
refl 12668
law 12696
subst 12671 12667 12653 12695 12697
+ 12650 1
+ 12386 12684
= 12699 12700
+ 12658 5
+ 12702 1
= 12703 12659
all 12704
spec 23 12369 1675
spec 12705 12370 12706
spec 12701 51 12707
subst 12652 12668 12654 12698 12708
subst 12652 12654 12372 12666 12709
s 12371
= 1 12651
+ 12371 0
s 12713
+ 12650 0
s 12715
= 12716 193
add0 12371
law 12718
refl 12714
law 12720
subst 12717 12713 12371 12719 12721
addS 12371 0
law 12723
subst 12652 12714 12711 12722 12724
refl 12648
law 12726
subst 12712 12648 12711 12725 12727
= 12365 193
= 12364 1
* 1 3491
+ 12731 5
+ 1 12732
* 17 12733
* 5 3724
+ 12735 17
+ 5 12736
* 112 12737
= 12738 1
* 17 12732
+ 70 12740
* 112 12736
+ 148 12742
= 12743 1
+ 1364 12740
+ 4408 12742
= 12746 12397
= 12742 1
* 17 12731
+ 12749 69
* 112 12735
+ 12751 421
= 12752 1
+ 12369 69
+ 12386 421
= 12755 12395
refl 12754
law 12757
subst 12756 69 3491 12636 12758
+ 1 421
= 12752 12760
= 12751 1
* 17 3491
* 1 12763
* 5 11740
= 12765 59
= 11740 1
* 3491 17
spec 12502 17 12503
* 69 17
= 11746 1043
refl 12770
law 12772
subst 12771 69 3491 12636 12773
= 1 11746
* 112 70
= 1220 12776
spec 11290 5 11291
spec 12777 17 12778
subst 12775 12770 12763 12779 12773
subst 12767 12770 12768 12774 12780
subst 12767 12768 12368 12769 12781
refl 12764
law 12783
subst 12766 12763 12368 12782 12784
* 1364 3491
spec 12480 3491 12481
* 70 3491
* 148 3724
= 12789 11048
refl 12788
law 12791
subst 12790 70 1364 12488 12792
= 1 12789
spec 4415 3491 12493
subst 12794 12788 12749 12795 12792
subst 12762 12788 12786 12793 12796
subst 12762 12786 12764 12787 12797
subst 12762 12764 12369 12785 12798
refl 12750
law 12800
subst 12761 12749 12369 12799 12801
subst 12753 12754 12384 12759 12802
+ 12735 1
* 112 12804
+ 12751 326
= 12805 12806
spec 11260 12731 11261
spec 12807 5 12808
subst 12748 12750 12384 12803 12809
refl 12745
law 12811
subst 12747 12740 12384 12810 12812
+ 1 12742
= 12743 12814
refl 12741
law 12816
subst 12815 70 1364 12488 12817
subst 12744 12745 12390 12813 12818
spec 11260 1 11261
spec 10455 12732 12820
subst 12739 12741 12390 12819 12821
subst 12739 12390 12371 12407 12822
= 12364 326
= 12363 1
+ 12732 1
+ 12736 5
= 12827 1
+ 12731 13
+ 12735 8
+ 5 12804
= 12830 12831
* 17 4396
+ 12833 8
+ 12833 1
+ 5 12835
= 12834 12836
all 12837
spec 34 12731 1675
spec 12838 1 12839
spec 12832 5 12840
+ 12731 8
+ 12735 18
= 12843 12804
refl 12842
law 12845
subst 12844 8 13 10645 12846
+ 12736 1
+ 12735 25
= 12848 12849
+ 12833 5
+ 12851 1
= 12852 12834
all 12853
spec 23 12731 1675
spec 12854 5 12855
spec 12850 1 12856
subst 12828 12842 12829 12847 12857
subst 12828 12829 12733 12841 12858
= 12363 13
= 12362 1
* 5 12378
* 17 12381
= 12863 1
+ 5 12731
spec 9778 12731 9779
* 5 1364
+ 10439 12867
* 17 4408
+ 10442 12869
= 12870 1
+ 5 12867
+ 17 12869
= 12873 25
= 12869 1
* 64 17
spec 11360 17 11361
* 59 17
* 69 112
= 12879 1043
refl 12878
law 12881
subst 12880 59 64 12461 12882
= 1 12879
spec 84 17 12466
subst 12884 12878 12867 12885 12882
subst 12875 12878 12876 12883 12886
subst 12875 12876 12731 12877 12887
refl 12872
law 12889
subst 12874 12867 12731 12888 12890
+ 1 12869
= 12870 12892
refl 12868
law 12894
subst 12893 10439 5 5039 12895
subst 12871 12872 12865 12891 12896
spec 10471 1364 10472
subst 12864 12868 12865 12897 12898
subst 12864 12865 12732 12866 12899
= 12362 70
refl 475
law 12902
subst 12901 474 12378 12606 12903
subst 12861 12862 12732 12900 12904
refl 476
law 12906
subst 12860 475 12732 12905 12907
subst 12825 12826 12733 12859 12908
refl 477
law 12910
subst 12824 476 12733 12909 12911
subst 12730 12734 12371 12823 12912
refl 478
law 12914
subst 12729 477 12371 12913 12915
subst 12366 12711 12648 12728 12916
subst 12366 12648 12372 12710 12917
subst 12366 12372 480 12647 12918
gen 12919
gen 12920
gen 12921
mp 484 12360 12922
intro 12923
* 7067 5
* 7691 1
s 12926
= 12925 12927
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
= 58 267
imp 12935 89
all 12936
spec 8481 193 1675
spec 308 1 1675
mp 308 12938 12939
= 113 127
imp 12941 89
all 12942
imp 12943 89
imp 707 186
imp 8332 12945
spec 12017 17 12018
spec 12946 112 12947
+ 193 5
= 12949 17
spec 493 5 1675
+ 6 17
= 12952 1
+ 51 13
+ 168 5
= 1 12955
= 12955 1
+ 5316 5
= 12958 1
+ 51 18
= 12960 304
refl 11875
law 12962
subst 12961 8 13 10645 12963
+ 5316 1
+ 51 25
= 12965 12966
spec 12416 5 12417
spec 12967 1 12968
subst 12959 11875 12954 12964 12969
= 12955 13
= 168 1
+ 5 51
spec 9778 51 9779
= 1 5344
= 5344 1
+ 5 0
s 12977
= 5352 193
add0 5
law 12980
refl 12978
law 12982
subst 12979 12977 5 12981 12983
addS 5 0
law 12985
subst 12976 12978 6 12984 12986
refl 12973
law 12988
subst 12975 12973 6 12987 12989
subst 12972 12973 10603 12974 12990
refl 7
law 12992
subst 12971 6 10603 12991 12993
subst 12957 12414 12954 12970 12994
subst 12956 7 12954 12995 12993
+ 304 5
spec 12416 1 12417
spec 12415 5 12998
= 12952 42
= 6 1
+ 1 51
spec 15 1 1675
spec 14 51 13003
= 1 12973
= 12973 1
+ 1 0
s 13007
= 12978 193
add0 1
law 13010
refl 13008
law 13012
subst 13009 13007 1 13011 13013
addS 1 0
law 13015
subst 13006 13008 193 13014 13016
refl 13002
law 13018
subst 13005 13002 193 13017 13019
subst 13001 13002 304 13004 13020
refl 12949
law 13022
subst 13000 193 304 13021 13023
subst 12953 12997 12954 12999 13024
subst 12953 12954 7 12996 13025
subst 12953 7 17 1675 13026
mp 12950 12951 13027
intro 13028
mp 495 12948 13029
mp 12944 13030 1675
mp 9800 12940 13031
* 8631 5
s 12283
= 13033 13034
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
* 7067 1
* 7066 7066
* 7066 13043
s 13044
= 13042 13045
imp 13046 89
all 13047
= 304 7066
imp 13049 89
all 13050
imp 13051 89
spec 419 452 1675
= 304 640
imp 13054 89
all 13055
imp 13056 89
imp 317 13057
imp 9962 13058
spec 324 168 1675
spec 13059 267 13060
mp 9958 13061 9993
mp 8528 13062 1675
mp 13052 13053 13063
* 635 762
s 13065
* 13066 5
s 12268
= 13067 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
* 633 17
* 633 8630
* 13076 13077
+ 13078 5
* 8631 13079
= 13080 13034
imp 13081 89
all 13082
imp 13083 89
* 371 7066
* 4621 13085
+ 13086 1
spec 13073 13087 1675
* 7067 13087
* 7691 13086
s 13090
= 13089 13091
spec 13082 13086 1675
= 13080 1
* 7067 13086
+ 13095 13042
* 8631 13078
+ 13097 13033
= 13098 1
+ 13095 13045
* 8630 8630
* 8630 13101
s 13102
+ 13097 13103
= 13104 1
* 585 13086
s 13106
+ 13095 13107
* 7629 13078
s 13109
+ 13097 13110
= 13111 1
+ 7067 585
* 13113 13086
s 13114
+ 8631 7629
* 13116 13078
s 13117
* 1 13078
s 13119
= 13118 13120
= 1 7720
= 7720 1
+ 371 168
* 13124 584
s 13125
+ 633 371
* 13127 591
s 13128
= 13129 1
+ 7066 585
s 13131
= 1 13116
+ 8631 1
+ 8630 1
s 13135
= 13134 13136
spec 11 7066 1675
spec 13137 585 13138
refl 13113
law 13140
subst 13133 13113 13132 13139 13141
= 13129 193
* 13127 1
+ 643 376
= 13144 13145
+ 635 5
* 13147 1
+ 9232 59
= 13148 13149
all 13150
spec 80 371 1675
spec 13151 168 13152
spec 13146 584 13153
refl 13126
law 13155
subst 13143 13125 13131 13154 13156
subst 13130 13132 13113 13142 13157
s 5148
= 7720 13159
+ 371 17
s 13161
= 1 13127
addS 371 17
law 13164
refl 13124
law 13166
subst 13163 13124 13162 13165 13167
= 635 193
+ 633 112
= 1 13170
refl 13161
law 13172
subst 13171 13161 127 1675 13173
refl 633
law 13175
subst 13169 127 13161 13174 13176
subst 10614 13162 13124 13168 13177
refl 7691
law 13179
subst 13160 633 13124 13178 13180
subst 13123 13126 13113 13158 13181
subst 13122 7691 13113 13182 13180
refl 13115
law 13184
subst 13121 13113 7691 13183 13185
+ 13095 13106
s 13187
+ 13097 13109
s 13189
= 13190 193
= 1 13117
* 13116 1
* 8631 1
* 7629 1
+ 13194 13195
= 13193 13196
+ 13066 5
* 13198 1
* 13066 1
+ 13200 59
= 13199 13201
all 13202
spec 80 7067 1675
spec 13203 585 13204
spec 13197 13086 13205
refl 13114
law 13207
subst 13192 13114 13187 13206 13208
refl 13188
law 13210
subst 13191 13187 13114 13209 13211
addS 13095 13106
law 13213
subst 13112 13188 13115 13212 13214
subst 13112 13115 13091 13186 13215
+ 13097 193
= 13104 13217
= 1 13109
= 13109 1
* 168 4621
* 584 13085
* 13221 13222
* 591 13077
* 1 13224
= 13225 13102
* 371 13076
= 1 13227
= 13227 1
* 168 5
* 371 13230
* 371 17
* 633 13232
= 13233 643
refl 13231
law 13235
subst 13234 13230 584 1675 13236
+ 12735 4408
+ 3491 13238
+ 5 13239
= 1 13233
= 13233 1
+ 5 3491
* 5318 13243
* 5374 11052
= 13245 1
+ 13243 13238
+ 11052 1
+ 17 12433
= 13248 13249
spec 10346 3491 10347
spec 13250 13238 13251
* 51 13243
* 112 13243
+ 13253 13254
* 51 11052
* 127 11052
+ 13256 13257
= 13258 1
+ 13243 13254
+ 11052 13257
= 13261 13248
= 13257 1
+ 4408 12735
+ 1 4387
= 12401 13265
spec 15 4408 1675
spec 13266 12735 13267
* 112 3491
+ 148 13269
* 127 3724
+ 146 13271
= 13272 1
+ 4408 13269
+ 4387 13271
= 13275 12401
= 13271 1
* 5 421
* 17 4385
= 13279 70
refl 13278
law 13281
subst 13280 421 3724 11447 13282
* 4408 17
spec 4412 17 4418
* 148 17
* 146 112
= 13287 1043
refl 13286
law 13289
subst 13288 148 4408 4424 13290
= 1 13287
spec 4430 17 4437
subst 13292 13286 13269 13293 13290
subst 13277 13286 13284 13291 13294
subst 13277 13284 13278 13285 13295
subst 13277 13278 12735 13283 13296
refl 13274
law 13298
subst 13276 13269 12735 13297 13299
+ 1 13271
= 13272 13301
refl 13270
law 13303
subst 13302 148 4408 4424 13304
subst 13273 13274 13264 13300 13305
* 127 25
+ 146 1413
= 13307 13308
* 267 8
+ 4431 1268
= 13310 13311
all 13312
spec 74 112 1675
spec 13313 5 13314
spec 13309 3491 13315
subst 13263 13270 13264 13306 13316
subst 13263 13264 13238 13268 13317
refl 13260
law 13319
subst 13262 13254 13238 13318 13320
+ 1 13257
= 13258 13322
= 13256 1
* 51 3491
+ 233 13325
+ 2539 11819
= 13327 1
+ 5 13325
+ 17 11819
= 13330 25
spec 56 3491 1675
refl 13329
law 13333
subst 13331 13325 3491 13332 13334
+ 1 11819
= 13327 13336
refl 13326
law 13338
subst 13337 233 5 11833 13339
subst 13328 13329 13243 13335 13340
spec 11840 3491 11846
subst 13324 13326 13243 13341 13342
refl 13255
law 13344
subst 13323 13253 13243 13343 13345
subst 13259 13260 13247 13321 13346
spec 11940 13243 11941
subst 13246 13255 13247 13347 13348
subst 13246 13247 13240 13252 13349
* 5318 13230
* 5374 13232
= 13352 11938
= 13232 1
* 5316 5
* 5318 17
= 13356 1
+ 233 69
+ 2539 421
= 13359 1
+ 5 69
+ 17 421
= 13362 25
refl 13361
law 13364
subst 13363 69 3491 12636 13365
= 13359 12760
refl 13358
law 13368
subst 13367 233 5 11833 13369
subst 13360 13361 13243 13366 13370
= 11920 11923
spec 10607 17 10608
spec 13372 5 13373
subst 13357 13358 13243 13371 13374
= 13232 1364
refl 13230
law 13377
subst 13376 168 5316 5364 13378
subst 13354 13355 13243 13375 13379
refl 13351
law 13381
subst 13353 13230 13243 13380 13382
* 1 13232
= 13233 13384
subst 13385 371 5318 11421 13236
subst 13242 13351 13244 13383 13386
subst 13242 13244 13240 13350 13387
subst 13241 13231 13240 13388 13236
+ 5 4408
* 5316 13390
+ 17 4387
* 5318 13392
= 13393 1
+ 3491 12735
+ 13390 13395
+ 3724 12833
+ 13392 13397
= 13398 1
+ 4408 13395
+ 5 13400
+ 4387 13397
+ 17 13402
= 13403 25
= 13402 1
+ 3491 13264
+ 4387 12833
+ 3724 13407
= 13408 12433
refl 13406
law 13410
subst 13409 13264 13238 13268 13411
+ 4387 12433
+ 3724 12401
= 13413 13414
+ 869 8
+ 869 1
+ 5 13417
= 13416 13418
all 13419
spec 34 4408 1675
spec 13420 3491 13421
spec 13415 12735 13422
subst 13405 13406 13239 13412 13423
refl 13401
law 13425
subst 13404 13400 13239 13424 13426
+ 13392 1
+ 17 12401
= 13428 13429
spec 10346 4408 10347
spec 13430 13395 13431
subst 13399 13401 13240 13427 13432
* 51 13390
* 17 13390
+ 13434 13435
* 51 13392
* 112 13392
+ 13437 13438
= 13439 1
+ 13390 13435
+ 13392 13438
= 13442 13428
= 13438 1
+ 69 12869
* 112 4387
+ 421 13446
= 13447 1
+ 3491 12869
+ 3724 13446
= 13450 12433
= 13446 1
* 3491 112
spec 12502 112 12503
* 421 127
= 13455 3147
refl 12879
law 13457
subst 13456 69 3491 12636 13458
= 1 13455
spec 12777 112 12778
subst 13460 12879 12869 13461 13458
subst 13452 12879 13453 13459 13462
subst 13452 13453 12735 13454 13463
refl 13449
law 13465
subst 13451 12869 12735 13464 13466
+ 1 13446
= 13447 13468
refl 13445
law 13470
subst 13469 69 3491 12636 13471
subst 13448 13449 13395 13467 13472
* 112 25
+ 421 326
= 13474 13475
spec 11260 5 11261
spec 13476 4408 13477
subst 13444 13445 13395 13473 13478
refl 13441
law 13480
subst 13443 13435 13395 13479 13481
+ 1 13438
= 13439 13483
= 13437 1
+ 233 12538
* 51 4387
+ 2539 13487
= 13488 1
+ 5 12538
+ 17 13487
= 13491 25
spec 56 4408 1675
refl 13490
law 13494
subst 13492 12538 4408 13493 13495
+ 1 13487
= 13488 13497
refl 13486
law 13499
subst 13498 233 5 11833 13500
subst 13489 13490 13390 13496 13501
spec 11840 4408 11846
subst 13485 13486 13390 13502 13503
refl 13436
law 13505
subst 13484 13434 13390 13504 13506
subst 13440 13441 13396 13482 13507
spec 13372 13390 13373
subst 13394 13436 13396 13508 13509
subst 13394 13396 13240 13433 13510
* 5316 4621
* 5318 13076
= 13513 11920
= 13076 1
* 5318 5
* 5374 17
= 13517 1
+ 233 148
+ 2539 146
= 13520 1
+ 5 148
+ 17 146
= 13523 25
refl 13522
law 13525
subst 13524 148 4408 4424 13526
+ 1 146
= 13520 13528
refl 13519
law 13530
subst 13529 233 5 11833 13531
subst 13521 13522 13390 13527 13532
spec 11940 5 11941
subst 13518 13519 13390 13533 13534
= 13076 1364
refl 4621
law 13537
subst 13536 371 5318 11421 13538
subst 13515 13516 13390 13535 13539
refl 13512
law 13541
subst 13514 4621 13390 13540 13542
* 1 13076
= 13227 13544
refl 13221
law 13546
subst 13545 168 5316 5364 13547
subst 13229 13512 13391 13543 13548
subst 13229 13391 13240 13511 13549
subst 13229 13240 13231 13389 13550
subst 13229 13231 7066 13237 13551
subst 13228 13221 7066 13552 13547
* 8630 1
= 13554 13102
= 1 13224
= 13224 1
* 584 371
* 13558 7066
* 591 633
* 13560 8630
* 1 8630
= 13561 13562
= 2240 5148
spec 66 584 1675
spec 13564 371 13565
refl 13559
law 13567
subst 13563 13558 7066 13566 13568
= 1 13561
* 13560 1
* 591 643
= 13571 13572
* 762 5
* 13574 1
* 762 59
= 13575 13576
all 13577
spec 86 584 1675
spec 13578 371 13579
spec 13573 7066 13580
subst 13570 13559 13222 13581 13568
subst 13557 13559 13043 13569 13582
refl 13222
law 13584
subst 13556 13222 13043 13583 13585
refl 13044
law 13587
subst 13555 13043 13222 13586 13588
subst 13226 7066 13221 13553 13589
* 13076 1
* 7629 13591
* 13227 2240
= 13592 13593
* 7675 59
* 640 2349
= 13595 13596
all 13597
* 5996 59
* 1016 70
= 13599 13600
all 13601
all 13602
spec 427 168 1675
spec 13603 584 13604
spec 13598 4621 13605
spec 13594 13085 13606
subst 13220 13223 13044 13590 13607
refl 13106
law 13609
subst 13219 13106 13044 13608 13610
refl 13100
law 13612
subst 13218 13044 13106 13611 13613
subst 13105 13108 13091 13216 13614
+ 13097 1
= 13098 13616
refl 13096
law 13618
subst 13617 13042 13045 1675 13619
subst 13099 13100 13091 13615 13620
+ 13078 1
* 8631 13622
+ 13097 13194
= 13623 13624
* 13066 8
+ 13067 13200
= 13626 13627
all 13628
spec 74 7067 1675
spec 13629 13086 13630
spec 13625 1 13631
subst 13094 13096 13091 13621 13632
mp 13092 13093 13633
intro 13634
mp 13084 13088 13635
intro 13636
mp 13075 1675 13637
intro 13638
gen 13639
mp 13048 13064 13640
intro 13641
dne 13642
mp 13041 1675 13643
intro 13644
gen 13645
mp 12937 13032 13646
intro 13647
dne 13648
mp 12934 1675 13649
intro 13650
gen 13651
mp 450 1675 13652
intro 13653
dne 13654
intro 13655
intro 13656
intro 13657
intro 13658
gen 13659
gen 13660
gen 13661
gen 13662
mp 473 12924 13663
intro 13664
* 4385 69
= 13666 1
* 112 83
* 112 69
* 127 13669
= 13670 1
* 112 11359
* 146 148
= 1 13673
spec 4430 70 4437
refl 423
law 13676
subst 13674 423 13672 13675 13677
= 13670 1413
= 13669 1
* 17 148
= 1 13681
= 13681 1
= 13681 70
refl 11359
law 13685
subst 13684 70 1364 12488 13686
subst 13683 12867 12731 12888 13687
subst 13682 11359 12731 13688 13686
* 17 64
= 13269 1
* 1 69
= 13278 59
refl 13692
law 13694
subst 13693 69 3491 12636 13695
* 1364 5
spec 12480 5 12481
* 70 5
= 13286 1364
refl 13699
law 13701
subst 13700 70 1364 12488 13702
= 1 13286
spec 4415 5 12493
subst 13704 13699 13690 13705 13702
subst 13691 13699 13697 13703 13706
subst 13691 13697 13692 13698 13707
subst 13691 13692 12731 13696 13708
= 13669 326
refl 83
law 13711
subst 13710 59 64 12461 13712
subst 13680 13690 12731 13709 13713
subst 13680 12731 11359 13689 13714
refl 13668
law 13716
subst 13679 83 11359 13715 13717
subst 13671 13672 423 13678 13718
spec 11755 59 11756
subst 13667 13668 423 13719 13720
gen 13721
gen 13722
gen 13723
gen 13724
mp 428 13665 13725
intro 13726
spec 410 1 1675
mp 317 13728 1675
* 168 1
* 17 12367
s 13731
= 13730 13732
imp 13733 89
all 13734
imp 13735 89
s 59
* 6 13737
= 13738 414
spec 13734 13737 1675
s 64
* 193 13741
* 1 1
* 1 13743
s 13744
= 13742 13745
subst 1619 5 193 1675 3108
* 6 5
s 13748
* 7308 13749
= 13750 1
+ 13743 13744
+ 13743 13752
+ 13743 13753
+ 1 13754
+ 1 13755
+ 1 13756
+ 51 13757
+ 51 13758
* 193 193
* 193 13760
s 13761
* 6 6
* 6 13763
s 13764
= 1 13765
= 13765 1
+ 13758 51
+ 412 413
+ 412 13769
+ 412 13770
+ 5 13771
+ 5 13772
+ 5 13773
+ 51 13774
+ 13775 51
= 13776 1
+ 13757 51
+ 51 13778
+ 13774 51
+ 51 13780
= 13781 304
= 13780 1
+ 51 13756
+ 1 13784
spec 11876 13756 11878
+ 13756 51
+ 1 13787
+ 13773 51
+ 5 13789
= 13790 8
= 13789 1
+ 51 13755
+ 1 13793
spec 11876 13755 11878
+ 13755 51
+ 1 13796
+ 13772 51
+ 5 13798
= 13799 8
= 13798 1
+ 51 13754
+ 1 13802
spec 11876 13754 11878
+ 13754 51
+ 1 13805
+ 13771 51
+ 5 13807
= 13808 8
= 13807 1
+ 51 13753
+ 13743 13811
+ 412 304
+ 412 1
+ 51 13814
= 13813 13815
+ 12367 8
+ 12367 1
+ 5 13818
= 13817 13819
all 13820
spec 34 13743 1675
spec 13821 51 13822
spec 13816 13753 13823
+ 13753 51
+ 13743 13825
+ 13770 51
+ 412 13827
= 13828 13814
= 13827 1
+ 51 13752
+ 13743 13831
spec 13816 13752 13823
+ 13752 51
+ 13743 13834
+ 13769 51
+ 412 13836
= 13837 13814
= 13836 1
+ 51 13744
+ 13743 13840
spec 13816 13744 13823
+ 13744 51
+ 13743 13843
+ 413 51
+ 412 13845
= 13846 13814
+ 413 1
+ 1 413
= 13848 13849
spec 15 13744 1675
spec 13850 51 13851
refl 13844
law 13853
subst 13847 13843 13840 13852 13854
+ 13769 1
+ 412 13848
= 13856 13857
+ 12367 5
+ 13859 1
= 13860 13817
all 13861
spec 23 13743 1675
spec 13862 13744 13863
spec 13858 51 13864
subst 13839 13844 13841 13855 13865
subst 13839 13841 13831 13842 13866
refl 13835
law 13868
subst 13838 13834 13831 13867 13869
+ 13770 1
+ 412 13856
= 13871 13872
spec 13862 13752 13863
spec 13873 51 13874
subst 13830 13835 13832 13870 13875
subst 13830 13832 13811 13833 13876
refl 13826
law 13878
subst 13829 13825 13811 13877 13879
+ 13771 1
+ 412 13871
= 13881 13882
spec 13862 13753 13863
spec 13883 51 13884
subst 13810 13826 13812 13880 13885
subst 13810 13812 13802 13824 13886
refl 13806
law 13888
subst 13809 13805 13802 13887 13889
+ 13772 1
+ 5 13881
= 13891 13892
spec 22 13754 10388
spec 13893 51 13894
subst 13801 13806 13803 13890 13895
subst 13801 13803 13793 13804 13896
refl 13797
law 13898
subst 13800 13796 13793 13897 13899
+ 13773 1
+ 5 13891
= 13901 13902
spec 22 13755 10388
spec 13903 51 13904
subst 13792 13797 13794 13900 13905
subst 13792 13794 13784 13795 13906
refl 13788
law 13908
subst 13791 13787 13784 13907 13909
+ 13774 1
+ 5 13901
= 13911 13912
spec 22 13756 10388
spec 13913 51 13914
subst 13783 13788 13785 13910 13915
subst 13783 13785 13758 13786 13916
refl 13779
law 13918
subst 13782 13778 13758 13917 13919
+ 13775 1
+ 51 13911
= 13921 13922
spec 12416 13757 12417
spec 13923 51 13924
subst 13777 13779 13759 13920 13925
s 13758
= 1 13776
+ 13758 0
s 13929
+ 13775 0
s 13931
= 13932 193
add0 13758
law 13934
refl 13930
law 13936
subst 13933 13929 13758 13935 13937
addS 13758 0
law 13939
subst 13777 13930 13927 13938 13940
refl 13768
law 13942
subst 13928 13768 13927 13941 13943
= 13765 193
= 13764 1
+ 1 13743
+ 1 13947
+ 51 13948
* 304 13949
+ 5 412
+ 5 13951
+ 51 13952
* 10603 13953
= 13954 1
+ 1 13753
+ 13949 13956
+ 5 13770
+ 13953 13958
= 13959 1
+ 13948 13956
+ 51 13961
+ 13952 13958
+ 51 13963
= 13964 304
= 13963 1
+ 13947 13956
+ 1 13967
+ 13951 13958
+ 5 13969
= 13970 8
= 13969 1
+ 13743 13956
+ 1 13973
+ 412 13958
+ 5 13975
= 13976 8
+ 412 8
+ 5 13814
= 13978 13979
spec 13821 1 13822
spec 13980 13753 13981
refl 13974
law 13983
subst 13977 13973 13755 13982 13984
+ 13951 1
= 13986 13979
spec 22 13743 10388
spec 13987 13956 13988
subst 13972 13974 13756 13985 13989
refl 13968
law 13991
subst 13971 13967 13756 13990 13992
+ 13952 1
+ 5 13986
= 13994 13995
spec 22 13947 10388
spec 13996 13956 13997
subst 13966 13968 13757 13993 13998
refl 13962
law 14000
subst 13965 13961 13757 13999 14001
+ 13953 1
+ 51 13994
= 14003 14004
spec 12416 13948 12417
spec 14005 13956 14006
subst 13960 13962 13758 14002 14007
* 51 13949
* 1 13949
+ 14009 14010
* 51 13953
* 5 13953
+ 14012 14013
= 14014 1
+ 13949 14010
+ 13953 14013
= 14017 14003
= 14013 1
* 1 13948
+ 52 14020
* 5 13952
+ 10439 14022
= 14023 1
+ 1 14020
+ 5 14022
= 14026 8
= 14022 1
* 1 13947
+ 13743 14029
* 5 13951
+ 412 14031
= 14032 13814
* 5 8
+ 412 59
= 14034 14035
spec 73 1 10492
spec 14036 13743 14037
refl 14030
law 14039
subst 14033 14029 13752 14038 14040
spec 14036 13947 14037
subst 14028 14030 13753 14041 14042
refl 14025
law 14044
subst 14027 14020 13753 14043 14045
+ 1 14022
= 14023 14047
refl 14021
law 14049
subst 14048 52 1 10500 14050
subst 14024 14025 13956 14046 14051
spec 10507 13948 10508
subst 14019 14021 13956 14052 14053
refl 14016
law 14055
subst 14018 14010 13956 14054 14056
+ 1 14013
= 14014 14058
= 14012 1
* 51 13948
+ 12535 14061
* 51 13952
+ 12535 14063
= 14064 1
+ 51 14061
+ 51 14063
= 14067 304
= 14063 1
* 51 13947
+ 55 14070
* 51 13951
+ 233 14072
= 14073 1
+ 1 14070
+ 5 14072
= 14076 8
= 14072 1
* 51 13743
+ 55 14079
* 51 412
+ 233 14081
= 14082 1
+ 1 14079
+ 5 14081
= 14085 8
spec 56 13743 1675
refl 14084
law 14088
subst 14086 14079 13743 14087 14089
+ 1 14081
= 14082 14091
refl 14080
law 14093
subst 14092 55 1 10978 14094
subst 14083 14084 13947 14090 14095
spec 11844 1 11845
spec 11843 13743 14097
subst 14078 14080 13947 14096 14098
refl 14075
law 14100
subst 14077 14070 13947 14099 14101
+ 1 14072
= 14073 14103
refl 14071
law 14105
subst 14104 55 1 10978 14106
subst 14074 14075 13948 14102 14107
spec 11843 13947 14097
subst 14069 14071 13948 14108 14109
refl 14066
law 14111
subst 14068 14061 13948 14110 14112
+ 1 14063
= 14064 14114
refl 14062
law 14116
subst 14115 12535 51 12550 14117
subst 14065 14066 13949 14113 14118
spec 12557 13948 12558
subst 14060 14062 13949 14119 14120
refl 14011
law 14122
subst 14059 14009 13949 14121 14123
subst 14015 14016 13957 14057 14124
spec 10607 1 10608
spec 10606 13949 14126
subst 13955 14011 13957 14125 14127
subst 13955 13957 13758 14008 14128
* 304 13760
* 10603 13763
= 14131 10604
= 13763 1
* 304 304
* 10603 10603
= 14135 1
+ 304 13947
spec 12415 13947 12998
* 1 304
+ 12555 14139
* 51 10603
* 5 10603
+ 14141 14142
= 14143 1
+ 304 14139
+ 10603 14142
= 14146 12414
= 14142 1
+ 52 13743
+ 10439 412
+ 1 412
= 14150 14151
refl 14149
law 14153
subst 14152 52 1 10500 14154
spec 10507 1 10508
subst 14148 14149 13947 14155 14156
refl 14145
law 14158
subst 14147 14139 13947 14157 14159
+ 1 14142
= 14143 14161
= 14141 1
+ 12535 233
= 14164 1
+ 51 55
+ 51 233
= 14167 304
refl 14166
law 14169
subst 14168 55 1 10978 14170
+ 1 233
= 14164 14172
refl 12556
law 14174
subst 14173 12535 51 12550 14175
subst 14165 14166 304 14171 14176
spec 12557 1 12558
subst 14163 12556 304 14177 14178
refl 14140
law 14180
subst 14162 12555 304 14179 14181
subst 14144 14145 14137 14160 14182
spec 10606 304 14126
subst 14136 14140 14137 14183 14184
subst 14136 14137 13949 14138 14185
* 304 193
* 10603 6
= 14188 10604
refl 14187
law 14190
subst 14189 193 304 13021 14191
* 1 6
= 13763 14193
refl 13760
law 14195
subst 14194 193 304 13021 14196
subst 14133 14187 14134 14192 14197
subst 14133 14134 13949 14186 14198
refl 14130
law 14200
subst 14132 13760 13949 14199 14201
* 1 13763
= 13764 14203
refl 13761
law 14205
subst 14204 193 304 13021 14206
subst 13946 14130 13950 14202 14207
subst 13946 13950 13758 14129 14208
refl 13762
law 14210
subst 13945 13761 13758 14209 14211
subst 13767 13927 13768 13944 14212
subst 13767 13768 13759 13926 14213
subst 13766 13762 13759 14214 14211
+ 51 304
+ 51 13947
* 14216 14217
+ 51 10603
+ 51 13951
* 14219 14220
= 14221 1
+ 1 13956
+ 51 14223
+ 14217 14224
+ 5 13958
+ 51 14226
+ 14220 14227
= 14228 1
+ 13947 14224
+ 51 14230
+ 13951 14227
+ 51 14232
= 14233 304
= 14232 1
+ 13743 14224
+ 1 14236
+ 412 14227
+ 5 14238
= 14239 8
= 14238 1
+ 13743 14223
+ 51 14242
+ 412 14226
+ 51 14244
= 14245 304
= 14244 1
spec 13980 13956 13981
subst 14247 13974 13756 13985 14248
refl 14243
law 14250
subst 14246 14242 13756 14249 14251
spec 13816 14223 13823
subst 14241 14243 13784 14252 14253
refl 14237
law 14255
subst 14240 14236 13784 14254 14256
spec 13987 14224 13988
subst 14235 14237 13785 14257 14258
subst 14235 13785 13758 13786 14259
refl 14231
law 14261
subst 14234 14230 13758 14260 14262
+ 14220 1
+ 51 13986
= 14264 14265
spec 12416 13947 12417
spec 14266 14224 14267
subst 14229 14231 13759 14263 14268
* 51 14217
* 304 14217
+ 14270 14271
* 51 14220
* 10603 14220
+ 14273 14274
= 14275 1
+ 14217 14271
+ 14220 14274
= 14278 14264
= 14274 1
+ 1 13752
+ 14217 14281
+ 5 13769
+ 14220 14283
= 14284 1
+ 13947 14281
+ 51 14286
+ 13951 14283
+ 51 14288
= 14289 304
= 14288 1
+ 13743 14281
+ 1 14292
+ 412 14283
+ 5 14294
= 14295 8
spec 13980 13752 13981
refl 14293
law 14298
subst 14296 14292 13956 14297 14299
spec 13987 14281 13988
subst 14291 14293 14223 14300 14301
refl 14287
law 14303
subst 14290 14286 14223 14302 14304
spec 14266 14281 14267
subst 14285 14287 14224 14305 14306
* 1 14217
+ 14270 14308
* 5 14220
+ 14273 14310
= 14311 1
+ 14217 14308
+ 14220 14310
= 14314 14264
= 14310 1
+ 52 14029
+ 10439 14031
= 14318 1
+ 1 14029
+ 5 14031
= 14321 8
refl 14320
law 14323
subst 14322 14029 13752 14038 14324
+ 1 14031
= 14318 14326
refl 14317
law 14328
subst 14327 52 1 10500 14329
subst 14319 14320 14281 14325 14330
spec 10507 13947 10508
subst 14316 14317 14281 14331 14332
refl 14313
law 14334
subst 14315 14308 14281 14333 14335
+ 1 14310
= 14311 14337
= 14273 1
+ 12535 14070
+ 12535 14072
= 14341 1
+ 51 14070
+ 51 14072
= 14344 304
refl 14343
law 14346
subst 14345 14070 13947 14099 14347
= 14341 14103
refl 14340
law 14350
subst 14349 12535 51 12550 14351
subst 14342 14343 14217 14348 14352
spec 12557 13947 12558
subst 14339 14340 14217 14353 14354
refl 14309
law 14356
subst 14338 14270 14217 14355 14357
subst 14312 14313 14282 14336 14358
spec 10606 14217 14126
subst 14280 14309 14282 14359 14360
subst 14280 14282 14224 14307 14361
refl 14277
law 14363
subst 14279 14271 14224 14362 14364
+ 1 14274
= 14275 14366
refl 14272
law 14368
subst 14367 14270 14217 14355 14369
subst 14276 14277 14225 14365 14370
* 14219 1
+ 55 10604
= 14372 14373
spec 10607 304 10608
spec 14374 14217 14375
subst 14222 14272 14225 14371 14376
subst 14222 14225 13759 14269 14377
* 193 1
s 14379
* 14216 14380
* 14219 13749
= 14382 14372
= 13749 1
+ 13947 51
+ 13951 51
= 14386 1
+ 51 13743
+ 1 14388
spec 11876 13743 11878
+ 13743 51
+ 1 14391
+ 412 51
+ 5 14393
= 14394 8
= 13814 14151
spec 15 13743 1675
spec 14396 51 14397
refl 14392
law 14399
subst 14395 14391 14388 14398 14400
spec 13987 51 13988
subst 14387 14392 14389 14401 14402
subst 14387 14389 14217 14390 14403
s 13947
= 1 14386
+ 13947 0
s 14407
+ 13951 0
s 14409
= 14410 193
add0 13947
law 14412
refl 14408
law 14414
subst 14411 14407 13947 14413 14415
addS 13947 0
law 14417
subst 14387 14408 14405 14416 14418
refl 14385
law 14420
subst 14406 14385 14405 14419 14421
= 13749 193
= 13748 1
* 304 1
* 10603 5
= 14426 1
+ 55 13743
+ 233 412
= 14429 14151
refl 14428
law 14431
subst 14430 55 1 10978 14432
spec 10606 1 14126
subst 14427 14428 13947 14433 14434
= 13748 64
refl 14379
law 14437
subst 14436 193 304 13021 14438
subst 14424 14425 13947 14435 14439
refl 14380
law 14441
subst 14423 14379 13947 14440 14442
subst 14384 14405 14385 14422 14443
subst 14384 14385 14217 14404 14444
refl 14381
law 14446
subst 14383 14380 14217 14445 14447
* 1 13749
= 13750 14449
s 193
= 7308 1
+ 304 51
+ 10603 51
= 14454 1
+ 51 13002
+ 51 12973
= 14457 304
refl 14456
law 14459
subst 14458 13002 304 13004 14460
spec 12415 51 12998
subst 14455 14456 14216 14461 14462
s 304
= 1 14454
+ 304 0
s 14466
+ 10603 0
s 14468
= 14469 193
add0 304
law 14471
refl 14467
law 14473
subst 14470 14466 304 14472 14474
addS 304 0
law 14476
subst 14455 14467 14464 14475 14477
refl 14453
law 14479
subst 14465 14453 14464 14478 14480
= 7308 193
refl 14451
law 14483
subst 14482 193 304 13021 14484
subst 14452 14464 14453 14481 14485
subst 14452 14453 14216 14463 14486
* 14451 14380
refl 14488
law 14489
subst 14450 14451 14216 14487 14490
subst 13751 14381 14218 14448 14491
subst 13751 14218 13759 14378 14492
subst 13751 13759 13762 14215 14493
subst 13746 193 5 13747 14494
mp 13739 13740 14495
intro 14496
mp 13736 1675 14497
intro 14498
gen 14499
mp 196 13729 14500
intro 14501
dne 14502
intro 14503
gen 14504
mp 420 13727 14505
intro 14506
spec 198 1 1675
imp 317 1995
spec 189 0 1675
spec 14509 1 14510
mp 317 14511 1675
subst 5031 1 0 1675 5037
mp 1994 14512 14513
intro 14514
mp 192 14508 14515
intro 14516
gen 14517
mp 411 14507 14518
intro 14519
imp 398 89
all 14521
= 9024 17
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 688 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
* 193 5
spec 388 14533 1675
spec 14532 17 14534
imp 696 89
all 14536
imp 14537 89
spec 14536 1 1675
imp 9031 696
* 453 1
+ 14541 5
= 14542 584
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
imp 6791 14547
imp 14548 89
imp 14549 6800
all 14550
= 391 591
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
imp 257 14556
imp 14557 89
= 591 259
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
imp 257 14563
imp 14564 89
imp 14558 14565
all 14566
all 14567
spec 402 112 1675
spec 14568 17 14569
spec 14551 5 14570
spec 14540 1 14571
mp 398 14572 1675
mp 266 14539 14573
intro 14574
mp 14538 1675 14575
intro 14576
gen 14577
mp 14522 14535 14578
intro 14579
dne 14580
gen 14581
gen 14582
gen 14583
mp 409 14520 14584
intro 14585
mp 397 1675 9170
intro 14587
dne 14588
mp 257 1675 14589
mp 395 1675 1675
intro 14591
intro 14592
mp 397 1675 14593
intro 14594
dne 14595
spec 536 1 1675
= 1 9183
subst 14598 391 127 1675 9194
subst 3748 391 259 9195 14599
mp 260 14597 14600
intro 14601
mp 538 1675 14602
intro 14603
gen 14604
mp 394 14596 14605
intro 14606
dne 14607
mp 263 14590 14608
intro 14609
intro 14610
gen 14611
gen 14612
gen 14613
gen 14614
mp 403 14586 14615
intro 14616
= 377 168
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
imp 375 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 387 14627
all 14628
= 7 168
imp 14630 89
all 14631
imp 14632 89
+ 13730 5
= 14634 0
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 14633 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
ind 387
+ 58 0
= 14646 0
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 308 14651
imp 14652 89
spec 14642 0 1675
mp 308 1675 12939
* 193 0
+ 14656 0
= 14657 0
spec 14648 0 1675
* 6 0
+ 14660 0
= 14661 1
mul0 193
law 14663
add0 14656
law 14665
subst 14662 14656 0 14664 14666
mp 14658 14659 14667
intro 14668
mp 14650 14655 14669
intro 14670
mp 14653 14654 14671
intro 14672
mp 14644 14645 14673
+ 643 5
= 14675 371
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
imp 12039 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
mp 381 1675 1675
intro 14686
intro 14687
mp 383 1675 14688
intro 14689
dne 14690
+ 9232 5
= 14692 633
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 12126 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
= 6 371
imp 14703 89
= 7005 633
imp 14705 89
all 14706
imp 14707 89
+ 643 168
= 14709 371
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 14708 14714
imp 14715 89
spec 14700 6 1675
imp 12972 89
= 7010 5
imp 14719 89
all 14720
imp 14721 89
imp 14718 14722
imp 6192 14723
spec 210 6 1675
spec 14724 371 14725
mp 8353 14726 1675
mp 14704 14727 1675
mp 14708 1675 14728
+ 376 6
= 14730 168
spec 14711 1 1675
+ 640 168
= 14733 1
s 377
s 9216
= 14736 193
refl 14735
law 14738
subst 14737 377 17 1675 14739
addS 376 5
law 14741
subst 14734 14735 168 14740 14742
mp 14731 14732 14743
intro 14744
mp 14713 14729 14745
intro 14746
mp 14716 14717 14747
intro 14748
mp 14702 1675 14749
intro 14750
+ 643 0
= 14752 371
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
imp 9962 14757
imp 14758 89
spec 14700 0 1675
spec 308 112 1675
mp 9962 1675 14761
* 371 193
+ 14763 0
= 14764 168
spec 14754 193 1675
+ 9655 0
= 14767 1
+ 376 371
= 9500 1
+ 64 1
+ 64 168
= 14771 14772
= 1 633
= 1 168
refl 6
law 14776
subst 14775 6 371 1675 14777
refl 371
law 14779
subst 14774 371 6 14778 14780
+ 58 6
refl 14782
law 14783
subst 14773 6 371 14781 14784
subst 14770 14730 168 14743 14785
mulS 371 1
law 14787
add0 14763
law 14789
subst 14768 14763 14769 14788 14790
subst 14768 14769 168 14786 14791
mp 14765 14766 14792
intro 14793
mp 14756 14762 14794
intro 14795
mp 14759 14760 14796
intro 14797
mp 14702 1675 14798
intro 14799
mp 14704 14751 14800
intro 14801
dne 14802
mp 14702 1675 14803
intro 14804
gen 14805
mp 380 14691 14806
intro 14807
dne 14808
intro 14809
mp 383 1675 9390
intro 14811
dne 14812
mp 375 14810 14813
mp 14685 1675 14814
intro 14815
gen 14816
mp 386 1675 14817
intro 14818
dne 14819
intro 14820
gen 14821
mp 14629 14674 14822
gen 14823
mp 389 14617 14824
intro 14825
= 8 371
imp 14827 89
all 14828
imp 14829 89
imp 14830 356
imp 317 14831
all 14832
imp 14833 360
imp 14834 89
imp 14835 89
imp 317 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 368 14841
all 14842
imp 216 89
all 14844
imp 14845 89
imp 14846 356
imp 317 14847
all 14848
imp 14849 200
imp 14850 89
imp 14851 89
imp 317 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
ind 368
= 59 168
imp 14859 89
all 14860
imp 14861 89
imp 14846 14862
imp 317 14863
all 14864
imp 102 89
imp 14865 14866
imp 14867 89
imp 14868 89
imp 308 14869
imp 14870 89
spec 14855 193 1675
= 304 0
imp 14873 89
all 14874
imp 14875 89
spec 181 0 1675
imp 108 317
imp 313 14878
all 14879
spec 125 51 1675
spec 14880 1 14881
spec 14879 0 14882
mp 317 14883 1675
mp 14846 14884 1675
mp 14876 14877 14885
intro 14886
dne 14887
intro 14888
intro 14889
gen 14890
mp 14865 1675 14891
mp 102 14892 9006
intro 14893
mp 14868 14655 14894
intro 14895
mp 14871 14872 14896
intro 14897
mp 14857 14858 14898
= 8 633
imp 14900 89
all 14901
imp 14902 89
imp 14903 356
imp 317 14904
all 14905
imp 707 89
imp 14906 14907
imp 14908 89
imp 14909 89
imp 317 14910
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
* 5 168
= 304 14916
imp 14917 89
all 14918
imp 14919 89
* 17 371
= 59 14921
imp 14922 89
all 14923
imp 14924 89
imp 14830 14925
imp 317 14926
all 14927
= 113 14916
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 14928 14933
imp 14934 89
imp 14935 89
imp 14920 14936
imp 14937 89
spec 14913 14193 1675
= 304 168
imp 14940 89
all 14941
imp 14942 89
spec 324 1 1675
spec 323 6 14944
mp 317 14945 1675
spec 308 5 1675
mp 14943 14946 14947
mp 14920 1675 14948
imp 14775 89
= 70 148
imp 14951 89
all 14952
imp 14953 89
imp 1712 14954
spec 337 1 1675
spec 336 5 14956
spec 14955 168 14957
imp 436 488
imp 317 14959
spec 14960 1 1675
mp 317 14961 1675
spec 339 17 12249
spec 209 168 9752
mp 14830 14964 1675
mp 14950 14965 1675
mp 375 14963 14966
mp 352 14962 14967
mp 356 14958 14968
mp 14925 1675 14969
intro 14970
= 64 14916
spec 14923 5 1675
= 1364 14921
subst 5031 1 168 1675 5037
* 1 371
= 376 14976
spec 66 168 1675
spec 14977 5 14978
subst 14974 168 1 14975 14979
mp 14972 14973 14980
intro 14981
mp 14925 1675 14982
intro 14983
mp 14950 14971 14984
intro 14985
dne 14986
intro 14987
intro 14988
gen 14989
mp 14928 1675 14990
= 8 14916
imp 14992 89
all 14993
imp 14994 89
spec 1982 1 1983
spec 9907 14193 14996
mp 121 14997 1675
spec 347 1 1675
spec 346 6 14999
mp 14943 15000 14947
mp 14995 14998 15001
mp 14932 14991 15002
intro 15003
mp 14935 14949 15004
intro 15005
mp 14938 14939 15006
intro 15007
intro 15008
mp 121 1675 1675
intro 15010
intro 15011
mp 361 1675 15012
intro 15013
dne 15014
mp 121 15009 15015
intro 15016
mp 359 1675 1675
intro 15018
intro 15019
mp 361 1675 15020
intro 15021
dne 15022
mp 359 15017 15023
intro 15024
mp 362 1675 1675
intro 15026
intro 15027
mp 364 1675 15028
intro 15029
dne 15030
mp 362 15025 15031
intro 15032
mp 364 1675 8310
intro 15034
dne 15035
mp 317 15033 15036
intro 15037
mp 365 15038 1675
mp 14915 1675 15039
intro 15040
gen 15041
mp 367 1675 15042
intro 15043
dne 15044
intro 15045
gen 15046
mp 14843 14899 15047
gen 15048
mp 370 14826 15049
intro 15050
+ 10442 1
= 15052 69
imp 15053 89
all 15054
imp 15055 89
= 25 10442
imp 15057 89
all 15058
imp 15059 89
= 113 11247
imp 15061 89
all 15062
imp 15063 89
+ 11247 1
= 15065 5
imp 15066 89
all 15067
imp 15068 89
imp 15069 121
imp 15064 15070
spec 9908 10439 9909
spec 15071 59 15072
= 5 10439
spec 9759 10439 9760
= 1 10442
refl 10439
law 15077
subst 15076 10439 5 5039 15078
mp 15074 15075 15079
mp 15060 15073 15080
= 15065 148
imp 15082 89
all 15083
imp 15084 89
imp 317 15085
imp 12061 15086
= 147 1986
imp 15088 89
all 15089
imp 15090 89
imp 108 15091
imp 9954 15092
all 15093
+ 4443 1
= 15095 148
imp 15096 89
all 15097
imp 15098 89
imp 108 15099
imp 2626 15100
all 15101
all 15102
spec 157 5 1675
spec 15103 5 15104
spec 15094 51 15105
spec 15087 1 15106
mp 8345 15107 8347
mp 317 15108 1675
mp 15056 15081 15109
intro 15110
gen 15111
gen 15112
mp 348 15051 15113
intro 15114
+ 5344 1
= 15116 12973
imp 15117 89
all 15118
imp 15119 89
= 5399 18
imp 15121 89
all 15122
imp 15123 89
imp 15124 1314
all 15125
spec 166 5 1675
spec 15126 1 15127
spec 164 51 15128
= 169 12973
imp 15130 89
all 15131
imp 15132 89
= 15116 168
imp 15134 89
all 15135
imp 15136 89
+ 5349 1
= 15138 371
imp 15139 89
all 15140
imp 15141 89
= 15138 5
imp 15143 89
all 15144
imp 15145 89
imp 6192 15146
imp 15142 15147
+ 5386 1
= 15149 17
imp 15150 89
all 15151
imp 15152 89
= 15149 5
imp 15154 89
all 15155
imp 15156 89
imp 108 15157
imp 15153 15158
all 15159
spec 125 12973 1675
spec 15160 6 15161
spec 15148 13002 15162
= 12973 6
imp 12976 15146
spec 110 12973 1675
spec 15165 6 15166
subst 14775 6 10603 12991 14777
subst 12976 10603 6 15168 12974
mp 15164 15167 15169
mp 15137 15163 15170
= 7 12973
imp 15172 89
all 15173
imp 15174 89
= 737 168
imp 15176 89
all 15177
imp 15178 89
imp 186 6192
imp 15179 15180
spec 6201 193 6202
spec 15181 13002 15182
mp 173 15183 1675
= 193 13002
imp 13001 186
spec 110 193 1675
spec 15186 13002 15187
subst 13005 13002 304 13004 13019
subst 13001 304 13002 15189 13021
mp 15185 15188 15190
mp 15175 15184 15191
mp 15133 15171 15192
mp 15120 15129 15193
intro 15194
gen 15195
gen 15196
mp 341 15115 15197
intro 15198
= 1413 421
imp 15200 89
all 15201
imp 15202 89
* 112 64
= 15204 69
spec 15201 64 1675
* 127 3491
= 15207 1
* 326 5
* 1986 17
= 15210 1364
refl 15209
law 15212
subst 15211 326 17 1675 15213
= 1 15210
spec 5266 5 5267
subst 15215 15209 15204 15216 15213
subst 15208 15209 69 15214 15217
mp 15205 15206 15218
intro 15219
mp 15203 1675 15220
intro 15221
gen 15222
mp 329 1675 15223
intro 15224
dne 15225
intro 15226
gen 15227
gen 15228
gen 15229
mp 338 15199 15230
intro 15231
+ 12535 1
= 15233 69
imp 15234 89
all 15235
imp 15236 89
= 304 12535
imp 15238 89
all 15239
imp 15240 89
= 15233 5
imp 15242 89
all 15243
imp 15244 89
imp 15245 317
imp 15241 15246
spec 14880 12535 14881
spec 15247 59 15248
= 51 12535
= 51 1
imp 15251 317
spec 110 51 1675
spec 15252 12535 15253
= 1 12535
refl 12535
law 15256
subst 15255 12535 51 12550 15257
mp 15250 15254 15258
mp 15241 15249 15259
= 15233 148
imp 15261 89
all 15262
imp 15263 89
imp 317 15264
imp 565 15265
= 9973 1986
imp 15267 89
all 15268
imp 15269 89
imp 108 15270
imp 432 15271
all 15272
spec 9988 5 9989
spec 15273 51 15274
spec 15266 1 15275
mp 313 15276 1675
mp 317 15277 1675
mp 15237 15260 15278
intro 15279
intro 15280
gen 15281
gen 15282
mp 325 15232 15283
intro 15284
imp 97 308
spec 175 0 1675
spec 15286 1 15287
mp 97 15288 2000
gen 15289
mp 309 15285 15290
intro 15291
= 51 240
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
imp 238 15297
imp 15298 89
= 51 259
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
imp 257 15304
imp 15305 89
s 4403
+ 15307 1
= 15308 273
imp 15309 89
all 15310
imp 15311 89
+ 278 4403
= 51 15313
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
imp 15312 15318
imp 15319 89
imp 15306 15320
imp 251 15321
all 15322
all 15323
imp 15299 89
imp 15324 15325
imp 15326 89
imp 15327 89
imp 15299 15328
imp 15329 89
imp 15330 89
all 15331
imp 15332 89
spec 300 51 1675
s 12535
= 232 15335
imp 15336 89
all 15337
imp 15338 89
* 1 15335
+ 15340 51
= 51 15341
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
imp 15339 15346
imp 15347 89
* 168 51
s 15349
= 7 15350
imp 15351 89
all 15352
imp 15353 89
* 1 15350
+ 15355 5
= 51 15356
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
imp 15354 15361
imp 15362 89
s 4408
+ 15364 1
* 271 51
s 15366
= 15365 15367
imp 15368 89
all 15369
imp 15370 89
* 1 15367
+ 15372 4408
= 51 15373
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
imp 15371 15378
imp 15379 89
imp 15363 15380
imp 251 15381
all 15382
all 15383
imp 15348 89
imp 15384 15385
imp 15386 89
imp 15387 89
imp 15348 15388
imp 15389 89
spec 15331 51 1675
+ 231 0
= 15392 15335
spec 15337 0 1675
= 15392 1
+ 51 51
= 1 15335
= 15335 1
= 1 15396
= 15396 1
+ 51 0
s 15401
= 15402 193
add0 51
law 15404
refl 15402
law 15406
subst 15403 15401 51 15405 15407
addS 51 0
law 15409
subst 15400 15402 231 15408 15410
refl 15396
law 15412
subst 15399 15396 231 15411 15413
= 15335 193
refl 15335
law 15416
subst 15415 12535 51 12550 15417
subst 15398 231 15396 15414 15418
subst 15397 15335 15396 15419 15417
+ 15396 0
add0 15396
law 15422
= 15392 13007
refl 15392
law 15425
subst 15424 231 15396 15414 15426
subst 15395 15421 15396 15423 15427
subst 15395 15396 15335 15420 15428
mp 15393 15394 15429
intro 15430
mp 15339 1675 15431
* 0 15335
+ 15433 51
= 51 15434
spec 15343 0 1675
= 1 15434
= 15434 1
+ 0 51
spec 3 51 1675
= 15434 13002
= 15433 1
* 0 15396
spec 49 15396 1675
= 15433 48
refl 15433
law 15446
subst 15445 15335 15396 15419 15447
subst 15442 15443 0 15444 15448
refl 15434
law 15450
subst 15441 15433 0 15449 15451
subst 15438 15439 51 15440 15452
subst 15437 15434 51 15453 15451
mp 15435 15436 15454
intro 15455
mp 15345 15432 15456
intro 15457
mp 15348 1675 15458
mp 15384 1675 8409
mp 15348 15460 15458
intro 15461
mp 15387 15459 15462
intro 15463
mp 15390 15391 15464
intro 15465
mp 15333 15334 15466
intro 15467
gen 15468
mp 303 15292 15469
intro 15470
imp 117 89
= 221 220
= 220 4370
= 17 112
imp 15474 15475
imp 12944 15476
= 4370 221
imp 15478 1595
imp 1314 15479
all 15480
spec 226 5 1675
spec 15481 17 15482
spec 15477 1 15483
imp 14907 436
spec 206 17 1675
spec 15485 5 15486
mp 15472 15487 1675
mp 447 15484 15488
* 112 6
= 1 15490
refl 220
law 15492
subst 15491 220 221 1675 15493
mp 15473 15489 15494
subst 1619 5 17 15495 3108
mp 37 1675 15496
intro 15497
= 4370 220
imp 15499 5872
imp 132 15500
* 127 193
= 15502 221
imp 15503 2293
imp 1975 15504
all 15505
spec 226 17 1675
spec 15506 5 15507
spec 15501 1 15508
mp 117 15509 1675
mp 222 15510 1675
mp 37 1675 15511
intro 15512
mp 15472 15498 15513
intro 15514
dne 15515
intro 15516
gen 15517
gen 15518
gen 15519
mp 230 15471 15520
intro 15521
= 14193 0
= 127 128
= 1 10617
refl 5072
law 15526
subst 15525 5072 112 11411 15527
subst 15524 0 1 14513 15528
subst 2584 113 17 1675 15529
intro 15530
= 14771 0
= 11084 0
imp 15533 191
spec 218 64 1675
spec 15534 1 15535
+ 3491 5
= 15537 1
= 1 14916
mulS 1 5
law 15540
refl 14193
law 15542
subst 15539 14193 14771 15541 15543
subst 15538 14193 0 1675 15544
mp 15532 15536 15545
mp 191 15531 15546
intro 15547
+ 15490 14193
+ 15490 0
= 15549 15550
+ 1 14916
= 15552 13007
= 14916 0
imp 15553 15554
+ 1 14921
= 15556 13
= 14921 5
imp 15557 15558
all 15559
spec 46 14193 1675
spec 15560 0 15561
spec 15555 15490 15562
* 127 168
+ 15564 14916
= 15565 1
* 113 6
* 5398 168
= 15568 1
* 17 6
* 112 168
= 15571 1
+ 15564 0
= 1 15573
add0 15490
law 15575
refl 15550
law 15577
subst 15574 15550 15490 15576 15578
= 1 15564
refl 15490
law 15581
subst 15580 15490 15570 1675 15582
subst 15572 15490 15550 15579 15583
* 1 168
= 15568 15585
refl 15567
law 15587
subst 15586 113 17 1675 15588
subst 15569 15570 15550 15584 15589
+ 4408 112
+ 64 15591
+ 1 15592
= 1 15568
* 5345 10603
+ 5 127
* 15596 5316
= 15597 1
+ 1 64
+ 15599 15591
+ 13243 1
+ 5 11084
= 15601 15602
spec 22 64 10388
spec 15603 15591 15604
* 1 10603
* 112 10603
+ 15606 15607
* 5 5316
* 127 5316
+ 15609 15610
= 15611 1
+ 15599 15607
+ 13243 15610
= 15614 15601
= 15610 1
+ 112 4408
spec 10833 4408 10834
+ 11247 148
* 127 51
+ 15620 146
= 15621 1
+ 112 148
+ 127 146
= 15624 128
refl 15623
law 15626
subst 15625 148 4408 4424 15627
= 15621 13528
spec 53 112 1675
refl 15619
law 15631
subst 15629 11247 112 15630 15632
subst 15622 15623 15617 15628 15633
* 127 304
+ 15620 1413
= 15635 15636
spec 13313 51 13314
spec 15637 5 15638
subst 15616 15619 15617 15634 15639
subst 15616 15617 15591 15618 15640
refl 15613
law 15642
subst 15615 15607 15591 15641 15643
+ 1 15610
= 15611 15645
= 15609 1
+ 52 64
+ 10439 3491
+ 1 3491
= 15649 15650
refl 15648
law 15652
subst 15651 52 1 10500 15653
spec 10507 5 10508
subst 15647 15648 15599 15654 15655
refl 15608
law 15657
subst 15646 15606 15599 15656 15658
subst 15612 15613 15600 15644 15659
* 15596 1
+ 59 1413
= 15661 15662
spec 79 112 10518
spec 15663 10603 15664
subst 15598 15608 15600 15660 15665
subst 15598 15600 15593 15605 15666
* 5345 6
* 15596 168
= 15669 15661
refl 15668
law 15671
subst 15670 6 10603 12991 15672
spec 10833 1 10834
subst 15586 113 5345 15674 15588
subst 15569 15668 15595 15673 15675
subst 15569 15595 15593 15667 15676
subst 15594 15567 15593 15677 15588
+ 15591 15599
+ 4387 127
+ 15680 13243
= 15681 1
+ 64 112
+ 1 15683
+ 4408 15684
+ 3491 127
+ 5 15686
+ 4387 15687
= 15688 1
+ 4408 15683
+ 1 15690
+ 4387 15686
+ 5 15692
= 15693 8
+ 4387 11084
+ 3491 12401
= 15695 15696
spec 13420 64 13421
spec 15697 112 15698
refl 15691
law 15700
subst 15694 15690 15592 15699 15701
spec 13420 1 13421
spec 12403 15683 15703
subst 15689 15691 15593 15702 15704
+ 112 15599
+ 4408 15706
+ 127 13243
+ 4387 15708
= 15709 12401
= 15708 1
+ 112 64
+ 1 15712
+ 127 3491
+ 5 15714
= 15715 8
spec 10833 64 10834
refl 15713
law 15718
subst 15716 15712 15683 15717 15719
spec 5381 64 10853
subst 15711 15713 15684 15720 15721
refl 15707
law 15723
subst 15710 15706 15684 15722 15724
+ 15680 1
+ 4387 128
= 15726 15727
+ 869 5
+ 15729 1
= 15730 13416
all 15731
spec 23 4408 1675
spec 15732 112 15733
spec 15728 15599 15734
subst 15682 15707 15685 15725 15735
subst 15682 15685 15593 15705 15736
+ 15591 14193
+ 15680 14916
= 15739 15726
= 14916 1
= 14916 59
subst 15742 6 10603 12991 15543
subst 15741 15606 15599 15656 15743
refl 15738
law 15745
subst 15740 14193 15599 15744 15746
= 15565 15552
= 15564 1
= 15564 1413
subst 15750 6 10603 12991 15582
subst 15749 15607 15591 15641 15751
refl 15549
law 15753
subst 15748 15490 15591 15752 15754
subst 15566 15738 15679 15747 15755
subst 15566 15679 15593 15737 15756
subst 15566 15593 15567 15678 15757
subst 15566 15567 15550 15590 15758
mp 15551 15563 15759
mp 15523 15548 15760
mp 5872 1675 15761
intro 15762
gen 15763
mp 116 1675 15764
intro 15765
dne 15766
intro 15767
intro 15768
gen 15769
gen 15770
gen 15771
mp 227 15522 15772
intro 15773
+ 5 193
= 15775 0
= 193 0
imp 15776 15777
imp 217 15778
all 15779
= 13007 0
imp 15781 1453
ind 217
mp 15782 15783 2522
= 9 0
nz 8
law 15786
s 18
= 15788 1
+ 17 6
= 1 15790
addS 5 1
law 15792
refl 15775
law 15794
subst 15791 15775 9 15793 15795
subst 15789 15775 0 1675 15796
mp 15785 15787 15797
intro 15798
dne 15799
intro 15800
intro 15801
gen 15802
mp 15780 15784 15803
gen 15804
mp 219 15774 15805
intro 15806
spec 6201 1 6202
spec 12016 5 15808
spec 7289 1 7290
mp 108 15810 1675
mp 187 15811 1675
mp 186 15809 15812
mp 204 15813 1675
mp 8390 8391 15814
intro 15815
dne 15816
intro 15817
intro 15818
gen 15819
gen 15820
mp 215 15807 15821
intro 15822
mp 192 14508 1675
spec 1757 1 1675
+ 633 5
= 15826 1
= 1 133
refl 135
law 15829
subst 15828 135 17 1675 15830
subst 1676 17 135 15831 5882
= 15826 128
+ 51 5345
+ 112 193
+ 127 6
= 1 15836
= 15836 1
+ 127 10603
= 15839 1
+ 51 5398
= 15841 304
refl 5377
law 15843
subst 15842 113 5345 15674 15844
+ 127 304
+ 51 128
= 15846 15847
spec 10845 51 10846
spec 15848 1 15849
subst 15840 5377 15834 15845 15850
= 15836 128
refl 15835
law 15853
subst 15852 193 304 13021 15854
subst 15838 5376 15834 15851 15855
subst 15837 15835 15834 15856 15854
+ 5318 1
+ 5374 5
= 15859 1
+ 5374 1
= 15861 15847
spec 12416 112 12417
spec 15862 1 15863
subst 15860 5377 15834 15845 15864
= 15826 13
refl 737
law 15867
subst 15866 371 5318 11421 15868
subst 15827 15858 15834 15865 15869
subst 15827 15834 15835 15857 15870
subst 15833 193 5 13747 15871
subst 15827 135 17 15832 15872
mp 1752 15825 15873
intro 15874
mp 1759 1675 15875
intro 15876
gen 15877
mp 196 15824 15878
intro 15879
dne 15880
mp 1755 1675 15881
intro 15882
= 112 113
subst 15884 0 1 14513 5078
subst 6484 25 5 1675 15885
mp 37 1675 15886
intro 15887
dne 15888
mp 1755 1675 15889
intro 15890
mp 192 15883 15891
intro 15892
dne 15893
mp 1755 1675 15894
intro 15895
gen 15896
mp 107 1675 15897
intro 15898
dne 15899
intro 15900
intro 15901
gen 15902
gen 15903
mp 211 15823 15904
intro 15905
imp 186 89
= 8 168
imp 15908 89
all 15909
imp 15910 89
imp 15907 15911
all 15912
imp 206 15913
all 15914
imp 97 89
imp 15916 14846
all 15917
ind 206
mp 97 1675 2000
intro 15920
dne 15921
intro 15922
gen 15923
mp 15918 15919 15924
= 25 371
imp 15926 89
all 15927
imp 15928 89
spec 175 1 1675
spec 174 17 15930
spec 15485 1 1675
= 634 6
imp 15933 89
all 15934
imp 15935 89
imp 707 15936
spec 175 17 1675
spec 15937 1 15938
mp 121 15939 1675
subst 1763 193 5 13747 15940
mp 1755 1675 15941
intro 15942
mp 360 15932 15943
mp 352 15931 15944
subst 14903 193 5 13747 15945
mp 15929 1675 15946
intro 15947
gen 15948
mp 196 15824 15949
intro 15950
dne 15951
mp 15911 1675 15952
intro 15953
spec 97 6 1675
subst 14830 0 1 14513 15955
mp 15911 1675 15956
intro 15957
mp 192 15954 15958
intro 15959
dne 15960
intro 15961
gen 15962
intro 15963
gen 15964
mp 15915 15925 15965
mp 207 15906 15966
intro 15967
imp 15777 89
= 6 193
imp 15970 89
all 15971
imp 15972 89
imp 15969 15973
imp 198 15974
all 15975
= 0 193
imp 15977 89
all 15978
imp 15979 89
imp 1466 15980
ind 198
dne 3275
intro 15983
mp 15981 15982 15984
= 193 193
spec 15971 1 1675
refl 193
law 15988
mp 15986 15987 15989
intro 15990
intro 15991
intro 15992
gen 15993
mp 15976 15985 15994
mp 199 15968 15995
intro 15996
mp 186 15809 1675
spec 110 1 1675
spec 109 5 15999
subst 1619 5 1 1675 3108
mp 5031 16000 16001
mp 204 15998 16002
mp 8390 8391 16003
intro 16004
intro 16005
gen 16006
gen 16007
mp 190 15997 16008
intro 16009
nz 1
law 16011
= 15775 12977
+ 1 6
= 16014 13007
= 6 0
imp 16015 16016
+ 1 168
= 16018 13
= 168 5
imp 16019 16020
all 16021
spec 46 193 1675
spec 16022 0 16023
spec 16017 5 16024
= 15790 1
= 1 5071
refl 12977
law 16028
subst 16027 12977 5 12981 16029
subst 12957 5 12977 16030 1675
+ 17 10603
= 16032 1
+ 17 304
= 16034 12966
spec 10687 51 10688
spec 16035 1 16036
subst 16033 11875 12954 12964 16037
= 15790 25
subst 16039 193 304 13021 15795
subst 16026 11874 12954 16038 16040
subst 16026 12954 7 12996 16041
subst 16026 7 12977 16031 16042
mp 16013 16025 16043
mp 15777 16012 16044
mp 89 1675 16045
intro 16046
gen 16047
mp 179 1675 16048
intro 16049
dne 16050
intro 16051
gen 16052
mp 182 16010 16053
intro 16054
spec 15177 1 1675
+ 371 5
= 16057 193
= 1 135
refl 25
law 16060
subst 16059 25 5 1675 16061
subst 1619 5 25 16062 3108
= 16057 1
+ 51 42
s 25
s 135
= 1 16067
= 16067 1
+ 42 51
+ 5 112
+ 16071 51
= 16072 1
+ 1 5316
spec 11876 17 11878
+ 1 5344
+ 5 5349
= 16077 8
refl 16076
law 16079
subst 16078 5344 5316 5348 16080
+ 16071 1
= 16082 10685
spec 22 17 10388
spec 16083 51 16084
subst 16073 16076 16074 16081 16085
subst 16073 16074 16065 16075 16086
s 42
= 1 16072
+ 42 0
s 16090
+ 16071 0
s 16092
= 16093 193
add0 42
law 16095
refl 16091
law 16097
subst 16094 16090 42 16096 16098
addS 42 0
law 16100
subst 16073 16091 16088 16099 16101
refl 16070
law 16103
subst 16089 16070 16088 16102 16104
= 16067 193
spec 5346 1 5347
refl 16066
law 16108
subst 16106 25 42 16107 16109
subst 16069 16088 16070 16105 16110
subst 16069 16070 16065 16087 16111
subst 16068 16066 16065 16112 16109
+ 5318 5
= 16114 1
+ 51 135
= 16116 304
refl 12966
law 16118
subst 16117 25 42 16107 16119
= 15858 5377
spec 12416 17 12417
spec 16121 1 16122
subst 16115 12966 16065 16120 16123
= 16057 13
refl 169
law 16126
subst 16125 168 5316 5364 16127
subst 16064 12965 16065 16124 16128
subst 16064 16065 16066 16113 16129
subst 16058 25 5 16063 16130
mp 170 16056 16131
intro 16132
mp 15179 1675 16133
intro 16134
gen 16135
mp 107 1675 16136
intro 16137
dne 16138
intro 16139
gen 16140
gen 16141
mp 176 16055 16142
intro 16143
spec 130 1 1675
+ 113 5
= 16146 18
= 5399 113
= 5398 112
imp 16148 16149
= 7845 8
= 7844 5
imp 16151 16152
all 16153
spec 40 113 1675
spec 16154 17 16155
spec 16150 5 16156
+ 5398 17
= 16158 1
+ 1 16071
+ 133 5
= 1 16161
= 16161 1
+ 5311 5
= 16164 1
+ 5 5345
spec 32 112 10703
+ 17 5398
= 16168 25
refl 10685
law 16170
subst 16169 113 5345 15674 16171
+ 5311 1
+ 17 128
= 16173 16174
spec 10346 112 10347
spec 16175 1 16176
subst 16165 10685 16166 16172 16177
subst 16165 16166 16160 16167 16178
= 16161 13
spec 10833 5 10834
refl 159
law 16182
subst 16180 135 16071 16181 16183
subst 16163 16082 16160 16179 16184
subst 16162 159 16160 16185 16183
+ 5345 5
+ 15596 17
= 16188 1
+ 1 135
+ 5 133
= 16191 8
refl 16190
law 16193
subst 16192 135 16071 16181 16194
+ 15596 1
= 16196 5380
spec 22 112 10388
spec 16197 5 16198
subst 16189 16190 16160 16195 16199
= 16158 42
refl 16146
law 16202
subst 16201 113 5345 15674 16203
subst 16159 16187 16160 16200 16204
subst 16159 16160 159 16186 16205
subst 16159 159 18 1675 16206
mp 16147 16157 16207
mp 114 16145 16208
intro 16209
mp 132 1675 16210
intro 16211
gen 16212
mp 162 1675 16213
intro 16214
dne 16215
intro 16216
gen 16217
gen 16218
gen 16219
mp 167 16144 16220
intro 16221
+ 1123 1
= 16223 146
imp 16224 89
all 16225
imp 16226 89
+ 5170 1
= 16228 1123
imp 16229 89
all 16230
imp 16231 89
+ 4408 1413
+ 1123 16233
= 16234 146
spec 16230 16233 1675
+ 4387 64
+ 5170 16237
= 16238 1043
= 1 10234
refl 547
law 16241
subst 16240 547 127 1675 16242
subst 9185 127 547 16243 9187
* 10234 5
+ 4387 16245
+ 5170 16246
* 10234 1
= 16247 16248
= 1 5398
refl 113
law 16251
subst 16250 113 17 1675 16252
subst 1676 17 113 16253 5882
= 16247 1
+ 4408 869
+ 4391 16256
+ 64 16257
* 547 113
* 10234 5398
= 1 16260
= 16260 1
+ 5 267
* 16263 5345
+ 17 584
* 16265 15596
= 16266 1
+ 64 4408
+ 4391 869
+ 16268 16269
+ 3491 4387
+ 922 6734
+ 16271 16272
= 16273 1
+ 4408 16269
+ 64 16275
+ 4387 16272
+ 3491 16277
= 16278 11084
+ 4387 10316
+ 922 12401
= 16280 16281
spec 13420 4391 13421
spec 16282 869 16283
refl 16276
law 16285
subst 16279 16275 16257 16284 16286
+ 16271 1
= 16288 15696
spec 11194 4408 11195
spec 16289 16269 16290
subst 16274 16276 16258 16287 16291
* 5 5345
* 267 5345
+ 16293 16294
* 17 15596
* 584 15596
+ 16296 16297
= 16298 1
+ 16268 16294
+ 16271 16297
= 16301 16288
= 16297 1
+ 1268 1123
+ 6610 5170
= 16305 1
+ 4391 1123
+ 922 5170
= 16308 10316
spec 10914 112 10915
refl 16307
law 16311
subst 16309 1123 869 16310 16312
+ 1 5170
= 16305 16314
refl 16304
law 16316
subst 16315 1268 4391 10916 16317
subst 16306 16307 16269 16313 16318
* 584 8
+ 6610 1539
= 16320 16321
* 591 8
* 591 5
+ 16324 2240
= 16323 16325
all 16326
spec 74 267 1675
spec 16327 1 16328
spec 16322 112 16329
subst 16303 16304 16269 16319 16330
refl 16300
law 16332
subst 16302 16294 16269 16331 16333
+ 1 16297
= 16298 16335
= 16296 1
+ 59 4408
+ 69 4387
= 16339 13265
refl 16338
law 16341
subst 16340 59 64 12461 16342
spec 10456 1 10457
spec 72 112 16344
subst 16337 16338 16268 16343 16345
refl 16295
law 16347
subst 16336 16293 16268 16346 16348
subst 16299 16300 16270 16334 16349
* 16265 1
+ 70 1539
= 16351 16352
* 135 1
+ 326 59
= 16354 16355
all 16356
spec 80 5 1675
spec 16357 267 16358
spec 16353 5345 16359
subst 16267 16295 16270 16350 16360
subst 16267 16270 16258 16292 16361
* 16263 113
* 16265 5398
= 16364 16351
refl 16363
law 16366
subst 16365 113 5345 15674 16367
* 1 5398
= 16260 16369
spec 10548 5 10549
refl 16259
law 16372
subst 16370 547 16263 16371 16373
subst 16262 16363 16264 16368 16374
subst 16262 16264 16258 16362 16375
subst 16261 16259 16258 16376 16373
+ 4391 4408
+ 64 16378
+ 869 16379
+ 922 4387
+ 3491 16381
+ 6734 16382
= 16383 1
+ 869 16378
+ 64 16385
+ 6734 16381
+ 3491 16387
= 16388 11084
= 16387 1
+ 869 4408
+ 4391 16391
+ 6734 4387
+ 922 16393
= 16394 10316
+ 6734 1
+ 1 6734
= 16396 16397
spec 15 869 1675
spec 16398 4408 16399
refl 16392
law 16401
subst 16395 16391 16256 16400 16402
+ 6734 10316
+ 922 16396
= 16404 16405
+ 6761 8
+ 6761 1
+ 5 16408
= 16407 16409
all 16410
spec 34 869 1675
spec 16411 4391 16412
spec 16406 4408 16413
subst 16390 16392 16257 16403 16414
refl 16386
law 16416
subst 16389 16385 16257 16415 16417
+ 6734 11084
+ 3491 16396
= 16419 16420
spec 16411 64 16412
spec 16421 16378 16422
subst 16384 16386 16258 16418 16423
* 547 1
+ 4408 16425
+ 869 16426
+ 6734 16246
= 16428 16396
= 16246 1
+ 64 4391
+ 4408 16431
+ 3491 922
+ 4387 16433
= 16434 1
+ 4408 4391
+ 64 16436
+ 4387 922
+ 3491 16438
= 16439 11084
spec 13266 4391 13267
refl 16437
law 16442
subst 16440 16436 16378 16441 16443
spec 15697 4391 15698
subst 16435 16437 16379 16444 16445
= 16246 12401
= 16245 1
* 16263 1
* 16265 5
= 16450 1
+ 59 1268
+ 69 6610
= 16453 1
+ 64 1268
+ 3491 6610
= 16456 11084
refl 16455
law 16458
subst 16457 1268 4391 10916 16459
= 16453 10920
refl 16452
law 16462
subst 16461 59 64 12461 16463
subst 16454 16455 16431 16460 16464
spec 16353 1 16359
subst 16451 16452 16431 16465 16466
= 16245 64
refl 16425
law 16469
subst 16468 547 16263 16371 16470
subst 16448 16449 16431 16467 16471
refl 16426
law 16473
subst 16447 16425 16431 16472 16474
subst 16430 16432 16379 16446 16475
refl 16427
law 16477
subst 16429 16426 16379 16476 16478
+ 1 16246
= 16247 16480
+ 1123 16426
refl 16482
law 16483
subst 16481 1123 869 16310 16484
subst 16255 16427 16380 16479 16485
subst 16255 16380 16258 16424 16486
subst 16255 16258 16259 16377 16487
subst 16249 113 17 16254 16488
subst 16239 547 127 16244 16489
mp 16235 16236 16490
intro 16491
mp 16232 1675 16492
intro 16493
gen 16494
mp 116 1675 16495
intro 16496
dne 16497
mp 16227 1675 16498
intro 16499
gen 16500
mp 131 1675 16501
intro 16502
dne 16503
intro 16504
intro 16505
gen 16506
gen 16507
gen 16508
gen 16509
mp 158 16222 16510
intro 16511
+ 5308 1
= 16513 133
imp 16514 89
all 16515
imp 16516 89
+ 1126 1
= 16518 5308
imp 16519 89
all 16520
imp 16521 89
+ 5308 8
= 16523 133
spec 16520 8 1675
+ 1126 18
= 16526 5345
+ 10234 1
= 16526 16528
= 16526 1
+ 5 5371
+ 1 16531
+ 547 113
+ 10234 5398
= 1 16534
= 16534 1
+ 16263 5345
+ 16265 15596
= 16538 1
+ 1 5371
+ 5 16540
spec 32 5371 10703
+ 267 5345
+ 5 16543
+ 584 15596
+ 17 16545
= 16546 25
= 16545 1
+ 1 5308
+ 5 1126
= 16550 8
spec 10548 112 10549
refl 16549
law 16553
subst 16551 5308 5371 16552 16554
+ 591 8
+ 5 2170
= 16556 16557
all 16558
spec 34 267 1675
spec 16559 1 16560
spec 5336 112 16561
subst 16548 16549 16540 16555 16562
refl 16544
law 16564
subst 16547 16543 16540 16563 16565
+ 16265 1
+ 17 1488
= 16567 16568
spec 10346 267 10347
spec 16569 5345 16570
subst 16539 16544 16541 16566 16571
subst 16539 16541 16532 16542 16572
+ 16263 113
+ 16265 5398
= 16575 16567
refl 16574
law 16577
subst 16576 113 5345 15674 16578
+ 1 5398
= 16534 16580
refl 16533
law 16582
subst 16581 547 16263 16371 16583
subst 16536 16574 16537 16579 16584
subst 16536 16537 16532 16573 16585
subst 16535 16533 16532 16586 16583
+ 5371 13
+ 127 584
+ 16589 10397
= 16590 1
+ 1 16263
+ 112 16592
+ 5 16265
+ 127 16594
= 16595 1
+ 112 16263
+ 1 16597
+ 127 16265
+ 5 16599
= 16600 8
+ 127 25
= 16602 16174
spec 10845 5 10846
spec 16603 267 16604
refl 16598
law 16606
subst 16601 16597 16531 16605 16607
spec 5381 16263 10853
subst 16596 16598 16532 16608 16609
+ 267 13
+ 112 16611
+ 584 10397
+ 127 16613
= 16614 128
= 16613 1
+ 1 547
+ 5 10234
= 16618 8
refl 16617
law 16620
subst 16619 547 16263 16371 16621
spec 5336 5 16561
subst 16616 16617 16592 16622 16623
refl 16612
law 16625
subst 16615 16611 16592 16624 16626
+ 16589 1
+ 127 1488
= 16628 16629
+ 547 1
= 16631 10842
all 16632
spec 23 112 1675
spec 16633 267 16634
spec 16630 13 16635
subst 16591 16612 16593 16627 16636
subst 16591 16593 16532 16610 16637
+ 5371 8
+ 16589 18
= 16640 16628
refl 16639
law 16642
subst 16641 8 13 10645 16643
+ 1 18
= 16526 16645
refl 16523
law 16647
subst 16646 5308 5371 16552 16648
subst 16530 16639 16588 16644 16649
subst 16530 16588 16532 16638 16650
subst 16530 16532 16533 16587 16651
subst 16529 113 17 16254 16652
subst 16527 547 127 16244 16653
mp 16524 16525 16654
intro 16655
mp 16522 1675 16656
intro 16657
gen 16658
mp 116 1675 16659
intro 16660
dne 16661
mp 16517 1675 16662
intro 16663
gen 16664
mp 131 1675 16665
intro 16666
dne 16667
intro 16668
intro 16669
gen 16670
gen 16671
gen 16672
gen 16673
mp 145 16512 16674
intro 16675
= 5379 17
spec 2624 8 1675
+ 267 18
= 16679 1
= 16679 13
= 1 7844
subst 16682 5398 112 1675 7966
refl 112
law 16684
subst 12204 112 5398 16683 16685
+ 1 15596
+ 7844 5
= 1 16688
= 16688 1
+ 8146 5
= 16691 1
+ 5 9218
spec 32 127 10703
+ 17 547
= 16695 25
spec 5325 1 5326
refl 5380
law 16698
subst 16696 128 9218 16697 16699
+ 8146 1
+ 17 1329
= 16701 16702
spec 10346 127 10347
spec 16703 1 16704
subst 16692 5380 16693 16700 16705
subst 16692 16693 16687 16694 16706
= 16688 13
spec 5325 5 5326
refl 5399
law 16710
subst 16708 5398 15596 16709 16711
subst 16690 16196 16687 16707 16712
subst 16689 5399 16687 16713 16711
+ 127 13
+ 267 10397
= 16716 1
+ 5 7844
= 16718 8
refl 16580
law 16720
subst 16719 5398 15596 16709 16721
spec 5337 1 5338
spec 10844 5 16723
subst 16717 16580 16687 16722 16724
= 16679 1329
refl 5379
law 16727
subst 16726 8 13 10645 16728
subst 16680 16715 16687 16725 16729
subst 16680 16687 5399 16714 16730
subst 16681 5398 112 16686 16731
subst 16680 113 17 16254 16732
mp 16677 16678 16733
intro 16734
mp 2626 1675 16735
intro 16736
gen 16737
mp 116 1675 16738
intro 16739
dne 16740
mp 1314 1675 16741
intro 16742
gen 16743
mp 116 1675 16744
intro 16745
dne 16746
intro 16747
intro 16748
gen 16749
gen 16750
gen 16751
mp 126 16676 16752
intro 16753
= 12977 1
spec 106 0 1675
= 5071 1
subst 16757 5 1 1675 12981
mp 16755 16756 16758
intro 16759
intro 16760
gen 16761
gen 16762
mp 111 16754 16763
intro 16764
= 13002 193
spec 100 51 1675
= 1 6
subst 16768 193 304 13021 15989
subst 13006 304 193 16769 13004
mp 16766 16767 16770
intro 16771
gen 16772
mp 103 16765 16773
intro 16774
spec 95 1 1675
spec 3 1 1675
mp 3 16776 16777
intro 16778
gen 16779
mp 98 16775 16780
intro 16781
= 13007 1
spec 90 0 1675
mp 16783 16784 13011
intro 16785
gen 16786
mp 93 16782 16787
intro 16788
* 69 193
* 17 221
= 16790 16791
imp 84 16792
all 16793
* 59 0
* 1 0
* 5 16796
= 16795 16797
ind 84
* 69 0
= 16800 1
* 5 0
= 2018 70
= 1 16802
mul0 1
law 16805
refl 16796
law 16807
subst 16804 16796 0 16806 16808
refl 16802
law 16810
subst 16803 0 16796 16809 16811
= 1 2018
mul0 5
law 16814
subst 16813 16802 0 16815 16811
subst 1994 16802 16797 16812 16816
mul0 59
law 16818
subst 16801 0 16797 16817 16819
mp 16798 16799 16820
* 421 6
= 16822 1
+ 82 69
* 421 5
+ 16825 421
= 16826 1
+ 83 69
+ 13669 421
= 16829 1
+ 59 5
* 17 16831
+ 69 17
* 112 16833
= 16834 326
= 1 15570
mulS 5 1
law 16837
refl 221
law 16839
subst 16836 221 16831 16838 16840
refl 16832
law 16842
subst 16835 16831 221 16841 16843
= 1 16834
+ 69 1
* 112 16846
+ 13669 326
= 16847 16848
spec 11260 59 11261
spec 16849 5 16850
subst 16845 16832 16828 16851 16843
subst 16830 16832 16791 16844 16852
= 16826 12760
refl 16824
law 16855
subst 16854 82 83 1675 16856
subst 16827 16828 16791 16853 16857
mulS 69 1
law 16859
subst 16823 16824 16791 16858 16860
intro 16861
gen 16862
mp 16794 16821 16863
gen 16864
gen 16865
mp 87 16789 16866
intro 16867
+ 112 17
* 16869 5
= 16870 1
* 1 18
* 5 16869
= 16873 1
+ 1364 64
+ 4408 3491
= 16876 1
+ 70 64
+ 148 3491
= 16879 1953
spec 66 1 1675
spec 65 5 16881
refl 16878
law 16883
subst 16880 64 59 16882 16884
= 16876 15650
spec 65 17 16881
refl 16875
law 16888
subst 16886 1364 70 16887 16889
subst 16877 16878 77 16885 16890
* 5 113
+ 4408 59
= 16892 16893
spec 73 17 10492
spec 16894 5 16895
subst 16874 16875 77 16891 16896
* 16869 1
* 1 16869
= 16898 16899
spec 66 18 1675
spec 16900 1 16901
subst 16871 16872 77 16897 16902
gen 16903
gen 16904
gen 16905
mp 81 16868 16906
intro 16907
* 17 15775
+ 69 220
= 16909 16910
imp 72 16911
all 16912
* 5 13007
+ 59 16802
= 16914 16915
ind 72
* 17 12977
= 16918 1
= 69 1
+ 59 0
+ 69 0
= 16922 16846
refl 16921
law 16924
subst 16923 0 16802 16816 16925
= 1 16922
add0 59
law 16928
subst 16927 16921 59 16929 16925
subst 16920 16921 16915 16926 16930
= 16918 70
refl 16914
law 16933
subst 16932 13007 1 13011 16934
subst 16919 59 16915 16931 16935
mp 16916 16917 16936
* 112 15790
= 16938 1
* 17 9
* 112 15788
= 16941 1
+ 68 17
* 112 18
+ 16944 112
= 16945 1
+ 71 17
+ 421 148
+ 16948 112
= 16949 1
+ 70 17
+ 69 16951
+ 148 112
+ 421 16953
+ 421 1
= 16954 16955
mulS 17 1
law 16957
subst 15491 220 16951 16958 15493
refl 16952
law 16960
subst 16956 16951 220 16959 16961
+ 16948 1
+ 421 1953
= 16963 16964
+ 4385 5
+ 16966 1
+ 4385 8
= 16967 16968
all 16969
spec 23 69 1675
spec 16970 70 16971
spec 16965 17 16972
subst 16950 16952 16910 16962 16973
= 16945 5345
refl 16943
law 16976
subst 16975 68 71 1675 16977
subst 16946 16947 16910 16974 16978
mulS 17 8
law 16980
subst 16942 16943 16910 16979 16981
= 16938 326
refl 16909
law 16984
subst 16983 15775 9 15793 16985
subst 16939 16940 16910 16982 16986
intro 16987
gen 16988
mp 16913 16937 16989
gen 16990
gen 16991
mp 75 16908 16992
intro 16993
= 221 14533
imp 65 16995
all 16996
= 16796 48
ind 65
= 16802 1
* 0 5
= 1 17001
spec 49 1 1675
refl 48
law 17004
subst 17002 48 0 17003 17005
subst 17000 0 48 17006 16806
mp 16998 16999 17007
= 15570 1
= 16833 1
+ 64 5
* 6 17
= 1 17012
spec 62 1 1675
spec 61 5 17014
refl 14533
law 17016
subst 17013 14533 17011 17015 17017
= 16833 42
refl 16831
law 17020
subst 17019 59 64 1675 17021
subst 17010 17011 14533 17018 17022
subst 17009 16831 14533 17023 16838
intro 17024
gen 17025
mp 16997 17008 17026
gen 17027
mp 67 16994 17028
intro 17029
* 6 193
+ 221 193
= 17031 17032
imp 61 17033
all 17034
+ 16796 0
= 14656 17036
ind 61
= 14660 1
+ 16802 0
= 1 17040
add0 16796
law 17042
refl 17036
law 17044
subst 17041 17036 16796 17043 17045
subst 1994 16796 17036 17046 16809
subst 17039 0 17036 17047 14664
mp 17037 17038 17048
* 168 6
= 17050 1
+ 13230 168
= 17052 1
+ 60 6
+ 69 5
+ 17055 168
= 17056 1
+ 60 5
s 17058
+ 17055 17
s 17060
= 17061 1
+ 16831 1
s 17063
+ 16833 5
s 17065
= 17066 1
+ 16831 193
+ 16833 6
= 17069 16014
refl 17068
law 17071
subst 17070 16831 221 16841 17072
= 1 17069
addS 16831 1
law 17075
subst 17074 17068 17064 17076 17072
subst 17067 17068 17032 17073 17077
= 17061 193
+ 17055 1
+ 16846 5
= 17080 17081
+ 517 1
+ 16955 5
= 17083 17084
all 17085
spec 29 59 1675
spec 17086 1 17087
spec 17082 5 17088
refl 17059
law 17090
subst 17079 17058 17063 17089 17091
subst 17062 17064 17032 17078 17092
addS 60 5
law 17094
subst 17057 17059 17032 17093 17095
= 17052 16018
subst 17097 58 60 1675 14784
subst 17053 17054 17032 17096 17098
mulS 6 1
law 17100
subst 17051 14782 17032 17099 17101
intro 17102
gen 17103
mp 17035 17049 17104
gen 17105
mp 63 17030 17106
intro 17107
* 51 193
= 17109 193
imp 56 17110
all 17111
* 51 0
= 17113 0
ind 56
mul0 51
law 17116
mp 17114 17115 17117
* 51 6
= 17119 1
+ 55 51
+ 233 51
= 17122 1
+ 55 0
s 17124
+ 233 0
s 17126
= 17127 1
s 55
= 234 193
refl 17129
law 17131
subst 17130 55 1 1675 17132
= 17127 193
add0 55
law 17135
refl 17125
law 17137
subst 17134 17124 55 17136 17138
subst 17128 17129 193 17133 17139
addS 55 0
law 17141
subst 17123 17125 193 17140 17142
mulS 51 1
law 17144
subst 17120 17121 193 17143 17145
intro 17146
gen 17147
mp 17112 17118 17148
mp 57 17108 17149
intro 17150
= 10439 1
+ 16796 1
+ 16802 5
= 17154 1
= 17154 13
refl 17153
law 17157
subst 17156 16796 0 16806 17158
subst 17155 2 1 16777 17159
mulS 1 0
law 17161
subst 17152 17153 1 17160 17162
gen 17163
mp 54 17151 17164
intro 17165
* 0 193
= 17167 0
imp 49 17168
all 17169
* 0 0
= 17171 0
ind 49
mul0 0
law 17174
mp 17172 17173 17175
* 0 6
= 17177 1
+ 48 0
+ 17001 0
= 17180 1
add0 48
law 17182
subst 17181 48 0 1675 17183
mulS 0 1
law 17185
subst 17178 17179 0 17184 17186
intro 17187
gen 17188
mp 17170 17176 17189
mp 50 17166 17190
intro 17191
= 113 25
imp 17193 5872
= 128 8
imp 17195 2293
all 17196
spec 40 17 1675
spec 17197 5 17198
spec 17194 1 17199
= 135 1
= 16071 1
spec 14 5 13003
subst 17202 13 8 17203 1675
subst 17201 42 8 17204 16107
mp 36 17200 17205
intro 17206
gen 17207
gen 17208
gen 17209
mp 47 17192 17210
intro 17211
+ 17 193
= 17213 15775
imp 17214 37
imp 38 17215
all 17216
= 12977 13007
imp 17218 104
ind 38
subst 16757 13007 1 13011 1675
subst 2017 12977 1 17221 16030
intro 17222
mp 17219 17220 17223
= 16066 9
inj 25 8
law 17226
+ 112 6
= 17228 1
subst 17229 15775 9 15793 1675
= 1 17228
addS 17 1
law 17232
refl 17213
law 17234
subst 17231 17213 16066 17233 17235
subst 16069 17213 9 17230 17236
mp 17225 17227 17237
mp 36 1675 17238
intro 17239
intro 17240
gen 17241
mp 17217 17224 17242
gen 17243
gen 17244
mp 41 17212 17245
intro 17246
+ 112 18
= 17248 1
+ 16869 5
= 17250 1
+ 10397 1
+ 17 112
+ 17253 1
= 17254 11111
spec 10346 17 10347
spec 17255 1 17256
= 17250 13
spec 5346 5 5347
refl 19
law 17260
subst 17258 18 10397 17259 17261
subst 17251 17252 31 17257 17262
= 1 17250
+ 16869 1
= 17265 11110
spec 5401 5 5402
spec 17266 1 17267
subst 17264 19 20 17268 17261
subst 17249 19 31 17263 17269
gen 17270
gen 17271
gen 17272
mp 35 17247 17273
intro 17274
+ 17 13
+ 135 17
= 1 17277
spec 5401 1 5402
spec 10345 5 17279
refl 26
law 17281
subst 17278 26 17276 17280 17282
= 17248 113
refl 20
law 17285
subst 17284 8 13 10645 17286
subst 17249 17276 26 17283 17287
subst 17251 20 26 17288 17268
gen 17289
gen 17290
gen 17291
mp 30 17275 17292
intro 17293
+ 18 193
+ 17 15775
= 17295 17296
imp 21 17297
all 17298
+ 8 0
+ 5 13007
= 17300 17301
ind 21
+ 18 0
= 17304 1
= 18 25
= 1 12977
refl 13007
law 17308
subst 17307 13007 1 13011 17309
refl 8
law 17311
subst 17306 1 13007 17310 17312
add0 8
law 17314
subst 17305 8 17301 17313 17315
mp 17302 17303 17316
+ 16869 6
= 17318 1
s 19
s 17250
= 17321 1
s 20
s 17248
= 17324 1
+ 17 9
+ 112 15788
= 17327 113
refl 17326
law 17329
subst 17328 9 15775 15796 17330
= 1 17327
addS 17 8
law 17333
subst 17332 17326 17323 17334 17330
subst 17325 17326 17296 17331 17335
= 17321 193
refl 17320
law 17338
subst 17337 19 20 1675 17339
subst 17322 17323 17296 17336 17340
addS 18 1
law 17342
subst 17319 17320 17296 17341 17343
intro 17344
gen 17345
mp 17299 17317 17346
gen 17347
gen 17348
mp 24 17294 17349
intro 17350
= 15775 12949
imp 14 17352
all 17353
= 13007 2
ind 14
+ 0 5
= 1 17357
refl 2
law 17359
subst 17358 2 1 16777 17360
subst 16755 1 2 17361 13011
mp 17355 17356 17362
s 13
= 1 12952
spec 11 1 1675
spec 10 5 17366
subst 17365 12949 17364 17367 13023
= 15788 193
refl 9
law 17370
subst 17369 8 13 1675 17371
subst 15789 17364 12949 17368 17372
subst 16026 9 12949 17373 15793
intro 17374
gen 17375
mp 17354 17363 17376
gen 17377
mp 16 17351 17378
intro 17379
+ 6 193
s 15775
= 17381 17382
imp 10 17383
all 17384
+ 193 0
= 17386 13008
ind 10
+ 6 0
= 17389 1
subst 15970 1 13007 17310 15989
add0 193
law 17392
subst 17390 193 13008 17391 17393
mp 17387 17388 17394
+ 168 6
= 17396 1
s 7
s 12955
= 17399 1
s 9
s 15788
= 17402 193
refl 17401
law 17404
subst 17403 9 15775 15796 17405
= 17399 193
refl 17398
law 17408
subst 17407 7 9 1675 17409
subst 17400 17401 17382 17406 17410
addS 6 1
law 17412
subst 17397 17398 17382 17411 17413
intro 17414
gen 17415
mp 17385 17395 17416
gen 17417
mp 12 17380 17418
intro 17419
+ 0 193
= 17421 193
imp 3 17422
all 17423
+ 0 0
= 17425 0
ind 3
add0 0
law 17428
mp 17426 17427 17429
+ 0 6
= 17431 1
s 2
s 17357
= 17434 193
refl 17433
law 17436
subst 17435 2 1 1675 17437
addS 0 1
law 17439
subst 17432 17433 193 17438 17440
intro 17441
gen 17442
mp 17424 17430 17443
mp 4 17420 17444"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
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
    (link Peanis.Theory.pa target part9.rest 6 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (n2 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (n2 = 0)))))) :=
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
