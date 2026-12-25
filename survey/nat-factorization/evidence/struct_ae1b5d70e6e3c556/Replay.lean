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
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
imp 8 5
z
s 10
s 11
+ 12 1
= 13 3
imp 14 5
all 15
imp 16 5
v n3
= 2 18
imp 19 5
all 20
imp 21 5
= 1 11
imp 23 5
= 1 3
imp 24 25
imp 22 26
all 27
imp 28 5
imp 17 29
imp 30 5
+ 18 1
= 32 11
imp 33 5
all 34
imp 35 5
= 0 10
imp 36 37
= 18 10
imp 39 37
* 11 0
s 41
= 13 42
imp 43 5
all 44
imp 45 5
* 1 42
+ 47 11
= 3 48
imp 49 5
all 50
imp 51 5
imp 52 5
imp 46 53
imp 54 5
s 3
+ 56 1
v n7
= 57 58
imp 59 5
all 60
imp 61 5
s 0
+ 63 1
* 56 18
s 65
= 64 66
imp 67 5
all 68
imp 69 5
v n4
* 1 66
+ 72 0
= 71 73
imp 74 5
all 75
imp 76 5
imp 77 5
imp 70 78
imp 79 5
v n8
* 0 81
s 82
+ 83 1
s 56
* 85 18
s 86
= 84 87
imp 88 5
all 89
imp 90 5
* 1 87
+ 92 82
= 71 93
imp 94 5
all 95
imp 96 5
imp 97 5
imp 91 98
imp 99 5
imp 80 100
imp 62 101
all 102
all 103
s 18
+ 105 1
v n5
s 107
* 108 0
s 109
= 106 110
imp 111 5
all 112
imp 113 5
* 1 110
+ 115 18
= 3 116
imp 117 5
all 118
imp 119 5
imp 120 5
imp 114 121
imp 122 5
imp 123 5
imp 104 124
imp 125 5
imp 126 5
imp 55 127
imp 128 5
imp 129 5
all 130
imp 131 5
imp 132 5
all 133
imp 134 5
* 1 0
= 136 71
imp 137 5
imp 135 138
imp 139 5
imp 140 5
all 141
imp 142 5
= 13 18
imp 144 5
all 145
imp 146 5
imp 39 5
* 18 1
= 149 0
imp 150 5
all 151
imp 152 5
imp 153 5
imp 148 154
imp 147 155
imp 156 5
imp 143 157
imp 158 5
imp 159 5
imp 40 160
imp 161 5
imp 162 5
imp 38 163
imp 164 5
imp 165 5
all 166
imp 167 5
imp 31 168
imp 31 5
= 1 10
imp 170 171
imp 172 5
imp 169 173
imp 174 5
imp 175 171
all 176
imp 9 177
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
= 232 17
imp 1613 89
all 1614
imp 1615 89
imp 965 89
= 1 17
imp 1617 1618
imp 488 1619
all 1620
imp 1621 89
imp 1616 1622
imp 1623 89
imp 1624 89
hyp
imp 1335 1400
= 64 127
imp 1628 89
imp 1042 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1372 1467
imp 1465 1635
imp 1636 89
imp 1634 1637
imp 1638 89
imp 1639 89
imp 1627 1640
imp 1641 89
imp 1642 89
imp 1452 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1624 1648
imp 1625 191
imp 1650 89
imp 1649 1651
mp 1650 1626 1626
intro 1653
intro 1654
mp 1652 1626 1655
intro 1656
dne 1657
mp 1625 1658 1626
mp 191 1626 1659
intro 1660
imp 1209 1573
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1538 1418
imp 1412 1667
imp 1668 89
imp 1666 1669
imp 1670 89
imp 1671 89
imp 1557 1672
imp 1673 89
imp 1674 89
imp 1401 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 191
= 70 112
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1333 1400
imp 1264 1403
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1219 1273
imp 1233 1693
imp 1694 89
imp 1692 1695
imp 1696 89
imp 1697 89
imp 1402 1698
imp 1699 89
imp 1700 89
imp 1687 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 191
all 1707
imp 1467 1708
spec 1611 5 1626
spec 1709 17 1710
mp 1686 1711 1626
spec 1681 1 1712
mp 1649 1626 1626
intro 1714
intro 1715
mp 1652 1626 1716
intro 1717
dne 1718
mp 1624 1719 1626
mp 1648 1713 1720
mp 191 1626 1721
intro 1722
mp 1625 1661 1723
intro 1724
dne 1725
intro 1726
gen 1727
intro 1728
gen 1729
gen 1730
intro 1731
imp 1399 1453
imp 1218 1453
imp 251 1100
all 1735
all 1736
imp 1737 953
imp 1738 89
imp 1739 89
imp 247 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
= 1043 112
imp 1749 89
imp 1748 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
= 1413 112
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1219 1760
imp 1412 1761
imp 1762 89
imp 1755 1763
imp 1764 89
imp 1765 89
imp 1734 1766
imp 1767 89
imp 1768 89
imp 1733 1769
imp 1770 89
imp 1333 1453
imp 1335 1453
imp 251 1250
all 1774
all 1775
imp 1776 953
imp 1777 89
imp 1778 89
imp 247 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 1629
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1372 1273
imp 1233 1793
imp 1794 89
imp 1792 1795
imp 1796 89
imp 1797 89
imp 1773 1798
imp 1799 89
imp 1800 89
imp 1772 1801
imp 1802 89
imp 1803 1218
imp 1388 1804
+ 591 1
= 1806 51
imp 1807 89
all 1808
imp 1809 89
imp 1810 1494
= 267 0
imp 1812 1494
= 169 1234
imp 1814 89
all 1815
imp 1816 89
v n12
* 5 1818
s 1819
+ 1820 1
= 1821 273
imp 1822 89
all 1823
imp 1824 89
+ 278 1819
= 127 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1825 1831
imp 1832 89
imp 266 1833
imp 1817 1834
all 1835
all 1836
s 762
* 1838 5
s 1839
= 737 1840
imp 1841 89
all 1842
imp 1843 89
* 1 1840
+ 1845 112
= 17 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1844 1851
imp 1852 89
imp 1853 89
imp 1837 1854
imp 1855 89
imp 1856 89
imp 247 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
= 1043 584
imp 1866 89
imp 1865 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
= 232 591
imp 1873 89
all 1874
imp 1875 89
imp 1812 89
* 591 1
= 1878 112
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1876 1884
imp 1885 89
imp 1872 1886
imp 1887 89
imp 1888 89
imp 1813 1889
imp 1890 89
imp 1891 89
imp 1811 1892
imp 1893 89
imp 1810 1400
imp 1812 1400
imp 996 1834
all 1897
all 1898
imp 1899 1031
imp 1900 89
imp 1901 89
imp 247 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
= 64 584
imp 1911 89
imp 1910 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
= 1878 5
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1877 1922
imp 1876 1923
imp 1924 89
imp 1917 1925
imp 1926 89
imp 1927 89
imp 1896 1928
imp 1929 89
imp 1930 89
imp 1895 1931
imp 1932 89
= 127 5
imp 1933 1934
imp 1894 1935
all 1936
all 1937
+ 762 1
= 1939 51
imp 1940 89
all 1941
imp 1942 89
imp 1943 1335
= 584 0
imp 1945 1335
v n13
* 5 1947
s 1948
+ 1949 1
= 1950 273
imp 1951 89
all 1952
imp 1953 89
+ 278 1948
= 127 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1954 1960
imp 1961 89
imp 266 1962
imp 1277 1963
all 1964
all 1965
imp 1966 1297
imp 1967 89
imp 1968 89
imp 247 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
= 1043 591
imp 1978 89
imp 1977 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
= 232 762
imp 1985 89
all 1986
imp 1987 89
imp 1945 89
* 762 1
= 1990 112
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1989 1995
imp 1988 1996
imp 1997 89
imp 1984 1998
imp 1999 89
imp 2000 89
imp 1946 2001
imp 2002 89
imp 2003 89
imp 1944 2004
imp 2005 89
imp 1943 1400
imp 1945 1400
imp 996 1963
all 2009
all 2010
imp 2011 1031
imp 2012 89
imp 2013 89
imp 247 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
= 64 591
imp 2023 89
imp 2022 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
= 1990 5
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 1989 2034
imp 1988 2035
imp 2036 89
imp 2029 2037
imp 2038 89
imp 2039 89
imp 2008 2040
imp 2041 89
imp 2042 89
imp 2007 2043
imp 2044 89
imp 2045 1595
imp 2006 2046
all 2047
all 2048
all 2049
+ 795 1
= 2051 51
imp 2052 89
all 2053
imp 2054 89
imp 2055 1335
v n14
* 5 2057
s 2058
+ 2059 1
= 2060 273
imp 2061 89
all 2062
imp 2063 89
+ 278 2058
= 127 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2064 2070
imp 2071 89
imp 266 2072
imp 1277 2073
all 2074
all 2075
imp 2076 1297
imp 2077 89
imp 2078 89
imp 247 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 1528
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
= 232 795
imp 2093 89
all 2094
imp 2095 89
* 795 1
= 2097 112
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 1538 2102
imp 2096 2103
imp 2104 89
imp 2092 2105
imp 2106 89
imp 2107 89
imp 1495 2108
imp 2109 89
imp 2110 89
imp 2056 2111
imp 2112 89
imp 2055 1400
imp 996 2073
all 2115
all 2116
imp 2117 1031
imp 2118 89
imp 2119 89
imp 247 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 1573
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
= 2097 5
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 1538 2138
imp 2096 2139
imp 2140 89
imp 2133 2141
imp 2142 89
imp 2143 89
imp 1557 2144
imp 2145 89
imp 2146 89
imp 2114 2147
imp 2148 89
imp 2149 1595
imp 2113 2150
all 2151
all 2152
all 2153
all 2154
spec 1602 112 1626
spec 2155 17 2156
spec 2050 5 2157
spec 1938 1 2158
spec 1598 0 2159
spec 1805 17 2160
mp 1429 2161 1626
refl 0
law 2163
intro 2164
mp 1733 1626 2165
mp 1734 1626 2165
imp 251 1012
all 2168
all 2169
imp 2170 291
imp 2171 89
imp 2172 89
imp 247 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
* 51 17
= 2182 17
imp 2183 89
imp 2181 2184
imp 2185 89
spec 1753 51 1626
spec 302 112 1626
mp 2181 1626 2188
spec 56 17 1626
mp 2183 2189 2190
intro 2191
mp 2186 2187 2192
intro 2193
mp 1755 1626 2194
intro 1626
intro 2196
mp 1762 2195 2197
intro 2198
mp 1765 2167 2199
intro 2200
mp 1768 2166 2201
intro 2202
mp 1771 2162 2203
mp 1400 1626 2204
intro 2205
gen 2206
mp 1606 1626 2207
intro 2208
dne 2209
intro 2210
gen 2211
intro 2212
gen 2213
gen 2214
mp 1612 1732 2215
intro 2216
imp 1492 89
= 25 127
imp 2219 89
all 2220
imp 2221 89
= 1329 5
imp 2223 89
all 2224
imp 2225 89
= 8 267
imp 2227 89
all 2228
imp 2229 89
= 127 1
imp 2230 2231
imp 2226 2232
spec 214 112 1626
spec 2233 5 2234
= 59 584
imp 2236 89
all 2237
imp 2238 89
imp 1526 2239
all 2240
imp 2241 1314
imp 1314 2241
imp 2243 89
imp 2242 2244
imp 1571 1572
all 2246
imp 1165 1834
all 2248
all 2249
imp 2250 1352
imp 2251 89
imp 2252 89
imp 247 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 1911
all 2262
= 59 591
imp 2264 89
all 2265
imp 2266 89
imp 1865 2267
all 2268
= 1329 112
imp 2270 89
all 2271
imp 2272 89
imp 2269 2273
imp 2273 2269
imp 2275 89
imp 2274 2276
imp 2277 89
imp 1922 2278
imp 2263 2279
imp 1877 2280
imp 1876 2281
imp 2022 2023
all 2283
= 169 1496
imp 2285 89
all 2286
imp 2287 89
imp 2288 1963
all 2289
all 2290
s 795
* 2292 5
s 2293
= 737 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 112
= 17 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
imp 2307 89
imp 2291 2308
imp 2309 89
imp 2310 89
imp 247 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
= 59 762
imp 2320 89
all 2321
imp 2322 89
imp 2319 2323
all 2324
= 1488 17
imp 2326 89
all 2327
imp 2328 89
imp 2325 2329
imp 2329 2325
imp 2331 89
imp 2330 2332
imp 2333 89
imp 2034 2334
imp 2284 2335
imp 1989 2336
imp 1988 2337
all 2338
imp 2128 1265
all 2340
= 169 1818
imp 2342 89
all 2343
imp 2344 89
imp 2345 2073
all 2346
all 2347
s 1234
* 2349 5
s 2350
= 737 2351
imp 2352 89
all 2353
imp 2354 89
* 1 2351
+ 2356 112
= 17 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2355 2362
imp 2363 89
imp 2364 89
imp 2348 2365
imp 2366 89
imp 2367 89
imp 247 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 569
all 2377
= 1806 17
imp 2379 89
all 2380
imp 2381 89
imp 2378 2382
imp 2382 2378
imp 2384 89
imp 2383 2385
imp 2386 89
imp 2138 2387
imp 2341 2388
imp 1219 2389
imp 2096 2390
all 2391
all 2392
= 232 1234
imp 2394 89
all 2395
imp 2396 89
v n15
* 5 2398
s 2399
+ 2400 1
= 2401 273
imp 2402 89
all 2403
imp 2404 89
+ 278 2399
= 127 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2405 2411
imp 2412 89
imp 266 2413
imp 996 2414
all 2415
all 2416
imp 2417 1031
imp 2418 89
imp 2419 89
imp 247 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 1265
all 2429
* 1234 1
= 2431 5
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 1277 2414
all 2437
all 2438
imp 2439 1297
imp 2440 89
imp 2441 89
imp 247 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 569
all 2451
imp 2452 1314
imp 1314 2452
imp 2454 89
imp 2453 2455
imp 2456 89
imp 2436 2457
imp 2430 2458
imp 1219 2459
imp 2397 2460
all 2461
all 2462
all 2463
spec 1327 267 1626
spec 2464 112 2465
spec 2393 127 2466
spec 2339 5 2467
spec 2282 1 2468
= 1806 5
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
= 7 591
imp 2475 89
all 2476
imp 2477 89
imp 2474 2478
spec 631 267 1626
spec 2479 51 2480
mp 2218 2481 1626
mp 1537 2469 2482
mp 1538 2483 1626
imp 1810 1218
imp 1812 1218
imp 2261 1912
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 1925
imp 2492 89
imp 2493 89
imp 2486 2494
imp 2495 89
imp 2496 89
imp 2485 2497
imp 2498 89
imp 2499 2263
imp 2045 2284
all 2501
imp 2128 1403
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 1219 2138
imp 2096 2508
imp 2509 89
imp 2507 2510
imp 2511 89
imp 2512 89
imp 1402 2513
imp 2514 89
imp 2515 89
imp 2114 2516
imp 2517 89
imp 2518 2341
all 2519
all 2520
spec 1434 267 1626
spec 2521 127 2522
spec 2502 5 2523
spec 2500 1 2524
mp 1594 2525 1626
mp 2247 2484 2526
imp 2499 1924
imp 2045 2036
all 2529
imp 2518 2509
all 2531
all 2532
spec 1439 267 1626
spec 2533 127 2534
spec 2530 5 2535
spec 2528 1 2536
mp 1594 2537 1626
mp 1537 2538 2482
mp 1538 2539 1626
mp 1583 2527 2540
mp 2242 1626 1626
intro 2542
intro 2543
mp 2245 2541 2544
intro 2545
dne 2546
imp 1865 1912
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 1925
imp 2553 89
imp 2554 89
imp 1813 2555
imp 2556 89
imp 2557 89
imp 1811 2558
imp 2559 89
imp 2560 2269
imp 2022 2323
all 2562
imp 2045 2563
all 2564
imp 2128 569
all 2566
imp 2518 2567
all 2568
all 2569
spec 1446 267 1626
spec 2570 127 2571
spec 2565 112 2572
spec 2561 17 2573
mp 1555 2574 1626
mp 2241 2547 2575
mp 1314 2235 2576
imp 1571 2239
all 2578
imp 2579 2222
imp 2222 2579
imp 2581 89
imp 2580 2582
imp 1526 1527
all 2584
imp 1865 1911
all 2586
imp 2261 2267
all 2588
= 113 267
imp 2590 89
all 2591
imp 2592 89
imp 2589 2593
imp 2593 2589
imp 2595 89
imp 2594 2596
imp 2597 89
imp 1922 2598
imp 2587 2599
imp 1877 2600
imp 1876 2601
imp 1977 2323
all 2603
imp 2604 1314
imp 1314 2604
imp 2606 89
imp 2605 2607
imp 2608 89
imp 2034 2609
imp 2284 2610
imp 1989 2611
imp 1988 2612
all 2613
imp 1817 2073
all 2615
all 2616
imp 2617 1854
imp 2618 89
imp 2619 89
imp 247 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 569
all 2629
= 1329 17
imp 2631 89
all 2632
imp 2633 89
imp 2630 2634
imp 2634 2630
imp 2636 89
imp 2635 2637
imp 2638 89
imp 2138 2639
imp 2341 2640
imp 1219 2641
imp 2096 2642
all 2643
all 2644
spec 2464 5 2465
spec 2645 127 2646
spec 2614 112 2647
spec 2602 17 2648
mp 1537 2649 2482
mp 1538 2650 1626
imp 2560 2587
spec 2502 112 2523
spec 2652 17 2653
mp 1555 2654 1626
mp 2585 2651 2655
imp 2560 1924
spec 2530 112 2535
spec 2657 17 2658
mp 1555 2659 1626
mp 1537 2660 2482
mp 1538 2661 1626
mp 1544 2656 2662
mp 2580 1626 1626
intro 2664
intro 2665
mp 2583 2663 2666
intro 2667
dne 2668
imp 2499 2589
spec 2565 5 2572
spec 2670 1 2671
mp 1594 2672 1626
mp 2579 2669 2673
mp 2222 2577 2674
mp 1595 1626 2675
intro 2676
imp 1571 1456
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 1466 1583
imp 1537 2683
imp 2684 89
imp 2682 2685
imp 2686 89
imp 2687 89
imp 1454 2688
imp 2689 89
imp 2690 89
imp 1556 2691
imp 2692 89
imp 1453 1218
imp 2261 1456
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 1466 1922
imp 1876 2700
imp 2701 89
imp 2699 2702
imp 2703 89
imp 2704 89
imp 2694 2705
imp 2706 89
imp 2707 89
imp 2485 2708
imp 2709 89
imp 2710 1218
imp 2022 1456
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 1466 2034
imp 1988 2717
imp 2718 89
imp 2716 2719
imp 2720 89
imp 2721 89
imp 1454 2722
imp 2723 89
imp 2724 89
imp 2007 2725
imp 2726 89
imp 2727 1400
all 2728
spec 1481 267 1626
spec 2729 5 2730
spec 2711 1 2731
imp 191 1218
= 1364 5
imp 2734 89
imp 2261 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
= 1878 17
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 192 2745
imp 1876 2746
imp 2747 89
imp 2740 2748
imp 2749 89
imp 2750 89
imp 2733 2751
imp 2752 89
imp 2753 89
imp 2485 2754
imp 2755 89
subst 2756 127 0 1626 1626
mp 2693 2732 2757
refl 5
law 2759
subst 1618 5 0 2758 2760
imp 1453 1335
= 1043 0
imp 2763 89
imp 1526 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 1466 1544
imp 1537 2770
imp 2771 89
imp 2769 2772
imp 2773 89
imp 2774 89
imp 2762 2775
imp 2776 89
imp 2777 89
imp 1493 2778
imp 2779 89
imp 1453 1494
imp 1865 1456
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 2702
imp 2787 89
imp 2788 89
imp 2781 2789
imp 2790 89
imp 2791 89
imp 1811 2792
imp 2793 89
imp 2794 1494
spec 2729 112 2730
spec 2795 17 2796
imp 191 1494
* 1 127
= 2799 5
imp 2800 89
imp 1865 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
= 1878 127
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 192 2811
imp 1876 2812
imp 2813 89
imp 2806 2814
imp 2815 89
imp 2816 89
imp 2798 2817
imp 2818 89
imp 2819 89
imp 1811 2820
imp 2821 89
subst 2822 127 0 1626 1626
mp 2780 2797 2823
subst 2231 0 5 2761 2824
mp 1595 1626 2825
intro 2826
mp 1538 2677 2827
intro 2828
dne 2829
mp 1595 1626 2830
intro 2831
imp 2499 2485
imp 2045 2007
all 2834
imp 2518 2114
all 2836
all 2837
spec 1486 267 1626
spec 2838 127 2839
spec 2835 5 2840
spec 2833 1 2841
mp 1594 2842 1626
mp 1492 2843 1626
subst 1618 5 0 2844 2760
imp 2560 1811
spec 2835 112 2840
spec 2846 17 2847
mp 1555 2848 1626
mp 1492 2849 1626
subst 2231 0 5 2845 2850
mp 1595 1626 2851
intro 2852
mp 2218 2832 2853
intro 2854
dne 2855
intro 2856
intro 2857
gen 2858
gen 2859
gen 2860
gen 2861
gen 2862
gen 2863
mp 1603 2217 2864
intro 2865
mp 1399 1626 1626
intro 2867
mp 1420 1626 1626
intro 2869
intro 2870
mp 1422 1626 2871
intro 2872
dne 2873
mp 1420 2868 2874
intro 2875
mp 1408 1626 1626
intro 2877
intro 2878
mp 1422 1626 2879
intro 2880
dne 2881
mp 1408 2876 2882
intro 2883
mp 1423 1626 1626
intro 2885
intro 2886
mp 1425 1626 2887
intro 2888
dne 2889
mp 1423 2884 2890
intro 2891
mp 1402 1626 1626
intro 2893
intro 2894
mp 1425 1626 2895
intro 2896
dne 2897
mp 1402 2892 2898
intro 2899
mp 1426 1626 1626
intro 2901
intro 2902
mp 1428 1626 2903
intro 2904
dne 2905
mp 1426 2900 2906
intro 2907
mp 1401 1626 1626
intro 2909
intro 2910
mp 1428 1626 2911
intro 2912
dne 2913
mp 1401 2908 2914
intro 2915
mp 1429 2916 1626
intro 2917
intro 2918
gen 2919
gen 2920
gen 2921
gen 2922
mp 1487 2866 2923
intro 2924
mp 1453 1626 2164
intro 2926
mp 1469 1626 1626
intro 2928
intro 2929
mp 1471 1626 2930
intro 2931
dne 2932
mp 1469 2927 2933
intro 2934
mp 1461 1626 1626
intro 2936
intro 2937
mp 1471 1626 2938
intro 2939
dne 2940
mp 1461 2935 2941
intro 2942
mp 1472 1626 1626
intro 2944
intro 2945
mp 1474 1626 2946
intro 2947
dne 2948
mp 1472 2943 2949
intro 2950
mp 1454 1626 1626
intro 2952
intro 2953
mp 1474 1626 2954
intro 2955
dne 2956
mp 1454 2951 2957
intro 2958
mp 1475 1626 1626
intro 2960
intro 2961
mp 1477 1626 2962
intro 2963
dne 2964
mp 1475 2959 2965
intro 2966
mp 1452 1626 1626
intro 2968
intro 2969
mp 1477 1626 2970
intro 2971
dne 2972
mp 1452 2967 2973
intro 2974
mp 1478 2975 1626
intro 2976
gen 2977
gen 2978
gen 2979
mp 1482 2925 2980
intro 2981
spec 567 5 1626
imp 1363 1365
imp 1555 2984
= 1364 584
imp 2986 89
imp 1865 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 1877 2745
imp 1876 2993
imp 2994 89
imp 2992 2995
imp 2996 89
imp 2997 89
imp 1813 2998
imp 2999 89
imp 3000 89
imp 1811 3001
imp 3002 89
imp 1526 1572
imp 3003 3004
all 3005
imp 1943 1218
imp 1945 1218
imp 1165 1963
all 3009
all 3010
imp 3011 1352
imp 3012 89
imp 3013 89
imp 247 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
= 1364 591
imp 3023 89
imp 3022 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
= 1990 17
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 1989 3034
imp 1988 3035
imp 3036 89
imp 3029 3037
imp 3038 89
imp 3039 89
imp 3008 3040
imp 3041 89
imp 3042 89
imp 3007 3043
imp 3044 89
imp 1910 1911
imp 3045 3046
all 3047
all 3048
imp 2055 1218
imp 1165 2073
all 3051
all 3052
imp 3053 1352
imp 3054 89
imp 3055 89
imp 247 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 1366
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
= 2097 17
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 1372 3074
imp 2096 3075
imp 3076 89
imp 3069 3077
imp 3078 89
imp 3079 89
imp 1336 3080
imp 3081 89
imp 3082 89
imp 3050 3083
imp 3084 89
imp 2022 1265
imp 3085 3086
all 3087
all 3088
all 3089
spec 1394 127 1626
spec 3090 112 3091
spec 3049 17 3092
spec 3006 5 3093
spec 2985 1 3094
mp 1388 3095 1626
mp 1209 3096 1626
mp 1265 2983 3097
intro 3098
intro 3099
gen 3100
intro 3101
gen 3102
gen 3103
gen 3104
gen 3105
mp 1447 2982 3106
intro 3107
mp 1412 1626 1626
mp 1219 3109 1626
intro 3110
mp 1420 3111 2874
intro 3112
mp 1408 3113 2882
intro 3114
mp 1423 3115 2890
intro 3116
mp 1402 3117 2898
intro 3118
mp 1426 3119 2906
intro 3120
mp 1401 3121 2914
intro 3122
mp 1429 3123 1626
intro 3124
intro 3125
intro 3126
gen 3127
gen 3128
gen 3129
gen 3130
mp 1440 3108 3131
intro 3132
intro 3097
gen 3134
intro 3135
gen 3136
gen 3137
gen 3138
gen 3139
mp 1435 3133 3140
intro 3141
* 5 17
= 3143 127
imp 1339 1184
imp 3145 89
imp 3146 89
imp 247 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
= 634 1283
imp 3156 89
all 3157
imp 3158 89
+ 1288 127
= 17 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3159 3165
imp 3166 89
imp 3167 89
imp 1515 3168
imp 3169 89
imp 3170 89
imp 247 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 1526 104
imp 3179 3180
= 634 1840
imp 3182 89
all 3183
imp 3184 89
+ 1845 127
= 17 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3185 3191
imp 3192 89
imp 3193 89
imp 1837 3194
imp 3195 89
imp 3196 89
imp 247 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 1865 104
imp 3205 3206
all 3207
imp 2011 1067
imp 3209 89
imp 3210 89
imp 247 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 2022 104
imp 3219 3220
all 3221
all 3222
spec 1083 267 1626
spec 3223 112 3224
spec 3208 1 3225
spec 3181 5 3226
mp 1363 3227 1626
mp 3155 3228 1626
subst 1527 1 5 3229 1626
intro 3230
mp 1365 1626 1626
intro 3232
intro 3233
mp 1367 1626 3234
intro 3235
dne 3236
mp 1365 3231 3237
intro 3238
mp 1363 1626 1626
intro 3240
intro 3241
mp 1367 1626 3242
intro 3243
dne 3244
mp 1363 3239 3245
intro 3246
mp 1368 3247 1626
mp 3144 1626 3248
intro 3249
gen 3250
mp 1370 1626 3251
intro 3252
dne 3253
intro 3254
mp 1379 1626 1626
intro 3256
intro 3257
mp 1381 1626 3258
intro 3259
dne 3260
mp 1379 3255 3261
intro 3262
mp 1371 1626 1626
intro 3264
intro 3265
mp 1381 1626 3266
intro 3267
dne 3268
mp 1371 3263 3269
intro 3270
mp 1382 1626 1626
intro 3272
intro 3273
mp 1384 1626 3274
intro 3275
dne 3276
mp 1382 3271 3277
intro 3278
mp 1336 1626 1626
intro 3280
intro 3281
mp 1384 1626 3282
intro 3283
dne 3284
mp 1336 3279 3285
intro 3286
mp 1385 1626 1626
intro 3288
intro 3289
mp 1387 1626 3290
intro 3291
dne 3292
mp 1385 3287 3293
intro 3294
mp 1334 1626 1626
intro 3296
intro 3297
mp 1387 1626 3298
intro 3299
dne 3300
mp 1334 3295 3301
intro 3302
mp 1388 3303 1626
intro 3304
intro 3305
gen 3306
gen 3307
gen 3308
gen 3309
gen 3310
mp 1395 3142 3311
intro 3312
imp 1264 89
all 3314
imp 755 1512
all 3316
all 3317
imp 3318 849
imp 3319 89
imp 3320 89
imp 247 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
spec 907 127 1626
spec 3332 5 3333
imp 1817 1512
all 3335
all 3336
imp 3337 1854
imp 3338 89
imp 3339 89
imp 247 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 755 1834
all 3351
all 3352
imp 3353 849
imp 3354 89
imp 3355 89
imp 247 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
spec 907 267 1626
spec 3367 127 3368
* 17 591
* 3370 1
= 3371 267
imp 3372 89
all 3373
imp 3374 89
* 17 112
= 3371 3376
imp 3377 89
all 3378
imp 3379 89
imp 1400 89
* 112 762
* 3382 1
= 3383 148
imp 3384 89
all 3385
imp 3386 89
imp 3387 2033
imp 1219 3388
* 146 1
* 127 5
= 3390 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 912
imp 1372 3396
all 3397
spec 1228 5 1626
spec 3398 584 3399
spec 3389 17 3400
= 267 1
subst 1618 5 0 1626 2760
spec 49 17 1626
subst 2763 0 5 3403 3404
= 1 3376
refl 3143
law 3407
subst 3406 3143 127 1626 3408
subst 3402 3143 0 3405 3409
mp 1494 1626 3410
intro 3411
mp 3381 3401 3412
= 3383 5
imp 3414 89
all 3415
imp 3416 89
subst 3417 127 3143 3409 1626
mp 3380 3413 3418
mp 1882 1626 3419
intro 3420
= 3371 5
imp 3422 89
all 3423
imp 3424 89
= 3383 17
imp 3426 89
all 3427
imp 3428 89
imp 912 3417
imp 3429 3430
* 127 795
* 3432 1
= 3433 17
imp 3434 89
all 3435
imp 3436 89
= 3433 5
imp 3438 89
all 3439
imp 3440 89
imp 912 3441
imp 3437 3442
all 3443
spec 920 922 1626
spec 3444 1 3445
spec 3431 127 3446
= 169 1838
imp 3448 89
all 3449
imp 3450 89
imp 3451 1512
all 3452
all 3453
s 3432
+ 3455 1
s 861
* 3457 5
s 3458
= 3456 3459
imp 3460 89
all 3461
imp 3462 89
* 1 3459
+ 3464 3432
= 17 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3463 3470
imp 3471 89
imp 3472 89
imp 3454 3473
imp 3474 89
imp 3475 89
imp 247 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
= 634 584
imp 3485 89
all 3486
imp 3487 89
+ 635 1
= 3489 591
imp 3490 89
all 3491
imp 3492 89
= 169 2292
imp 3494 89
all 3495
imp 3496 89
imp 3497 1834
all 3498
all 3499
* 267 1234
s 3501
+ 3502 1
s 1281
* 3504 5
s 3505
= 3503 3506
imp 3507 89
all 3508
imp 3509 89
* 1 3506
+ 3511 3501
= 17 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3510 3517
imp 3518 89
imp 3519 89
imp 3500 3520
imp 3521 89
imp 3522 89
imp 247 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 2288 1834
all 3532
all 3533
imp 3534 2308
imp 3535 89
imp 3536 89
imp 247 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 3417
imp 3531 3546
imp 3493 3547
+ 861 1
= 3549 762
imp 3550 89
all 3551
imp 3552 89
= 169 2349
imp 3554 89
all 3555
imp 3556 89
imp 3557 1963
all 3558
all 3559
s 1838
* 3561 5
s 3562
= 634 3563
imp 3564 89
all 3565
imp 3566 89
* 1 3563
+ 3568 127
= 17 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3567 3574
imp 3575 89
imp 3576 89
imp 3560 3577
imp 3578 89
imp 3579 89
imp 247 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 2345 1963
all 3589
all 3590
imp 3591 2365
imp 3592 89
imp 3593 89
imp 247 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 912
imp 3588 3603
imp 3553 3604
all 3605
+ 1281 1
= 3607 112
imp 3608 89
all 3609
imp 3610 89
s 1496
= 169 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 2073
all 3617
all 3618
s 2292
* 3620 5
s 3621
= 634 3622
imp 3623 89
all 3624
imp 3625 89
* 1 3622
+ 3627 127
= 17 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3626 3633
imp 3634 89
imp 3635 89
imp 3619 3636
imp 3637 89
imp 3638 89
imp 247 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 2128 912
imp 3647 3648
imp 3611 3649
all 3650
all 3651
imp 1165 2414
all 3653
all 3654
imp 3655 1184
imp 3656 89
imp 3657 89
imp 247 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 2428 912
imp 3666 3667
imp 132 3668
all 3669
all 3670
all 3671
spec 1216 584 1626
spec 3672 371 3673
spec 3652 267 3674
spec 3606 922 3675
spec 3548 1 3676
= 1488 127
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
spec 2479 112 2480
mp 3682 3683 1626
mp 3488 3677 3684
imp 1165 1512
all 3686
all 3687
imp 3688 1184
imp 3689 89
imp 3690 89
imp 247 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 1277 1834
all 3700
all 3701
imp 3702 1297
imp 3703 89
imp 3704 89
imp 247 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
* 112 1234
s 3714
+ 3715 1
= 3716 3506
imp 3717 89
all 3718
imp 3719 89
+ 3511 3714
= 17 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3720 3726
imp 3727 89
imp 3728 89
imp 3500 3729
imp 3730 89
imp 3731 89
imp 247 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3713 3740
imp 755 1963
all 3742
all 3743
imp 3744 849
imp 3745 89
imp 3746 89
imp 247 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 865 1963
all 3756
all 3757
* 112 1496
s 3759
+ 3760 1
= 3761 874
imp 3762 89
all 3763
imp 3764 89
+ 879 3759
= 17 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3765 3771
imp 3772 89
imp 3773 89
imp 3758 3774
imp 3775 89
imp 3776 89
imp 247 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3755 3785
all 3786
spec 902 584 1626
spec 3787 112 3788
spec 3741 5 3789
mp 3699 3790 1626
mp 3484 3685 3791
mp 3348 3792 1626
mp 3425 3447 3793
imp 3545 2239
spec 3795 1 1626
mp 3348 3796 1626
mp 440 3794 3797
mp 3375 3421 3798
intro 3799
imp 3713 1527
spec 3801 5 1626
mp 3699 3802 1626
mp 3144 3800 3803
mp 89 1626 3804
intro 3805
gen 3806
mp 3350 3369 3807
intro 3808
dne 3809
mp 89 1626 3810
intro 3811
gen 3812
mp 3315 3334 3813
intro 3814
dne 3815
intro 3816
dne 3817
intro 3818
mp 1315 1626 3819
imp 3688 1352
imp 3821 89
imp 3822 89
imp 247 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
spec 3367 17 3368
= 70 267
imp 3835 89
all 3836
imp 3837 89
= 1413 17
imp 3839 89
all 3840
imp 3841 89
imp 912 1417
imp 3842 3843
all 3844
spec 920 5 1626
spec 3845 1 3846
spec 918 127 3847
imp 3337 3194
imp 3849 89
imp 3850 89
imp 247 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
= 1806 267
imp 3860 89
all 3861
imp 3862 89
= 3489 2294
imp 3864 89
all 3865
imp 3866 89
+ 2299 267
= 17 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3867 3873
imp 3874 89
imp 3875 89
imp 3534 3876
imp 3877 89
imp 3878 89
imp 247 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3713 916
imp 3887 3888
imp 3863 3889
= 1939 584
imp 3891 89
all 3892
imp 3893 89
= 634 2351
imp 3895 89
all 3896
imp 3897 89
+ 2356 127
= 17 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3898 3904
imp 3905 89
imp 3906 89
imp 3591 3907
imp 3908 89
imp 3909 89
imp 247 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 1817 1963
all 3919
all 3920
imp 3921 1854
imp 3922 89
imp 3923 89
imp 247 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 912
imp 3918 3933
imp 3894 3934
all 3935
= 2051 112
imp 3937 89
all 3938
imp 3939 89
= 169 1947
imp 3941 89
all 3942
imp 3943 89
imp 3944 2073
all 3945
all 3946
* 3612 5
s 3948
= 634 3949
imp 3950 89
all 3951
imp 3952 89
* 1 3949
+ 3954 127
= 17 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3953 3960
imp 3961 89
imp 3962 89
imp 3947 3963
imp 3964 89
imp 3965 89
imp 247 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 3648
imp 3940 3975
all 3976
all 3977
spec 3672 267 3673
spec 3978 112 3979
spec 3936 5 3980
spec 3890 1 3981
mp 3681 3982 1626
mp 3859 3983 1626
mp 3831 3984 1626
mp 912 3848 3985
spec 438 17 1626
spec 3801 1 1626
mp 3831 3988 1626
mp 1365 3987 3989
intro 3990
mp 440 3986 3991
mp 3838 1626 3992
intro 3993
gen 3994
mp 3833 3834 3995
intro 3996
dne 3997
intro 3998
gen 3999
intro 4000
mp 1316 3820 4001
intro 4002
intro 4003
intro 4004
intro 4005
intro 4006
gen 4007
gen 4008
gen 4009
gen 4010
gen 4011
mp 1328 3313 4012
intro 4013
spec 328 1 1626
= 127 193
imp 4016 89
all 4017
spec 198 112 1626
mp 1372 4019 1626
= 148 17
* 148 193
= 4022 220
* 146 193
* 112 193
= 4024 4025
= 146 112
imp 4026 4027
* 1123 193
= 4029 221
= 1123 5
imp 4030 4031
all 4032
spec 229 148 1626
spec 4033 17 4034
spec 4028 1 4035
= 3390 326
* 146 267
= 4038 1
* 127 112
* 4040 5
* 17 127
* 267 127
* 4043 17
= 4044 1
* 1 267
= 1268 4046
spec 66 127 1626
spec 4047 17 4048
subst 4045 146 4042 4049 1626
* 112 127
* 5 4051
= 1 4044
* 4051 5
* 127 267
* 4055 17
= 4056 1
* 5 127
* 112 4058
* 17 267
* 127 4060
= 4061 1
* 5 112
* 4063 127
* 4042 1
* 17 1413
= 4065 4066
* 148 1
* 112 59
= 4068 4069
all 4070
spec 86 5 1626
spec 4071 112 4072
spec 4067 127 4073
* 148 127
= 4038 4046
= 1413 2799
spec 66 112 1626
spec 4077 5 4078
refl 4075
law 4080
subst 4076 148 4063 4079 4081
= 1 4038
* 127 70
= 3390 4084
* 267 5
* 4086 1
* 267 59
= 4087 4088
all 4089
spec 86 112 1626
spec 4090 5 4091
spec 4085 127 4092
subst 4083 4075 4059 4093 4081
subst 4062 4075 4064 4082 4094
subst 4062 4064 4052 4074 4095
* 112 3391
* 267 17
* 127 4098
= 4099 1413
spec 4047 5 4048
refl 4097
law 4102
subst 4100 3391 4058 4101 4103
* 4055 1
* 127 1268
= 4105 4106
spec 4090 127 4091
spec 4107 5 4108
subst 4057 4097 4059 4104 4109
subst 4057 4059 4052 4096 4110
= 4044 1364
spec 4047 112 4048
refl 4041
law 4114
subst 4112 4040 4051 4113 4115
subst 4045 4054 4052 4111 4116
subst 4053 4041 4052 4117 4115
subst 4039 4064 4052 4074 4082
subst 4039 4052 4041 4118 4119
subst 4039 4041 4042 4050 4120
subst 4037 127 193 1626 4121
mp 4023 4036 4122
mp 4021 1626 4123
intro 4124
gen 4125
mp 4018 4020 4126
intro 4127
dne 4128
mp 909 4015 4129
intro 4130
mp 330 1626 4131
intro 4132
gen 4133
mp 1223 1626 4134
intro 4135
dne 4136
intro 4137
intro 4138
gen 4139
gen 4140
gen 4141
mp 1229 4014 4142
intro 4143
spec 3367 1 3368
= 3489 1283
imp 4146 89
all 4147
imp 4148 89
+ 1288 267
= 17 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4149 4155
imp 4156 89
imp 4157 89
imp 1515 4158
imp 4159 89
imp 4160 89
imp 247 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
* 584 112
s 4170
+ 4171 1
= 4172 1283
imp 4173 89
all 4174
imp 4175 89
+ 1288 4170
= 17 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4176 4182
imp 4183 89
imp 4184 89
imp 1515 4185
imp 4186 89
imp 4187 89
imp 247 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
* 591 127
s 4197
+ 4198 1
= 4199 1840
imp 4200 89
all 4201
imp 4202 89
+ 1845 4197
= 17 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
imp 4211 89
imp 1837 4212
imp 4213 89
imp 4214 89
imp 247 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
= 3391 1
imp 1865 4224
imp 4223 4225
= 634 2294
imp 4227 89
all 4228
imp 4229 89
+ 2299 127
= 17 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4230 4236
imp 4237 89
imp 4238 89
imp 2291 4239
imp 4240 89
imp 4241 89
imp 247 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 2319 104
imp 4250 4251
all 4252
imp 2117 1067
imp 4254 89
imp 4255 89
imp 247 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 2128 104
imp 4264 4265
all 4266
all 4267
spec 1083 584 1626
spec 4268 127 4269
spec 4253 326 4270
spec 4226 17 4271
imp 583 1834
all 4273
all 4274
* 371 5
s 4276
= 4199 4277
imp 4278 89
all 4279
imp 4280 89
* 1 4277
+ 4282 4197
= 17 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4281 4288
imp 4289 89
imp 4290 89
imp 4275 4291
imp 4292 89
imp 4293 89
imp 247 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
+ 1496 591
= 169 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 1834
all 4308
all 4309
* 591 112
s 4311
+ 4312 1
+ 795 267
s 4314
* 4315 5
s 4316
= 4313 4317
imp 4318 89
all 4319
imp 4320 89
* 1 4317
+ 4322 4311
= 17 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4321 4328
imp 4329 89
imp 4330 89
imp 4310 4331
imp 4332 89
imp 4333 89
imp 247 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 1910 4342
+ 1818 584
= 169 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 1963
all 4349
all 4350
* 762 112
s 4352
+ 4353 1
+ 1234 127
s 4355
* 4356 5
s 4357
= 4354 4358
imp 4359 89
all 4360
imp 4361 89
* 1 4358
+ 4363 4352
= 17 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4362 4369
imp 4370 89
imp 4371 89
imp 4351 4372
imp 4373 89
imp 4374 89
imp 247 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 3755 4383
all 4384
= 3549 1840
imp 4386 89
all 4387
imp 4388 89
+ 1845 584
= 17 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4389 4395
imp 4396 89
imp 4397 89
imp 3337 4398
imp 4399 89
imp 4400 89
imp 247 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 755 2073
all 4410
all 4411
imp 4412 849
imp 4413 89
imp 4414 89
imp 247 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
+ 1947 584
= 169 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 2073
all 4429
all 4430
+ 1496 127
s 4432
* 4433 5
s 4434
= 1125 4435
imp 4436 89
all 4437
imp 4438 89
* 1 4435
+ 4440 1123
= 17 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4439 4446
imp 4447 89
imp 4448 89
imp 4431 4449
imp 4450 89
imp 4451 89
imp 247 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4423 4460
all 4461
all 4462
imp 3545 4463
imp 755 2414
all 4465
all 4466
imp 4467 849
imp 4468 89
imp 4469 89
imp 247 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 1119 2414
all 4479
all 4480
imp 4481 1143
imp 4482 89
imp 4483 89
imp 247 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4478 4492
all 4493
all 4494
imp 3755 4495
all 4496
spec 1160 584 1626
spec 4497 267 4498
spec 4464 112 4499
mp 4409 4500 1626
spec 4385 5 4501
spec 4343 1 4502
mp 3329 4503 1626
subst 4302 547 127 1626 4504
mp 4196 4272 4505
mp 4169 4506 1626
= 326 326
= 1413 3391
imp 4509 89
spec 4510 1 1626
refl 326
law 4512
mp 4508 4511 4513
intro 4514
subst 1272 326 17 4507 4515
mp 1759 1626 4516
intro 4517
gen 4518
mp 3331 4145 4519
intro 4520
dne 4521
mp 330 1626 4522
intro 4523
gen 4524
mp 131 1626 4525
intro 4526
dne 4527
intro 4528
intro 4529
intro 4530
gen 4531
gen 4532
gen 4533
gen 4534
gen 4535
mp 1217 4144 4536
intro 4537
imp 865 1100
all 4539
all 4540
imp 4541 981
imp 4542 89
imp 4543 89
imp 247 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
+ 762 861
= 169 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 1100
all 4558
all 4559
+ 584 633
s 4561
* 4562 5
s 4563
= 1125 4564
imp 4565 89
all 4566
imp 4567 89
* 1 4564
+ 4569 1123
= 17 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4568 4575
imp 4576 89
imp 4577 89
imp 4560 4578
imp 4579 89
imp 4580 89
imp 247 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4552 4589
all 4590
imp 1156 4591
all 4592
imp 2170 953
imp 4594 89
imp 4595 89
imp 247 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
+ 591 0
= 169 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 1012
all 4610
all 4611
s 4040
+ 4613 1
+ 267 0
s 4615
* 4616 5
s 4617
= 4614 4618
imp 4619 89
all 4620
imp 4621 89
* 1 4618
+ 4623 4040
= 17 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4622 4629
imp 4630 89
imp 4631 89
imp 4612 4632
imp 4633 89
imp 4634 89
imp 247 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4604 4643
all 4644
ind 1156
+ 762 0
= 169 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 1100
all 4652
all 4653
+ 584 0
s 4655
* 4656 5
s 4657
= 737 4658
imp 4659 89
all 4660
imp 4661 89
* 1 4658
+ 4663 112
= 17 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4662 4669
imp 4670 89
imp 4671 89
imp 4654 4672
imp 4673 89
imp 4674 89
imp 247 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
= 1 69
= 70 17
= 1 5
imp 1748 965
spec 967 112 1626
spec 4687 1 4688
mp 4604 4689 1626
refl 1
law 4691
subst 4686 1 51 4690 4692
spec 53 5 1626
subst 4685 51 1 4693 4694
refl 59
law 4696
subst 4684 59 5 4695 4697
imp 583 1100
all 4699
all 4700
= 3489 4277
imp 4702 89
all 4703
imp 4704 89
+ 4282 267
= 17 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4705 4711
imp 4712 89
imp 4713 89
imp 4701 4714
imp 4715 89
imp 4716 89
imp 247 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
+ 17 0
+ 112 0
= 1 4727
add0 17
law 4729
refl 4726
law 4731
subst 4728 4726 17 4730 4732
subst 4725 17 4726 4733 1626
subst 4683 5 59 4698 4734
intro 4735
gen 4736
mp 4645 4646 4737
= 5 4046
imp 4739 89
imp 1264 4740
imp 4741 89
imp 4742 89
all 4743
= 169 1281
imp 4745 89
all 4746
imp 4747 89
imp 4748 1250
all 4749
all 4750
s 635
* 4752 5
s 4753
= 737 4754
imp 4755 89
all 4756
imp 4757 89
* 1 4754
+ 4759 112
= 17 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4758 4765
imp 4766 89
imp 4767 89
imp 4751 4768
imp 4769 89
imp 4770 89
imp 247 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
* 1 584
= 5 4780
imp 4781 89
imp 3831 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4779 4787
imp 865 1512
all 4789
all 4790
imp 4791 981
imp 4792 89
imp 4793 89
imp 247 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
* 1 591
= 5 4803
imp 4804 89
imp 1910 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4802 4810
all 4811
spec 1053 127 1626
spec 4812 5 4813
spec 4788 1 4814
mp 4552 4815 1626
+ 795 1281
= 169 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 1250
all 4822
all 4823
* 584 127
s 4825
+ 4826 1
+ 591 635
s 4828
* 4829 5
s 4830
= 4827 4831
imp 4832 89
all 4833
imp 4834 89
* 1 4831
+ 4836 4825
= 17 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4835 4842
imp 4843 89
imp 4844 89
imp 4824 4845
imp 4846 89
imp 4847 89
imp 247 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
+ 1234 1838
= 169 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 1512
all 4862
all 4863
s 4553
* 4865 5
s 4866
= 737 4867
imp 4868 89
all 4869
imp 4870 89
* 1 4867
+ 4872 112
= 17 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4871 4878
imp 4879 89
imp 4880 89
imp 4864 4881
imp 4882 89
imp 4883 89
imp 247 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
* 326 267
* 3391 584
= 4894 1
* 112 4046
* 127 922
= 4897 1413
subst 1618 5 4046 1626 2760
refl 4896
law 4900
subst 4898 4046 5 4899 4901
* 1 869
= 1 4897
= 4897 1
* 1043 267
* 4058 1
* 5 1413
= 4907 4908
spec 86 1 1626
spec 85 112 4910
spec 4909 267 4911
= 4894 4780
spec 4077 1 4078
refl 4893
law 4915
subst 4913 326 1043 4914 4916
= 1 4894
* 3391 1
* 127 59
= 4919 4920
spec 4090 1 4091
spec 4921 267 4922
subst 4918 4893 4896 4923 4916
subst 4905 4893 4906 4917 4924
subst 4905 4906 4903 4912 4925
subst 4904 4896 4903 4926 4901
subst 4895 4906 4903 4912 4917
subst 4895 4903 4896 4927 4928
subst 4895 4896 148 4902 4929
imp 583 1512
all 4931
all 4932
* 4197 795
s 4934
+ 4935 1
= 4936 4277
imp 4937 89
all 4938
imp 4939 89
+ 4282 4934
= 17 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4940 4946
imp 4947 89
imp 4948 89
imp 4933 4949
imp 4950 89
imp 4951 89
imp 247 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
s 133
+ 127 168
+ 267 112
s 4963
= 4964 1
+ 17 127
+ 51 4966
+ 267 371
= 1 4968
= 4968 1
+ 51 17
+ 127 4971
+ 51 112
+ 267 4973
= 4974 1
+ 51 133
+ 51 4963
= 4977 304
+ 1 267
= 1329 4979
spec 15 127 1626
spec 4980 17 4981
refl 4976
law 4983
subst 4978 133 4966 4982 4984
+ 267 304
+ 51 1329
= 4986 4987
+ 584 8
+ 5 1488
= 4989 4990
all 4991
spec 34 127 1626
spec 4992 51 4993
spec 4988 17 4994
subst 4975 4976 4967 4985 4995
= 4968 1329
= 371 1
+ 17 51
+ 1 112
= 113 5000
spec 15 17 1626
spec 5001 51 5002
+ 112 51
= 1 5004
= 5004 1
s 4726
s 4727
= 5008 193
refl 5007
law 5010
subst 5009 4726 17 4730 5011
addS 17 0
law 5013
subst 5006 5007 168 5012 5014
refl 4999
law 5016
subst 5005 4999 168 5015 5017
subst 4998 4999 4971 5003 5018
refl 4962
law 5020
subst 4997 168 4971 5019 5021
subst 4970 4972 4967 4996 5022
subst 4969 4962 4967 5023 5021
+ 4966 51
+ 112 267
+ 5026 51
= 5027 1
+ 51 127
+ 17 5029
+ 112 304
+ 51 113
= 5031 5032
+ 127 8
+ 5 128
= 5034 5035
all 5036
spec 34 17 1626
spec 5037 51 5038
spec 5033 127 5039
+ 127 51
+ 17 5041
+ 267 51
+ 112 5043
= 5044 113
spec 4980 51 4981
refl 5042
law 5047
subst 5045 5041 5029 5046 5048
+ 5026 1
+ 112 1329
= 5050 5051
+ 127 5
+ 5053 1
= 5054 5034
all 5055
spec 23 17 1626
spec 5056 127 5057
spec 5052 51 5058
subst 5028 5042 5030 5049 5059
subst 5028 5030 4967 5040 5060
s 4966
= 1 5027
+ 4966 0
s 5064
+ 5026 0
s 5066
= 5067 193
add0 4966
law 5069
refl 5065
law 5071
subst 5068 5064 4966 5070 5072
addS 4966 0
law 5074
subst 5028 5065 5062 5073 5075
refl 5025
law 5077
subst 5063 5025 5062 5076 5078
= 4964 193
refl 4961
law 5081
subst 5080 133 4966 4982 5082
subst 4965 5062 5025 5079 5083
subst 4965 5025 4967 5061 5084
subst 4965 4967 4962 5024 5085
+ 795 591
= 169 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 1250
all 5092
all 5093
+ 591 267
s 5095
* 5096 5
s 5097
= 4172 5098
imp 5099 89
all 5100
imp 5101 89
* 1 5098
+ 5103 4170
= 17 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5102 5109
imp 5110 89
imp 5111 89
imp 5094 5112
imp 5113 89
imp 5114 89
imp 247 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
+ 1234 762
= 169 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 1512
all 5129
all 5130
s 1115
* 5132 5
s 5133
= 737 5134
imp 5135 89
all 5136
imp 5137 89
* 1 5134
+ 5139 112
= 17 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5138 5145
imp 5146 89
imp 5147 89
imp 5131 5148
imp 5149 89
imp 5150 89
imp 247 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
s 5124
= 169 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 1512
all 5165
all 5166
* 112 795
s 5168
+ 5169 1
s 5132
* 5171 5
s 5172
= 5170 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 5168
= 17 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
imp 5186 89
imp 5167 5187
imp 5188 89
imp 5189 89
imp 247 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5159 5198
imp 865 1834
all 5200
all 5201
= 3716 874
imp 5203 89
all 5204
imp 5205 89
+ 879 3714
= 17 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5206 5212
imp 5213 89
imp 5214 89
imp 5202 5215
imp 5216 89
imp 5217 89
imp 247 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 3364 5226
all 5227
spec 902 267 1626
spec 5228 133 5229
spec 5199 326 5230
= 4313 5134
imp 5232 89
all 5233
imp 5234 89
+ 5139 4311
= 17 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
imp 5243 89
imp 5131 5244
imp 5245 89
imp 5246 89
imp 247 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 3831 5255
spec 5256 1 1626
mp 1264 5257 1626
mp 5123 5231 5258
subst 4960 4961 4962 5086 5259
subst 4892 4893 148 4930 5260
intro 5261
mp 4739 1626 1626
intro 5263
intro 5264
mp 4741 1626 5265
intro 5266
dne 5267
mp 4739 5262 5268
intro 5269
mp 1264 1626 1626
intro 5271
intro 5272
mp 4741 1626 5273
intro 5274
dne 5275
mp 1264 5270 5276
intro 5277
mp 4742 5278 1626
mp 4856 1626 5279
intro 5280
gen 5281
mp 4744 4816 5282
intro 5283
dne 5284
intro 5285
gen 5286
intro 5287
gen 5288
mp 4593 4738 5289
intro 5290
gen 5291
gen 5292
gen 5293
mp 1161 4538 5294
intro 5295
imp 4748 1012
all 5297
all 5298
= 634 4754
imp 5300 89
all 5301
imp 5302 89
+ 4759 127
= 17 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5303 5309
imp 5310 89
imp 5311 89
imp 5299 5312
imp 5313 89
imp 5314 89
imp 247 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5299 4768
imp 5324 89
imp 5325 89
imp 247 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 104
imp 5323 5335
all 5336
all 5337
imp 1082 5338
all 5339
imp 251 845
all 5341
all 5342
= 634 234
imp 5344 89
all 5345
imp 5346 89
+ 239 127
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
imp 5343 953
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
ind 1082
= 17 1
imp 4604 965
spec 967 17 1626
spec 5385 1 5386
mp 5378 5387 1626
subst 4686 1 51 5388 4692
spec 5385 5 5386
mp 5367 5390 1626
subst 5384 51 1 5389 5391
intro 5392
intro 5393
gen 5394
gen 5395
mp 5382 5383 5396
imp 1168 1352
imp 5398 89
imp 5399 89
imp 247 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
= 17 2799
imp 5409 89
imp 5408 5410
imp 5411 89
imp 5412 89
all 5413
imp 3451 1100
all 5415
all 5416
= 737 3459
imp 5418 89
all 5419
imp 5420 89
+ 3464 112
= 17 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5421 5427
imp 5428 89
imp 5429 89
imp 5417 5430
imp 5431 89
imp 5432 89
imp 247 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 1308 4740
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5441 5446
imp 865 1250
all 5448
all 5449
imp 5450 981
imp 5451 89
imp 5452 89
imp 247 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 1571 4782
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5461 5466
all 5467
spec 1053 112 1626
spec 5468 17 5469
spec 5447 5 5470
mp 5323 5471 1626
= 17 4046
imp 5473 89
imp 1308 5474
imp 5475 89
imp 5476 89
all 5477
= 634 3459
imp 5479 89
all 5480
imp 5481 89
+ 3464 127
= 17 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5482 5488
imp 5489 89
imp 5490 89
imp 5417 5491
imp 5492 89
imp 5493 89
imp 247 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 3497 1250
all 5503
all 5504
= 737 3506
imp 5506 89
all 5507
imp 5508 89
+ 3511 112
= 17 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5509 5515
imp 5516 89
imp 5517 89
imp 5505 5518
imp 5519 89
imp 5520 89
imp 247 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 3348 4782
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5529 5534
spec 4812 112 4813
spec 5535 5 5536
mp 5502 5537 1626
= 112 17
* 17 584
= 5540 1
= 1 112
mp 5473 1626 1626
intro 5543
intro 5544
mp 5475 1626 5545
intro 5546
dne 5547
refl 17
law 5549
subst 5542 17 4046 5548 5550
= 5540 4780
imp 1280 3168
imp 5553 89
imp 5554 89
imp 247 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
= 3489 1840
imp 5564 89
all 5565
imp 5566 89
+ 1845 267
= 17 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5567 5573
imp 5574 89
imp 5575 89
imp 3337 5576
imp 5577 89
imp 5578 89
imp 247 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 3348 5384
imp 5587 5588
imp 3534 4239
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
imp 3545 104
imp 5600 5601
all 5602
spec 5603 5 1626
spec 5589 1 5604
= 112 268
imp 5606 89
imp 5563 5607
mp 5563 1626 1626
intro 5609
intro 5610
mp 5608 1626 5611
intro 5612
dne 5613
mp 5563 5605 5614
mp 1308 1626 1626
intro 5616
intro 5617
mp 5475 1626 5618
intro 5619
dne 5620
mp 1308 5615 5621
refl 268
law 5623
subst 5552 5 1 5622 5624
subst 5541 4046 17 5551 5625
mp 5606 1626 1626
intro 5627
intro 5628
mp 5608 1626 5629
intro 5630
dne 5631
subst 2231 268 17 5626 5632
mp 5539 1626 5633
intro 5634
gen 5635
mp 5478 5538 5636
intro 5637
dne 5638
mp 37 1626 5639
intro 5640
gen 5641
mp 5414 5472 5642
intro 5643
dne 5644
intro 5645
intro 5646
gen 5647
gen 5648
intro 5649
gen 5650
mp 5340 5397 5651
gen 5652
mp 1084 5296 5653
intro 5654
imp 5414 89
= 112 4046
imp 5657 89
imp 1308 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
* 635 17
s 5664
= 7 5665
imp 5666 89
all 5667
imp 5668 89
* 1 5665
+ 5670 5
= 112 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
imp 5678 89
all 5679
= 267 259
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 257 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
all 5690
spec 408 5 1626
spec 5691 1 5692
spec 406 112 5693
= 127 4780
imp 5695 89
imp 3348 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
spec 5699 1 1626
= 127 240
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 238 5707
imp 5708 89
= 584 259
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 257 5714
imp 5715 89
= 584 1092
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 1091 5721
imp 5722 89
imp 5716 5723
imp 1165 5724
all 5725
all 5726
= 169 1170
imp 5728 89
all 5729
imp 5730 89
+ 1175 17
= 127 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 5731 5737
imp 5738 89
imp 5739 89
imp 5727 5740
imp 5741 89
imp 5742 89
imp 5709 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
spec 1306 17 1626
s 2182
= 232 5750
imp 5751 89
all 5752
imp 5753 89
* 1 5750
+ 5755 51
= 112 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5754 5761
imp 5762 89
* 271 127
s 5764
= 999 5765
imp 5766 89
all 5767
imp 5768 89
* 1 5765
+ 5770 997
= 267 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5769 5776
imp 5777 89
imp 819 5778
imp 996 5779
all 5780
all 5781
imp 5782 5679
imp 5783 89
imp 5784 89
imp 5763 5785
imp 5786 89
spec 5746 5 1626
mp 5763 1626 1626
= 737 1838
imp 5790 89
all 5791
imp 5792 89
= 7 456
imp 5794 89
all 5795
imp 5796 89
* 1 456
+ 5798 5
= 584 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5797 5804
imp 5805 89
s 371
* 5807 267
s 5808
= 1087 5809
imp 5810 89
all 5811
imp 5812 89
* 1 5809
+ 5814 1085
= 584 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5813 5820
imp 5821 89
imp 5806 5822
imp 5793 5823
* 271 584
s 5825
= 1237 5826
imp 5827 89
all 5828
imp 5829 89
* 1 5826
+ 5831 1235
= 591 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5830 5837
imp 5838 89
imp 600 5839
imp 3497 5840
all 5841
spec 5842 5 1626
spec 5824 1 5843
= 1806 1281
imp 5845 89
all 5846
imp 5847 89
= 737 762
imp 5849 89
all 5850
imp 5851 89
= 1939 5
imp 5853 89
all 5854
imp 5855 89
= 737 5
imp 5857 89
all 5858
imp 5859 89
imp 5856 5860
imp 5852 5861
= 634 17
imp 5863 89
all 5864
imp 5865 89
= 634 5
imp 5867 89
all 5868
imp 5869 89
imp 108 5870
imp 5866 5871
all 5872
spec 125 6 1626
spec 5873 584 5874
spec 5862 861 5875
mp 996 5876 1626
spec 102 584 1626
mp 5848 5877 5878
mp 4748 5844 5879
mp 819 5880 1626
intro 5881
intro 5882
gen 5883
gen 5884
mp 5782 1626 5885
mp 5678 5886 1626
intro 5887
mp 5784 5789 5888
intro 5889
mp 5787 5788 5890
intro 5891
mp 5748 5749 5892
intro 5893
mp 1308 1626 5894
* 4752 17
s 5896
= 924 5897
imp 5898 89
all 5899
imp 5900 89
* 1 5897
+ 5902 922
= 112 5903
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 5901 5908
imp 5909 89
= 634 5897
imp 5911 89
all 5912
imp 5913 89
+ 5902 127
= 112 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5914 5920
imp 5921 89
* 3457 112
s 5923
= 3489 5924
imp 5925 89
all 5926
imp 5927 89
* 1 5924
+ 5929 267
= 127 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5928 5935
imp 5936 89
= 7 5924
imp 5938 89
all 5939
imp 5940 89
+ 5929 5
= 127 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5941 5947
imp 5948 89
imp 5949 2231
imp 5937 5950
* 3504 127
s 5952
= 169 5953
imp 5954 89
all 5955
imp 5956 89
* 1 5953
+ 5958 17
= 267 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5957 5964
imp 5965 89
= 7 5953
imp 5967 89
all 5968
imp 5969 89
+ 5958 5
= 267 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5970 5976
imp 5977 89
imp 5978 104
imp 5966 5979
all 5980
= 169 456
imp 5982 89
all 5983
imp 5984 89
+ 5798 17
= 584 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5985 5991
imp 5992 89
imp 5806 104
imp 5993 5994
all 5995
all 5996
= 591 534
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 532 6002
imp 6003 89
= 591 689
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 688 6009
imp 6010 89
imp 6011 104
imp 6004 6012
all 6013
all 6014
all 6015
spec 702 17 1626
spec 6016 5 6017
spec 5997 633 6018
spec 5981 112 6019
spec 5951 4046 6020
mp 5922 6021 1626
= 3489 635
imp 6023 89
all 6024
imp 6025 89
= 3549 861
imp 6027 89
all 6028
imp 6029 89
* 861 112
s 6031
= 7 6032
imp 6033 89
all 6034
imp 6035 89
* 1 6032
+ 6037 5
= 127 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6036 6043
imp 6044 89
= 832 5924
imp 6046 89
all 6047
imp 6048 89
+ 5929 830
= 127 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6049 6055
imp 6056 89
imp 6045 6057
imp 6030 6058
imp 4748 5779
all 6060
spec 6061 127 1626
spec 6059 1 6062
spec 92 633 1626
mp 6026 6063 6064
mp 5678 6065 1626
mp 5910 6022 6066
mp 5657 5895 6067
intro 6068
mp 5660 5702 6069
intro 6070
mp 5701 1626 6071
intro 6072
gen 6073
mp 5680 5694 6074
intro 6075
dne 6076
intro 6077
mp 980 1626 1626
intro 6079
intro 6080
mp 982 1626 6081
intro 6082
dne 6083
mp 980 6078 6084
intro 6085
mp 868 1626 1626
intro 6087
intro 6088
mp 982 1626 6089
intro 6090
dne 6091
mp 868 6086 6092
intro 6093
mp 983 1626 1626
intro 6095
intro 6096
mp 985 1626 6097
intro 6098
dne 6099
mp 983 6094 6100
intro 6101
mp 247 1626 1626
intro 6103
intro 6104
mp 985 1626 6105
intro 6106
dne 6107
mp 247 6102 6108
intro 6109
mp 986 6110 1626
mp 5663 1626 6111
intro 6112
gen 6113
mp 988 1626 6114
intro 6115
dne 6116
mp 5656 1626 6117
intro 6118
gen 6119
mp 991 1626 6120
intro 6121
dne 6122
intro 6123
gen 6124
gen 6125
gen 6126
mp 1054 5655 6127
intro 6128
= 5 51
= 17 51
= 634 5750
imp 6132 89
all 6133
imp 6134 89
+ 5755 127
= 112 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6135 6141
imp 6142 89
= 7 5750
imp 6144 89
all 6145
imp 6146 89
+ 5755 5
= 112 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6147 6153
imp 6154 89
= 112 1
imp 6155 6156
imp 6143 6157
* 51 112
s 6159
= 169 6160
imp 6161 89
all 6162
imp 6163 89
* 1 6160
+ 6165 17
= 127 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6164 6171
imp 6172 89
= 7 6160
imp 6174 89
all 6175
imp 6176 89
+ 6165 5
= 127 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6177 6183
imp 6184 89
imp 6185 104
imp 6173 6186
all 6187
= 584 534
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 532 6193
imp 6194 89
= 584 689
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 688 6200
imp 6201 89
imp 6202 104
imp 6195 6203
all 6204
all 6205
all 6206
spec 702 5 1626
spec 6207 1 6208
spec 700 0 6209
spec 6188 17 6210
spec 6158 51 6211
mp 952 6212 1626
mp 247 6213 1626
intro 6214
mp 952 1626 1626
intro 6216
intro 6217
mp 954 1626 6218
intro 6219
dne 6220
mp 952 6215 6221
intro 6222
mp 940 1626 1626
intro 6224
intro 6225
mp 954 1626 6226
intro 6227
dne 6228
mp 940 6223 6229
intro 6230
mp 955 1626 1626
intro 6232
intro 6233
mp 957 1626 6234
intro 6235
dne 6236
mp 955 6231 6237
intro 6238
mp 957 1626 6105
intro 6240
dne 6241
mp 247 6239 6242
intro 6243
mp 958 6244 1626
mp 6131 1626 6245
intro 6246
gen 6247
mp 960 1626 6248
intro 6249
dne 6250
mp 6130 1626 6251
intro 6252
gen 6253
mp 963 1626 6254
intro 6255
dne 6256
intro 6257
gen 6258
gen 6259
mp 968 6129 6260
intro 6261
= 1268 112
imp 6263 89
all 6264
imp 6265 89
= 4920 17
spec 6264 59 1626
* 267 69
= 6269 1
* 4098 5
= 6271 1
= 6271 64
refl 4919
law 6274
subst 6273 3391 112 1626 6275
subst 6272 326 17 1626 6276
= 1 6271
* 4098 1
* 267 70
= 6279 6280
* 584 5
* 6282 1
* 584 59
= 6283 6284
all 6285
spec 86 127 1626
spec 6286 5 6287
spec 6281 1 6288
subst 6278 4919 4920 6289 6275
subst 6270 4919 17 6277 6290
mp 6267 6268 6291
intro 6292
mp 6266 1626 6293
intro 6294
gen 6295
mp 329 1626 6296
intro 6297
dne 6298
mp 3842 1626 6299
intro 6300
gen 6301
mp 329 1626 6302
intro 6303
dne 6304
intro 6305
intro 6306
gen 6307
gen 6308
gen 6309
mp 921 6262 6310
intro 6311
imp 992 89
all 6313
imp 6314 89
imp 906 6315
all 6316
imp 964 89
all 6318
imp 6319 89
ind 906
spec 6318 51 1626
spec 302 1 1626
mp 302 6322 6323
intro 6324
mp 6320 6321 6325
imp 5334 89
all 6327
imp 6328 89
spec 6327 1364 1626
* 112 584
s 6331
+ 6332 1
= 6333 4754
imp 6334 89
all 6335
imp 6336 89
+ 4759 6331
= 17 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6337 6343
imp 6344 89
imp 6345 89
imp 5299 6346
imp 6347 89
imp 6348 89
imp 247 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 1042 6357
* 112 591
s 6359
+ 6360 1
= 6361 874
imp 6362 89
all 6363
imp 6364 89
+ 879 6359
= 17 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6365 6371
imp 6372 89
imp 6373 89
imp 4541 6374
imp 6375 89
imp 6376 89
imp 247 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 1114 6385
all 6386
spec 902 17 1626
spec 6387 5 6388
spec 6358 1 6389
mp 860 6390 1626
mp 899 6330 6391
intro 6392
mp 6329 1626 6393
intro 6394
gen 6395
mp 905 1626 6396
intro 6397
dne 6398
intro 6399
gen 6400
mp 6317 6326 6401
gen 6402
mp 908 6312 6403
intro 6404
* 127 584
s 6406
+ 6407 1
= 6408 4754
imp 6409 89
all 6410
imp 6411 89
+ 4759 6406
= 17 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6412 6418
imp 6419 89
imp 6420 89
imp 5299 6421
imp 6422 89
imp 6423 89
imp 247 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
* 267 591
s 6433
+ 6434 1
= 6435 3459
imp 6436 89
all 6437
imp 6438 89
+ 3464 6433
= 17 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6439 6445
imp 6446 89
imp 6447 89
imp 5417 6448
imp 6449 89
imp 6450 89
imp 247 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
= 7 453
imp 6460 89
all 6461
imp 6462 89
* 1 453
+ 6464 5
= 584 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6463 6470
imp 6471 89
imp 6472 266
imp 3451 6473
all 6474
all 6475
imp 6476 89
imp 6447 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 600 266
imp 3497 6485
all 6486
all 6487
imp 6488 89
imp 5517 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
= 795 764
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 761 6502
imp 6503 89
imp 6504 266
imp 755 6505
all 6506
all 6507
imp 6508 89
imp 751 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
all 6517
all 6518
spec 787 5 1626
spec 6519 1 6520
spec 785 371 6521
spec 6497 4042 6522
* 584 762
s 6524
+ 6525 1
= 6526 3506
imp 6527 89
all 6528
imp 6529 89
+ 3511 6524
= 17 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6530 6536
imp 6537 89
imp 6538 89
imp 5505 6539
imp 6540 89
imp 6541 89
imp 247 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 3557 1512
all 6551
all 6552
* 591 795
s 6554
+ 6555 1
= 6556 3563
imp 6557 89
all 6558
imp 6559 89
+ 3568 6554
= 17 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 6560 6566
imp 6567 89
imp 6568 89
imp 6553 6569
imp 6570 89
imp 6571 89
imp 247 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
= 112 240
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 238 6585
imp 6586 89
= 267 1242
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 1241 6592
imp 6593 89
imp 5687 6594
imp 3497 6595
all 6596
all 6597
= 112 6531
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6530 6603
imp 6604 89
imp 6605 89
imp 6598 6606
imp 6607 89
imp 6608 89
imp 6587 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
spec 6578 5 1626
spec 6612 1 1626
= 232 6160
imp 6617 89
all 6618
imp 6619 89
+ 6165 51
= 127 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6620 6626
imp 6627 89
= 304 861
imp 6629 89
all 6630
imp 6631 89
= 304 1281
imp 6633 89
all 6634
imp 6635 89
* 51 127
s 6637
= 7 6638
imp 6639 89
all 6640
imp 6641 89
* 1 6638
+ 6643 5
= 267 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6642 6649
imp 6650 89
imp 6651 6155
imp 6636 6652
spec 6475 0 1626
spec 6653 51 6654
spec 308 267 1626
mp 6632 6655 6656
mp 6628 6657 1626
mp 247 1626 6658
= 5 591
imp 6660 89
* 271 267
s 6662
= 1087 6663
imp 6664 89
all 6665
imp 6666 89
* 1 6663
+ 6668 1085
= 584 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6667 6674
imp 6675 89
+ 271 1
= 6677 1838
imp 6678 89
all 6679
imp 6680 89
+ 5807 1
= 6682 2292
imp 6683 89
all 6684
imp 6685 89
* 5807 584
s 6687
= 7 6688
imp 6689 89
all 6690
imp 6691 89
* 1 6688
+ 6693 5
= 591 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6692 6699
imp 6700 89
* 5807 127
s 6702
= 7 6703
imp 6704 89
all 6705
imp 6706 89
* 1 6703
+ 6708 5
= 267 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6707 6714
imp 6715 89
imp 6701 6716
imp 6686 6717
* 1 762
imp 771 6472
imp 3557 6720
all 6721
spec 6722 6 1626
spec 6718 6719 6723
= 6682 6
imp 6725 89
all 6726
imp 6727 89
imp 5860 6728
spec 175 6 1626
spec 6729 591 6730
mp 1165 6731 1626
mp 6681 6724 6732
= 737 795
imp 6734 89
all 6735
imp 6736 89
* 371 584
s 6738
= 7 6739
imp 6740 89
all 6741
imp 6742 89
* 1 6739
+ 6744 5
= 591 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6743 6750
imp 6751 89
= 1237 6688
imp 6753 89
all 6754
imp 6755 89
+ 6693 1235
= 591 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6756 6762
imp 6763 89
imp 6752 6764
imp 6737 6765
* 271 591
s 6767
= 1499 6768
imp 6769 89
all 6770
imp 6771 89
* 1 6768
+ 6773 1497
= 762 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6772 6779
imp 6780 89
imp 771 6781
imp 1817 6782
all 6783
spec 6784 5 1626
spec 6766 1 6785
mp 1165 6786 1626
all 6722
imp 3616 805
all 6789
all 6790
= 737 2292
imp 6792 89
all 6793
imp 6794 89
imp 696 6752
imp 6795 6796
imp 6791 6797
s 1818
= 169 6799
imp 6800 89
all 6801
imp 6802 89
* 168 795
s 6804
= 7 6805
imp 6806 89
all 6807
imp 6808 89
* 1 6805
+ 6810 5
= 1234 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6809 6816
imp 6817 89
imp 6818 771
imp 6803 6819
all 6820
all 6821
imp 6472 771
imp 3557 6823
imp 6822 6824
all 6825
* 168 1234
s 6827
= 7 6828
imp 6829 89
all 6830
imp 6831 89
* 1 6828
+ 6833 5
= 1496 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 6832 6839
imp 6840 89
imp 6841 804
imp 583 6842
all 6843
all 6844
imp 600 804
imp 812 6846
imp 6845 6847
all 6848
all 6849
* 168 1496
s 6851
= 7 6852
imp 6853 89
all 6854
imp 6855 89
* 1 6852
+ 6857 5
= 1818 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6856 6863
imp 6864 89
= 1234 593
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 590 6870
imp 6871 89
imp 6865 6872
imp 583 6873
all 6874
all 6875
= 762 715
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 713 6881
imp 6882 89
imp 6883 6818
imp 812 6884
imp 6876 6885
all 6886
all 6887
all 6888
* 168 1818
s 6890
= 7 6891
imp 6892 89
all 6893
imp 6894 89
* 1 6891
+ 6896 5
= 1947 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6895 6902
imp 6903 89
imp 6904 600
imp 583 6905
all 6906
all 6907
imp 819 6841
imp 812 6909
imp 6908 6910
all 6911
all 6912
all 6913
all 6914
= 2057 797
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 794 6920
imp 6921 89
imp 6922 600
imp 583 6923
all 6924
all 6925
= 1818 593
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 590 6931
imp 6932 89
imp 819 6933
imp 812 6934
imp 6926 6935
all 6936
all 6937
all 6938
all 6939
all 6940
spec 828 267 1626
spec 6941 127 6942
spec 6915 112 6943
spec 6889 17 6944
spec 6850 1281 6945
spec 6826 5 6946
spec 6798 1 6947
mp 6788 6948 1626
mp 3451 6949 1626
mp 266 6950 1626
mp 6472 6787 6951
mp 6676 6733 6952
intro 6953
= 25 762
imp 6955 89
all 6956
imp 6957 89
imp 5384 89
imp 6959 5860
imp 121 6960
spec 210 5 1626
spec 6961 591 6962
= 737 6
imp 6964 89
all 6965
imp 6966 89
imp 6967 121
spec 340 5 1626
spec 6968 591 6969
mp 3451 6970 1626
mp 6958 6963 6971
mp 6661 6972 1626
mp 1165 6954 6973
mp 1099 1626 6974
intro 6975
* 17 1234
s 6977
+ 6978 1
s 6
* 6980 127
s 6981
= 6979 6982
imp 6983 89
all 6984
imp 6985 89
* 1 6982
+ 6987 6977
= 267 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6986 6993
imp 6994 89
subst 1618 5 591 1626 2760
* 3620 127
s 6997
= 1237 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 1235
= 267 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
* 1838 112
s 7012
= 7 7013
imp 7014 89
all 7015
imp 7016 89
* 1 7013
+ 7018 5
= 127 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7017 7024
imp 7025 89
= 3607 7013
imp 7027 89
all 7028
imp 7029 89
+ 7018 591
= 127 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7030 7036
imp 7037 89
+ 1838 1
* 2292 127
s 7040
= 7039 7041
imp 7042 89
all 7043
imp 7044 89
* 1 7041
+ 7046 762
= 267 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7045 7052
imp 7053 89
= 7 7041
imp 7055 89
all 7056
imp 7057 89
+ 7046 5
= 267 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7058 7064
imp 7065 89
= 591 1
imp 7066 7067
imp 7054 7068
* 2349 267
s 7070
= 169 7071
imp 7072 89
all 7073
imp 7074 89
* 1 7071
+ 7076 17
= 584 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7075 7082
imp 7083 89
= 7 7071
imp 7085 89
all 7086
imp 7087 89
+ 7076 5
= 584 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7088 7094
imp 7095 89
imp 7096 104
imp 7084 7097
all 7098
= 169 6739
imp 7100 89
all 7101
imp 7102 89
+ 6744 17
= 591 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7103 7109
imp 7110 89
imp 6752 104
imp 7111 7112
all 7113
all 7114
= 762 534
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 532 7120
imp 7121 89
= 762 689
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 688 7127
imp 7128 89
imp 7129 104
imp 7122 7130
all 7131
all 7132
all 7133
spec 702 112 1626
spec 7134 17 7135
spec 7115 591 7136
spec 7099 584 7137
spec 7069 1 7138
* 1838 267
s 7140
= 3607 7141
imp 7142 89
all 7143
imp 7144 89
* 1 7141
+ 7146 591
= 584 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7145 7152
imp 7153 89
= 7039 1838
imp 7155 89
all 7156
imp 7157 89
+ 2292 1
= 7159 2292
imp 7160 89
all 7161
imp 7162 89
* 2292 584
s 7164
= 7 7165
imp 7166 89
all 7167
imp 7168 89
* 1 7165
+ 7170 5
= 591 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7169 7176
imp 7177 89
imp 7178 7066
imp 7163 7179
spec 6722 591 1626
spec 7180 584 7181
spec 92 1281 1626
mp 7158 7182 7183
mp 7154 7184 1626
mp 7038 7139 7185
= 169 497
imp 7187 89
all 7188
imp 7189 89
* 1 497
+ 7191 17
= 267 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
subst 7199 5 591 1626 1626
mp 7026 7186 7200
subst 7011 584 1 7201 1626
subst 6995 591 5 6996 7202
mp 1099 1626 7203
intro 7204
mp 6661 6976 7205
intro 7206
dne 7207
intro 7208
intro 7209
gen 7210
gen 7211
mp 5417 1626 7212
mp 6447 7213 1626
intro 7214
mp 6450 6659 7215
intro 7216
mp 6453 6616 7217
intro 7218
mp 6614 6615 7219
intro 7220
intro 7221
mp 6476 1626 1626
intro 7223
intro 7224
mp 6478 1626 7225
intro 7226
dne 7227
mp 6476 7222 7228
intro 7229
mp 6447 1626 1626
intro 7231
intro 7232
mp 6478 1626 7233
intro 7234
dne 7235
mp 6447 7230 7236
intro 7237
mp 6479 7238 1626
mp 6580 1626 7239
intro 7240
gen 7241
mp 6481 1626 7242
intro 7243
dne 7244
mp 6550 1626 7245
intro 7246
gen 7247
mp 6484 6523 7248
intro 7249
dne 7250
intro 7251
mp 751 1626 1626
intro 7253
intro 7254
mp 850 1626 7255
intro 7256
dne 7257
mp 751 7252 7258
intro 7259
mp 848 1626 1626
intro 7261
intro 7262
mp 850 1626 7263
intro 7264
dne 7265
mp 848 7260 7266
intro 7267
mp 851 1626 1626
intro 7269
intro 7270
mp 853 1626 7271
intro 7272
dne 7273
mp 851 7268 7274
intro 7275
mp 853 1626 6105
intro 7277
dne 7278
mp 247 7276 7279
intro 7280
mp 854 7281 1626
mp 6459 1626 7282
intro 7283
gen 7284
mp 856 1626 7285
intro 7286
dne 7287
mp 6432 1626 7288
intro 7289
gen 7290
mp 859 1626 7291
intro 7292
dne 7293
intro 7294
gen 7295
gen 7296
gen 7297
mp 903 6405 7298
intro 7299
* 371 591
s 7301
= 7 7302
imp 7303 89
all 7304
imp 7305 89
* 1 7302
+ 7307 5
= 762 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7306 7313
imp 7314 89
imp 7315 89
all 7316
imp 804 89
all 7318
imp 7319 89
= 1234 259
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 257 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
all 7330
spec 408 584 1626
spec 7331 267 7332
spec 7320 5 7333
= 169 7302
imp 7335 89
all 7336
imp 7337 89
+ 7307 17
= 762 7339
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 7338 7344
imp 7345 89
* 633 762
s 7347
= 7 7348
imp 7349 89
all 7350
imp 7351 89
* 1 7348
+ 7353 5
= 795 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7352 7359
imp 7360 89
* 633 584
s 7362
= 169 7363
imp 7364 89
all 7365
imp 7366 89
* 1 7363
+ 7368 17
= 591 7369
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 7367 7374
imp 7375 89
= 7 7363
imp 7377 89
all 7378
imp 7379 89
+ 7368 5
= 591 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7380 7386
imp 7387 89
imp 7388 104
imp 7376 7389
* 635 591
s 7391
= 169 7392
imp 7393 89
all 7394
imp 7395 89
* 1 7392
+ 7397 17
= 762 7398
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 7396 7403
imp 7404 89
= 7 7392
imp 7406 89
all 7407
imp 7408 89
+ 7397 5
= 762 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7409 7415
imp 7416 89
imp 7417 104
imp 7405 7418
all 7419
* 371 762
s 7421
= 169 7422
imp 7423 89
all 7424
imp 7425 89
* 1 7422
+ 7427 17
= 795 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7426 7433
imp 7434 89
= 7 7422
imp 7436 89
all 7437
imp 7438 89
+ 7427 5
= 795 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 7439 7445
imp 7446 89
imp 7447 104
imp 7435 7448
all 7449
all 7450
= 1234 534
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 532 7456
imp 7457 89
= 1234 689
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 688 7463
imp 7464 89
imp 7465 104
imp 7458 7466
all 7467
all 7468
all 7469
spec 702 267 1626
spec 7470 127 7471
spec 7451 17 7472
spec 7420 1 7473
spec 7390 5 7474
= 737 127
imp 7476 89
all 7477
imp 7478 89
= 634 267
imp 7480 89
all 7481
imp 7482 89
imp 7361 7388
imp 7483 7484
imp 755 6819
all 7486
spec 7487 17 1626
spec 7485 1 7488
mp 7479 7489 1626
mp 7315 7490 1626
mp 5806 7475 7491
mp 5993 7492 1626
subst 7361 1 5 7493 1626
mp 7346 1626 7494
intro 7495
gen 7496
mp 7317 7334 7497
intro 7498
dne 7499
intro 7500
intro 7501
intro 7502
gen 7503
gen 7504
gen 7505
gen 7506
gen 7507
gen 7508
gen 7509
mp 829 7300 7510
intro 7511
imp 436 356
imp 317 7513
all 7514
+ 267 17
+ 7516 1
= 7517 5
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7515 7522
imp 7523 89
imp 7524 89
imp 317 7525
imp 7526 89
imp 7527 89
all 7528
+ 584 112
+ 7530 1
= 7531 5
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 359 7536
imp 7537 89
imp 7538 89
imp 317 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
spec 369 113 1626
spec 7544 5 7545
imp 804 266
imp 996 7547
all 7548
all 7549
imp 7550 89
imp 1066 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 771 722
imp 755 7560
all 7561
all 7562
imp 7563 89
all 7564
imp 2230 356
imp 317 7566
all 7567
= 1488 5
imp 7569 89
all 7570
imp 7571 89
imp 804 722
imp 996 7573
all 7574
all 7575
imp 7576 89
all 7577
imp 7578 89
imp 7572 7579
imp 7568 7580
imp 317 7581
imp 6818 722
imp 583 7583
all 7584
all 7585
imp 7586 89
all 7587
imp 7588 89
imp 2473 7589
imp 359 7590
imp 317 7591
all 7592
= 1496 593
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 590 7598
imp 7599 89
imp 7600 722
imp 583 7601
all 7602
all 7603
imp 7604 89
all 7605
imp 7606 89
imp 5856 7607
imp 359 7608
imp 317 7609
all 7610
all 7611
spec 735 127 1626
spec 7612 112 7613
spec 7593 17 7614
spec 7582 1 7615
mp 317 7616 1626
mp 7515 7617 1626
= 1329 7516
imp 7619 89
all 7620
imp 7621 89
= 1488 7530
imp 7623 89
all 7624
imp 7625 89
imp 7535 7572
imp 7626 7627
imp 108 2473
imp 2382 7629
all 7630
spec 125 127 1626
spec 7631 5053 7632
spec 7628 1 7633
= 5053 5053
spec 7620 5 1626
refl 5053
law 7637
mp 7635 7636 7638
intro 7639
mp 7622 7634 7640
mp 7521 7641 1626
mp 2226 7618 7642
= 3489 1170
imp 7644 89
all 7645
imp 7646 89
+ 1175 267
= 17 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7647 7653
imp 7654 89
imp 6818 266
imp 1165 7656
all 7657
all 7658
imp 7659 89
imp 7655 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
* 635 112
s 7669
= 634 7670
imp 7671 89
all 7672
imp 7673 89
* 1 7670
+ 7675 127
= 5 7676
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 7674 7681
imp 7682 89
= 127 6465
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 6463 7688
imp 7689 89
= 112 6465
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 6463 7695
imp 7696 89
imp 7690 7697
imp 996 7698
all 7699
all 7700
imp 7701 89
imp 7683 7702
imp 7703 89
imp 7704 89
all 7705
imp 2230 488
imp 317 7707
all 7708
= 8 584
imp 7710 89
all 7711
imp 7712 89
imp 7713 569
imp 317 7714
all 7715
* 861 127
s 7717
= 169 7718
imp 7719 89
all 7720
imp 7721 89
* 1 7718
+ 7723 17
= 5 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7722 7729
imp 7730 89
= 267 593
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 590 7736
imp 7737 89
imp 7738 607
imp 1165 7739
all 7740
all 7741
imp 7742 89
imp 7731 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 352 7748
imp 7716 7749
imp 565 7750
imp 352 440
imp 317 7752
all 7753
= 5 5986
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 5985 7759
imp 7760 89
= 584 764
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 761 7766
imp 7767 89
= 112 764
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 761 7773
imp 7774 89
imp 7768 7775
imp 583 7776
all 7777
all 7778
imp 7779 89
imp 7761 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 436 7785
imp 7754 7786
imp 432 7787
all 7788
spec 623 1 1626
spec 622 5 7790
spec 7789 112 7791
spec 7751 17 7792
mp 313 7793 1626
mp 7709 7794 1626
= 7531 17
imp 7796 89
all 7797
imp 7798 89
= 113 7530
imp 7800 89
all 7801
imp 7802 89
+ 591 127
= 128 7804
imp 7805 89
all 7806
imp 7807 89
+ 7804 1
= 7809 5
imp 7810 89
all 7811
imp 7812 89
imp 7813 707
imp 7808 7814
imp 108 2226
imp 2634 7816
all 7817
spec 125 17 1626
spec 7818 7516 7819
spec 7815 5 7820
+ 17 267
= 7822 7516
spec 7801 267 1626
spec 5001 267 5002
mp 7823 7824 7825
intro 7826
mp 7803 7821 7827
mp 7799 7828 1626
mp 117 7795 7829
= 3549 1283
imp 7831 89
all 7832
imp 7833 89
+ 1288 584
= 17 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7834 7840
imp 7841 89
imp 6841 266
imp 1277 7843
all 7844
all 7845
imp 7846 89
imp 7842 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
spec 7853 1 1626
imp 804 7697
imp 996 7857
all 7858
all 7859
imp 7860 89
imp 7683 7861
imp 7862 89
spec 7663 17 1626
mp 7683 1626 1626
= 267 6745
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 6743 7870
imp 7871 89
= 127 6745
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 6743 7877
imp 7878 89
imp 7872 7879
imp 5852 7880
= 267 764
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 761 7886
imp 7887 89
imp 7768 7888
imp 1277 7889
all 7890
spec 7891 5 1626
spec 7881 1 7892
mp 996 7893 1626
* 371 795
s 7895
= 7 7896
imp 7897 89
all 7898
imp 7899 89
* 1 7896
+ 7901 5
= 1234 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7900 7907
imp 7908 89
imp 7909 7872
imp 5852 7910
imp 6841 7768
imp 1277 7912
all 7913
spec 7914 5 1626
spec 7911 1 7915
mp 996 7916 1626
mp 804 7917 1626
mp 7690 7894 7918
intro 7919
intro 7920
gen 7921
gen 7922
mp 7860 7865 7923
intro 7924
mp 7863 7864 7925
intro 7926
mp 7665 7856 7927
intro 7928
intro 7929
mp 7701 1626 1626
intro 7931
intro 7932
mp 7703 1626 7933
intro 7934
dne 7935
mp 7701 7930 7936
intro 7937
intro 7865
intro 7939
mp 7703 1626 7940
intro 7941
dne 7942
mp 7683 7938 7943
intro 7944
mp 7704 7945 1626
mp 7855 1626 7946
intro 7947
gen 7948
mp 7706 7830 7949
intro 7950
dne 7951
mp 7668 1626 7952
intro 7953
gen 7954
mp 7565 7643 7955
intro 7956
dne 7957
intro 7958
mp 7521 1626 1626
intro 7960
intro 7961
mp 7523 1626 7962
intro 7963
dne 7964
mp 7521 7959 7965
intro 7966
mp 7515 1626 1626
intro 7968
intro 7969
mp 7523 1626 7970
intro 7971
dne 7972
mp 7515 7967 7973
intro 7974
mp 7524 1626 1626
intro 7976
intro 7977
mp 7526 1626 7978
intro 7979
dne 7980
mp 7524 7975 7981
intro 7982
mp 317 1626 1626
intro 7984
intro 7985
mp 7526 1626 7986
intro 7987
dne 7988
mp 317 7983 7989
intro 7990
mp 7527 7991 1626
mp 7559 1626 7992
intro 7993
gen 7994
mp 7529 7546 7995
intro 7996
dne 7997
gen 7998
gen 7999
gen 8000
gen 8001
mp 788 7512 8002
intro 8003
= 169 127
imp 8005 89
all 8006
imp 8007 89
imp 771 7697
imp 8008 8009
all 8010
all 8011
imp 8012 89
all 8013
imp 8014 89
imp 352 8015
all 8016
= 25 17
imp 8018 89
all 8019
imp 8020 89
spec 8016 5 1626
spec 92 5 1626
mp 8021 8022 8023
intro 8024
= 169 633
imp 8026 89
all 8027
imp 8028 89
imp 8029 8009
all 8030
all 8031
imp 8032 89
all 8033
imp 8034 89
imp 495 8035
imp 8016 8036
all 8037
= 2 17
imp 8039 89
all 8040
imp 8041 89
imp 251 723
all 8043
all 8044
imp 8045 89
all 8046
imp 8047 89
imp 8042 8048
ind 8016
= 0 259
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 257 8055
imp 8056 89
imp 6472 8057
imp 251 8058
all 8059
all 8060
spec 8046 0 1626
= 169 17
imp 8063 89
all 8064
imp 8065 89
spec 181 5 1626
= 737 0
imp 8068 89
all 8069
imp 8070 89
imp 97 5860
imp 8071 8072
spec 5873 0 5874
spec 8073 5 8074
mp 251 8075 1626
spec 97 5 1626
mp 8042 8076 8077
mp 8066 8067 8078
intro 8079
dne 8080
intro 8081
intro 8082
gen 8083
gen 8084
mp 8061 8062 8085
intro 8086
intro 8087
mp 8049 8050 8088
mp 352 1626 1626
= 169 635
imp 8091 89
all 8092
imp 8093 89
imp 804 607
imp 8094 8095
all 8096
all 8097
imp 8098 89
all 8099
imp 8100 89
imp 6752 89
all 8102
imp 771 89
all 8104
imp 8105 89
= 795 259
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 257 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
all 8116
spec 408 267 1626
spec 8117 127 8118
spec 8106 5 8119
imp 6818 7775
imp 865 8121
all 8122
all 8123
imp 8124 89
all 8125
imp 8126 89
* 633 267
s 8128
= 169 8129
imp 8130 89
all 8131
imp 8132 89
* 1 8129
+ 8134 17
= 5 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8133 8140
imp 8141 89
imp 7888 7775
imp 755 8143
all 8144
all 8145
imp 8146 89
imp 8142 8147
imp 8148 89
imp 8149 89
all 8150
= 304 267
imp 8152 89
all 8153
imp 8154 89
imp 2230 2239
imp 317 8156
all 8157
* 635 584
s 8159
= 169 8160
imp 8161 89
all 8162
imp 8163 89
* 1 8160
+ 8165 17
= 5 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8164 8171
imp 8172 89
= 584 797
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
imp 794 8178
imp 8179 89
= 112 797
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 794 8185
imp 8186 89
imp 8180 8187
imp 996 8188
all 8189
all 8190
imp 8191 89
imp 8173 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 2230 8197
imp 8158 8198
imp 8155 8199
= 304 584
imp 8201 89
all 8202
imp 8203 89
imp 352 2267
imp 317 8205
all 8206
= 5 7339
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 7338 8212
imp 8213 89
= 591 6811
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 6809 8219
imp 8220 89
= 112 6811
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 6809 8226
imp 8227 89
imp 8221 8228
imp 583 8229
all 8230
all 8231
imp 8232 89
imp 8214 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 7713 8238
imp 8207 8239
imp 8204 8240
all 8241
= 762 593
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 590 8247
imp 8248 89
imp 8249 607
imp 583 8250
all 8251
all 8252
imp 8253 89
imp 579 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 352 8259
imp 572 8260
imp 565 8261
all 8262
all 8263
spec 623 5 1626
spec 8264 112 8265
spec 8242 17 8266
spec 8200 1 8267
mp 432 8268 1626
= 8 591
imp 8270 89
all 8271
imp 8272 89
imp 8273 2239
imp 317 8274
spec 8275 1 1626
mp 317 8276 1626
= 128 584
imp 8278 89
all 8279
imp 8280 89
= 25 267
imp 8282 89
all 8283
imp 8284 89
imp 2226 108
imp 8285 8286
spec 125 1 1626
spec 124 112 8288
spec 8287 267 8289
mp 436 8290 1626
mp 8281 8291 1626
mp 7713 8277 8292
intro 8293
intro 8294
gen 8295
mp 443 8269 8296
= 1806 127
imp 8298 89
all 8299
imp 8300 89
imp 5856 108
imp 6958 8302
spec 124 584 8288
spec 8303 112 8304
* 633 591
s 8306
= 7 8307
imp 8308 89
all 8309
imp 8310 89
* 1 8307
+ 8312 5
= 762 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8311 8318
imp 8319 89
= 8 762
imp 8321 89
all 8322
imp 8323 89
imp 8320 8324
= 8 795
imp 8326 89
all 8327
imp 8328 89
imp 804 8329
all 8330
= 8 1234
imp 8332 89
all 8333
imp 8334 89
imp 7327 8335
all 8336
all 8337
spec 628 584 1626
spec 8338 267 8339
spec 8331 17 8340
spec 8325 1 8341
mp 6752 8342 1626
mp 8273 8305 8343
mp 8301 8344 1626
mp 436 8297 8345
imp 6841 8187
imp 4748 8347
all 8348
all 8349
imp 8350 89
all 8351
imp 8352 89
spec 8351 1 1626
= 5 267
imp 8355 89
= 737 591
imp 8357 89
all 8358
imp 8359 89
= 584 7440
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 7439 8365
imp 8366 89
= 127 7440
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 7439 8372
imp 8373 89
imp 8367 8374
imp 8360 8375
= 267 6811
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 6809 8381
imp 8382 89
imp 8221 8383
imp 1165 8384
all 8385
spec 8386 5 1626
spec 8376 1 8387
mp 755 8388 1626
* 371 1234
s 8390
= 7 8391
imp 8392 89
all 8393
imp 8394 89
* 1 8391
+ 8396 5
= 1496 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8395 8402
imp 8403 89
imp 8404 8367
imp 8360 8405
imp 6865 8221
imp 1165 8407
all 8408
spec 8409 5 1626
spec 8406 1 8410
mp 755 8411 1626
mp 6818 8412 1626
mp 7888 8389 8413
intro 8414
= 25 584
imp 8416 89
all 8417
imp 8418 89
spec 6961 267 6962
spec 6968 267 6969
mp 865 8421 1626
mp 8419 8420 8422
mp 8356 8423 1626
mp 755 8415 8424
mp 7775 1626 8425
intro 8426
* 6 762
s 8428
= 169 8429
imp 8430 89
all 8431
imp 8432 89
* 1 8429
+ 8434 17
= 127 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8433 8440
imp 8441 89
subst 1618 5 267 1626 2760
* 861 795
s 8444
= 7 8445
imp 8446 89
all 8447
imp 8448 89
* 1 8445
+ 8450 5
= 1234 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8449 8456
imp 8457 89
* 1281 762
s 8459
= 7 8460
imp 8461 89
all 8462
imp 8463 89
* 1 8460
+ 8465 5
= 127 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 8464 8471
imp 8472 89
= 634 8445
imp 8474 89
all 8475
imp 8476 89
+ 8450 127
= 1234 8478
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 8477 8483
imp 8484 89
* 1281 1234
s 8486
= 3489 8487
imp 8488 89
all 8489
imp 8490 89
* 1 8487
+ 8492 267
= 1496 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 8491 8498
imp 8499 89
= 7 8487
imp 8501 89
all 8502
imp 8503 89
+ 8492 5
= 1496 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8504 8510
imp 8511 89
imp 8512 2231
imp 8500 8513
* 1838 1496
s 8515
= 169 8516
imp 8517 89
all 8518
imp 8519 89
* 1 8516
+ 8521 17
= 1818 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8520 8527
imp 8528 89
= 7 8516
imp 8530 89
all 8531
imp 8532 89
+ 8521 5
= 1818 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8533 8539
imp 8540 89
imp 8541 104
imp 8529 8542
all 8543
* 371 1818
s 8545
= 169 8546
imp 8547 89
all 8548
imp 8549 89
* 1 8546
+ 8551 17
= 1947 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8550 8557
imp 8558 89
= 7 8546
imp 8560 89
all 8561
imp 8562 89
+ 8551 5
= 1947 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8563 8569
imp 8570 89
imp 8571 104
imp 8559 8572
all 8573
all 8574
= 2057 534
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 532 8580
imp 8581 89
= 2057 689
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 688 8587
imp 8588 89
imp 8589 104
imp 8582 8590
all 8591
all 8592
all 8593
spec 702 795 1626
spec 8594 762 8595
spec 8575 267 8596
spec 8544 112 8597
spec 8514 1 8598
mp 8485 8599 1626
mp 8458 8600 1626
subst 8473 112 1 8601 1626
intro 8602
* 6 1234
s 8604
= 169 8605
imp 8606 89
all 8607
imp 8608 89
* 1 8605
+ 8610 17
= 1496 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 8609 8616
imp 8617 89
= 1 584
refl 267
law 8620
subst 8619 267 5 8443 8621
subst 8618 5 267 8622 1626
mp 8458 8603 8623
subst 8442 267 5 8443 8624
mp 7775 1626 8625
intro 8626
mp 8356 8427 8627
intro 8628
dne 8629
intro 8630
intro 8631
gen 8632
gen 8633
mp 8124 8354 8634
intro 8635
intro 8636
mp 8146 1626 1626
intro 8638
intro 8639
mp 8148 1626 8640
intro 8641
dne 8642
mp 8146 8637 8643
intro 8644
mp 8142 1626 1626
intro 8646
intro 8647
mp 8148 1626 8648
intro 8649
dne 8650
mp 8142 8645 8651
intro 8652
mp 8149 8653 1626
mp 8353 1626 8654
intro 8655
gen 8656
mp 8151 8346 8657
intro 8658
dne 8659
mp 8127 1626 8660
intro 8661
gen 8662
mp 8103 8120 8663
intro 8664
dne 8665
mp 8101 1626 8666
intro 8667
gen 8668
mp 8014 8090 8669
intro 8670
dne 8671
intro 8672
= 25 168
imp 8674 89
all 8675
imp 8676 89
imp 186 108
imp 8677 8678
spec 124 193 8288
spec 8679 17 8680
spec 102 1 1626
mp 102 8681 8682
mp 495 8683 1626
mp 352 8673 8684
intro 8685
intro 8686
gen 8687
mp 8038 8089 8688
mp 8017 8025 8689
intro 8690
intro 8691
intro 8692
gen 8693
gen 8694
gen 8695
gen 8696
mp 736 8004 8697
intro 8698
+ 542 5
= 8700 267
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 688 8705
imp 8706 89
+ 542 17
= 8708 267
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 532 8713
imp 8714 89
= 737 8129
imp 8716 89
all 8717
imp 8718 89
* 8129 1
+ 8720 112
= 8721 584
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8719 8726
imp 8727 89
= 7 8129
imp 8729 89
all 8730
imp 8731 89
+ 8720 5
= 8733 584
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 8732 8738
imp 8739 89
imp 8740 5384
imp 8728 8741
* 8160 1
+ 8743 17
= 8744 591
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8164 8749
imp 8750 89
= 7 8160
imp 8752 89
all 8753
imp 8754 89
+ 8743 5
= 8756 591
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 8755 8761
imp 8762 89
imp 8763 104
imp 8751 8764
all 8765
= 659 762
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
imp 658 8771
imp 8772 89
= 377 762
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 375 8778
imp 8779 89
imp 8780 104
imp 8773 8781
all 8782
all 8783
spec 678 127 1626
spec 8784 252 8785
spec 8766 5 8786
spec 8742 1 8787
+ 8134 5
= 584 8789
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
imp 8732 8794
imp 8795 89
imp 8796 8740
* 586 1
+ 8798 5
= 8799 591
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 590 8804
imp 8805 89
imp 600 8806
all 8807
= 762 259
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 257 8813
imp 8814 89
= 391 762
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 257 8820
imp 8821 89
imp 8815 8822
all 8823
all 8824
spec 683 127 1626
spec 8825 112 8826
spec 8808 17 8827
spec 8797 5 8828
mp 541 8829 1626
mp 8715 8788 8830
spec 8797 1 8828
mp 696 8832 1626
mp 8707 8831 8833
intro 8834
intro 8835
gen 8836
gen 8837
gen 8838
gen 8839
gen 8840
mp 703 8699 8841
intro 8842
mp 257 1626 1626
intro 8844
intro 8845
mp 265 1626 8846
intro 8847
dne 8848
mp 257 1626 8849
mp 263 1626 1626
intro 8851
intro 8852
mp 265 1626 8853
intro 8854
dne 8855
spec 8710 1 1626
* 500 5
+ 8858 17
= 8859 1
= 1 267
refl 127
law 8862
subst 8861 127 259 1626 8863
= 8859 42
= 542 533
spec 66 253 1626
spec 8866 1 8867
refl 391
law 8869
subst 8865 390 258 8868 8870
subst 8860 259 127 8864 8871
mp 392 8857 8872
intro 8873
mp 8712 1626 8874
intro 8875
gen 8876
mp 262 8856 8877
intro 8878
dne 8879
mp 395 8850 8880
intro 8881
intro 8882
gen 8883
gen 8884
gen 8885
gen 8886
mp 684 8843 8887
intro 8888
imp 645 89
all 8890
+ 640 17
= 641 8892
+ 1 127
= 8894 5000
= 127 112
imp 8895 8896
= 4979 13
= 267 5
imp 8898 8899
all 8900
spec 46 112 1626
spec 8901 17 8902
spec 8897 640 8903
+ 5664 127
= 8905 1
= 584 1
* 635 1
+ 8908 112
+ 5664 112
= 8909 8910
imp 352 5384
imp 121 8912
spec 214 5 1626
spec 8913 1 8914
= 737 635
imp 8916 89
all 8917
imp 8918 89
= 634 861
imp 8920 89
all 8921
imp 8922 89
+ 1016 112
= 8924 584
+ 8908 127
= 8926 584
imp 8927 204
imp 8925 8928
imp 8923 8929
= 3489 1281
imp 8931 89
all 8932
imp 8933 89
+ 1169 127
= 8935 591
* 861 1
+ 8937 267
= 8938 591
imp 8939 204
imp 8936 8940
imp 8934 8941
all 8942
= 3549 1838
imp 8944 89
all 8945
imp 8946 89
+ 1282 267
= 8948 762
* 1281 1
+ 8950 17
= 8951 762
imp 8952 204
imp 8949 8953
imp 8947 8954
all 8955
all 8956
= 634 2292
imp 8958 89
all 8959
imp 8960 89
+ 1839 112
= 8962 795
* 1838 1
+ 8964 17
= 8965 795
imp 8966 204
imp 8963 8967
imp 8961 8968
all 8969
all 8970
all 8971
= 641 1234
= 644 1234
imp 8974 204
imp 8973 8975
imp 639 8976
all 8977
all 8978
all 8979
all 8980
spec 653 267 1626
spec 8981 127 8982
spec 8972 17 8983
spec 8957 112 8984
spec 8943 1 8985
spec 8930 5 8986
mp 8919 8987 1626
mp 645 8988 1626
mp 642 8989 1626
mp 108 8915 8990
= 3489 861
imp 8992 89
all 8993
imp 8994 89
= 8905 584
= 8909 584
imp 8997 352
imp 8996 8998
imp 8995 8999
= 3549 1281
imp 9001 89
all 9002
imp 9003 89
+ 1169 267
= 9005 591
+ 8937 127
= 9007 591
imp 9008 204
imp 9006 9009
imp 9004 9010
all 9011
= 3607 1838
imp 9013 89
all 9014
imp 9015 89
+ 1282 584
= 9017 762
imp 9018 8953
imp 9016 9019
all 9020
all 9021
spec 8972 112 8983
spec 9022 17 9023
spec 9012 5 9024
spec 9000 1 9025
mp 639 9026 1626
mp 642 9027 1626
mp 645 9028 1626
mp 204 8991 9029
subst 1618 5 1 9030 2760
subst 4686 1 5 9031 4692
refl 8892
law 9033
subst 8911 5 1 9032 9034
= 1 8924
refl 644
law 9037
subst 9036 644 267 1626 9038
subst 8907 644 8892 9035 9039
subst 8906 267 8892 9040 1626
mp 8893 8904 9041
mp 5539 1626 9042
intro 9043
gen 9044
mp 8891 1626 9045
intro 9046
dne 9047
mp 37 1626 9048
intro 9049
gen 9050
mp 662 1626 9051
intro 9052
dne 9053
intro 9054
mp 670 1626 1626
intro 9056
intro 9057
mp 672 1626 9058
intro 9059
dne 9060
mp 670 9055 9061
intro 9062
mp 375 1626 1626
intro 9064
intro 9065
mp 672 1626 9066
intro 9067
dne 9068
mp 375 9063 9069
intro 9070
mp 673 9071 1626
intro 9072
mp 663 1626 1626
intro 9074
intro 9075
mp 665 1626 9076
intro 9077
dne 9078
mp 663 9073 9079
intro 9080
mp 658 1626 1626
intro 9082
intro 9083
mp 665 1626 9084
intro 9085
dne 9086
mp 658 9081 9087
intro 9088
mp 666 9089 1626
intro 9090
intro 9091
gen 9092
gen 9093
gen 9094
gen 9095
mp 679 8889 9096
intro 9097
s 8905
+ 9099 1
= 9100 8905
imp 9101 89
all 9102
imp 9103 89
spec 181 641 1626
+ 8924 1
= 9106 8905
imp 9107 89
all 9108
imp 9109 89
= 9100 8924
imp 9111 89
all 9112
imp 9113 89
+ 6031 267
s 9115
+ 9116 1
* 861 17
+ 9118 127
= 9117 9119
imp 9120 89
all 9121
imp 9122 89
+ 9119 1
= 9124 5
imp 9125 89
all 9126
imp 9127 89
= 9117 5
imp 9129 89
all 9130
imp 9131 89
imp 9128 9132
imp 9123 9133
* 1281 127
+ 9135 584
s 9136
+ 9137 1
= 9138 17
imp 9139 89
all 9140
imp 9141 89
= 9138 5
imp 9143 89
all 9144
imp 9145 89
imp 108 9146
imp 9142 9147
all 9148
s 641
spec 125 9150 1626
spec 9149 644 9151
spec 9134 641 9152
+ 5664 635
+ 9154 1
= 9155 8924
imp 9156 89
all 9157
imp 9158 89
= 9100 9154
imp 9160 89
all 9161
imp 9162 89
+ 6031 861
= 9117 9164
imp 9165 89
all 9166
imp 9167 89
+ 9164 1
= 9169 5
imp 9170 89
all 9171
imp 9172 89
imp 9173 9132
imp 9168 9174
+ 640 633
spec 9149 9176 9151
spec 9175 644 9177
+ 5664 633
+ 9179 1
= 9180 9154
imp 9181 89
all 9182
imp 9183 89
= 9100 9179
imp 9185 89
all 9186
imp 9187 89
+ 6031 635
= 9117 9189
imp 9190 89
all 9191
imp 9192 89
+ 9189 1
= 9194 5
imp 9195 89
all 9196
imp 9197 89
imp 9198 9132
imp 9193 9199
+ 640 371
spec 9149 9201 9151
spec 9200 9176 9202
= 9150 9201
= 9099 1
imp 9205 9132
spec 110 9150 1626
spec 9206 9201 9207
= 1 9179
addS 640 112
law 9210
refl 9201
law 9212
subst 9209 9201 9150 9211 9213
mp 9204 9208 9214
mp 9188 9203 9215
+ 5664 1
= 9217 5664
imp 9218 89
all 9219
imp 9220 89
+ 6031 1
= 9222 6031
imp 9223 89
all 9224
imp 9225 89
= 3489 5
imp 9227 89
all 9228
imp 9229 89
+ 6031 5
= 9194 9231
imp 9232 89
all 9233
imp 9234 89
imp 9230 9235
imp 9226 9236
+ 9135 1
= 9238 9135
imp 9239 89
all 9240
imp 9241 89
+ 9135 17
+ 9243 1
+ 9135 5
= 9244 9245
imp 9246 89
all 9247
imp 9248 89
imp 108 9249
imp 9242 9250
all 9251
+ 7140 1
= 9253 112
imp 9254 89
all 9255
imp 9256 89
+ 7140 17
+ 9258 1
= 9259 135
imp 9260 89
all 9261
imp 9262 89
imp 108 9263
imp 9257 9264
all 9265
all 9266
spec 144 640 1626
spec 9267 640 9268
spec 9252 371 9269
spec 9237 633 9270
spec 92 640 1626
mp 9221 9271 9272
mp 639 9273 1626
mp 9184 9216 9274
mp 9163 9178 9275
+ 1016 1
= 9277 8924
imp 9278 89
all 9279
imp 9280 89
= 9155 1016
imp 9282 89
all 9283
imp 9284 89
= 9169 9118
imp 9286 89
all 9287
imp 9288 89
+ 9118 1
= 9290 5
imp 9291 89
all 9292
imp 9293 89
imp 9294 9173
imp 9289 9295
+ 9135 1281
+ 9297 1
= 9298 17
imp 9299 89
all 9300
imp 9301 89
= 9298 5
imp 9303 89
all 9304
imp 9305 89
imp 108 9306
imp 9302 9307
all 9308
spec 125 9176 1626
spec 9309 643 9310
spec 9296 644 9311
* 635 168
+ 9313 1
= 9314 1016
imp 9315 89
all 9316
imp 9317 89
= 9155 9313
imp 9319 89
all 9320
imp 9321 89
* 861 371
= 9169 9323
imp 9324 89
all 9325
imp 9326 89
+ 9323 1
= 9328 5
imp 9329 89
all 9330
imp 9331 89
imp 9332 9173
imp 9327 9333
* 633 6
spec 9309 9335 9310
spec 9334 643 9336
= 9176 9335
= 9154 1
imp 9339 9173
spec 110 9176 1626
spec 9340 9335 9341
= 1 9313
mulS 633 5
law 9344
refl 9335
law 9346
subst 9343 9335 9176 9345 9347
mp 9338 9342 9348
mp 9322 9337 9349
= 9328 1169
imp 9351 89
all 9352
imp 9353 89
imp 5860 9354
imp 6030 9355
= 3607 1281
imp 9357 89
all 9358
imp 9359 89
* 1281 17
+ 9361 1
= 9362 1282
imp 9363 89
all 9364
imp 9365 89
imp 108 9366
imp 9360 9367
all 9368
= 7039 112
imp 9370 89
all 9371
imp 9372 89
* 1838 17
+ 9374 1
= 9375 148
imp 9376 89
all 9377
imp 9378 89
imp 108 9379
imp 9373 9380
all 9381
all 9382
spec 157 633 1626
spec 9383 633 9384
spec 9369 6 9385
spec 9356 1 9386
mp 6026 9387 6064
mp 186 9388 1626
mp 9318 9350 9389
mp 9285 9312 9390
= 644 644
spec 9279 17 1626
mp 9392 9393 9038
intro 9394
mp 9281 9391 9395
mp 9159 9276 9396
mp 9114 9153 9397
= 644 641
= 8924 1
imp 9400 9128
spec 110 644 1626
spec 9401 641 9402
= 1 8905
refl 641
law 9405
subst 9404 641 267 1626 9406
subst 9400 267 641 9407 1626
mp 9399 9403 9408
mp 9110 9398 9409
mp 9104 9105 9410
intro 9411
imp 204 89
spec 631 1 1626
spec 630 5 9414
mp 9413 9415 1626
mp 186 9412 9416
intro 9417
dne 9418
intro 9419
intro 9420
intro 9421
gen 9422
gen 9423
gen 9424
gen 9425
gen 9426
gen 9427
mp 654 9098 9428
intro 9429
imp 4686 89
spec 210 1 1626
spec 209 5 9432
imp 360 352
spec 206 5 1626
spec 9434 1 9435
mp 200 9436 1626
mp 204 9433 9437
imp 5384 121
spec 110 5 1626
spec 9439 1 9440
subst 4686 1 5 1626 4692
mp 104 9441 9442
mp 108 1626 9443
intro 9444
mp 9431 9438 9445
intro 9446
gen 9447
gen 9448
mp 632 9430 9449
intro 9450
+ 5 258
= 9452 127
spec 8283 258 1626
* 5 500
+ 17 9455
= 9456 1
= 25 42
spec 15 5 1626
spec 9458 258 9459
subst 9457 259 127 8864 9460
mp 9453 9454 9461
intro 9462
mp 8285 1626 9463
intro 9464
gen 9465
mp 262 8856 9466
intro 9467
dne 9468
intro 9469
gen 9470
gen 9471
gen 9472
gen 9473
mp 629 9451 9474
intro 9475
= 7 127
imp 9477 89
all 9478
imp 9479 89
* 6 267
s 9481
* 9482 1
* 8129 17
s 9484
= 9483 9485
imp 9486 89
all 9487
imp 9488 89
imp 9480 9489
all 9490
imp 9491 89
all 9492
imp 204 440
imp 317 9494
all 9495
* 6 584
s 9497
* 9498 1
* 6739 17
s 9500
= 9499 9501
imp 9502 89
all 9503
imp 9504 89
imp 495 9505
all 9506
imp 9507 89
all 9508
imp 9509 89
imp 9496 9510
imp 432 9511
spec 514 17 1626
spec 9512 5 9513
mp 565 9514 1626
mp 572 9515 1626
+ 8134 112
= 5 9517
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
imp 8719 9522
imp 9523 89
imp 771 7775
imp 755 9525
all 9526
all 9527
imp 9528 89
imp 9524 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
s 8858
* 499 267
+ 9536 17
* 9535 9537
+ 267 9538
= 9539 534
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 532 9544
imp 9545 89
* 8160 112
s 9547
* 8159 591
+ 9549 127
* 9548 9550
+ 591 9551
= 9552 593
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 590 9557
imp 9558 89
imp 600 9559
imp 583 9560
all 9561
all 9562
imp 9563 89
imp 9546 9564
imp 9565 89
s 390
* 252 127
+ 9568 5
* 9567 9569
+ 127 9570
spec 9532 9571 1626
= 25 499
imp 9573 89
all 9574
imp 9575 89
imp 121 6967
spec 175 5 1626
spec 9577 252 9578
= 128 499
imp 9580 89
all 9581
imp 9582 89
imp 2226 121
imp 2593 9584
imp 108 707
imp 1314 9586
all 9587
spec 125 5 1626
spec 9588 112 9589
spec 9585 252 9590
mp 2222 9591 1626
+ 6637 1
= 9593 499
imp 9594 89
all 9595
imp 9596 89
= 128 6637
imp 9598 89
all 9599
imp 9600 89
* 51 267
= 1329 9602
imp 9603 89
all 9604
imp 9605 89
+ 9602 1
= 9607 5
imp 9608 89
all 9609
imp 9610 89
imp 9611 2226
imp 9606 9612
imp 108 7572
imp 2329 9614
all 9615
spec 125 112 1626
spec 9616 6159 9617
spec 9613 252 9618
= 112 6159
imp 2231 2226
spec 110 112 1626
spec 9621 6159 9622
= 1 6637
spec 56 112 1626
refl 6159
law 9626
subst 9624 6159 112 9625 9627
mp 9620 9623 9628
mp 9601 9619 9629
= 128 127
imp 9631 89
all 9632
imp 9633 89
= 304 371
imp 9635 89
all 9636
imp 9637 89
= 304 633
imp 9639 89
all 9640
imp 9641 89
= 9607 640
imp 9643 89
all 9644
imp 9645 89
imp 2226 9646
imp 9642 9647
= 304 635
imp 9649 89
all 9650
imp 9651 89
+ 2182 1
= 9653 1016
imp 9654 89
all 9655
imp 9656 89
imp 108 9657
imp 9652 9658
all 9659
= 9653 148
imp 9661 89
all 9662
imp 9663 89
imp 108 9664
imp 565 9665
all 9666
all 9667
spec 157 51 1626
spec 9668 168 9669
spec 9660 112 9670
spec 9648 112 9671
spec 308 17 1626
mp 9638 9672 9673
spec 92 112 1626
mp 9634 9674 9675
mp 9597 9630 9676
mp 9583 9592 9677
mp 9576 9579 9678
mp 532 1626 9679
* 1 9569
+ 9681 127
* 9682 253
+ 9683 5
= 9571 9684
spec 9541 9682 1626
s 542
* 9687 9537
+ 267 9688
* 1 9537
+ 9690 267
* 9691 500
+ 9692 17
= 9689 9693
s 8720
* 8128 584
+ 9696 5
* 9695 9697
+ 584 9698
* 1 9697
+ 9700 584
* 9701 8129
+ 9702 5
= 9699 9703
all 9704
s 8743
* 8159 17
+ 9707 5
* 9706 9708
+ 17 9709
* 1 9708
+ 9711 17
* 9712 8160
+ 9713 5
= 9710 9714
all 9715
all 9716
spec 527 252 1626
spec 9717 127 9718
spec 9705 5 9719
spec 9694 1 9720
mp 9685 9686 9721
intro 9722
mp 9543 9680 9723
intro 9724
mp 9546 1626 9725
= 8798 9551
imp 9727 89
all 9728
imp 9729 89
* 7302 1
= 9731 5
imp 9732 89
all 9733
imp 9734 89
+ 762 5
= 9736 7339
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 7338 9741
imp 9742 89
imp 9735 9743
imp 7346 9744
+ 9696 112
* 9485 9746
= 169 7348
imp 9748 89
all 9749
imp 9750 89
+ 7353 17
= 795 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9751 9757
imp 9758 89
* 7348 1
= 9760 5
imp 9761 89
all 9762
imp 9763 89
+ 795 5
= 9765 9752
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9751 9770
imp 9771 89
imp 9764 9772
imp 9759 9773
all 9774
= 169 7896
imp 9776 89
all 9777
imp 9778 89
+ 7901 17
= 1234 9780
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 9779 9785
imp 9786 89
* 7896 1
= 9788 5
imp 9789 89
all 9790
imp 9791 89
+ 1234 5
= 9793 9780
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 9779 9798
imp 9799 89
imp 9792 9800
imp 9787 9801
all 9802
all 9803
= 1496 534
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 532 9809
imp 9810 89
+ 1496 5
= 9812 534
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 532 9817
imp 9818 89
imp 546 9819
imp 9811 9820
all 9821
all 9822
all 9823
spec 560 584 1626
spec 9824 267 9825
spec 9804 5 9826
spec 9775 1 9827
spec 9745 9747 9828
mp 600 9829 1626
= 8798 9548
imp 9831 89
all 9832
imp 9833 89
* 861 591
s 9835
* 9836 127
s 9837
= 9731 9838
imp 9839 89
all 9840
imp 9841 89
* 9838 5
= 9731 9843
imp 9844 89
all 9845
imp 9846 89
imp 9842 9847
= 9760 17
imp 9849 89
all 9850
imp 9851 89
= 9760 69
imp 9853 89
all 9854
imp 9855 89
imp 9852 9856
all 9857
spec 337 9482 1626
spec 9858 9485 9859
spec 9848 9746 9860
= 7 584
imp 9862 89
all 9863
imp 9864 89
* 6 591
s 9866
* 9867 1
= 9868 9838
imp 9869 89
all 9870
imp 9871 89
imp 9865 9872
spec 9873 5 1626
mp 583 9874 1626
mp 9834 9861 9875
mp 9730 9830 9876
intro 9877
intro 9878
gen 9879
gen 9880
mp 9563 9726 9881
intro 9882
mp 9566 9572 9883
intro 9884
mp 9534 1626 9885
intro 9886
gen 9887
mp 9493 9516 9888
intro 9889
dne 9890
intro 9891
intro 9892
intro 9893
gen 9894
gen 9895
gen 9896
gen 9897
mp 624 9476 9898
intro 9899
mp 532 1626 1626
intro 9901
intro 9902
mp 540 1626 9903
intro 9904
dne 9905
mp 532 1626 9906
mp 538 1626 1626
intro 9908
intro 9909
mp 540 1626 9910
intro 9911
dne 9912
+ 584 17
= 9914 9517
imp 9915 89
all 9916
imp 9917 89
= 8720 17
imp 9919 89
all 9920
+ 591 112
+ 8165 127
= 9922 9923
imp 9924 89
all 9925
imp 9926 89
* 8 8129
+ 9928 112
= 9914 9929
spec 9925 8 1626
* 18 8160
+ 9932 127
= 5000 9933
* 5 8129
+ 9935 112
= 1 591
refl 584
law 9938
subst 9937 584 9936 1626 9939
* 17 8160
+ 9941 127
+ 9942 1
= 9943 9933
* 8160 5
= 1 9945
refl 8720
law 9947
subst 9946 8720 17 1626 9948
subst 5542 17 8720 9949 5550
+ 9942 9945
= 9951 1
* 1 4055
* 5 4055
+ 268 112
+ 9954 9955
+ 5 9956
+ 4046 9957
+ 9953 9958
+ 1 9959
= 1 9933
= 9933 1
+ 9954 268
+ 5 9963
+ 4046 9964
+ 9953 9965
+ 1 9966
+ 9967 112
* 267 584
* 5 9969
* 17 9969
+ 9971 5540
+ 17 9972
+ 922 9973
+ 9970 9974
+ 5 9975
+ 9976 127
= 9977 1
+ 9966 112
+ 1 9979
+ 9975 127
+ 5 9981
= 9982 8
= 9981 1
+ 9965 112
+ 9953 9985
+ 9974 127
+ 9970 9987
+ 9970 1
= 9988 9989
= 9987 1
+ 9964 112
+ 4046 9992
+ 9973 127
+ 922 9994
+ 922 1
= 9995 9996
= 9994 1
+ 9963 112
+ 5 9999
+ 9972 127
+ 17 10001
= 10002 25
+ 9972 1
+ 5540 1
+ 9971 10005
= 10004 10006
* 584 591
* 112 10008
+ 10009 5
+ 10010 1
+ 10009 8
= 10011 10012
all 10013
spec 23 9954 1626
spec 10014 268 10015
spec 10007 112 10016
refl 10000
law 10018
subst 10003 9999 9956 10017 10019
+ 9973 1
+ 17 10004
= 10021 10022
+ 112 8
= 159 10024
all 10025
spec 23 5 1626
spec 10026 9963 10027
spec 10023 112 10028
subst 9998 10000 9957 10020 10029
refl 9993
law 10031
subst 9997 9992 9957 10030 10032
+ 9974 1
+ 922 10021
= 10034 10035
+ 3370 5
+ 10037 1
+ 3370 8
= 10038 10039
all 10040
spec 23 4046 1626
spec 10041 9964 10042
spec 10036 112 10043
subst 9991 9993 9958 10033 10044
refl 9986
law 10046
subst 9990 9985 9958 10045 10047
+ 9975 1
+ 9970 10034
= 10049 10050
* 17 10008
+ 10052 5
+ 10053 1
+ 10052 8
= 10054 10055
all 10056
spec 23 9953 1626
spec 10057 9965 10058
spec 10051 112 10059
subst 9984 9986 9959 10048 10060
refl 9980
law 10062
subst 9983 9979 9959 10061 10063
+ 9976 1
+ 5 10049
= 10065 10066
spec 23 1 1626
spec 22 9966 10068
spec 10067 112 10069
subst 9978 9980 9960 10064 10070
= 9933 8894
= 9932 1
+ 4055 267
+ 51 10074
* 13 10075
+ 5 17
+ 9969 584
+ 51 10078
* 10077 10079
= 10080 1
+ 9953 4046
+ 1 10082
+ 10083 9964
+ 9970 922
+ 5 10085
+ 10086 9973
= 10087 1
+ 10082 9964
+ 1 10089
+ 10085 9973
+ 5 10091
= 10092 8
+ 10085 1
+ 9970 9996
= 10094 10095
spec 10057 4046 10058
spec 10096 9964 10097
refl 10090
law 10099
subst 10093 10089 9966 10098 10100
+ 10086 1
+ 5 10094
= 10102 10103
spec 22 10082 10068
spec 10104 9964 10105
subst 10088 10090 9967 10101 10106
* 1 10075
* 5 10075
+ 10108 10109
* 5 10079
* 17 10079
+ 10111 10112
= 10113 1
+ 10083 10109
+ 10086 10112
= 10116 10102
= 10112 1
* 5 51
* 5 10074
+ 10119 10120
* 17 51
* 17 10078
+ 10122 10123
= 10124 1
+ 5 10120
+ 17 10123
= 10127 25
+ 9969 1
* 17 10129
+ 9971 70
= 10130 10131
* 112 8
+ 148 326
= 10133 10134
all 10135
spec 74 5 1626
spec 10136 4055 10137
spec 10132 267 10138
refl 10126
law 10140
subst 10128 10120 9963 10139 10141
+ 1 10123
= 10124 10143
refl 10121
law 10145
subst 10144 10119 5 4694 10146
subst 10125 10126 9964 10142 10147
* 17 304
+ 10122 70
= 10149 10150
spec 10136 51 10137
spec 10151 10074 10152
subst 10118 10121 9964 10148 10153
refl 10115
law 10155
subst 10117 10109 9964 10154 10156
+ 1 10112
= 10113 10158
= 10111 1
* 1 10074
+ 52 10161
* 5 10078
+ 10119 10163
= 10164 1
+ 1 10161
+ 5 10163
= 10167 8
* 5 10129
+ 9970 59
= 10169 10170
spec 74 1 1626
spec 73 4055 10172
spec 10171 267 10173
refl 10166
law 10175
subst 10168 10161 10082 10174 10176
+ 1 10163
= 10164 10178
spec 53 1 1626
refl 10162
law 10181
subst 10179 52 1 10180 10182
subst 10165 10166 10083 10177 10183
* 5 304
+ 10119 59
= 10185 10186
spec 73 51 10172
spec 10187 10074 10188
subst 10160 10162 10083 10184 10189
refl 10110
law 10191
subst 10159 10108 10083 10190 10192
subst 10114 10115 10084 10157 10193
* 10077 1
+ 59 70
= 10195 10196
spec 80 1 1626
spec 79 5 10198
spec 10197 10075 10199
subst 10081 10110 10084 10194 10200
subst 10081 10084 9967 10107 10201
* 13 8129
* 10077 8160
= 10204 10195
= 8160 1
+ 10074 51
+ 10078 51
= 10208 1
+ 51 267
+ 4055 10210
+ 9969 304
+ 51 10129
= 10212 10213
+ 10008 8
+ 10008 1
+ 5 10216
= 10215 10217
all 10218
spec 34 4055 1626
spec 10219 51 10220
spec 10214 267 10221
+ 4055 5043
+ 584 51
+ 9969 10224
= 10225 10129
+ 1 584
= 1488 10227
spec 15 267 1626
spec 10228 51 10229
refl 10223
law 10231
subst 10226 5043 10210 10230 10232
+ 10078 1
+ 9969 1488
= 10234 10235
+ 10008 5
+ 10237 1
= 10238 10215
all 10239
spec 23 4055 1626
spec 10240 267 10241
spec 10236 51 10242
subst 10209 10223 10211 10233 10243
subst 10209 10211 10075 10222 10244
s 10074
= 1 10208
+ 10074 0
s 10248
+ 10078 0
s 10250
= 10251 193
add0 10074
law 10253
refl 10249
law 10255
subst 10252 10248 10074 10254 10256
addS 10074 0
law 10258
subst 10209 10249 10246 10257 10259
refl 10207
law 10261
subst 10247 10207 10246 10260 10262
= 8160 193
= 8159 1
* 5029 267
* 10210 584
= 10267 1
+ 267 4055
spec 10228 4055 10229
+ 9602 4055
* 51 584
+ 10272 9969
+ 1 9969
= 10273 10274
spec 56 267 1626
refl 10271
law 10277
subst 10275 9602 267 10276 10278
* 10210 1
+ 55 1268
= 10280 10281
+ 51 5
* 10283 1
+ 55 59
= 10284 10285
all 10286
spec 80 51 1626
spec 10287 127 10288
spec 10282 267 10289
subst 10268 10271 10269 10279 10290
subst 10268 10269 10074 10270 10291
= 8159 4780
= 635 1
= 1 5043
= 5043 1
+ 127 0
s 10297
= 4616 193
add0 127
law 10300
refl 10298
law 10302
subst 10299 10297 127 10301 10303
addS 127 0
law 10305
subst 10296 10298 633 10304 10306
refl 5041
law 10308
subst 10295 5041 633 10307 10309
subst 10294 5041 5029 5046 10310
refl 8128
law 10312
subst 10293 633 5029 10311 10313
subst 10265 10266 10074 10292 10314
refl 8129
law 10316
subst 10264 8128 10074 10315 10317
subst 10206 10246 10207 10263 10318
subst 10206 10207 10075 10245 10319
refl 10203
law 10321
subst 10205 8129 10075 10320 10322
= 9932 8165
spec 9458 1 9459
refl 9928
law 10326
subst 10324 8 13 10325 10327
subst 10073 10203 10076 10323 10328
subst 10073 10076 9967 10202 10329
refl 9929
law 10331
subst 10072 9928 9967 10330 10332
subst 9962 9968 9960 10071 10333
subst 9961 9929 9960 10334 10332
+ 9957 10083
+ 5540 127
+ 9971 10337
+ 17 10338
+ 10339 10086
= 10340 1
+ 4046 9956
+ 9953 10342
+ 1 10343
+ 5 10344
+ 922 10338
+ 9970 10346
+ 5 10347
+ 17 10348
= 10349 1
+ 5 10343
+ 1 10351
+ 17 10347
+ 5 10353
= 10354 8
= 10353 1
+ 5 10342
+ 9953 10357
+ 17 10346
+ 9970 10359
= 10360 9989
+ 17 9996
+ 922 25
= 10362 10363
+ 5 113
= 10024 10365
all 10366
spec 34 5 1626
spec 10367 4046 10368
spec 10364 9956 10369
refl 10358
law 10371
subst 10361 10357 9958 10370 10372
+ 17 9989
+ 9970 25
= 10374 10375
spec 10367 9953 10368
spec 10376 10342 10377
subst 10356 10358 9959 10373 10378
refl 10352
law 10380
subst 10355 10351 9959 10379 10381
spec 10367 1 10368
spec 32 10343 10383
subst 10350 10352 9960 10382 10384
+ 9956 10083
+ 5 10386
+ 10338 10086
+ 17 10388
= 10389 25
= 10388 1
+ 4046 9955
+ 9953 10392
+ 1 10393
+ 9954 10394
+ 922 10337
+ 9970 10396
+ 5 10397
+ 9971 10398
= 10399 1
+ 9954 10393
+ 1 10401
+ 9971 10397
+ 5 10403
= 10404 8
= 10403 1
+ 9954 10392
+ 9953 10407
+ 9971 10396
+ 9970 10409
= 10410 9989
+ 9971 9996
+ 9971 1
+ 922 10413
= 10412 10414
+ 10009 1
+ 5 10416
= 10012 10417
all 10418
spec 34 9954 1626
spec 10419 4046 10420
spec 10415 9955 10421
refl 10408
law 10423
subst 10411 10407 10342 10422 10424
+ 9971 9989
+ 9970 10413
= 10426 10427
spec 10419 9953 10420
spec 10428 10392 10429
subst 10406 10408 10343 10425 10430
refl 10402
law 10432
subst 10405 10401 10343 10431 10433
+ 9971 8
+ 5 10413
= 10435 10436
spec 10419 1 10420
spec 10437 10393 10438
subst 10400 10402 10344 10434 10439
+ 9955 10083
+ 9954 10441
+ 10337 10086
+ 9971 10443
= 10444 10413
= 10443 1
+ 4046 112
+ 9953 10447
+ 1 10448
+ 268 10449
+ 922 127
+ 9970 10451
+ 5 10452
+ 5540 10453
= 10454 1
+ 268 10448
+ 1 10456
+ 5540 10452
+ 5 10458
= 10459 8
= 10458 1
+ 268 10447
+ 9953 10462
+ 5540 10451
+ 9970 10464
= 10465 9989
+ 5540 9996
+ 922 10005
= 10467 10468
+ 6359 8
+ 6359 1
+ 5 10471
= 10470 10472
all 10473
spec 34 268 1626
spec 10474 4046 10475
spec 10469 112 10476
refl 10463
law 10478
subst 10466 10462 10392 10477 10479
+ 5540 9989
+ 9970 10005
= 10481 10482
spec 10474 9953 10475
spec 10483 10447 10484
subst 10461 10463 10393 10480 10485
refl 10457
law 10487
subst 10460 10456 10393 10486 10488
+ 5540 8
+ 5 10005
= 10490 10491
spec 10474 1 10475
spec 10492 10448 10493
subst 10455 10457 10394 10489 10494
+ 112 10083
+ 268 10496
+ 127 10086
+ 5540 10498
= 10499 10005
= 10498 1
+ 112 10082
+ 1 10502
+ 127 10085
+ 5 10504
= 10505 8
= 10504 1
+ 112 4046
+ 9953 10508
+ 127 922
+ 9970 10510
= 10511 9989
= 128 8894
spec 15 112 1626
spec 10513 4046 10514
refl 10509
law 10516
subst 10512 10508 10447 10515 10517
+ 127 9989
+ 9970 128
= 10519 10520
+ 267 8
+ 5 1329
= 10522 10523
all 10524
spec 34 112 1626
spec 10525 9953 10526
spec 10521 4046 10527
subst 10507 10509 10448 10518 10528
refl 10503
law 10530
subst 10506 10502 10448 10529 10531
spec 10525 1 10526
spec 5036 10082 10533
subst 10501 10503 10449 10532 10534
refl 10497
law 10536
subst 10500 10496 10449 10535 10537
+ 10337 1
+ 5540 128
= 10539 10540
+ 6359 5
+ 10542 1
= 10543 10470
all 10544
spec 23 268 1626
spec 10545 112 10546
spec 10541 10083 10547
subst 10446 10497 10450 10538 10548
subst 10446 10450 10394 10495 10549
refl 10442
law 10551
subst 10445 10441 10394 10550 10552
+ 10338 1
+ 9971 10539
= 10554 10555
spec 10014 9955 10015
spec 10556 10083 10557
subst 10391 10442 10395 10553 10558
subst 10391 10395 10344 10440 10559
refl 10387
law 10561
subst 10390 10386 10344 10560 10562
+ 10339 1
+ 17 10554
= 10564 10565
spec 10026 9956 10027
spec 10566 10083 10567
subst 10341 10387 10345 10563 10568
subst 10341 10345 9960 10385 10569
+ 9957 8720
+ 10339 9945
= 10572 10564
= 9945 1
* 10075 1
* 10079 5
= 10576 1
* 10074 1
+ 55 10578
* 10078 5
+ 233 10580
= 10581 1
+ 1 10578
+ 5 10580
= 10584 8
= 10580 1
+ 4105 1268
* 9969 5
+ 10588 6282
= 10589 1
+ 9953 1268
+ 9970 6282
= 10592 9989
= 1539 4780
spec 66 267 1626
spec 10594 1 10595
refl 10591
law 10597
subst 10593 1268 4046 10596 10598
+ 1 6282
= 10589 10600
= 10588 1
* 127 4046
* 267 922
= 10604 1
* 2799 267
* 268 1
* 5 1268
= 10607 10608
spec 85 127 4910
spec 10609 267 10610
* 1413 267
* 4086 584
= 10613 4780
spec 4047 1 4048
refl 10612
law 10616
subst 10614 1413 2799 10615 10617
= 1 10613
spec 6286 1 6287
spec 4089 267 10620
subst 10619 10612 10603 10621 10617
subst 10605 10612 10606 10618 10622
subst 10605 10606 9953 10611 10623
* 267 6282
= 10625 1268
refl 4106
law 10627
subst 10626 1268 4046 10596 10628
* 9969 1
* 267 1539
= 10630 10631
spec 6286 267 6287
spec 10632 1 10633
subst 10602 4106 10603 10629 10634
subst 10602 10603 9953 10624 10635
refl 10587
law 10637
subst 10601 4105 9953 10636 10638
subst 10590 10591 10082 10599 10639
* 10078 1
+ 10630 1539
= 10641 10642
* 10237 1
* 10008 1
+ 10645 59
= 10644 10646
all 10647
spec 80 4055 1626
spec 10648 267 10649
spec 10643 1 10650
subst 10586 10587 10082 10640 10651
refl 10583
law 10653
subst 10585 10578 10082 10652 10654
+ 1 10580
= 10581 10656
spec 56 1 1626
refl 10579
law 10659
subst 10657 55 1 10658 10660
subst 10582 10583 10083 10655 10661
* 10079 1
+ 55 10641
= 10663 10664
spec 10287 10074 10288
spec 10665 1 10666
subst 10577 10579 10083 10662 10667
= 9945 64
subst 10669 8129 10075 10320 9948
subst 10574 10575 10083 10668 10670
refl 10571
law 10672
subst 10573 8720 10083 10671 10673
+ 1 9945
= 9951 10675
= 9942 1
= 9942 8894
= 9941 1
= 9941 70
refl 9935
law 10681
subst 10680 8129 10075 10320 10682
subst 10679 10109 9964 10154 10683
refl 9936
law 10685
subst 10678 9935 9964 10684 10686
subst 10677 9992 9957 10030 10687
+ 9936 8720
refl 10689
law 10690
subst 10676 9936 9957 10688 10691
subst 9952 10571 10336 10674 10692
subst 9952 10336 9960 10570 10693
subst 9952 9960 9929 10335 10694
subst 9944 8720 17 9950 10695
subst 9934 9936 584 9940 10696
mp 9930 9931 10697
intro 10698
mp 9927 1626 10699
intro 10700
gen 10701
mp 9921 1626 10702
intro 10703
dne 10704
mp 9918 1626 10705
intro 10706
gen 10707
mp 537 9913 10708
intro 10709
dne 10710
mp 551 9907 10711
intro 10712
intro 10713
intro 10714
gen 10715
gen 10716
gen 10717
gen 10718
gen 10719
mp 561 9900 10720
intro 10721
+ 4040 17
* 738 10723
+ 112 10724
= 10725 1
* 1 4063
* 1 3376
* 112 112
* 17 10729
* 1 10730
+ 17 3376
+ 5 10732
+ 10731 10733
+ 10728 10734
+ 10727 10735
+ 64 10736
* 5 10723
+ 10738 112
* 10739 633
+ 10740 17
= 1 10741
= 10741 1
+ 10731 10732
+ 10728 10744
+ 10727 10745
+ 64 10746
+ 10747 5
* 5 4042
* 127 127
* 112 10750
* 5 10751
+ 112 4051
+ 10752 10753
+ 4052 10754
+ 10749 10755
+ 3143 10756
+ 10757 17
= 10758 1
+ 10746 5
+ 64 10760
+ 10756 17
+ 3143 10762
+ 3143 1
= 10763 10764
= 10762 1
+ 10745 5
+ 10727 10767
+ 10755 17
+ 10749 10769
+ 10749 1
= 10770 10771
= 10769 1
+ 10744 5
+ 10728 10774
+ 10754 17
+ 4052 10776
+ 4052 1
= 10777 10778
= 10776 1
+ 10732 5
+ 10731 10781
+ 10753 17
+ 10752 10783
+ 10752 1
= 10784 10785
= 10783 1
+ 5 3376
+ 17 10788
+ 112 25
+ 17 113
= 10790 10791
spec 5037 5 5038
spec 10792 3376 10793
+ 3376 5
+ 17 10795
+ 4051 17
+ 112 10797
= 10798 113
+ 4051 1
+ 1 4051
= 10800 10801
spec 15 3376 1626
spec 10802 5 10803
refl 10796
law 10805
subst 10799 10795 10788 10804 10806
+ 10753 1
+ 112 10800
= 10808 10809
spec 5056 3376 5057
spec 10810 5 10811
subst 10787 10796 10789 10807 10812
subst 10787 10789 10733 10794 10813
refl 10782
law 10815
subst 10786 10781 10733 10814 10816
+ 10754 1
+ 10752 10808
= 10818 10819
* 267 267
* 127 10821
* 17 10822
+ 10823 5
+ 10824 1
+ 10823 8
= 10825 10826
all 10827
spec 23 10731 1626
spec 10828 10732 10829
spec 10820 5 10830
subst 10780 10782 10734 10817 10831
refl 10775
law 10833
subst 10779 10774 10734 10832 10834
+ 10755 1
+ 4052 10818
= 10836 10837
* 17 4055
+ 10839 5
+ 10840 1
+ 10839 8
= 10841 10842
all 10843
spec 23 10728 1626
spec 10844 10744 10845
spec 10838 5 10846
subst 10773 10775 10735 10835 10847
refl 10768
law 10849
subst 10772 10767 10735 10848 10850
+ 10756 1
+ 10749 10836
= 10852 10853
* 17 869
+ 10855 5
+ 10856 1
+ 10855 8
= 10857 10858
all 10859
spec 23 10727 1626
spec 10860 10745 10861
spec 10854 5 10862
subst 10766 10768 10736 10851 10863
refl 10761
law 10865
subst 10765 10760 10736 10864 10866
+ 10757 1
+ 3143 10852
= 10868 10869
+ 10795 1
+ 3376 8
= 10871 10872
all 10873
spec 23 64 1626
spec 10874 10746 10875
spec 10870 5 10876
subst 10759 10761 10737 10867 10877
= 10741 42
= 10740 1
+ 10728 17
+ 64 10881
* 10882 4973
+ 4052 112
+ 3143 10884
* 10885 5029
= 10886 1
+ 64 10727
+ 10888 10745
+ 3143 10749
+ 10890 1
+ 3143 10771
= 10891 10892
spec 10874 10727 10875
spec 10893 10745 10894
* 64 4973
* 10881 4973
+ 10896 10897
* 3143 5029
* 10884 5029
+ 10899 10900
= 10901 1
+ 10888 10897
+ 10890 10900
= 10904 10891
= 10900 1
+ 10728 10731
+ 10907 10732
+ 4052 10752
+ 10909 1
+ 4052 10785
= 10910 10911
spec 10844 10731 10845
spec 10912 10732 10913
* 10728 4973
* 17 4973
+ 10915 10916
* 4052 5029
* 112 5029
+ 10918 10919
= 10920 1
+ 10907 10916
+ 10909 10919
= 10923 10910
= 10919 1
+ 10122 3376
* 112 51
+ 10927 4051
= 10928 10801
spec 53 17 1626
refl 10926
law 10931
subst 10929 10122 17 10930 10932
* 112 304
+ 10927 326
= 10934 10935
* 127 8
+ 3391 1413
= 10937 10938
all 10939
spec 74 17 1626
spec 10940 51 10941
spec 10936 112 10942
subst 10925 10926 10732 10933 10943
refl 10922
law 10945
subst 10924 10916 10732 10944 10946
+ 1 10919
= 10920 10948
= 10918 1
* 10728 51
* 10728 112
+ 10951 10952
* 4052 51
* 4052 127
+ 10954 10955
= 10956 1
+ 10728 10952
+ 4052 10955
= 10959 10778
= 10955 1
* 3376 112
* 1 10962
* 4051 127
* 5 10964
= 10965 59
* 4051 1
* 112 1413
= 10967 10968
all 4921
spec 86 17 1626
spec 10970 112 10971
spec 10969 112 10972
refl 10963
law 10974
subst 10966 10962 10730 10973 10975
* 4052 1
* 5 10967
= 10977 10978
spec 85 3376 4910
spec 10979 112 10980
subst 10961 10963 10731 10976 10981
refl 10958
law 10983
subst 10960 10952 10731 10982 10984
+ 1 10955
= 10956 10986
spec 53 10728 1626
refl 10953
law 10989
subst 10987 10951 10728 10988 10990
subst 10957 10958 10907 10985 10991
* 4052 304
+ 10954 10977
= 10993 10994
* 10839 8
* 10839 5
* 10839 1
+ 10997 10998
= 10996 10999
all 11000
spec 74 10728 1626
spec 11001 51 11002
spec 10995 112 11003
subst 10950 10953 10907 10992 11004
refl 10917
law 11006
subst 10949 10915 10907 11005 11007
subst 10921 10922 10908 10947 11008
* 10884 1
+ 10977 326
= 11010 11011
* 10840 1
+ 10998 59
= 11013 11014
all 11015
spec 80 10728 1626
spec 11016 17 11017
spec 11012 4973 11018
subst 10906 10917 10908 11009 11019
subst 10906 10908 10745 10914 11020
refl 10903
law 11022
subst 10905 10897 10745 11021 11023
+ 1 10900
= 10901 11025
= 10899 1
* 64 51
* 64 112
+ 11028 11029
* 3143 51
* 3143 127
+ 11031 11032
= 11033 1
+ 64 11029
+ 3143 11032
= 11036 10764
* 3143 1
* 5 70
= 11038 11039
spec 85 5 4910
spec 11040 112 11041
refl 11035
law 11043
subst 11037 11029 10727 11042 11044
+ 1 11032
= 11033 11046
spec 53 64 1626
refl 11030
law 11049
subst 11047 11028 64 11048 11050
subst 11034 11035 10888 11045 11051
* 3143 304
+ 11031 11038
= 11053 11054
* 3376 8
* 3376 5
* 3376 1
+ 11057 11058
= 11056 11059
all 11060
spec 74 64 1626
spec 11061 51 11062
spec 11055 112 11063
subst 11027 11030 10888 11052 11064
refl 10898
law 11066
subst 11026 10896 10888 11065 11067
subst 10902 10903 10889 11024 11068
* 10885 1
+ 11038 11010
= 11070 11071
* 10795 1
+ 11058 59
= 11073 11074
all 11075
spec 80 64 1626
spec 11076 10881 11077
spec 11072 4973 11078
subst 10887 10898 10889 11069 11079
subst 10887 10889 10747 10895 11080
* 10882 371
* 10885 633
= 11083 11070
= 633 1
spec 10513 51 10514
= 1 5041
= 5041 1
= 10298 193
add0 112
law 11090
refl 5008
law 11092
subst 11089 4727 112 11091 11093
addS 112 0
law 11095
subst 11088 5008 371 11094 11096
refl 5004
law 11098
subst 11087 5004 371 11097 11099
subst 11085 5004 4973 11086 11100
refl 11082
law 11102
subst 11084 371 4973 11101 11103
* 1 633
= 10740 11105
= 10739 1
+ 64 10728
+ 11108 17
+ 3143 4052
+ 11110 1
+ 3143 10778
= 11111 11112
spec 10874 10728 10875
spec 11113 17 11114
= 10739 5000
= 10738 1
* 1 10788
* 5 25
+ 3143 59
= 11119 11120
spec 73 5 10172
spec 11121 3376 11122
= 10738 59
= 10723 1
= 10723 42
spec 4077 17 4078
refl 517
law 11128
subst 11126 421 3376 11127 11129
subst 11125 10795 10788 10804 11130
refl 520
law 11132
subst 11124 517 10788 11131 11133
subst 11117 11118 11108 11123 11134
refl 521
law 11136
subst 11116 520 11108 11135 11137
subst 11107 11109 10882 11115 11138
refl 522
law 11140
subst 11106 521 10882 11139 11141
subst 10880 11082 10883 11104 11142
subst 10880 10883 10747 11081 11143
refl 523
law 11145
subst 10879 522 10747 11144 11146
subst 10743 10748 10737 10878 11147
subst 10742 523 10737 11148 11146
+ 10731 10788
+ 10728 11150
+ 10727 11151
+ 64 11152
+ 17 11153
+ 17 4051
+ 10752 11155
+ 4052 11156
+ 10749 11157
+ 3143 11158
+ 112 11159
= 11160 1
+ 17 11152
+ 64 11162
+ 112 11158
+ 3143 11164
= 11165 10764
= 11164 1
+ 17 11151
+ 10727 11168
+ 112 11157
+ 10749 11170
= 11171 10771
= 11170 1
+ 17 11150
+ 10728 11174
+ 112 11156
+ 4052 11176
= 11177 10778
= 11176 1
+ 10731 10789
+ 112 11155
+ 10752 11181
= 11182 10785
refl 11180
law 11184
subst 11183 10789 10733 10794 11185
+ 112 10785
+ 10752 113
= 11187 11188
spec 5037 10731 5038
spec 11189 10788 11190
subst 11179 11180 10734 11186 11191
refl 11175
law 11193
subst 11178 11174 10734 11192 11194
+ 112 10778
+ 4052 113
= 11196 11197
spec 5037 10728 5038
spec 11198 11150 11199
subst 11173 11175 10735 11195 11200
refl 11169
law 11202
subst 11172 11168 10735 11201 11203
+ 112 10771
+ 10749 113
= 11205 11206
spec 5037 10727 5038
spec 11207 11151 11208
subst 11167 11169 10736 11204 11209
refl 11163
law 11211
subst 11166 11162 10736 11210 11212
+ 112 10764
+ 3143 113
= 11214 11215
spec 5037 64 5038
spec 11216 11152 11217
subst 11161 11163 10737 11213 11218
= 10725 113
= 10724 1
+ 1 1043
+ 51 11222
* 11223 10788
+ 5 4058
+ 51 11225
* 11226 11155
= 11227 1
+ 10727 10907
+ 64 11229
+ 10788 11230
+ 10749 10909
+ 3143 11232
+ 11155 11233
= 11234 1
+ 10731 3376
+ 10728 11236
+ 10727 11237
+ 64 11238
+ 5 11239
+ 10752 4051
+ 4052 11241
+ 10749 11242
+ 3143 11243
+ 17 11244
= 11245 1
+ 5 11238
+ 64 11247
+ 17 11243
+ 3143 11249
= 11250 10764
= 11249 1
+ 5 11237
+ 10727 11253
+ 17 11242
+ 10749 11255
= 11256 10771
= 11255 1
+ 5 11236
+ 10728 11259
+ 17 11241
+ 4052 11261
= 11262 10778
+ 17 10785
+ 10752 25
= 11264 11265
spec 10367 10731 10368
spec 11266 3376 11267
refl 11260
law 11269
subst 11263 11259 11150 11268 11270
+ 17 10778
+ 4052 25
= 11272 11273
spec 10367 10728 10368
spec 11274 11236 11275
subst 11258 11260 11151 11271 11276
refl 11254
law 11278
subst 11257 11253 11151 11277 11279
+ 17 10771
+ 10749 25
= 11281 11282
spec 10367 10727 10368
spec 11283 11237 11284
subst 11252 11254 11152 11280 11285
refl 11248
law 11287
subst 11251 11247 11152 11286 11288
+ 17 10764
+ 3143 25
= 11290 11291
spec 10367 64 10368
spec 11292 11238 11293
subst 11246 11248 11153 11289 11294
+ 3376 11230
+ 5 11296
+ 4051 11233
+ 17 11298
= 11299 25
= 11298 1
+ 3376 11229
+ 64 11302
+ 4051 11232
+ 3143 11304
= 11305 10764
= 11304 1
+ 3376 10907
+ 10727 11308
+ 4051 10909
+ 10749 11310
= 11311 10771
= 11310 1
+ 3376 10731
+ 10728 11314
+ 4051 10752
+ 4052 11316
= 11317 10778
spec 10802 10731 10803
refl 11315
law 11320
subst 11318 11314 11236 11319 11321
+ 4051 10778
+ 4052 10800
= 11323 11324
+ 4055 8
+ 4055 1
+ 5 11327
= 11326 11328
all 11329
spec 34 3376 1626
spec 11330 10728 11331
spec 11325 10731 11332
subst 11313 11315 11237 11322 11333
refl 11309
law 11335
subst 11312 11308 11237 11334 11336
+ 4051 10771
+ 10749 10800
= 11338 11339
spec 11330 10727 11331
spec 11340 10907 11341
subst 11307 11309 11238 11337 11342
refl 11303
law 11344
subst 11306 11302 11238 11343 11345
+ 4051 10764
+ 3143 10800
= 11347 11348
spec 11330 64 11331
spec 11349 11229 11350
subst 11301 11303 11239 11346 11351
refl 11297
law 11353
subst 11300 11296 11239 11352 11354
+ 11155 1
+ 17 10800
= 11356 11357
spec 10026 3376 10027
spec 11358 11230 11359
subst 11235 11297 11240 11355 11360
subst 11235 11240 11153 11295 11361
* 51 10788
* 11222 10788
+ 11363 11364
* 51 11155
* 11225 11155
+ 11366 11367
= 11368 1
+ 10788 11364
+ 11155 11367
= 11371 11356
= 11367 1
+ 10727 10731
+ 11108 11374
+ 10749 10752
+ 11110 11376
= 11377 1
+ 10728 11374
+ 64 11379
+ 4052 11376
+ 3143 11381
= 11382 10764
+ 4052 10771
+ 10749 10778
= 11384 11385
+ 10839 1
+ 5 11387
= 10842 11388
all 11389
spec 34 10728 1626
spec 11390 10727 11391
spec 11386 10731 11392
refl 11380
law 11394
subst 11383 11379 11229 11393 11395
spec 11113 11374 11114
subst 11378 11380 11230 11396 11397
* 1043 10788
+ 11118 11399
* 5 11155
* 4058 11155
+ 11401 11402
= 11403 1
+ 11108 11399
+ 11110 11402
= 11406 11111
= 11402 1
* 1043 5
* 1043 3376
+ 11409 11410
* 4058 17
* 4058 4051
+ 11412 11413
= 11414 1
+ 10727 11410
+ 10749 11413
= 11417 10771
= 11413 1
* 112 3376
* 1 11420
* 127 4051
* 5 11422
= 11423 59
= 11422 1
* 421 112
* 4040 127
= 11427 2799
refl 11426
law 11429
subst 11428 421 3376 11127 11430
= 1 11427
* 4040 1
* 127 326
= 11433 11434
spec 4090 17 4091
spec 11435 112 11436
subst 11432 11426 11420 11437 11430
subst 11425 11426 10962 11431 11438
subst 11425 10962 10730 10973 11439
refl 11421
law 11441
subst 11424 11420 10730 11440 11442
spec 4909 3376 4911
subst 11419 11421 10731 11443 11444
refl 11416
law 11446
subst 11418 11410 10731 11445 11447
+ 1 11413
= 11414 11449
= 11412 1
* 1 148
* 5 146
= 11453 59
refl 11452
law 11455
subst 11454 148 4063 4079 11456
spec 4909 5 4911
subst 11451 11452 10727 11457 11458
refl 11411
law 11460
subst 11450 11409 10727 11459 11461
subst 11415 11416 11374 11448 11462
* 4058 25
+ 11412 4907
= 11464 11465
* 4060 8
* 4060 5
* 4060 1
+ 11468 11469
= 11467 11470
all 11471
spec 74 1043 1626
spec 11472 5 11473
spec 11466 3376 11474
subst 11408 11411 11374 11463 11475
refl 11405
law 11477
subst 11407 11399 11374 11476 11478
+ 1 11402
= 11403 11480
refl 11400
law 11482
subst 11481 11118 11108 11123 11483
subst 11404 11405 11375 11479 11484
* 11225 1
+ 59 4907
= 11486 11487
spec 79 1043 10198
spec 11488 10788 11489
subst 11373 11400 11375 11485 11490
subst 11373 11375 11230 11398 11491
refl 11370
law 11493
subst 11372 11364 11230 11492 11494
+ 1 11367
= 11368 11496
= 11366 1
* 51 3376
+ 233 11499
* 51 4051
+ 2182 11501
= 11502 1
+ 5 11499
+ 17 11501
= 11505 25
spec 56 3376 1626
refl 11504
law 11508
subst 11506 11499 3376 11507 11509
+ 1 11501
= 11502 11511
spec 56 5 1626
refl 11500
law 11514
subst 11512 233 5 11513 11515
subst 11503 11504 10788 11510 11516
* 51 25
+ 2182 55
= 11518 11519
* 51 8
+ 233 55
= 11521 11522
all 11523
spec 74 51 1626
spec 11524 5 11525
spec 11520 3376 11526
subst 11498 11500 10788 11517 11527
refl 11365
law 11529
subst 11497 11363 10788 11528 11530
subst 11369 11370 11231 11495 11531
* 11226 1
+ 55 11486
= 11533 11534
spec 10287 11222 10288
spec 11535 10788 11536
subst 11228 11365 11231 11532 11537
subst 11228 11231 11153 11362 11538
* 11223 517
* 11226 10723
= 11541 11533
refl 11540
law 11543
subst 11542 517 10788 11131 11544
* 1 10723
= 10724 11546
= 738 1
+ 11222 51
+ 11225 51
= 11550 1
+ 51 1043
+ 1 11552
+ 5 304
+ 51 8
= 11554 11555
spec 34 1 1626
spec 33 51 11557
spec 11556 1043 11558
+ 1043 51
+ 1 11560
+ 4058 51
+ 5 11562
= 11563 8
+ 4058 1
+ 1 4058
= 11565 11566
spec 15 1043 1626
spec 11567 51 11568
refl 11561
law 11570
subst 11564 11560 11552 11569 11571
+ 11225 1
+ 5 11565
= 11573 11574
spec 22 1043 10068
spec 11575 51 11576
subst 11551 11561 11553 11572 11577
subst 11551 11553 11223 11559 11578
s 11222
= 1 11550
+ 11222 0
s 11582
+ 11225 0
s 11584
= 11585 193
add0 11222
law 11587
refl 11583
law 11589
subst 11586 11582 11222 11588 11590
addS 11222 0
law 11592
subst 11551 11583 11580 11591 11593
refl 11549
law 11595
subst 11581 11549 11580 11594 11596
= 738 193
= 640 1
* 4973 1
* 5029 5
= 11601 1
+ 55 326
+ 233 3391
= 11604 1
+ 1 326
+ 5 3391
= 11607 8
refl 11606
law 11609
subst 11608 326 1043 4914 11610
+ 1 3391
= 11604 11612
refl 11603
law 11614
subst 11613 55 1 10658 11615
subst 11605 11606 11222 11611 11616
* 5029 1
+ 55 1413
= 11618 11619
spec 10287 112 10288
spec 11620 1 11621
subst 11602 11603 11222 11617 11622
= 640 64
refl 376
law 11625
subst 11624 371 4973 11101 11626
subst 11599 11600 11222 11623 11627
refl 516
law 11629
subst 11598 376 11222 11628 11630
subst 11548 11580 11549 11597 11631
subst 11548 11549 11223 11579 11632
refl 518
law 11634
subst 11547 516 11223 11633 11635
subst 11221 11540 11224 11545 11636
subst 11221 11224 11153 11539 11637
refl 519
law 11639
subst 11220 518 11153 11638 11640
subst 10726 11154 10737 11219 11641
subst 10726 10737 523 11149 11642
gen 11643
gen 11644
gen 11645
gen 11646
mp 528 10722 11647
intro 11648
imp 495 9489
all 11650
imp 11651 89
all 11652
imp 11653 89
imp 204 11654
all 11655
spec 11655 1 1626
spec 92 1 1626
mp 92 11657 11658
intro 11659
imp 375 9489
all 11661
imp 11662 89
all 11663
imp 11664 89
imp 451 11665
imp 11655 11666
all 11667
= 7 0
imp 11669 89
all 11670
imp 11671 89
imp 11672 506
all 11673
imp 11674 89
all 11675
imp 11676 89
imp 97 11677
ind 11655
* 6 112
s 11680
* 11681 1
* 253 0
s 11683
= 11682 11684
imp 11685 89
all 11686
imp 11687 89
imp 11672 11688
all 11689
spec 11675 0 1626
spec 181 1 1626
imp 97 186
imp 251 11693
= 737 17
imp 11695 89
all 11696
imp 11697 89
imp 108 5860
imp 11698 11699
all 11700
spec 125 193 1626
spec 11701 0 11702
spec 11694 1 11703
mp 11672 11704 1626
spec 97 1 1626
mp 97 11705 11706
mp 180 11692 11707
intro 11708
dne 11709
intro 11710
gen 11711
mp 11690 11691 11712
intro 11713
intro 11714
mp 11678 11679 11715
spec 8679 5 8680
mp 102 11717 8682
mp 451 11718 1626
mp 204 1626 11719
= 7 633
imp 11721 89
all 11722
imp 11723 89
* 8160 17
s 11725
= 9499 11726
imp 11727 89
all 11728
imp 11729 89
imp 11724 11730
all 11731
imp 11732 89
all 11733
imp 11734 89
* 456 5
= 11736 9695
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
= 113 112
imp 11743 89
all 11744
imp 11745 89
* 586 5
= 11747 9706
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 9480 11754
imp 9634 11755
imp 8158 11756
imp 8155 11757
imp 7713 2267
imp 317 11759
all 11760
* 757 5
s 9731
= 11762 11763
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 451 11770
imp 8285 11771
imp 11761 11772
imp 8204 11773
all 11774
= 304 591
imp 11776 89
all 11777
imp 11778 89
imp 436 2323
imp 317 11780
all 11781
* 790 5
* 7422 1
s 11784
= 11783 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 451 11792
imp 447 11793
imp 11782 11794
imp 11779 11795
all 11796
all 11797
spec 472 112 1626
spec 11798 17 11799
spec 11775 17 11800
spec 11758 5 11801
mp 432 11802 1626
mp 443 11803 1626
spec 92 17 1626
mp 11746 11804 11805
mp 812 11806 1626
= 7 635
imp 11808 89
all 11809
imp 11810 89
* 9836 17
s 11812
= 9868 11813
imp 11814 89
all 11815
imp 11816 89
imp 11811 11817
all 11818
imp 11819 89
all 11820
imp 11821 89
= 7 861
imp 11823 89
all 11824
imp 11825 89
* 8429 1
* 8460 17
s 11828
= 11827 11829
imp 11830 89
all 11831
imp 11832 89
imp 11826 11833
all 11834
imp 11835 89
all 11836
imp 11837 89
* 127 11813
+ 11839 17
* 9836 11840
s 11841
= 9868 11842
imp 11843 89
all 11844
imp 11845 89
imp 11811 11846
all 11847
* 17 9695
+ 11849 1
spec 11836 11850 1626
* 790 1
= 11852 5
imp 11853 89
all 11854
imp 11855 89
s 9945
* 9548 11857
* 112 11857
+ 11859 5
* 8160 11860
s 11861
= 1 11842
* 9836 1
s 11864
* 127 11865
+ 11866 1
* 9836 11867
s 11868
* 9838 11865
= 11869 11870
* 8460 1
s 11872
* 5 11873
+ 11874 1
* 8460 11875
s 11876
* 8460 5
s 11878
* 11879 11873
= 11877 11880
all 11881
spec 483 8160 1626
spec 11882 112 11883
spec 11871 5 11884
refl 11862
law 11886
subst 11863 11862 11858 11885 11887
= 1 127
imp 11889 89
* 9838 11813
= 9868 11891
imp 11892 89
all 11893
imp 11894 89
* 8460 267
s 11896
= 11852 11897
imp 11898 89
all 11899
imp 11900 89
* 11897 5
= 11852 11902
imp 11903 89
all 11904
imp 11905 89
imp 11901 11906
= 9788 17
imp 11908 89
all 11909
imp 11910 89
= 9788 69
imp 11912 89
all 11913
imp 11914 89
imp 11911 11915
all 11916
* 193 584
s 11918
spec 337 11919 1626
spec 11917 9548 11920
spec 11907 11857 11921
= 7 267
imp 11923 89
all 11924
imp 11925 89
= 11827 11897
imp 11927 89
all 11928
imp 11929 89
imp 9865 11930
spec 11931 1 1626
spec 209 127 9432
spec 340 1 1626
spec 339 127 11934
mp 11811 11935 1626
mp 2230 11933 11936
mp 11890 11937 1626
mp 11926 11932 11938
mp 9872 11922 11939
mp 11895 1626 11940
intro 11941
* 8460 112
s 11943
* 11897 11944
= 11827 11945
imp 11946 89
all 11947
imp 11948 89
subst 4686 1 127 1626 4692
* 861 762
s 11951
* 11952 1
= 11953 5
imp 11954 89
all 11955
imp 11956 89
* 11857 9548
= 1 11891
* 9838 1
* 1 9838
= 11960 11961
spec 66 9548 1626
spec 11962 11857 11963
refl 11858
law 11965
subst 11959 11858 11958 11964 11966
* 7392 1
= 11968 11813
imp 11969 89
all 11970
imp 11971 89
= 11953 11944
imp 11973 89
all 11974
imp 11975 89
* 11944 5
= 11953 11977
imp 11978 89
all 11979
imp 11980 89
imp 11976 11981
* 1281 795
s 11983
* 11984 1
= 11985 17
imp 11986 89
all 11987
imp 11988 89
= 11985 69
imp 11990 89
all 11991
imp 11992 89
imp 11989 11993
all 11994
spec 337 7363 1626
spec 11995 11857 11996
spec 11982 9548 11997
* 7363 17
= 11999 11857
spec 11970 17 1626
mp 12000 12001 1626
intro 12002
mp 11972 11998 12003
subst 11957 11958 11858 11967 12004
subst 11949 127 1 11950 12005
mp 11895 1626 12006
intro 12007
mp 11890 11942 12008
intro 12009
dne 12010
subst 11856 11858 11862 11888 12011
intro 12012
gen 12013
mp 11848 11851 12014
intro 12015
mp 11838 1626 12016
intro 12017
gen 12018
mp 11739 1626 12019
intro 12020
dne 12021
mp 11822 1626 12022
intro 12023
gen 12024
mp 11742 11807 12025
intro 12026
dne 12027
mp 11735 1626 12028
intro 12029
gen 12030
mp 11653 11720 12031
intro 12032
dne 12033
intro 12034
intro 12035
gen 12036
mp 11668 11716 12037
mp 11656 11660 12038
intro 12039
intro 12040
gen 12041
gen 12042
mp 515 11649 12043
intro 12044
s 148
* 17 12046
+ 12047 5
* 112 12048
s 12049
= 12050 1
* 17 17
* 5 12052
* 1 12053
+ 1364 3143
+ 12054 12055
+ 51 12056
s 421
* 12058 12046
= 1 12059
= 12059 1
+ 51 3143
+ 51 1364
* 12062 12063
+ 51 3376
+ 51 4063
* 12065 12066
= 12067 1
+ 12054 3143
+ 12063 12069
* 5 10730
+ 12071 3376
+ 12066 12072
= 12073 1
+ 1364 12069
+ 51 12075
+ 4063 12072
+ 51 12077
= 12078 304
+ 12071 1
+ 4063 12080
+ 4063 1
+ 12071 12082
= 12081 12083
+ 4042 8
+ 4042 1
+ 5 12086
= 12085 12087
all 12088
spec 34 1364 1626
spec 12089 12054 12090
spec 12084 3143 12091
refl 12076
law 12093
subst 12079 12075 12056 12092 12094
+ 12066 1
+ 51 12082
= 12096 12097
+ 10283 1
= 12099 11555
all 12100
spec 23 51 1626
spec 12101 1364 12102
spec 12098 12069 12103
subst 12074 12076 12057 12095 12104
* 51 12063
* 3143 12063
+ 12106 12107
* 51 12066
* 3376 12066
+ 12109 12110
= 12111 1
+ 12063 12107
+ 12066 12110
= 12114 12096
= 12110 1
+ 3143 12054
+ 3376 1
+ 1 3376
= 12118 12119
spec 15 3143 1626
spec 12120 12054 12121
* 3143 1364
+ 11031 12123
* 3376 51
* 3376 4063
+ 12125 12126
= 12127 1
+ 3143 12123
+ 3376 12126
= 12130 12118
= 12126 1
* 1 12052
* 5 12133
* 5 10729
* 17 12135
= 12136 1
* 64 12052
spec 11040 12052 11041
* 59 12052
* 69 10729
* 1 10729
= 12141 12142
= 70 1364
spec 66 5 1626
spec 12144 1 12145
refl 12140
law 12147
subst 12143 59 64 12146 12148
= 1 12141
spec 4071 1 4072
spec 84 12052 12151
subst 12150 12140 12134 12152 12148
subst 12137 12140 12138 12149 12153
subst 12137 12138 12054 12139 12154
* 17 1364
* 5 12156
* 112 4063
* 17 12158
= 12159 70
= 12158 1
* 1364 17
* 4063 1
* 5 326
= 12163 12164
spec 85 17 4910
spec 12165 17 12166
* 70 17
* 148 112
= 12169 1043
= 326 1043
spec 66 17 1626
spec 12171 1 12172
refl 12168
law 12174
subst 12170 70 1364 12173 12175
= 1 12169
spec 10970 1 10971
spec 4070 17 12178
subst 12177 12168 12156 12179 12175
subst 12161 12168 12162 12176 12180
subst 12161 12162 12133 12167 12181
refl 12157
law 12183
subst 12160 12156 12133 12182 12184
* 17 326
= 11058 12186
spec 4071 17 4072
spec 12187 1364 12188
subst 12132 12157 12134 12185 12189
subst 12132 12134 12054 12155 12190
refl 12129
law 12192
subst 12131 12123 12054 12191 12193
+ 1 12126
= 12127 12195
spec 53 3143 1626
refl 12124
law 12198
subst 12196 11031 3143 12197 12199
subst 12128 12129 12117 12194 12200
* 3376 304
+ 12125 11058
= 12202 12203
* 4051 8
+ 4054 10967
= 12205 12206
all 12207
spec 74 3143 1626
spec 12208 51 12209
spec 12204 1364 12210
subst 12116 12124 12117 12201 12211
subst 12116 12117 12069 12122 12212
refl 12113
law 12214
subst 12115 12107 12069 12213 12215
+ 1 12110
= 12111 12217
= 12109 1
* 51 51
* 51 1364
+ 12220 12221
* 51 4063
+ 12220 12223
= 12224 1
+ 51 12221
+ 51 12223
= 12227 304
spec 56 1364 1626
refl 12226
law 12230
subst 12228 12221 1364 12229 12231
+ 1 12223
= 12224 12233
spec 56 51 1626
refl 12222
law 12236
subst 12234 12220 51 12235 12237
subst 12225 12226 12063 12232 12238
* 51 304
+ 12220 55
= 12240 12241
spec 11524 51 11525
spec 12242 1364 12243
subst 12219 12222 12063 12239 12244
refl 12108
law 12246
subst 12218 12106 12063 12245 12247
subst 12112 12113 12070 12216 12248
* 12065 1
+ 55 11058
= 12250 12251
spec 10287 3143 10288
spec 12252 12063 12253
subst 12068 12108 12070 12249 12254
subst 12068 12070 12057 12105 12255
* 12062 474
* 12065 12046
= 12258 12250
= 12046 1
+ 1364 51
+ 1 4063
= 12082 12262
spec 15 1364 1626
spec 12263 51 12264
s 1364
+ 4063 51
= 1 12267
= 12267 1
+ 1364 0
s 12270
+ 4063 0
s 12272
= 12273 193
add0 1364
law 12275
refl 12271
law 12277
subst 12274 12270 1364 12276 12278
addS 1364 0
law 12280
subst 12269 12271 12266 12279 12281
refl 12261
law 12283
subst 12268 12261 12266 12282 12284
= 12046 193
refl 474
law 12287
subst 12286 70 1364 12173 12288
subst 12260 12266 12261 12285 12289
subst 12260 12261 12063 12265 12290
refl 12257
law 12292
subst 12259 474 12063 12291 12293
* 1 12046
= 12059 12295
= 12058 1
+ 3143 51
spec 12120 51 12121
s 3143
+ 3376 51
= 1 12301
= 12301 1
+ 3143 0
s 12304
+ 3376 0
s 12306
= 12307 193
add0 3143
law 12309
refl 12305
law 12311
subst 12308 12304 3143 12310 12312
addS 3143 0
law 12314
subst 12303 12305 12300 12313 12315
refl 12298
law 12317
subst 12302 12298 12300 12316 12318
= 12058 193
spec 12171 5 12172
refl 479
law 12322
subst 12320 69 3143 12321 12323
subst 12297 12300 12298 12319 12324
subst 12297 12298 12062 12299 12325
refl 480
law 12327
subst 12296 479 12062 12326 12328
subst 12061 12257 12064 12294 12329
subst 12061 12064 12057 12256 12330
subst 12060 480 12057 12331 12328
+ 12056 51
+ 4063 3376
+ 12071 12334
+ 12335 51
= 12336 1
+ 51 12055
+ 12054 12338
+ 12071 304
+ 51 12080
= 12340 12341
* 17 10751
+ 12343 8
+ 12343 1
+ 5 12345
= 12344 12346
all 12347
spec 34 12054 1626
spec 12348 51 12349
spec 12342 12055 12350
+ 12055 51
+ 12054 12352
+ 12334 51
+ 12071 12354
= 12355 12080
= 12354 1
+ 1364 12062
+ 4063 304
= 12359 12097
spec 12089 51 12090
spec 12360 3143 12361
+ 1364 12298
+ 4063 12301
= 12364 12082
refl 12363
law 12366
subst 12365 12298 12062 12299 12367
+ 12334 1
+ 4063 12118
= 12369 12370
+ 4042 5
+ 12372 1
= 12373 12085
all 12374
spec 23 1364 1626
spec 12375 3143 12376
spec 12371 51 12377
subst 12357 12363 12358 12368 12378
subst 12357 12358 12338 12362 12379
refl 12353
law 12381
subst 12356 12352 12338 12380 12382
+ 12335 1
+ 12071 12369
= 12384 12385
+ 12343 5
+ 12387 1
= 12388 12344
all 12389
spec 23 12054 1626
spec 12390 12055 12391
spec 12386 51 12392
subst 12337 12353 12339 12383 12393
subst 12337 12339 12057 12351 12394
s 12056
= 1 12336
+ 12056 0
s 12398
+ 12335 0
s 12400
= 12401 193
add0 12056
law 12403
refl 12399
law 12405
subst 12402 12398 12056 12404 12406
addS 12056 0
law 12408
subst 12337 12399 12396 12407 12409
refl 12333
law 12411
subst 12397 12333 12396 12410 12412
= 12050 193
= 12049 1
* 1 3143
+ 12416 5
+ 1 12417
* 17 12418
* 5 3376
+ 12420 17
+ 5 12421
* 112 12422
= 12423 1
* 17 12417
+ 70 12425
* 112 12421
+ 148 12427
= 12428 1
+ 1364 12425
+ 4063 12427
= 12431 12082
= 12427 1
* 17 12416
+ 12434 69
* 112 12420
+ 12436 421
= 12437 1
+ 12054 69
+ 12071 421
= 12440 12080
refl 12439
law 12442
subst 12441 69 3143 12321 12443
+ 1 421
= 12437 12445
= 12436 1
* 17 3143
* 1 12448
* 5 11420
= 12450 59
= 11420 1
* 3143 17
spec 12187 17 12188
* 69 17
= 11426 1043
refl 12455
law 12457
subst 12456 69 3143 12321 12458
= 1 11426
* 112 70
= 1220 12461
spec 10970 5 10971
spec 12462 17 12463
subst 12460 12455 12448 12464 12458
subst 12452 12455 12453 12459 12465
subst 12452 12453 12053 12454 12466
refl 12449
law 12468
subst 12451 12448 12053 12467 12469
* 1364 3143
spec 12165 3143 12166
* 70 3143
* 148 3376
= 12474 10728
refl 12473
law 12476
subst 12475 70 1364 12173 12477
= 1 12474
spec 4070 3143 12178
subst 12479 12473 12434 12480 12477
subst 12447 12473 12471 12478 12481
subst 12447 12471 12449 12472 12482
subst 12447 12449 12054 12470 12483
refl 12435
law 12485
subst 12446 12434 12054 12484 12486
subst 12438 12439 12069 12444 12487
+ 12420 1
* 112 12489
+ 12436 326
= 12490 12491
spec 10940 12416 10941
spec 12492 5 12493
subst 12433 12435 12069 12488 12494
refl 12430
law 12496
subst 12432 12425 12069 12495 12497
+ 1 12427
= 12428 12499
refl 12426
law 12501
subst 12500 70 1364 12173 12502
subst 12429 12430 12075 12498 12503
spec 10940 1 10941
spec 10135 12417 12505
subst 12424 12426 12075 12504 12506
subst 12424 12075 12056 12092 12507
= 12049 326
= 12048 1
+ 12417 1
+ 12421 5
= 12512 1
+ 12416 13
+ 12420 8
+ 5 12489
= 12515 12516
* 17 4051
+ 12518 8
+ 12518 1
+ 5 12520
= 12519 12521
all 12522
spec 34 12416 1626
spec 12523 1 12524
spec 12517 5 12525
+ 12416 8
+ 12420 18
= 12528 12489
refl 12527
law 12530
subst 12529 8 13 10325 12531
+ 12421 1
+ 12420 25
= 12533 12534
+ 12518 5
+ 12536 1
= 12537 12519
all 12538
spec 23 12416 1626
spec 12539 5 12540
spec 12535 1 12541
subst 12513 12527 12514 12532 12542
subst 12513 12514 12418 12526 12543
= 12048 13
= 12047 1
* 5 12063
* 17 12066
= 12548 1
+ 5 12416
spec 9458 12416 9459
* 5 1364
+ 10119 12552
* 17 4063
+ 10122 12554
= 12555 1
+ 5 12552
+ 17 12554
= 12558 25
= 12554 1
* 64 17
spec 11040 17 11041
* 59 17
* 69 112
= 12564 1043
refl 12563
law 12566
subst 12565 59 64 12146 12567
= 1 12564
spec 84 17 12151
subst 12569 12563 12552 12570 12567
subst 12560 12563 12561 12568 12571
subst 12560 12561 12416 12562 12572
refl 12557
law 12574
subst 12559 12552 12416 12573 12575
+ 1 12554
= 12555 12577
refl 12553
law 12579
subst 12578 10119 5 4694 12580
subst 12556 12557 12550 12576 12581
spec 10151 1364 10152
subst 12549 12553 12550 12582 12583
subst 12549 12550 12417 12551 12584
= 12047 70
refl 475
law 12587
subst 12586 474 12063 12291 12588
subst 12546 12547 12417 12585 12589
refl 476
law 12591
subst 12545 475 12417 12590 12592
subst 12510 12511 12418 12544 12593
refl 477
law 12595
subst 12509 476 12418 12594 12596
subst 12415 12419 12056 12508 12597
refl 478
law 12599
subst 12414 477 12056 12598 12600
subst 12051 12396 12333 12413 12601
subst 12051 12333 12057 12395 12602
subst 12051 12057 480 12332 12603
gen 12604
gen 12605
gen 12606
mp 484 12045 12607
intro 12608
* 6739 5
* 7363 1
s 12611
= 12610 12612
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
= 58 267
imp 12620 89
all 12621
spec 8157 193 1626
spec 308 1 1626
mp 308 12623 12624
= 113 127
imp 12626 89
all 12627
imp 12628 89
imp 707 186
imp 8008 12630
spec 11701 17 11702
spec 12631 112 12632
+ 193 5
= 12634 17
spec 493 5 1626
+ 6 17
= 12637 1
+ 51 13
+ 168 5
= 1 12640
= 12640 1
+ 4971 5
= 12643 1
+ 51 18
= 12645 304
refl 11555
law 12647
subst 12646 8 13 10325 12648
+ 4971 1
+ 51 25
= 12650 12651
spec 12101 5 12102
spec 12652 1 12653
subst 12644 11555 12639 12649 12654
= 12640 13
= 168 1
+ 5 51
spec 9458 51 9459
= 1 4999
= 4999 1
+ 5 0
s 12662
= 5007 193
add0 5
law 12665
refl 12663
law 12667
subst 12664 12662 5 12666 12668
addS 5 0
law 12670
subst 12661 12663 6 12669 12671
refl 12658
law 12673
subst 12660 12658 6 12672 12674
subst 12657 12658 10283 12659 12675
refl 7
law 12677
subst 12656 6 10283 12676 12678
subst 12642 12099 12639 12655 12679
subst 12641 7 12639 12680 12678
+ 304 5
spec 12101 1 12102
spec 12100 5 12683
= 12637 42
= 6 1
+ 1 51
spec 15 1 1626
spec 14 51 12688
= 1 12658
= 12658 1
+ 1 0
s 12692
= 12663 193
add0 1
law 12695
refl 12693
law 12697
subst 12694 12692 1 12696 12698
addS 1 0
law 12700
subst 12691 12693 193 12699 12701
refl 12687
law 12703
subst 12690 12687 193 12702 12704
subst 12686 12687 304 12689 12705
refl 12634
law 12707
subst 12685 193 304 12706 12708
subst 12638 12682 12639 12684 12709
subst 12638 12639 7 12681 12710
subst 12638 7 17 1626 12711
mp 12635 12636 12712
intro 12713
mp 495 12633 12714
mp 12629 12715 1626
mp 9480 12625 12716
* 8307 5
s 11968
= 12718 12719
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
* 6739 1
* 6738 6738
* 6738 12728
s 12729
= 12727 12730
imp 12731 89
all 12732
= 304 6738
imp 12734 89
all 12735
imp 12736 89
spec 419 452 1626
= 304 640
imp 12739 89
all 12740
imp 12741 89
imp 317 12742
imp 9642 12743
spec 324 168 1626
spec 12744 267 12745
mp 9638 12746 9673
mp 8204 12747 1626
mp 12737 12738 12748
* 635 762
s 12750
* 12751 5
s 11953
= 12752 12753
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
* 633 17
* 633 8306
* 12761 12762
+ 12763 5
* 8307 12764
= 12765 12719
imp 12766 89
all 12767
imp 12768 89
* 371 6738
* 4276 12770
+ 12771 1
spec 12758 12772 1626
* 6739 12772
* 7363 12771
s 12775
= 12774 12776
spec 12767 12771 1626
= 12765 1
* 6739 12771
+ 12780 12727
* 8307 12763
+ 12782 12718
= 12783 1
+ 12780 12730
* 8306 8306
* 8306 12786
s 12787
+ 12782 12788
= 12789 1
* 585 12771
s 12791
+ 12780 12792
* 7301 12763
s 12794
+ 12782 12795
= 12796 1
+ 6739 585
* 12798 12771
s 12799
+ 8307 7301
* 12801 12763
s 12802
* 1 12763
s 12804
= 12803 12805
= 1 7392
= 7392 1
+ 371 168
* 12809 584
s 12810
+ 633 371
* 12812 591
s 12813
= 12814 1
+ 6738 585
s 12816
= 1 12801
+ 8307 1
+ 8306 1
s 12820
= 12819 12821
spec 11 6738 1626
spec 12822 585 12823
refl 12798
law 12825
subst 12818 12798 12817 12824 12826
= 12814 193
* 12812 1
+ 643 376
= 12829 12830
+ 635 5
* 12832 1
+ 8908 59
= 12833 12834
all 12835
spec 80 371 1626
spec 12836 168 12837
spec 12831 584 12838
refl 12811
law 12840
subst 12828 12810 12816 12839 12841
subst 12815 12817 12798 12827 12842
s 4803
= 7392 12844
+ 371 17
s 12846
= 1 12812
addS 371 17
law 12849
refl 12809
law 12851
subst 12848 12809 12847 12850 12852
= 635 193
+ 633 112
= 1 12855
refl 12846
law 12857
subst 12856 12846 127 1626 12858
refl 633
law 12860
subst 12854 127 12846 12859 12861
subst 10294 12847 12809 12853 12862
refl 7363
law 12864
subst 12845 633 12809 12863 12865
subst 12808 12811 12798 12843 12866
subst 12807 7363 12798 12867 12865
refl 12800
law 12869
subst 12806 12798 7363 12868 12870
+ 12780 12791
s 12872
+ 12782 12794
s 12874
= 12875 193
= 1 12802
* 12801 1
* 8307 1
* 7301 1
+ 12879 12880
= 12878 12881
+ 12751 5
* 12883 1
* 12751 1
+ 12885 59
= 12884 12886
all 12887
spec 80 6739 1626
spec 12888 585 12889
spec 12882 12771 12890
refl 12799
law 12892
subst 12877 12799 12872 12891 12893
refl 12873
law 12895
subst 12876 12872 12799 12894 12896
addS 12780 12791
law 12898
subst 12797 12873 12800 12897 12899
subst 12797 12800 12776 12871 12900
+ 12782 193
= 12789 12902
= 1 12794
= 12794 1
* 168 4276
* 584 12770
* 12906 12907
* 591 12762
* 1 12909
= 12910 12787
* 371 12761
= 1 12912
= 12912 1
* 168 5
* 371 12915
* 371 17
* 633 12917
= 12918 643
refl 12916
law 12920
subst 12919 12915 584 1626 12921
+ 12420 4063
+ 3143 12923
+ 5 12924
= 1 12918
= 12918 1
+ 5 3143
* 4973 12928
* 5029 10732
= 12930 1
+ 12928 12923
+ 10732 1
+ 17 12118
= 12933 12934
spec 10026 3143 10027
spec 12935 12923 12936
* 51 12928
* 112 12928
+ 12938 12939
* 51 10732
* 127 10732
+ 12941 12942
= 12943 1
+ 12928 12939
+ 10732 12942
= 12946 12933
= 12942 1
+ 4063 12420
+ 1 4042
= 12086 12950
spec 15 4063 1626
spec 12951 12420 12952
* 112 3143
+ 148 12954
* 127 3376
+ 146 12956
= 12957 1
+ 4063 12954
+ 4042 12956
= 12960 12086
= 12956 1
* 5 421
* 17 4040
= 12964 70
refl 12963
law 12966
subst 12965 421 3376 11127 12967
* 4063 17
spec 4067 17 4073
* 148 17
* 146 112
= 12972 1043
refl 12971
law 12974
subst 12973 148 4063 4079 12975
= 1 12972
spec 4085 17 4092
subst 12977 12971 12954 12978 12975
subst 12962 12971 12969 12976 12979
subst 12962 12969 12963 12970 12980
subst 12962 12963 12420 12968 12981
refl 12959
law 12983
subst 12961 12954 12420 12982 12984
+ 1 12956
= 12957 12986
refl 12955
law 12988
subst 12987 148 4063 4079 12989
subst 12958 12959 12949 12985 12990
* 127 25
+ 146 1413
= 12992 12993
* 267 8
+ 4086 1268
= 12995 12996
all 12997
spec 74 112 1626
spec 12998 5 12999
spec 12994 3143 13000
subst 12948 12955 12949 12991 13001
subst 12948 12949 12923 12953 13002
refl 12945
law 13004
subst 12947 12939 12923 13003 13005
+ 1 12942
= 12943 13007
= 12941 1
* 51 3143
+ 233 13010
+ 2182 11499
= 13012 1
+ 5 13010
+ 17 11499
= 13015 25
spec 56 3143 1626
refl 13014
law 13018
subst 13016 13010 3143 13017 13019
+ 1 11499
= 13012 13021
refl 13011
law 13023
subst 13022 233 5 11513 13024
subst 13013 13014 12928 13020 13025
spec 11520 3143 11526
subst 13009 13011 12928 13026 13027
refl 12940
law 13029
subst 13008 12938 12928 13028 13030
subst 12944 12945 12932 13006 13031
spec 11620 12928 11621
subst 12931 12940 12932 13032 13033
subst 12931 12932 12925 12937 13034
* 4973 12915
* 5029 12917
= 13037 11618
= 12917 1
* 4971 5
* 4973 17
= 13041 1
+ 233 69
+ 2182 421
= 13044 1
+ 5 69
+ 17 421
= 13047 25
refl 13046
law 13049
subst 13048 69 3143 12321 13050
= 13044 12445
refl 13043
law 13053
subst 13052 233 5 11513 13054
subst 13045 13046 12928 13051 13055
= 11600 11603
spec 10287 17 10288
spec 13057 5 13058
subst 13042 13043 12928 13056 13059
= 12917 1364
refl 12915
law 13062
subst 13061 168 4971 5019 13063
subst 13039 13040 12928 13060 13064
refl 13036
law 13066
subst 13038 12915 12928 13065 13067
* 1 12917
= 12918 13069
subst 13070 371 4973 11101 12921
subst 12927 13036 12929 13068 13071
subst 12927 12929 12925 13035 13072
subst 12926 12916 12925 13073 12921
+ 5 4063
* 4971 13075
+ 17 4042
* 4973 13077
= 13078 1
+ 3143 12420
+ 13075 13080
+ 3376 12518
+ 13077 13082
= 13083 1
+ 4063 13080
+ 5 13085
+ 4042 13082
+ 17 13087
= 13088 25
= 13087 1
+ 3143 12949
+ 4042 12518
+ 3376 13092
= 13093 12118
refl 13091
law 13095
subst 13094 12949 12923 12953 13096
+ 4042 12118
+ 3376 12086
= 13098 13099
+ 869 8
+ 869 1
+ 5 13102
= 13101 13103
all 13104
spec 34 4063 1626
spec 13105 3143 13106
spec 13100 12420 13107
subst 13090 13091 12924 13097 13108
refl 13086
law 13110
subst 13089 13085 12924 13109 13111
+ 13077 1
+ 17 12086
= 13113 13114
spec 10026 4063 10027
spec 13115 13080 13116
subst 13084 13086 12925 13112 13117
* 51 13075
* 17 13075
+ 13119 13120
* 51 13077
* 112 13077
+ 13122 13123
= 13124 1
+ 13075 13120
+ 13077 13123
= 13127 13113
= 13123 1
+ 69 12554
* 112 4042
+ 421 13131
= 13132 1
+ 3143 12554
+ 3376 13131
= 13135 12118
= 13131 1
* 3143 112
spec 12187 112 12188
* 421 127
= 13140 2799
refl 12564
law 13142
subst 13141 69 3143 12321 13143
= 1 13140
spec 12462 112 12463
subst 13145 12564 12554 13146 13143
subst 13137 12564 13138 13144 13147
subst 13137 13138 12420 13139 13148
refl 13134
law 13150
subst 13136 12554 12420 13149 13151
+ 1 13131
= 13132 13153
refl 13130
law 13155
subst 13154 69 3143 12321 13156
subst 13133 13134 13080 13152 13157
* 112 25
+ 421 326
= 13159 13160
spec 10940 5 10941
spec 13161 4063 13162
subst 13129 13130 13080 13158 13163
refl 13126
law 13165
subst 13128 13120 13080 13164 13166
+ 1 13123
= 13124 13168
= 13122 1
+ 233 12223
* 51 4042
+ 2182 13172
= 13173 1
+ 5 12223
+ 17 13172
= 13176 25
spec 56 4063 1626
refl 13175
law 13179
subst 13177 12223 4063 13178 13180
+ 1 13172
= 13173 13182
refl 13171
law 13184
subst 13183 233 5 11513 13185
subst 13174 13175 13075 13181 13186
spec 11520 4063 11526
subst 13170 13171 13075 13187 13188
refl 13121
law 13190
subst 13169 13119 13075 13189 13191
subst 13125 13126 13081 13167 13192
spec 13057 13075 13058
subst 13079 13121 13081 13193 13194
subst 13079 13081 12925 13118 13195
* 4971 4276
* 4973 12761
= 13198 11600
= 12761 1
* 4973 5
* 5029 17
= 13202 1
+ 233 148
+ 2182 146
= 13205 1
+ 5 148
+ 17 146
= 13208 25
refl 13207
law 13210
subst 13209 148 4063 4079 13211
+ 1 146
= 13205 13213
refl 13204
law 13215
subst 13214 233 5 11513 13216
subst 13206 13207 13075 13212 13217
spec 11620 5 11621
subst 13203 13204 13075 13218 13219
= 12761 1364
refl 4276
law 13222
subst 13221 371 4973 11101 13223
subst 13200 13201 13075 13220 13224
refl 13197
law 13226
subst 13199 4276 13075 13225 13227
* 1 12761
= 12912 13229
refl 12906
law 13231
subst 13230 168 4971 5019 13232
subst 12914 13197 13076 13228 13233
subst 12914 13076 12925 13196 13234
subst 12914 12925 12916 13074 13235
subst 12914 12916 6738 12922 13236
subst 12913 12906 6738 13237 13232
* 8306 1
= 13239 12787
= 1 12909
= 12909 1
* 584 371
* 13243 6738
* 591 633
* 13245 8306
* 1 8306
= 13246 13247
= 1878 4803
spec 66 584 1626
spec 13249 371 13250
refl 13244
law 13252
subst 13248 13243 6738 13251 13253
= 1 13246
* 13245 1
* 591 643
= 13256 13257
* 762 5
* 13259 1
* 762 59
= 13260 13261
all 13262
spec 86 584 1626
spec 13263 371 13264
spec 13258 6738 13265
subst 13255 13244 12907 13266 13253
subst 13242 13244 12728 13254 13267
refl 12907
law 13269
subst 13241 12907 12728 13268 13270
refl 12729
law 13272
subst 13240 12728 12907 13271 13273
subst 12911 6738 12906 13238 13274
* 12761 1
* 7301 13276
* 12912 1878
= 13277 13278
* 7347 59
* 640 1990
= 13280 13281
all 13282
* 5664 59
* 1016 70
= 13284 13285
all 13286
all 13287
spec 427 168 1626
spec 13288 584 13289
spec 13283 4276 13290
spec 13279 12770 13291
subst 12905 12908 12729 13275 13292
refl 12791
law 13294
subst 12904 12791 12729 13293 13295
refl 12785
law 13297
subst 12903 12729 12791 13296 13298
subst 12790 12793 12776 12901 13299
+ 12782 1
= 12783 13301
refl 12781
law 13303
subst 13302 12727 12730 1626 13304
subst 12784 12785 12776 13300 13305
+ 12763 1
* 8307 13307
+ 12782 12879
= 13308 13309
* 12751 8
+ 12752 12885
= 13311 13312
all 13313
spec 74 6739 1626
spec 13314 12771 13315
spec 13310 1 13316
subst 12779 12781 12776 13306 13317
mp 12777 12778 13318
intro 13319
mp 12769 12773 13320
intro 13321
mp 12760 1626 13322
intro 13323
gen 13324
mp 12733 12749 13325
intro 13326
dne 13327
mp 12726 1626 13328
intro 13329
gen 13330
mp 12622 12717 13331
intro 13332
dne 13333
mp 12619 1626 13334
intro 13335
gen 13336
mp 450 1626 13337
intro 13338
dne 13339
intro 13340
intro 13341
intro 13342
intro 13343
gen 13344
gen 13345
gen 13346
gen 13347
mp 473 12609 13348
intro 13349
* 4040 69
= 13351 1
* 112 83
* 112 69
* 127 13354
= 13355 1
* 112 11039
* 146 148
= 1 13358
spec 4085 70 4092
refl 423
law 13361
subst 13359 423 13357 13360 13362
= 13355 1413
= 13354 1
* 17 148
= 1 13366
= 13366 1
= 13366 70
refl 11039
law 13370
subst 13369 70 1364 12173 13371
subst 13368 12552 12416 12573 13372
subst 13367 11039 12416 13373 13371
* 17 64
= 12954 1
* 1 69
= 12963 59
refl 13377
law 13379
subst 13378 69 3143 12321 13380
* 1364 5
spec 12165 5 12166
* 70 5
= 12971 1364
refl 13384
law 13386
subst 13385 70 1364 12173 13387
= 1 12971
spec 4070 5 12178
subst 13389 13384 13375 13390 13387
subst 13376 13384 13382 13388 13391
subst 13376 13382 13377 13383 13392
subst 13376 13377 12416 13381 13393
= 13354 326
refl 83
law 13396
subst 13395 59 64 12146 13397
subst 13365 13375 12416 13394 13398
subst 13365 12416 11039 13374 13399
refl 13353
law 13401
subst 13364 83 11039 13400 13402
subst 13356 13357 423 13363 13403
spec 11435 59 11436
subst 13352 13353 423 13404 13405
gen 13406
gen 13407
gen 13408
gen 13409
mp 428 13350 13410
intro 13411
spec 410 1 1626
mp 317 13413 1626
* 168 1
* 17 12052
s 13416
= 13415 13417
imp 13418 89
all 13419
imp 13420 89
s 59
* 6 13422
= 13423 414
spec 13419 13422 1626
s 64
* 193 13426
* 1 1
* 1 13428
s 13429
= 13427 13430
subst 1618 5 193 1626 2760
* 6 5
s 13433
* 6980 13434
= 13435 1
+ 13428 13429
+ 13428 13437
+ 13428 13438
+ 1 13439
+ 1 13440
+ 1 13441
+ 51 13442
+ 51 13443
* 193 193
* 193 13445
s 13446
* 6 6
* 6 13448
s 13449
= 1 13450
= 13450 1
+ 13443 51
+ 412 413
+ 412 13454
+ 412 13455
+ 5 13456
+ 5 13457
+ 5 13458
+ 51 13459
+ 13460 51
= 13461 1
+ 13442 51
+ 51 13463
+ 13459 51
+ 51 13465
= 13466 304
= 13465 1
+ 51 13441
+ 1 13469
spec 11556 13441 11558
+ 13441 51
+ 1 13472
+ 13458 51
+ 5 13474
= 13475 8
= 13474 1
+ 51 13440
+ 1 13478
spec 11556 13440 11558
+ 13440 51
+ 1 13481
+ 13457 51
+ 5 13483
= 13484 8
= 13483 1
+ 51 13439
+ 1 13487
spec 11556 13439 11558
+ 13439 51
+ 1 13490
+ 13456 51
+ 5 13492
= 13493 8
= 13492 1
+ 51 13438
+ 13428 13496
+ 412 304
+ 412 1
+ 51 13499
= 13498 13500
+ 12052 8
+ 12052 1
+ 5 13503
= 13502 13504
all 13505
spec 34 13428 1626
spec 13506 51 13507
spec 13501 13438 13508
+ 13438 51
+ 13428 13510
+ 13455 51
+ 412 13512
= 13513 13499
= 13512 1
+ 51 13437
+ 13428 13516
spec 13501 13437 13508
+ 13437 51
+ 13428 13519
+ 13454 51
+ 412 13521
= 13522 13499
= 13521 1
+ 51 13429
+ 13428 13525
spec 13501 13429 13508
+ 13429 51
+ 13428 13528
+ 413 51
+ 412 13530
= 13531 13499
+ 413 1
+ 1 413
= 13533 13534
spec 15 13429 1626
spec 13535 51 13536
refl 13529
law 13538
subst 13532 13528 13525 13537 13539
+ 13454 1
+ 412 13533
= 13541 13542
+ 12052 5
+ 13544 1
= 13545 13502
all 13546
spec 23 13428 1626
spec 13547 13429 13548
spec 13543 51 13549
subst 13524 13529 13526 13540 13550
subst 13524 13526 13516 13527 13551
refl 13520
law 13553
subst 13523 13519 13516 13552 13554
+ 13455 1
+ 412 13541
= 13556 13557
spec 13547 13437 13548
spec 13558 51 13559
subst 13515 13520 13517 13555 13560
subst 13515 13517 13496 13518 13561
refl 13511
law 13563
subst 13514 13510 13496 13562 13564
+ 13456 1
+ 412 13556
= 13566 13567
spec 13547 13438 13548
spec 13568 51 13569
subst 13495 13511 13497 13565 13570
subst 13495 13497 13487 13509 13571
refl 13491
law 13573
subst 13494 13490 13487 13572 13574
+ 13457 1
+ 5 13566
= 13576 13577
spec 22 13439 10068
spec 13578 51 13579
subst 13486 13491 13488 13575 13580
subst 13486 13488 13478 13489 13581
refl 13482
law 13583
subst 13485 13481 13478 13582 13584
+ 13458 1
+ 5 13576
= 13586 13587
spec 22 13440 10068
spec 13588 51 13589
subst 13477 13482 13479 13585 13590
subst 13477 13479 13469 13480 13591
refl 13473
law 13593
subst 13476 13472 13469 13592 13594
+ 13459 1
+ 5 13586
= 13596 13597
spec 22 13441 10068
spec 13598 51 13599
subst 13468 13473 13470 13595 13600
subst 13468 13470 13443 13471 13601
refl 13464
law 13603
subst 13467 13463 13443 13602 13604
+ 13460 1
+ 51 13596
= 13606 13607
spec 12101 13442 12102
spec 13608 51 13609
subst 13462 13464 13444 13605 13610
s 13443
= 1 13461
+ 13443 0
s 13614
+ 13460 0
s 13616
= 13617 193
add0 13443
law 13619
refl 13615
law 13621
subst 13618 13614 13443 13620 13622
addS 13443 0
law 13624
subst 13462 13615 13612 13623 13625
refl 13453
law 13627
subst 13613 13453 13612 13626 13628
= 13450 193
= 13449 1
+ 1 13428
+ 1 13632
+ 51 13633
* 304 13634
+ 5 412
+ 5 13636
+ 51 13637
* 10283 13638
= 13639 1
+ 1 13438
+ 13634 13641
+ 5 13455
+ 13638 13643
= 13644 1
+ 13633 13641
+ 51 13646
+ 13637 13643
+ 51 13648
= 13649 304
= 13648 1
+ 13632 13641
+ 1 13652
+ 13636 13643
+ 5 13654
= 13655 8
= 13654 1
+ 13428 13641
+ 1 13658
+ 412 13643
+ 5 13660
= 13661 8
+ 412 8
+ 5 13499
= 13663 13664
spec 13506 1 13507
spec 13665 13438 13666
refl 13659
law 13668
subst 13662 13658 13440 13667 13669
+ 13636 1
= 13671 13664
spec 22 13428 10068
spec 13672 13641 13673
subst 13657 13659 13441 13670 13674
refl 13653
law 13676
subst 13656 13652 13441 13675 13677
+ 13637 1
+ 5 13671
= 13679 13680
spec 22 13632 10068
spec 13681 13641 13682
subst 13651 13653 13442 13678 13683
refl 13647
law 13685
subst 13650 13646 13442 13684 13686
+ 13638 1
+ 51 13679
= 13688 13689
spec 12101 13633 12102
spec 13690 13641 13691
subst 13645 13647 13443 13687 13692
* 51 13634
* 1 13634
+ 13694 13695
* 51 13638
* 5 13638
+ 13697 13698
= 13699 1
+ 13634 13695
+ 13638 13698
= 13702 13688
= 13698 1
* 1 13633
+ 52 13705
* 5 13637
+ 10119 13707
= 13708 1
+ 1 13705
+ 5 13707
= 13711 8
= 13707 1
* 1 13632
+ 13428 13714
* 5 13636
+ 412 13716
= 13717 13499
* 5 8
+ 412 59
= 13719 13720
spec 73 1 10172
spec 13721 13428 13722
refl 13715
law 13724
subst 13718 13714 13437 13723 13725
spec 13721 13632 13722
subst 13713 13715 13438 13726 13727
refl 13710
law 13729
subst 13712 13705 13438 13728 13730
+ 1 13707
= 13708 13732
refl 13706
law 13734
subst 13733 52 1 10180 13735
subst 13709 13710 13641 13731 13736
spec 10187 13633 10188
subst 13704 13706 13641 13737 13738
refl 13701
law 13740
subst 13703 13695 13641 13739 13741
+ 1 13698
= 13699 13743
= 13697 1
* 51 13633
+ 12220 13746
* 51 13637
+ 12220 13748
= 13749 1
+ 51 13746
+ 51 13748
= 13752 304
= 13748 1
* 51 13632
+ 55 13755
* 51 13636
+ 233 13757
= 13758 1
+ 1 13755
+ 5 13757
= 13761 8
= 13757 1
* 51 13428
+ 55 13764
* 51 412
+ 233 13766
= 13767 1
+ 1 13764
+ 5 13766
= 13770 8
spec 56 13428 1626
refl 13769
law 13773
subst 13771 13764 13428 13772 13774
+ 1 13766
= 13767 13776
refl 13765
law 13778
subst 13777 55 1 10658 13779
subst 13768 13769 13632 13775 13780
spec 11524 1 11525
spec 11523 13428 13782
subst 13763 13765 13632 13781 13783
refl 13760
law 13785
subst 13762 13755 13632 13784 13786
+ 1 13757
= 13758 13788
refl 13756
law 13790
subst 13789 55 1 10658 13791
subst 13759 13760 13633 13787 13792
spec 11523 13632 13782
subst 13754 13756 13633 13793 13794
refl 13751
law 13796
subst 13753 13746 13633 13795 13797
+ 1 13748
= 13749 13799
refl 13747
law 13801
subst 13800 12220 51 12235 13802
subst 13750 13751 13634 13798 13803
spec 12242 13633 12243
subst 13745 13747 13634 13804 13805
refl 13696
law 13807
subst 13744 13694 13634 13806 13808
subst 13700 13701 13642 13742 13809
spec 10287 1 10288
spec 10286 13634 13811
subst 13640 13696 13642 13810 13812
subst 13640 13642 13443 13693 13813
* 304 13445
* 10283 13448
= 13816 10284
= 13448 1
* 304 304
* 10283 10283
= 13820 1
+ 304 13632
spec 12100 13632 12683
* 1 304
+ 12240 13824
* 51 10283
* 5 10283
+ 13826 13827
= 13828 1
+ 304 13824
+ 10283 13827
= 13831 12099
= 13827 1
+ 52 13428
+ 10119 412
+ 1 412
= 13835 13836
refl 13834
law 13838
subst 13837 52 1 10180 13839
spec 10187 1 10188
subst 13833 13834 13632 13840 13841
refl 13830
law 13843
subst 13832 13824 13632 13842 13844
+ 1 13827
= 13828 13846
= 13826 1
+ 12220 233
= 13849 1
+ 51 55
+ 51 233
= 13852 304
refl 13851
law 13854
subst 13853 55 1 10658 13855
+ 1 233
= 13849 13857
refl 12241
law 13859
subst 13858 12220 51 12235 13860
subst 13850 13851 304 13856 13861
spec 12242 1 12243
subst 13848 12241 304 13862 13863
refl 13825
law 13865
subst 13847 12240 304 13864 13866
subst 13829 13830 13822 13845 13867
spec 10286 304 13811
subst 13821 13825 13822 13868 13869
subst 13821 13822 13634 13823 13870
* 304 193
* 10283 6
= 13873 10284
refl 13872
law 13875
subst 13874 193 304 12706 13876
* 1 6
= 13448 13878
refl 13445
law 13880
subst 13879 193 304 12706 13881
subst 13818 13872 13819 13877 13882
subst 13818 13819 13634 13871 13883
refl 13815
law 13885
subst 13817 13445 13634 13884 13886
* 1 13448
= 13449 13888
refl 13446
law 13890
subst 13889 193 304 12706 13891
subst 13631 13815 13635 13887 13892
subst 13631 13635 13443 13814 13893
refl 13447
law 13895
subst 13630 13446 13443 13894 13896
subst 13452 13612 13453 13629 13897
subst 13452 13453 13444 13611 13898
subst 13451 13447 13444 13899 13896
+ 51 304
+ 51 13632
* 13901 13902
+ 51 10283
+ 51 13636
* 13904 13905
= 13906 1
+ 1 13641
+ 51 13908
+ 13902 13909
+ 5 13643
+ 51 13911
+ 13905 13912
= 13913 1
+ 13632 13909
+ 51 13915
+ 13636 13912
+ 51 13917
= 13918 304
= 13917 1
+ 13428 13909
+ 1 13921
+ 412 13912
+ 5 13923
= 13924 8
= 13923 1
+ 13428 13908
+ 51 13927
+ 412 13911
+ 51 13929
= 13930 304
= 13929 1
spec 13665 13641 13666
subst 13932 13659 13441 13670 13933
refl 13928
law 13935
subst 13931 13927 13441 13934 13936
spec 13501 13908 13508
subst 13926 13928 13469 13937 13938
refl 13922
law 13940
subst 13925 13921 13469 13939 13941
spec 13672 13909 13673
subst 13920 13922 13470 13942 13943
subst 13920 13470 13443 13471 13944
refl 13916
law 13946
subst 13919 13915 13443 13945 13947
+ 13905 1
+ 51 13671
= 13949 13950
spec 12101 13632 12102
spec 13951 13909 13952
subst 13914 13916 13444 13948 13953
* 51 13902
* 304 13902
+ 13955 13956
* 51 13905
* 10283 13905
+ 13958 13959
= 13960 1
+ 13902 13956
+ 13905 13959
= 13963 13949
= 13959 1
+ 1 13437
+ 13902 13966
+ 5 13454
+ 13905 13968
= 13969 1
+ 13632 13966
+ 51 13971
+ 13636 13968
+ 51 13973
= 13974 304
= 13973 1
+ 13428 13966
+ 1 13977
+ 412 13968
+ 5 13979
= 13980 8
spec 13665 13437 13666
refl 13978
law 13983
subst 13981 13977 13641 13982 13984
spec 13672 13966 13673
subst 13976 13978 13908 13985 13986
refl 13972
law 13988
subst 13975 13971 13908 13987 13989
spec 13951 13966 13952
subst 13970 13972 13909 13990 13991
* 1 13902
+ 13955 13993
* 5 13905
+ 13958 13995
= 13996 1
+ 13902 13993
+ 13905 13995
= 13999 13949
= 13995 1
+ 52 13714
+ 10119 13716
= 14003 1
+ 1 13714
+ 5 13716
= 14006 8
refl 14005
law 14008
subst 14007 13714 13437 13723 14009
+ 1 13716
= 14003 14011
refl 14002
law 14013
subst 14012 52 1 10180 14014
subst 14004 14005 13966 14010 14015
spec 10187 13632 10188
subst 14001 14002 13966 14016 14017
refl 13998
law 14019
subst 14000 13993 13966 14018 14020
+ 1 13995
= 13996 14022
= 13958 1
+ 12220 13755
+ 12220 13757
= 14026 1
+ 51 13755
+ 51 13757
= 14029 304
refl 14028
law 14031
subst 14030 13755 13632 13784 14032
= 14026 13788
refl 14025
law 14035
subst 14034 12220 51 12235 14036
subst 14027 14028 13902 14033 14037
spec 12242 13632 12243
subst 14024 14025 13902 14038 14039
refl 13994
law 14041
subst 14023 13955 13902 14040 14042
subst 13997 13998 13967 14021 14043
spec 10286 13902 13811
subst 13965 13994 13967 14044 14045
subst 13965 13967 13909 13992 14046
refl 13962
law 14048
subst 13964 13956 13909 14047 14049
+ 1 13959
= 13960 14051
refl 13957
law 14053
subst 14052 13955 13902 14040 14054
subst 13961 13962 13910 14050 14055
* 13904 1
+ 55 10284
= 14057 14058
spec 10287 304 10288
spec 14059 13902 14060
subst 13907 13957 13910 14056 14061
subst 13907 13910 13444 13954 14062
* 193 1
s 14064
* 13901 14065
* 13904 13434
= 14067 14057
= 13434 1
+ 13632 51
+ 13636 51
= 14071 1
+ 51 13428
+ 1 14073
spec 11556 13428 11558
+ 13428 51
+ 1 14076
+ 412 51
+ 5 14078
= 14079 8
= 13499 13836
spec 15 13428 1626
spec 14081 51 14082
refl 14077
law 14084
subst 14080 14076 14073 14083 14085
spec 13672 51 13673
subst 14072 14077 14074 14086 14087
subst 14072 14074 13902 14075 14088
s 13632
= 1 14071
+ 13632 0
s 14092
+ 13636 0
s 14094
= 14095 193
add0 13632
law 14097
refl 14093
law 14099
subst 14096 14092 13632 14098 14100
addS 13632 0
law 14102
subst 14072 14093 14090 14101 14103
refl 14070
law 14105
subst 14091 14070 14090 14104 14106
= 13434 193
= 13433 1
* 304 1
* 10283 5
= 14111 1
+ 55 13428
+ 233 412
= 14114 13836
refl 14113
law 14116
subst 14115 55 1 10658 14117
spec 10286 1 13811
subst 14112 14113 13632 14118 14119
= 13433 64
refl 14064
law 14122
subst 14121 193 304 12706 14123
subst 14109 14110 13632 14120 14124
refl 14065
law 14126
subst 14108 14064 13632 14125 14127
subst 14069 14090 14070 14107 14128
subst 14069 14070 13902 14089 14129
refl 14066
law 14131
subst 14068 14065 13902 14130 14132
* 1 13434
= 13435 14134
s 193
= 6980 1
+ 304 51
+ 10283 51
= 14139 1
+ 51 12687
+ 51 12658
= 14142 304
refl 14141
law 14144
subst 14143 12687 304 12689 14145
spec 12100 51 12683
subst 14140 14141 13901 14146 14147
s 304
= 1 14139
+ 304 0
s 14151
+ 10283 0
s 14153
= 14154 193
add0 304
law 14156
refl 14152
law 14158
subst 14155 14151 304 14157 14159
addS 304 0
law 14161
subst 14140 14152 14149 14160 14162
refl 14138
law 14164
subst 14150 14138 14149 14163 14165
= 6980 193
refl 14136
law 14168
subst 14167 193 304 12706 14169
subst 14137 14149 14138 14166 14170
subst 14137 14138 13901 14148 14171
* 14136 14065
refl 14173
law 14174
subst 14135 14136 13901 14172 14175
subst 13436 14066 13903 14133 14176
subst 13436 13903 13444 14063 14177
subst 13436 13444 13447 13900 14178
subst 13431 193 5 13432 14179
mp 13424 13425 14180
intro 14181
mp 13421 1626 14182
intro 14183
gen 14184
mp 196 13414 14185
intro 14186
dne 14187
intro 14188
gen 14189
mp 420 13412 14190
intro 14191
spec 198 1 1626
= 0 1
imp 14194 89
imp 317 14195
spec 189 0 1626
spec 14196 1 14197
mp 317 14198 1626
subst 4686 1 0 1626 4692
mp 14194 14199 14200
intro 14201
mp 192 14193 14202
intro 14203
gen 14204
mp 411 14192 14205
intro 14206
imp 398 89
all 14208
= 8700 17
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 688 14214
imp 14215 89
imp 14216 89
all 14217
imp 14218 89
* 193 5
spec 388 14220 1626
spec 14219 17 14221
imp 696 89
all 14223
imp 14224 89
spec 14223 1 1626
imp 8707 696
* 453 1
+ 14228 5
= 14229 584
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 6463 14234
imp 14235 89
imp 14236 6472
all 14237
= 391 591
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 257 14243
imp 14244 89
= 591 259
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 257 14250
imp 14251 89
imp 14245 14252
all 14253
all 14254
spec 402 112 1626
spec 14255 17 14256
spec 14238 5 14257
spec 14227 1 14258
mp 398 14259 1626
mp 266 14226 14260
intro 14261
mp 14225 1626 14262
intro 14263
gen 14264
mp 14209 14222 14265
intro 14266
dne 14267
gen 14268
gen 14269
gen 14270
mp 409 14207 14271
intro 14272
mp 397 1626 8846
intro 14274
dne 14275
mp 257 1626 14276
mp 395 1626 1626
intro 14278
intro 14279
mp 397 1626 14280
intro 14281
dne 14282
spec 536 1 1626
= 1 8859
subst 14285 391 127 1626 8870
subst 3402 391 259 8871 14286
mp 260 14284 14287
intro 14288
mp 538 1626 14289
intro 14290
gen 14291
mp 394 14283 14292
intro 14293
dne 14294
mp 263 14277 14295
intro 14296
intro 14297
gen 14298
gen 14299
gen 14300
gen 14301
mp 403 14273 14302
intro 14303
= 377 168
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 375 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
imp 387 14314
all 14315
= 7 168
imp 14317 89
all 14318
imp 14319 89
+ 13415 5
= 14321 0
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 14320 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
ind 387
+ 58 0
= 14333 0
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
imp 308 14338
imp 14339 89
spec 14329 0 1626
mp 308 1626 12624
* 193 0
+ 14343 0
= 14344 0
spec 14335 0 1626
* 6 0
+ 14347 0
= 14348 1
mul0 193
law 14350
add0 14343
law 14352
subst 14349 14343 0 14351 14353
mp 14345 14346 14354
intro 14355
mp 14337 14342 14356
intro 14357
mp 14340 14341 14358
intro 14359
mp 14331 14332 14360
+ 643 5
= 14362 371
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
imp 11724 14367
imp 14368 89
imp 14369 89
all 14370
imp 14371 89
mp 381 1626 1626
intro 14373
intro 14374
mp 383 1626 14375
intro 14376
dne 14377
+ 8908 5
= 14379 633
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 11811 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
= 6 371
imp 14390 89
= 6677 633
imp 14392 89
all 14393
imp 14394 89
+ 643 168
= 14396 371
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
imp 14395 14401
imp 14402 89
spec 14387 6 1626
imp 12657 89
= 6682 5
imp 14406 89
all 14407
imp 14408 89
imp 14405 14409
imp 5860 14410
spec 210 6 1626
spec 14411 371 14412
mp 8029 14413 1626
mp 14391 14414 1626
mp 14395 1626 14415
+ 376 6
= 14417 168
spec 14398 1 1626
+ 640 168
= 14420 1
s 377
s 8892
= 14423 193
refl 14422
law 14425
subst 14424 377 17 1626 14426
addS 376 5
law 14428
subst 14421 14422 168 14427 14429
mp 14418 14419 14430
intro 14431
mp 14400 14416 14432
intro 14433
mp 14403 14404 14434
intro 14435
mp 14389 1626 14436
intro 14437
+ 643 0
= 14439 371
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
imp 9642 14444
imp 14445 89
spec 14387 0 1626
spec 308 112 1626
mp 9642 1626 14448
* 371 193
+ 14450 0
= 14451 168
spec 14441 193 1626
+ 9335 0
= 14454 1
+ 376 371
= 9176 1
+ 64 1
+ 64 168
= 14458 14459
= 1 633
= 1 168
refl 6
law 14463
subst 14462 6 371 1626 14464
refl 371
law 14466
subst 14461 371 6 14465 14467
+ 58 6
refl 14469
law 14470
subst 14460 6 371 14468 14471
subst 14457 14417 168 14430 14472
mulS 371 1
law 14474
add0 14450
law 14476
subst 14455 14450 14456 14475 14477
subst 14455 14456 168 14473 14478
mp 14452 14453 14479
intro 14480
mp 14443 14449 14481
intro 14482
mp 14446 14447 14483
intro 14484
mp 14389 1626 14485
intro 14486
mp 14391 14438 14487
intro 14488
dne 14489
mp 14389 1626 14490
intro 14491
gen 14492
mp 380 14378 14493
intro 14494
dne 14495
intro 14496
mp 383 1626 9066
intro 14498
dne 14499
mp 375 14497 14500
mp 14372 1626 14501
intro 14502
gen 14503
mp 386 1626 14504
intro 14505
dne 14506
intro 14507
gen 14508
mp 14316 14361 14509
gen 14510
mp 389 14304 14511
intro 14512
= 8 371
imp 14514 89
all 14515
imp 14516 89
imp 14517 356
imp 317 14518
all 14519
imp 14520 360
imp 14521 89
imp 14522 89
imp 317 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 368 14528
all 14529
imp 216 89
all 14531
imp 14532 89
imp 14533 356
imp 317 14534
all 14535
imp 14536 200
imp 14537 89
imp 14538 89
imp 317 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
ind 368
= 59 168
imp 14546 89
all 14547
imp 14548 89
imp 14533 14549
imp 317 14550
all 14551
imp 102 89
imp 14552 14553
imp 14554 89
imp 14555 89
imp 308 14556
imp 14557 89
spec 14542 193 1626
= 304 0
imp 14560 89
all 14561
imp 14562 89
spec 181 0 1626
imp 108 317
imp 313 14565
all 14566
spec 125 51 1626
spec 14567 1 14568
spec 14566 0 14569
mp 317 14570 1626
mp 14533 14571 1626
mp 14563 14564 14572
intro 14573
dne 14574
intro 14575
intro 14576
gen 14577
mp 14552 1626 14578
mp 102 14579 8682
intro 14580
mp 14555 14342 14581
intro 14582
mp 14558 14559 14583
intro 14584
mp 14544 14545 14585
= 8 633
imp 14587 89
all 14588
imp 14589 89
imp 14590 356
imp 317 14591
all 14592
imp 707 89
imp 14593 14594
imp 14595 89
imp 14596 89
imp 317 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
* 5 168
= 304 14603
imp 14604 89
all 14605
imp 14606 89
* 17 371
= 59 14608
imp 14609 89
all 14610
imp 14611 89
imp 14517 14612
imp 317 14613
all 14614
= 113 14603
imp 14616 89
all 14617
imp 14618 89
imp 14619 89
imp 14615 14620
imp 14621 89
imp 14622 89
imp 14607 14623
imp 14624 89
spec 14600 13878 1626
= 304 168
imp 14627 89
all 14628
imp 14629 89
spec 324 1 1626
spec 323 6 14631
mp 317 14632 1626
spec 308 5 1626
mp 14630 14633 14634
mp 14607 1626 14635
imp 14462 89
= 70 148
imp 14638 89
all 14639
imp 14640 89
imp 1685 14641
spec 337 1 1626
spec 336 5 14643
spec 14642 168 14644
imp 436 488
imp 317 14646
spec 14647 1 1626
mp 317 14648 1626
spec 339 17 11934
spec 209 168 9432
mp 14517 14651 1626
mp 14637 14652 1626
mp 375 14650 14653
mp 352 14649 14654
mp 356 14645 14655
mp 14612 1626 14656
intro 14657
= 64 14603
spec 14610 5 1626
= 1364 14608
subst 4686 1 168 1626 4692
* 1 371
= 376 14663
spec 66 168 1626
spec 14664 5 14665
subst 14661 168 1 14662 14666
mp 14659 14660 14667
intro 14668
mp 14612 1626 14669
intro 14670
mp 14637 14658 14671
intro 14672
dne 14673
intro 14674
intro 14675
gen 14676
mp 14615 1626 14677
= 8 14603
imp 14679 89
all 14680
imp 14681 89
spec 7818 1 7819
spec 9587 13878 14683
mp 121 14684 1626
spec 347 1 1626
spec 346 6 14686
mp 14630 14687 14634
mp 14682 14685 14688
mp 14619 14678 14689
intro 14690
mp 14622 14636 14691
intro 14692
mp 14625 14626 14693
intro 14694
intro 14695
mp 121 1626 1626
intro 14697
intro 14698
mp 361 1626 14699
intro 14700
dne 14701
mp 121 14696 14702
intro 14703
mp 359 1626 1626
intro 14705
intro 14706
mp 361 1626 14707
intro 14708
dne 14709
mp 359 14704 14710
intro 14711
mp 362 1626 1626
intro 14713
intro 14714
mp 364 1626 14715
intro 14716
dne 14717
mp 362 14712 14718
intro 14719
mp 364 1626 7986
intro 14721
dne 14722
mp 317 14720 14723
intro 14724
mp 365 14725 1626
mp 14602 1626 14726
intro 14727
gen 14728
mp 367 1626 14729
intro 14730
dne 14731
intro 14732
gen 14733
mp 14530 14586 14734
gen 14735
mp 370 14513 14736
intro 14737
+ 10122 1
= 14739 69
imp 14740 89
all 14741
imp 14742 89
= 25 10122
imp 14744 89
all 14745
imp 14746 89
= 113 10927
imp 14748 89
all 14749
imp 14750 89
+ 10927 1
= 14752 5
imp 14753 89
all 14754
imp 14755 89
imp 14756 121
imp 14751 14757
spec 9588 10119 9589
spec 14758 59 14759
= 5 10119
spec 9439 10119 9440
= 1 10122
refl 10119
law 14764
subst 14763 10119 5 4694 14765
mp 14761 14762 14766
mp 14747 14760 14767
= 14752 148
imp 14769 89
all 14770
imp 14771 89
imp 317 14772
imp 11746 14773
= 147 3391
imp 14775 89
all 14776
imp 14777 89
imp 108 14778
imp 9634 14779
all 14780
+ 4098 1
= 14782 148
imp 14783 89
all 14784
imp 14785 89
imp 108 14786
imp 2273 14787
all 14788
all 14789
spec 157 5 1626
spec 14790 5 14791
spec 14781 51 14792
spec 14774 1 14793
mp 8021 14794 8023
mp 317 14795 1626
mp 14743 14768 14796
intro 14797
gen 14798
gen 14799
mp 348 14738 14800
intro 14801
+ 4999 1
= 14803 12658
imp 14804 89
all 14805
imp 14806 89
= 5054 18
imp 14808 89
all 14809
imp 14810 89
imp 14811 1314
all 14812
spec 166 5 1626
spec 14813 1 14814
spec 164 51 14815
= 169 12658
imp 14817 89
all 14818
imp 14819 89
= 14803 168
imp 14821 89
all 14822
imp 14823 89
+ 5004 1
= 14825 371
imp 14826 89
all 14827
imp 14828 89
= 14825 5
imp 14830 89
all 14831
imp 14832 89
imp 5860 14833
imp 14829 14834
+ 5041 1
= 14836 17
imp 14837 89
all 14838
imp 14839 89
= 14836 5
imp 14841 89
all 14842
imp 14843 89
imp 108 14844
imp 14840 14845
all 14846
spec 125 12658 1626
spec 14847 6 14848
spec 14835 12687 14849
= 12658 6
imp 12661 14833
spec 110 12658 1626
spec 14852 6 14853
subst 14462 6 10283 12676 14464
subst 12661 10283 6 14855 12659
mp 14851 14854 14856
mp 14824 14850 14857
= 7 12658
imp 14859 89
all 14860
imp 14861 89
= 737 168
imp 14863 89
all 14864
imp 14865 89
imp 186 5860
imp 14866 14867
spec 5873 193 5874
spec 14868 12687 14869
mp 173 14870 1626
= 193 12687
imp 12686 186
spec 110 193 1626
spec 14873 12687 14874
subst 12690 12687 304 12689 12704
subst 12686 304 12687 14876 12706
mp 14872 14875 14877
mp 14862 14871 14878
mp 14820 14858 14879
mp 14807 14816 14880
intro 14881
gen 14882
gen 14883
mp 341 14802 14884
intro 14885
= 1413 421
imp 14887 89
all 14888
imp 14889 89
* 112 64
= 14891 69
spec 14888 64 1626
* 127 3143
= 14894 1
* 326 5
* 3391 17
= 14897 1364
refl 14896
law 14899
subst 14898 326 17 1626 14900
= 1 14897
spec 4921 5 4922
subst 14902 14896 14891 14903 14900
subst 14895 14896 69 14901 14904
mp 14892 14893 14905
intro 14906
mp 14890 1626 14907
intro 14908
gen 14909
mp 329 1626 14910
intro 14911
dne 14912
intro 14913
gen 14914
gen 14915
gen 14916
mp 338 14886 14917
intro 14918
+ 12220 1
= 14920 69
imp 14921 89
all 14922
imp 14923 89
= 304 12220
imp 14925 89
all 14926
imp 14927 89
= 14920 5
imp 14929 89
all 14930
imp 14931 89
imp 14932 317
imp 14928 14933
spec 14567 12220 14568
spec 14934 59 14935
= 51 12220
= 51 1
imp 14938 317
spec 110 51 1626
spec 14939 12220 14940
= 1 12220
refl 12220
law 14943
subst 14942 12220 51 12235 14944
mp 14937 14941 14945
mp 14928 14936 14946
= 14920 148
imp 14948 89
all 14949
imp 14950 89
imp 317 14951
imp 565 14952
= 9653 3391
imp 14954 89
all 14955
imp 14956 89
imp 108 14957
imp 432 14958
all 14959
spec 9668 5 9669
spec 14960 51 14961
spec 14953 1 14962
mp 313 14963 1626
mp 317 14964 1626
mp 14924 14947 14965
intro 14966
intro 14967
gen 14968
gen 14969
mp 325 14919 14970
intro 14971
imp 97 308
spec 175 0 1626
spec 14973 1 14974
mp 97 14975 11706
gen 14976
mp 309 14972 14977
intro 14978
= 51 240
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
imp 238 14984
imp 14985 89
= 51 259
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 257 14991
imp 14992 89
s 4058
+ 14994 1
= 14995 273
imp 14996 89
all 14997
imp 14998 89
+ 278 4058
= 51 15000
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14999 15005
imp 15006 89
imp 14993 15007
imp 251 15008
all 15009
all 15010
imp 14986 89
imp 15011 15012
imp 15013 89
imp 15014 89
imp 14986 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
spec 300 51 1626
s 12220
= 232 15022
imp 15023 89
all 15024
imp 15025 89
* 1 15022
+ 15027 51
= 51 15028
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
imp 15026 15033
imp 15034 89
* 168 51
s 15036
= 7 15037
imp 15038 89
all 15039
imp 15040 89
* 1 15037
+ 15042 5
= 51 15043
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 15041 15048
imp 15049 89
s 4063
+ 15051 1
* 271 51
s 15053
= 15052 15054
imp 15055 89
all 15056
imp 15057 89
* 1 15054
+ 15059 4063
= 51 15060
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 15058 15065
imp 15066 89
imp 15050 15067
imp 251 15068
all 15069
all 15070
imp 15035 89
imp 15071 15072
imp 15073 89
imp 15074 89
imp 15035 15075
imp 15076 89
spec 15018 51 1626
+ 231 0
= 15079 15022
spec 15024 0 1626
= 15079 1
+ 51 51
= 1 15022
= 15022 1
= 1 15083
= 15083 1
+ 51 0
s 15088
= 15089 193
add0 51
law 15091
refl 15089
law 15093
subst 15090 15088 51 15092 15094
addS 51 0
law 15096
subst 15087 15089 231 15095 15097
refl 15083
law 15099
subst 15086 15083 231 15098 15100
= 15022 193
refl 15022
law 15103
subst 15102 12220 51 12235 15104
subst 15085 231 15083 15101 15105
subst 15084 15022 15083 15106 15104
+ 15083 0
add0 15083
law 15109
= 15079 12692
refl 15079
law 15112
subst 15111 231 15083 15101 15113
subst 15082 15108 15083 15110 15114
subst 15082 15083 15022 15107 15115
mp 15080 15081 15116
intro 15117
mp 15026 1626 15118
* 0 15022
+ 15120 51
= 51 15121
spec 15030 0 1626
= 1 15121
= 15121 1
+ 0 51
spec 3 51 1626
= 15121 12687
= 15120 1
* 0 15083
spec 49 15083 1626
= 15120 48
refl 15120
law 15133
subst 15132 15022 15083 15106 15134
subst 15129 15130 0 15131 15135
refl 15121
law 15137
subst 15128 15120 0 15136 15138
subst 15125 15126 51 15127 15139
subst 15124 15121 51 15140 15138
mp 15122 15123 15141
intro 15142
mp 15032 15119 15143
intro 15144
mp 15035 1626 15145
mp 15071 1626 8085
mp 15035 15147 15145
intro 15148
mp 15074 15146 15149
intro 15150
mp 15077 15078 15151
intro 15152
mp 15020 15021 15153
intro 15154
gen 15155
mp 303 14979 15156
intro 15157
imp 117 89
= 221 220
= 220 4025
= 17 112
imp 15161 15162
imp 12629 15163
= 4025 221
imp 15165 1595
imp 1314 15166
all 15167
spec 226 5 1626
spec 15168 17 15169
spec 15164 1 15170
imp 14594 436
spec 206 17 1626
spec 15172 5 15173
mp 15159 15174 1626
mp 447 15171 15175
* 112 6
= 1 15177
refl 220
law 15179
subst 15178 220 221 1626 15180
mp 15160 15176 15181
subst 1618 5 17 15182 2760
mp 37 1626 15183
intro 15184
= 4025 220
imp 15186 5539
imp 132 15187
* 127 193
= 15189 221
imp 15190 1934
imp 2634 15191
all 15192
spec 226 17 1626
spec 15193 5 15194
spec 15188 1 15195
mp 117 15196 1626
mp 222 15197 1626
mp 37 1626 15198
intro 15199
mp 15159 15185 15200
intro 15201
dne 15202
intro 15203
gen 15204
gen 15205
gen 15206
mp 230 15158 15207
intro 15208
= 13878 0
= 127 128
= 1 10297
refl 4727
law 15213
subst 15212 4727 112 11091 15214
subst 15211 0 1 14200 15215
subst 2231 113 17 1626 15216
intro 15217
= 14458 0
= 10764 0
imp 15220 191
spec 218 64 1626
spec 15221 1 15222
+ 3143 5
= 15224 1
= 1 14603
mulS 1 5
law 15227
refl 13878
law 15229
subst 15226 13878 14458 15228 15230
subst 15225 13878 0 1626 15231
mp 15219 15223 15232
mp 191 15218 15233
intro 15234
+ 15177 13878
+ 15177 0
= 15236 15237
+ 1 14603
= 15239 12692
= 14603 0
imp 15240 15241
+ 1 14608
= 15243 13
= 14608 5
imp 15244 15245
all 15246
spec 46 13878 1626
spec 15247 0 15248
spec 15242 15177 15249
* 127 168
+ 15251 14603
= 15252 1
* 113 6
* 5053 168
= 15255 1
* 17 6
* 112 168
= 15258 1
+ 15251 0
= 1 15260
add0 15177
law 15262
refl 15237
law 15264
subst 15261 15237 15177 15263 15265
= 1 15251
refl 15177
law 15268
subst 15267 15177 15257 1626 15269
subst 15259 15177 15237 15266 15270
* 1 168
= 15255 15272
refl 15254
law 15274
subst 15273 113 17 1626 15275
subst 15256 15257 15237 15271 15276
+ 4063 112
+ 64 15278
+ 1 15279
= 1 15255
* 5000 10283
+ 5 127
* 15283 4971
= 15284 1
+ 1 64
+ 15286 15278
+ 12928 1
+ 5 10764
= 15288 15289
spec 22 64 10068
spec 15290 15278 15291
* 1 10283
* 112 10283
+ 15293 15294
* 5 4971
* 127 4971
+ 15296 15297
= 15298 1
+ 15286 15294
+ 12928 15297
= 15301 15288
= 15297 1
+ 112 4063
spec 10513 4063 10514
+ 10927 148
* 127 51
+ 15307 146
= 15308 1
+ 112 148
+ 127 146
= 15311 128
refl 15310
law 15313
subst 15312 148 4063 4079 15314
= 15308 13213
spec 53 112 1626
refl 15306
law 15318
subst 15316 10927 112 15317 15319
subst 15309 15310 15304 15315 15320
* 127 304
+ 15307 1413
= 15322 15323
spec 12998 51 12999
spec 15324 5 15325
subst 15303 15306 15304 15321 15326
subst 15303 15304 15278 15305 15327
refl 15300
law 15329
subst 15302 15294 15278 15328 15330
+ 1 15297
= 15298 15332
= 15296 1
+ 52 64
+ 10119 3143
+ 1 3143
= 15336 15337
refl 15335
law 15339
subst 15338 52 1 10180 15340
spec 10187 5 10188
subst 15334 15335 15286 15341 15342
refl 15295
law 15344
subst 15333 15293 15286 15343 15345
subst 15299 15300 15287 15331 15346
* 15283 1
+ 59 1413
= 15348 15349
spec 79 112 10198
spec 15350 10283 15351
subst 15285 15295 15287 15347 15352
subst 15285 15287 15280 15292 15353
* 5000 6
* 15283 168
= 15356 15348
refl 15355
law 15358
subst 15357 6 10283 12676 15359
spec 10513 1 10514
subst 15273 113 5000 15361 15275
subst 15256 15355 15282 15360 15362
subst 15256 15282 15280 15354 15363
subst 15281 15254 15280 15364 15275
+ 15278 15286
+ 4042 127
+ 15367 12928
= 15368 1
+ 64 112
+ 1 15370
+ 4063 15371
+ 3143 127
+ 5 15373
+ 4042 15374
= 15375 1
+ 4063 15370
+ 1 15377
+ 4042 15373
+ 5 15379
= 15380 8
+ 4042 10764
+ 3143 12086
= 15382 15383
spec 13105 64 13106
spec 15384 112 15385
refl 15378
law 15387
subst 15381 15377 15279 15386 15388
spec 13105 1 13106
spec 12088 15370 15390
subst 15376 15378 15280 15389 15391
+ 112 15286
+ 4063 15393
+ 127 12928
+ 4042 15395
= 15396 12086
= 15395 1
+ 112 64
+ 1 15399
+ 127 3143
+ 5 15401
= 15402 8
spec 10513 64 10514
refl 15400
law 15405
subst 15403 15399 15370 15404 15406
spec 5036 64 10533
subst 15398 15400 15371 15407 15408
refl 15394
law 15410
subst 15397 15393 15371 15409 15411
+ 15367 1
+ 4042 128
= 15413 15414
+ 869 5
+ 15416 1
= 15417 13101
all 15418
spec 23 4063 1626
spec 15419 112 15420
spec 15415 15286 15421
subst 15369 15394 15372 15412 15422
subst 15369 15372 15280 15392 15423
+ 15278 13878
+ 15367 14603
= 15426 15413
= 14603 1
= 14603 59
subst 15429 6 10283 12676 15230
subst 15428 15293 15286 15343 15430
refl 15425
law 15432
subst 15427 13878 15286 15431 15433
= 15252 15239
= 15251 1
= 15251 1413
subst 15437 6 10283 12676 15269
subst 15436 15294 15278 15328 15438
refl 15236
law 15440
subst 15435 15177 15278 15439 15441
subst 15253 15425 15366 15434 15442
subst 15253 15366 15280 15424 15443
subst 15253 15280 15254 15365 15444
subst 15253 15254 15237 15277 15445
mp 15238 15250 15446
mp 15210 15235 15447
mp 5539 1626 15448
intro 15449
gen 15450
mp 116 1626 15451
intro 15452
dne 15453
intro 15454
intro 15455
gen 15456
gen 15457
gen 15458
mp 227 15209 15459
intro 15460
+ 5 193
= 15462 0
= 193 0
imp 15463 15464
imp 217 15465
all 15466
= 12692 0
imp 15468 1453
ind 217
mp 15469 15470 2165
= 9 0
nz 8
law 15473
s 18
= 15475 1
+ 17 6
= 1 15477
addS 5 1
law 15479
refl 15462
law 15481
subst 15478 15462 9 15480 15482
subst 15476 15462 0 1626 15483
mp 15472 15474 15484
intro 15485
dne 15486
intro 15487
intro 15488
gen 15489
mp 15467 15471 15490
gen 15491
mp 219 15461 15492
intro 15493
spec 5873 1 5874
spec 11700 5 15495
spec 6961 1 6962
mp 108 15497 1626
mp 187 15498 1626
mp 186 15496 15499
mp 204 15500 1626
mp 8066 8067 15501
intro 15502
dne 15503
intro 15504
intro 15505
gen 15506
gen 15507
mp 215 15494 15508
intro 15509
mp 192 14193 1626
= 634 112
imp 15512 89
all 15513
imp 15514 89
spec 15513 1 1626
+ 633 5
= 15517 1
= 1 133
refl 135
law 15520
subst 15519 135 17 1626 15521
subst 5542 17 135 15522 5550
= 15517 128
+ 51 5000
+ 112 193
+ 127 6
= 1 15527
= 15527 1
+ 127 10283
= 15530 1
+ 51 5053
= 15532 304
refl 5032
law 15534
subst 15533 113 5000 15361 15535
+ 127 304
+ 51 128
= 15537 15538
spec 10525 51 10526
spec 15539 1 15540
subst 15531 5032 15525 15536 15541
= 15527 128
refl 15526
law 15544
subst 15543 193 304 12706 15545
subst 15529 5031 15525 15542 15546
subst 15528 15526 15525 15547 15545
+ 4973 1
+ 5029 5
= 15550 1
+ 5029 1
= 15552 15538
spec 12101 112 12102
spec 15553 1 15554
subst 15551 5032 15525 15536 15555
= 15517 13
refl 737
law 15558
subst 15557 371 4973 11101 15559
subst 15518 15549 15525 15556 15560
subst 15518 15525 15526 15548 15561
subst 15524 193 5 13432 15562
subst 15518 135 17 15523 15563
mp 11695 15516 15564
intro 15565
mp 15515 1626 15566
intro 15567
gen 15568
mp 196 15511 15569
intro 15570
dne 15571
mp 11698 1626 15572
intro 15573
= 112 113
subst 15575 0 1 14200 4733
subst 6156 25 5 1626 15576
mp 37 1626 15577
intro 15578
dne 15579
mp 11698 1626 15580
intro 15581
mp 192 15574 15582
intro 15583
dne 15584
mp 11698 1626 15585
intro 15586
gen 15587
mp 107 1626 15588
intro 15589
dne 15590
intro 15591
intro 15592
gen 15593
gen 15594
mp 211 15510 15595
intro 15596
imp 186 89
= 8 168
imp 15599 89
all 15600
imp 15601 89
imp 15598 15602
all 15603
imp 206 15604
all 15605
imp 97 89
imp 15607 14533
all 15608
ind 206
mp 97 1626 11706
intro 15611
dne 15612
intro 15613
gen 15614
mp 15609 15610 15615
= 25 371
imp 15617 89
all 15618
imp 15619 89
spec 175 1 1626
spec 174 17 15621
spec 15172 1 1626
= 634 6
imp 15624 89
all 15625
imp 15626 89
imp 707 15627
spec 175 17 1626
spec 15628 1 15629
mp 121 15630 1626
subst 5870 193 5 13432 15631
mp 11698 1626 15632
intro 15633
mp 360 15623 15634
mp 352 15622 15635
subst 14590 193 5 13432 15636
mp 15620 1626 15637
intro 15638
gen 15639
mp 196 15511 15640
intro 15641
dne 15642
mp 15602 1626 15643
intro 15644
spec 97 6 1626
subst 14517 0 1 14200 15646
mp 15602 1626 15647
intro 15648
mp 192 15645 15649
intro 15650
dne 15651
intro 15652
gen 15653
intro 15654
gen 15655
mp 15606 15616 15656
mp 207 15597 15657
intro 15658
imp 15464 89
= 6 193
imp 15661 89
all 15662
imp 15663 89
imp 15660 15664
imp 198 15665
all 15666
= 0 193
imp 15668 89
all 15669
imp 15670 89
imp 1466 15671
ind 198
dne 2927
intro 15674
mp 15672 15673 15675
= 193 193
spec 15662 1 1626
refl 193
law 15679
mp 15677 15678 15680
intro 15681
intro 15682
intro 15683
gen 15684
mp 15667 15676 15685
mp 199 15659 15686
intro 15687
mp 186 15496 1626
spec 110 1 1626
spec 109 5 15690
subst 1618 5 1 1626 2760
mp 4686 15691 15692
mp 204 15689 15693
mp 8066 8067 15694
intro 15695
intro 15696
gen 15697
gen 15698
mp 190 15688 15699
intro 15700
nz 1
law 15702
= 15462 12662
+ 1 6
= 15705 12692
= 6 0
imp 15706 15707
+ 1 168
= 15709 13
= 168 5
imp 15710 15711
all 15712
spec 46 193 1626
spec 15713 0 15714
spec 15708 5 15715
= 15477 1
= 1 4726
refl 12662
law 15719
subst 15718 12662 5 12666 15720
subst 12642 5 12662 15721 1626
+ 17 10283
= 15723 1
+ 17 304
= 15725 12651
spec 10367 51 10368
spec 15726 1 15727
subst 15724 11555 12639 12649 15728
= 15477 25
subst 15730 193 304 12706 15482
subst 15717 11554 12639 15729 15731
subst 15717 12639 7 12681 15732
subst 15717 7 12662 15722 15733
mp 15704 15716 15734
mp 15464 15703 15735
mp 89 1626 15736
intro 15737
gen 15738
mp 179 1626 15739
intro 15740
dne 15741
intro 15742
gen 15743
mp 182 15701 15744
intro 15745
spec 14864 1 1626
+ 371 5
= 15748 193
= 1 135
refl 25
law 15751
subst 15750 25 5 1626 15752
subst 1618 5 25 15753 2760
= 15748 1
+ 51 42
s 25
s 135
= 1 15758
= 15758 1
+ 42 51
+ 5 112
+ 15762 51
= 15763 1
+ 1 4971
spec 11556 17 11558
+ 1 4999
+ 5 5004
= 15768 8
refl 15767
law 15770
subst 15769 4999 4971 5003 15771
+ 15762 1
= 15773 10365
spec 22 17 10068
spec 15774 51 15775
subst 15764 15767 15765 15772 15776
subst 15764 15765 15756 15766 15777
s 42
= 1 15763
+ 42 0
s 15781
+ 15762 0
s 15783
= 15784 193
add0 42
law 15786
refl 15782
law 15788
subst 15785 15781 42 15787 15789
addS 42 0
law 15791
subst 15764 15782 15779 15790 15792
refl 15761
law 15794
subst 15780 15761 15779 15793 15795
= 15758 193
spec 5001 1 5002
refl 15757
law 15799
subst 15797 25 42 15798 15800
subst 15760 15779 15761 15796 15801
subst 15760 15761 15756 15778 15802
subst 15759 15757 15756 15803 15800
+ 4973 5
= 15805 1
+ 51 135
= 15807 304
refl 12651
law 15809
subst 15808 25 42 15798 15810
= 15549 5032
spec 12101 17 12102
spec 15812 1 15813
subst 15806 12651 15756 15811 15814
= 15748 13
refl 169
law 15817
subst 15816 168 4971 5019 15818
subst 15755 12650 15756 15815 15819
subst 15755 15756 15757 15804 15820
subst 15749 25 5 15754 15821
mp 170 15747 15822
intro 15823
mp 14866 1626 15824
intro 15825
gen 15826
mp 107 1626 15827
intro 15828
dne 15829
intro 15830
gen 15831
gen 15832
mp 176 15746 15833
intro 15834
spec 130 1 1626
+ 113 5
= 15837 18
= 5054 113
= 5053 112
imp 15839 15840
= 7517 8
= 7516 5
imp 15842 15843
all 15844
spec 40 113 1626
spec 15845 17 15846
spec 15841 5 15847
+ 5053 17
= 15849 1
+ 1 15762
+ 133 5
= 1 15852
= 15852 1
+ 4966 5
= 15855 1
+ 5 5000
spec 32 112 10383
+ 17 5053
= 15859 25
refl 10365
law 15861
subst 15860 113 5000 15361 15862
+ 4966 1
+ 17 128
= 15864 15865
spec 10026 112 10027
spec 15866 1 15867
subst 15856 10365 15857 15863 15868
subst 15856 15857 15851 15858 15869
= 15852 13
spec 10513 5 10514
refl 159
law 15873
subst 15871 135 15762 15872 15874
subst 15854 15773 15851 15870 15875
subst 15853 159 15851 15876 15874
+ 5000 5
+ 15283 17
= 15879 1
+ 1 135
+ 5 133
= 15882 8
refl 15881
law 15884
subst 15883 135 15762 15872 15885
+ 15283 1
= 15887 5035
spec 22 112 10068
spec 15888 5 15889
subst 15880 15881 15851 15886 15890
= 15849 42
refl 15837
law 15893
subst 15892 113 5000 15361 15894
subst 15850 15878 15851 15891 15895
subst 15850 15851 159 15877 15896
subst 15850 159 18 1626 15897
mp 15838 15848 15898
mp 114 15836 15899
intro 15900
mp 132 1626 15901
intro 15902
gen 15903
mp 162 1626 15904
intro 15905
dne 15906
intro 15907
gen 15908
gen 15909
gen 15910
mp 167 15835 15911
intro 15912
+ 1123 1
= 15914 146
imp 15915 89
all 15916
imp 15917 89
+ 4825 1
= 15919 1123
imp 15920 89
all 15921
imp 15922 89
+ 4063 1413
+ 1123 15924
= 15925 146
spec 15921 15924 1626
+ 4042 64
+ 4825 15928
= 15929 1043
= 1 9914
refl 547
law 15932
subst 15931 547 127 1626 15933
subst 8861 127 547 15934 8863
* 9914 5
+ 4042 15936
+ 4825 15937
* 9914 1
= 15938 15939
= 1 5053
refl 113
law 15942
subst 15941 113 17 1626 15943
subst 5542 17 113 15944 5550
= 15938 1
+ 4063 869
+ 4046 15947
+ 64 15948
* 547 113
* 9914 5053
= 1 15951
= 15951 1
+ 5 267
* 15954 5000
+ 17 584
* 15956 15283
= 15957 1
+ 64 4063
+ 4046 869
+ 15959 15960
+ 3143 4042
+ 922 6406
+ 15962 15963
= 15964 1
+ 4063 15960
+ 64 15966
+ 4042 15963
+ 3143 15968
= 15969 10764
+ 4042 9996
+ 922 12086
= 15971 15972
spec 13105 4046 13106
spec 15973 869 15974
refl 15967
law 15976
subst 15970 15966 15948 15975 15977
+ 15962 1
= 15979 15383
spec 10874 4063 10875
spec 15980 15960 15981
subst 15965 15967 15949 15978 15982
* 5 5000
* 267 5000
+ 15984 15985
* 17 15283
* 584 15283
+ 15987 15988
= 15989 1
+ 15959 15985
+ 15962 15988
= 15992 15979
= 15988 1
+ 1268 1123
+ 6282 4825
= 15996 1
+ 4046 1123
+ 922 4825
= 15999 9996
spec 10594 112 10595
refl 15998
law 16002
subst 16000 1123 869 16001 16003
+ 1 4825
= 15996 16005
refl 15995
law 16007
subst 16006 1268 4046 10596 16008
subst 15997 15998 15960 16004 16009
* 584 8
+ 6282 1539
= 16011 16012
* 591 8
* 591 5
+ 16015 1878
= 16014 16016
all 16017
spec 74 267 1626
spec 16018 1 16019
spec 16013 112 16020
subst 15994 15995 15960 16010 16021
refl 15991
law 16023
subst 15993 15985 15960 16022 16024
+ 1 15988
= 15989 16026
= 15987 1
+ 59 4063
+ 69 4042
= 16030 12950
refl 16029
law 16032
subst 16031 59 64 12146 16033
spec 10136 1 10137
spec 72 112 16035
subst 16028 16029 15959 16034 16036
refl 15986
law 16038
subst 16027 15984 15959 16037 16039
subst 15990 15991 15961 16025 16040
* 15956 1
+ 70 1539
= 16042 16043
* 135 1
+ 326 59
= 16045 16046
all 16047
spec 80 5 1626
spec 16048 267 16049
spec 16044 5000 16050
subst 15958 15986 15961 16041 16051
subst 15958 15961 15949 15983 16052
* 15954 113
* 15956 5053
= 16055 16042
refl 16054
law 16057
subst 16056 113 5000 15361 16058
* 1 5053
= 15951 16060
spec 10228 5 10229
refl 15950
law 16063
subst 16061 547 15954 16062 16064
subst 15953 16054 15955 16059 16065
subst 15953 15955 15949 16053 16066
subst 15952 15950 15949 16067 16064
+ 4046 4063
+ 64 16069
+ 869 16070
+ 922 4042
+ 3143 16072
+ 6406 16073
= 16074 1
+ 869 16069
+ 64 16076
+ 6406 16072
+ 3143 16078
= 16079 10764
= 16078 1
+ 869 4063
+ 4046 16082
+ 6406 4042
+ 922 16084
= 16085 9996
+ 6406 1
+ 1 6406
= 16087 16088
spec 15 869 1626
spec 16089 4063 16090
refl 16083
law 16092
subst 16086 16082 15947 16091 16093
+ 6406 9996
+ 922 16087
= 16095 16096
+ 6433 8
+ 6433 1
+ 5 16099
= 16098 16100
all 16101
spec 34 869 1626
spec 16102 4046 16103
spec 16097 4063 16104
subst 16081 16083 15948 16094 16105
refl 16077
law 16107
subst 16080 16076 15948 16106 16108
+ 6406 10764
+ 3143 16087
= 16110 16111
spec 16102 64 16103
spec 16112 16069 16113
subst 16075 16077 15949 16109 16114
* 547 1
+ 4063 16116
+ 869 16117
+ 6406 15937
= 16119 16087
= 15937 1
+ 64 4046
+ 4063 16122
+ 3143 922
+ 4042 16124
= 16125 1
+ 4063 4046
+ 64 16127
+ 4042 922
+ 3143 16129
= 16130 10764
spec 12951 4046 12952
refl 16128
law 16133
subst 16131 16127 16069 16132 16134
spec 15384 4046 15385
subst 16126 16128 16070 16135 16136
= 15937 12086
= 15936 1
* 15954 1
* 15956 5
= 16141 1
+ 59 1268
+ 69 6282
= 16144 1
+ 64 1268
+ 3143 6282
= 16147 10764
refl 16146
law 16149
subst 16148 1268 4046 10596 16150
= 16144 10600
refl 16143
law 16153
subst 16152 59 64 12146 16154
subst 16145 16146 16122 16151 16155
spec 16044 1 16050
subst 16142 16143 16122 16156 16157
= 15936 64
refl 16116
law 16160
subst 16159 547 15954 16062 16161
subst 16139 16140 16122 16158 16162
refl 16117
law 16164
subst 16138 16116 16122 16163 16165
subst 16121 16123 16070 16137 16166
refl 16118
law 16168
subst 16120 16117 16070 16167 16169
+ 1 15937
= 15938 16171
+ 1123 16117
refl 16173
law 16174
subst 16172 1123 869 16001 16175
subst 15946 16118 16071 16170 16176
subst 15946 16071 15949 16115 16177
subst 15946 15949 15950 16068 16178
subst 15940 113 17 15945 16179
subst 15930 547 127 15935 16180
mp 15926 15927 16181
intro 16182
mp 15923 1626 16183
intro 16184
gen 16185
mp 116 1626 16186
intro 16187
dne 16188
mp 15918 1626 16189
intro 16190
gen 16191
mp 131 1626 16192
intro 16193
dne 16194
intro 16195
intro 16196
gen 16197
gen 16198
gen 16199
gen 16200
mp 158 15913 16201
intro 16202
+ 4963 1
= 16204 133
imp 16205 89
all 16206
imp 16207 89
+ 1126 1
= 16209 4963
imp 16210 89
all 16211
imp 16212 89
+ 4963 8
= 16214 133
spec 16211 8 1626
+ 1126 18
= 16217 5000
+ 9914 1
= 16217 16219
= 16217 1
+ 5 5026
+ 1 16222
+ 547 113
+ 9914 5053
= 1 16225
= 16225 1
+ 15954 5000
+ 15956 15283
= 16229 1
+ 1 5026
+ 5 16231
spec 32 5026 10383
+ 267 5000
+ 5 16234
+ 584 15283
+ 17 16236
= 16237 25
= 16236 1
+ 1 4963
+ 5 1126
= 16241 8
spec 10228 112 10229
refl 16240
law 16244
subst 16242 4963 5026 16243 16245
+ 591 8
+ 5 1806
= 16247 16248
all 16249
spec 34 267 1626
spec 16250 1 16251
spec 4991 112 16252
subst 16239 16240 16231 16246 16253
refl 16235
law 16255
subst 16238 16234 16231 16254 16256
+ 15956 1
+ 17 1488
= 16258 16259
spec 10026 267 10027
spec 16260 5000 16261
subst 16230 16235 16232 16257 16262
subst 16230 16232 16223 16233 16263
+ 15954 113
+ 15956 5053
= 16266 16258
refl 16265
law 16268
subst 16267 113 5000 15361 16269
+ 1 5053
= 16225 16271
refl 16224
law 16273
subst 16272 547 15954 16062 16274
subst 16227 16265 16228 16270 16275
subst 16227 16228 16223 16264 16276
subst 16226 16224 16223 16277 16274
+ 5026 13
+ 127 584
+ 16280 10077
= 16281 1
+ 1 15954
+ 112 16283
+ 5 15956
+ 127 16285
= 16286 1
+ 112 15954
+ 1 16288
+ 127 15956
+ 5 16290
= 16291 8
+ 127 25
= 16293 15865
spec 10525 5 10526
spec 16294 267 16295
refl 16289
law 16297
subst 16292 16288 16222 16296 16298
spec 5036 15954 10533
subst 16287 16289 16223 16299 16300
+ 267 13
+ 112 16302
+ 584 10077
+ 127 16304
= 16305 128
= 16304 1
+ 1 547
+ 5 9914
= 16309 8
refl 16308
law 16311
subst 16310 547 15954 16062 16312
spec 4991 5 16252
subst 16307 16308 16283 16313 16314
refl 16303
law 16316
subst 16306 16302 16283 16315 16317
+ 16280 1
+ 127 1488
= 16319 16320
+ 547 1
= 16322 10522
all 16323
spec 23 112 1626
spec 16324 267 16325
spec 16321 13 16326
subst 16282 16303 16284 16318 16327
subst 16282 16284 16223 16301 16328
+ 5026 8
+ 16280 18
= 16331 16319
refl 16330
law 16333
subst 16332 8 13 10325 16334
+ 1 18
= 16217 16336
refl 16214
law 16338
subst 16337 4963 5026 16243 16339
subst 16221 16330 16279 16335 16340
subst 16221 16279 16223 16329 16341
subst 16221 16223 16224 16278 16342
subst 16220 113 17 15945 16343
subst 16218 547 127 15935 16344
mp 16215 16216 16345
intro 16346
mp 16213 1626 16347
intro 16348
gen 16349
mp 116 1626 16350
intro 16351
dne 16352
mp 16208 1626 16353
intro 16354
gen 16355
mp 131 1626 16356
intro 16357
dne 16358
intro 16359
intro 16360
gen 16361
gen 16362
gen 16363
gen 16364
mp 145 16203 16365
intro 16366
= 5034 17
spec 2271 8 1626
+ 267 18
= 16370 1
= 16370 13
= 1 7516
subst 16373 5053 112 1626 7638
refl 112
law 16375
subst 11889 112 5053 16374 16376
+ 1 15283
+ 7516 5
= 1 16379
= 16379 1
+ 7822 5
= 16382 1
+ 5 8894
spec 32 127 10383
+ 17 547
= 16386 25
spec 4980 1 4981
refl 5035
law 16389
subst 16387 128 8894 16388 16390
+ 7822 1
+ 17 1329
= 16392 16393
spec 10026 127 10027
spec 16394 1 16395
subst 16383 5035 16384 16391 16396
subst 16383 16384 16378 16385 16397
= 16379 13
spec 4980 5 4981
refl 5054
law 16401
subst 16399 5053 15283 16400 16402
subst 16381 15887 16378 16398 16403
subst 16380 5054 16378 16404 16402
+ 127 13
+ 267 10077
= 16407 1
+ 5 7516
= 16409 8
refl 16271
law 16411
subst 16410 5053 15283 16400 16412
spec 4992 1 4993
spec 10524 5 16414
subst 16408 16271 16378 16413 16415
= 16370 1329
refl 5034
law 16418
subst 16417 8 13 10325 16419
subst 16371 16406 16378 16416 16420
subst 16371 16378 5054 16405 16421
subst 16372 5053 112 16377 16422
subst 16371 113 17 15945 16423
mp 16368 16369 16424
intro 16425
mp 2273 1626 16426
intro 16427
gen 16428
mp 116 1626 16429
intro 16430
dne 16431
mp 1314 1626 16432
intro 16433
gen 16434
mp 116 1626 16435
intro 16436
dne 16437
intro 16438
intro 16439
gen 16440
gen 16441
gen 16442
mp 126 16367 16443
intro 16444
= 12662 1
spec 106 0 1626
= 4726 1
subst 16448 5 1 1626 12666
mp 16446 16447 16449
intro 16450
intro 16451
gen 16452
gen 16453
mp 111 16445 16454
intro 16455
= 12687 193
spec 100 51 1626
= 1 6
subst 16459 193 304 12706 15680
subst 12691 304 193 16460 12689
mp 16457 16458 16461
intro 16462
gen 16463
mp 103 16456 16464
intro 16465
spec 95 1 1626
spec 3 1 1626
mp 3 16467 16468
intro 16469
gen 16470
mp 98 16466 16471
intro 16472
= 12692 1
spec 90 0 1626
mp 16474 16475 12696
intro 16476
gen 16477
mp 93 16473 16478
intro 16479
* 69 193
* 17 221
= 16481 16482
imp 84 16483
all 16484
* 59 0
* 1 0
* 5 16487
= 16486 16488
ind 84
* 69 0
= 16491 1
* 5 0
* 17 0
= 16494 70
= 1 16493
mul0 1
law 16497
refl 16487
law 16499
subst 16496 16487 0 16498 16500
refl 16493
law 16502
subst 16495 0 16487 16501 16503
= 1 16494
mul0 5
law 16506
subst 16505 16493 0 16507 16503
subst 14194 16493 16488 16504 16508
mul0 59
law 16510
subst 16492 0 16488 16509 16511
mp 16489 16490 16512
* 421 6
= 16514 1
+ 82 69
* 421 5
+ 16517 421
= 16518 1
+ 83 69
+ 13354 421
= 16521 1
+ 59 5
* 17 16523
+ 69 17
* 112 16525
= 16526 326
= 1 15257
mulS 5 1
law 16529
refl 221
law 16531
subst 16528 221 16523 16530 16532
refl 16524
law 16534
subst 16527 16523 221 16533 16535
= 1 16526
+ 69 1
* 112 16538
+ 13354 326
= 16539 16540
spec 10940 59 10941
spec 16541 5 16542
subst 16537 16524 16520 16543 16535
subst 16522 16524 16482 16536 16544
= 16518 12445
refl 16516
law 16547
subst 16546 82 83 1626 16548
subst 16519 16520 16482 16545 16549
mulS 69 1
law 16551
subst 16515 16516 16482 16550 16552
intro 16553
gen 16554
mp 16485 16513 16555
gen 16556
gen 16557
mp 87 16480 16558
intro 16559
+ 112 17
* 16561 5
= 16562 1
* 1 18
* 5 16561
= 16565 1
+ 1364 64
+ 4063 3143
= 16568 1
+ 70 64
+ 148 3143
+ 148 1
= 16571 16572
spec 66 1 1626
spec 65 5 16574
refl 16570
law 16576
subst 16573 64 59 16575 16577
= 16568 15337
spec 65 17 16574
refl 16567
law 16581
subst 16579 1364 70 16580 16582
subst 16569 16570 77 16578 16583
* 5 113
+ 4063 59
= 16585 16586
spec 73 17 10172
spec 16587 5 16588
subst 16566 16567 77 16584 16589
* 16561 1
* 1 16561
= 16591 16592
spec 66 18 1626
spec 16593 1 16594
subst 16563 16564 77 16590 16595
gen 16596
gen 16597
gen 16598
mp 81 16560 16599
intro 16600
* 17 15462
+ 69 220
= 16602 16603
imp 72 16604
all 16605
* 5 12692
+ 59 16493
= 16607 16608
ind 72
* 17 12662
= 16611 1
= 69 1
+ 59 0
+ 69 0
= 16615 16538
refl 16614
law 16617
subst 16616 0 16493 16508 16618
= 1 16615
add0 59
law 16621
subst 16620 16614 59 16622 16618
subst 16613 16614 16608 16619 16623
= 16611 70
refl 16607
law 16626
subst 16625 12692 1 12696 16627
subst 16612 59 16608 16624 16628
mp 16609 16610 16629
* 112 15477
= 16631 1
* 17 9
* 112 15475
= 16634 1
+ 68 17
* 112 18
+ 16637 112
= 16638 1
+ 71 17
+ 421 148
+ 16641 112
= 16642 1
+ 70 17
+ 69 16644
+ 148 112
+ 421 16646
+ 421 1
= 16647 16648
mulS 17 1
law 16650
subst 15178 220 16644 16651 15180
refl 16645
law 16653
subst 16649 16644 220 16652 16654
+ 16641 1
+ 421 16572
= 16656 16657
+ 4040 5
+ 16659 1
+ 4040 8
= 16660 16661
all 16662
spec 23 69 1626
spec 16663 70 16664
spec 16658 17 16665
subst 16643 16645 16603 16655 16666
= 16638 5000
refl 16636
law 16669
subst 16668 68 71 1626 16670
subst 16639 16640 16603 16667 16671
mulS 17 8
law 16673
subst 16635 16636 16603 16672 16674
= 16631 326
refl 16602
law 16677
subst 16676 15462 9 15480 16678
subst 16632 16633 16603 16675 16679
intro 16680
gen 16681
mp 16606 16630 16682
gen 16683
gen 16684
mp 75 16601 16685
intro 16686
= 221 14220
imp 65 16688
all 16689
= 16487 48
ind 65
= 16493 1
* 0 5
= 1 16694
spec 49 1 1626
refl 48
law 16697
subst 16695 48 0 16696 16698
subst 16693 0 48 16699 16498
mp 16691 16692 16700
= 15257 1
= 16525 1
+ 64 5
* 6 17
= 1 16705
spec 62 1 1626
spec 61 5 16707
refl 14220
law 16709
subst 16706 14220 16704 16708 16710
= 16525 42
refl 16523
law 16713
subst 16712 59 64 1626 16714
subst 16703 16704 14220 16711 16715
subst 16702 16523 14220 16716 16530
intro 16717
gen 16718
mp 16690 16701 16719
gen 16720
mp 67 16687 16721
intro 16722
* 6 193
+ 221 193
= 16724 16725
imp 61 16726
all 16727
+ 16487 0
= 14343 16729
ind 61
= 14347 1
+ 16493 0
= 1 16733
add0 16487
law 16735
refl 16729
law 16737
subst 16734 16729 16487 16736 16738
subst 14194 16487 16729 16739 16501
subst 16732 0 16729 16740 14351
mp 16730 16731 16741
* 168 6
= 16743 1
+ 12915 168
= 16745 1
+ 60 6
+ 69 5
+ 16748 168
= 16749 1
+ 60 5
s 16751
+ 16748 17
s 16753
= 16754 1
+ 16523 1
s 16756
+ 16525 5
s 16758
= 16759 1
+ 16523 193
+ 16525 6
= 16762 15705
refl 16761
law 16764
subst 16763 16523 221 16533 16765
= 1 16762
addS 16523 1
law 16768
subst 16767 16761 16757 16769 16765
subst 16760 16761 16725 16766 16770
= 16754 193
+ 16748 1
+ 16538 5
= 16773 16774
+ 517 1
+ 16648 5
= 16776 16777
all 16778
spec 29 59 1626
spec 16779 1 16780
spec 16775 5 16781
refl 16752
law 16783
subst 16772 16751 16756 16782 16784
subst 16755 16757 16725 16771 16785
addS 60 5
law 16787
subst 16750 16752 16725 16786 16788
= 16745 15709
subst 16790 58 60 1626 14471
subst 16746 16747 16725 16789 16791
mulS 6 1
law 16793
subst 16744 14469 16725 16792 16794
intro 16795
gen 16796
mp 16728 16742 16797
gen 16798
mp 63 16723 16799
intro 16800
* 51 193
= 16802 193
imp 56 16803
all 16804
* 51 0
= 16806 0
ind 56
mul0 51
law 16809
mp 16807 16808 16810
* 51 6
= 16812 1
+ 55 51
+ 233 51
= 16815 1
+ 55 0
s 16817
+ 233 0
s 16819
= 16820 1
s 55
= 234 193
refl 16822
law 16824
subst 16823 55 1 1626 16825
= 16820 193
add0 55
law 16828
refl 16818
law 16830
subst 16827 16817 55 16829 16831
subst 16821 16822 193 16826 16832
addS 55 0
law 16834
subst 16816 16818 193 16833 16835
mulS 51 1
law 16837
subst 16813 16814 193 16836 16838
intro 16839
gen 16840
mp 16805 16811 16841
mp 57 16801 16842
intro 16843
= 10119 1
+ 16487 1
+ 16493 5
= 16847 1
= 16847 13
refl 16846
law 16850
subst 16849 16487 0 16498 16851
subst 16848 2 1 16468 16852
mulS 1 0
law 16854
subst 16845 16846 1 16853 16855
gen 16856
mp 54 16844 16857
intro 16858
* 0 193
= 16860 0
imp 49 16861
all 16862
* 0 0
= 16864 0
ind 49
mul0 0
law 16867
mp 16865 16866 16868
* 0 6
= 16870 1
+ 48 0
+ 16694 0
= 16873 1
add0 48
law 16875
subst 16874 48 0 1626 16876
mulS 0 1
law 16878
subst 16871 16872 0 16877 16879
intro 16880
gen 16881
mp 16863 16869 16882
mp 50 16859 16883
intro 16884
= 113 25
imp 16886 5539
= 128 8
imp 16888 1934
all 16889
spec 40 17 1626
spec 16890 5 16891
spec 16887 1 16892
= 135 1
= 15762 1
spec 14 5 12688
subst 16895 13 8 16896 1626
subst 16894 42 8 16897 15798
mp 36 16893 16898
intro 16899
gen 16900
gen 16901
gen 16902
mp 47 16885 16903
intro 16904
+ 17 193
= 16906 15462
imp 16907 37
imp 38 16908
all 16909
= 12662 12692
imp 16911 104
ind 38
subst 16448 12692 1 12696 1626
subst 5384 12662 1 16914 15721
intro 16915
mp 16912 16913 16916
= 15757 9
inj 25 8
law 16919
+ 112 6
= 16921 1
subst 16922 15462 9 15480 1626
= 1 16921
addS 17 1
law 16925
refl 16906
law 16927
subst 16924 16906 15757 16926 16928
subst 15760 16906 9 16923 16929
mp 16918 16920 16930
mp 36 1626 16931
intro 16932
intro 16933
gen 16934
mp 16910 16917 16935
gen 16936
gen 16937
mp 41 16905 16938
intro 16939
+ 112 18
= 16941 1
+ 16561 5
= 16943 1
+ 10077 1
+ 17 112
+ 16946 1
= 16947 10791
spec 10026 17 10027
spec 16948 1 16949
= 16943 13
spec 5001 5 5002
refl 19
law 16953
subst 16951 18 10077 16952 16954
subst 16944 16945 31 16950 16955
= 1 16943
+ 16561 1
= 16958 10790
spec 5056 5 5057
spec 16959 1 16960
subst 16957 19 20 16961 16954
subst 16942 19 31 16956 16962
gen 16963
gen 16964
gen 16965
mp 35 16940 16966
intro 16967
+ 17 13
+ 135 17
= 1 16970
spec 5056 1 5057
spec 10025 5 16972
refl 26
law 16974
subst 16971 26 16969 16973 16975
= 16941 113
refl 20
law 16978
subst 16977 8 13 10325 16979
subst 16942 16969 26 16976 16980
subst 16944 20 26 16981 16961
gen 16982
gen 16983
gen 16984
mp 30 16968 16985
intro 16986
+ 18 193
+ 17 15462
= 16988 16989
imp 21 16990
all 16991
+ 8 0
+ 5 12692
= 16993 16994
ind 21
+ 18 0
= 16997 1
= 18 25
= 1 12662
refl 12692
law 17001
subst 17000 12692 1 12696 17002
refl 8
law 17004
subst 16999 1 12692 17003 17005
add0 8
law 17007
subst 16998 8 16994 17006 17008
mp 16995 16996 17009
+ 16561 6
= 17011 1
s 19
s 16943
= 17014 1
s 20
s 16941
= 17017 1
+ 17 9
+ 112 15475
= 17020 113
refl 17019
law 17022
subst 17021 9 15462 15483 17023
= 1 17020
addS 17 8
law 17026
subst 17025 17019 17016 17027 17023
subst 17018 17019 16989 17024 17028
= 17014 193
refl 17013
law 17031
subst 17030 19 20 1626 17032
subst 17015 17016 16989 17029 17033
addS 18 1
law 17035
subst 17012 17013 16989 17034 17036
intro 17037
gen 17038
mp 16992 17010 17039
gen 17040
gen 17041
mp 24 16987 17042
intro 17043
= 15462 12634
imp 14 17045
all 17046
= 12692 2
ind 14
+ 0 5
= 1 17050
refl 2
law 17052
subst 17051 2 1 16468 17053
subst 16446 1 2 17054 12696
mp 17048 17049 17055
s 13
= 1 12637
spec 11 1 1626
spec 10 5 17059
subst 17058 12634 17057 17060 12708
= 15475 193
refl 9
law 17063
subst 17062 8 13 1626 17064
subst 15476 17057 12634 17061 17065
subst 15717 9 12634 17066 15480
intro 17067
gen 17068
mp 17047 17056 17069
gen 17070
mp 16 17044 17071
intro 17072
+ 6 193
s 15462
= 17074 17075
imp 10 17076
all 17077
+ 193 0
= 17079 12693
ind 10
+ 6 0
= 17082 1
subst 15661 1 12692 17003 15680
add0 193
law 17085
subst 17083 193 12693 17084 17086
mp 17080 17081 17087
+ 168 6
= 17089 1
s 7
s 12640
= 17092 1
s 9
s 15475
= 17095 193
refl 17094
law 17097
subst 17096 9 15462 15483 17098
= 17092 193
refl 17091
law 17101
subst 17100 7 9 1626 17102
subst 17093 17094 17075 17099 17103
addS 6 1
law 17105
subst 17090 17091 17075 17104 17106
intro 17107
gen 17108
mp 17078 17088 17109
gen 17110
mp 12 17073 17111
intro 17112
+ 0 193
= 17114 193
imp 3 17115
all 17116
+ 0 0
= 17118 0
ind 3
add0 0
law 17121
mp 17119 17120 17122
+ 0 6
= 17124 1
s 2
s 17050
= 17127 193
refl 17126
law 17129
subst 17128 2 1 1626 17130
addS 0 1
law 17132
subst 17125 17126 193 17131 17133
intro 17134
gen 17135
mp 17117 17123 17136
mp 4 17113 17137"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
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
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (n2 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n1 * n2) = n0)) → False) → (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (n2 = 0)))))) :=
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
