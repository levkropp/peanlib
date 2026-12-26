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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
= 4 39
imp 108 9
all 109
imp 110 9
* 5 3
v n5
= 112 113
imp 114 9
all 115
imp 116 9
= 3 1
imp 118 9
= 3 39
imp 119 120
imp 117 121
all 122
imp 123 9
imp 111 124
imp 125 9
= 32 2
imp 127 9
v n9
= 24 129
imp 130 9
all 131
imp 132 9
* 5 2
s 134
+ 135 3
= 136 55
imp 137 9
all 138
imp 139 9
+ 60 134
= 39 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 140 146
imp 147 9
imp 48 148
imp 133 149
all 150
all 151
s 113
+ 153 3
s 49
* 155 5
s 156
= 154 157
imp 158 9
all 159
imp 160 9
* 3 157
+ 162 113
= 13 163
imp 164 9
all 165
imp 166 9
imp 167 9
imp 161 168
imp 169 9
imp 170 9
imp 152 171
imp 172 9
imp 173 9
imp 22 174
imp 175 9
imp 176 9
all 177
imp 178 9
imp 179 9
all 180
imp 181 9
= 24 49
imp 183 9
all 184
imp 185 9
v n10
* 5 187
s 188
+ 189 3
= 190 55
imp 191 9
all 192
imp 193 9
+ 60 188
= 39 195
imp 196 9
all 197
imp 198 9
imp 199 9
imp 194 200
imp 201 9
imp 48 202
imp 186 203
all 204
all 205
+ 75 3
* 153 5
s 208
= 207 209
imp 210 9
all 211
imp 212 9
* 3 209
+ 214 39
= 13 215
imp 216 9
all 217
imp 218 9
imp 219 9
imp 213 220
imp 221 9
imp 222 9
imp 206 223
imp 224 9
imp 225 9
imp 22 226
imp 227 9
imp 228 9
all 229
imp 230 9
imp 231 9
all 232
imp 233 9
* 39 3
+ 13 1
= 235 236
imp 237 9
all 238
imp 239 9
s 129
= 24 241
imp 242 9
all 243
imp 244 9
imp 245 149
all 246
all 247
s 155
* 249 5
s 250
= 74 251
imp 252 9
all 253
imp 254 9
* 3 251
+ 256 32
= 13 257
imp 258 9
all 259
imp 260 9
imp 261 9
imp 255 262
imp 263 9
imp 264 9
imp 248 265
imp 266 9
imp 267 9
imp 22 268
imp 269 9
imp 270 9
all 271
imp 272 9
imp 273 9
all 274
imp 275 9
* 3 5
+ 277 1
= 39 278
imp 279 9
all 280
imp 281 9
imp 276 282
imp 240 283
imp 234 284
imp 182 285
imp 128 286
imp 126 287
all 288
all 289
all 290
all 291
all 292
all 293
imp 294 9
imp 107 295
imp 296 9"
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
* 282 5
+ 17 924
* 282 1
+ 51 926
= 925 927
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 934 89
imp 875 935
imp 936 89
imp 937 89
all 938
imp 939 89
* 5 777
s 941
+ 942 1
= 943 288
imp 944 89
all 945
imp 946 89
+ 293 941
= 142 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 947 953
imp 954 89
imp 281 955
imp 770 956
all 957
all 958
imp 959 864
imp 960 89
imp 961 89
imp 262 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
* 599 5
+ 17 971
* 599 1
+ 51 973
= 972 974
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
imp 970 982
imp 983 89
imp 984 89
all 985
imp 986 89
* 5 810
s 988
+ 989 1
= 990 288
imp 991 89
all 992
imp 993 89
+ 293 988
= 142 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 994 1000
imp 1001 89
imp 281 1002
imp 770 1003
all 1004
all 1005
imp 1006 864
imp 1007 89
imp 1008 89
imp 262 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
* 606 5
+ 17 1018
* 606 1
+ 51 1020
= 1019 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1017 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 466 1035
imp 332 1036
all 1037
imp 1038 89
imp 987 1039
imp 1040 89
imp 1041 89
imp 219 1042
imp 1043 89
imp 1044 89
imp 332 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 940 1050
imp 332 1051
all 1052
all 1053
all 1054
+ 69 1
= 1056 127
imp 1057 89
imp 510 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 332 1066
all 1067
all 1068
+ 142 924
+ 127 926
= 1070 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
+ 127 924
+ 17 926
= 1079 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
= 1070 1080
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1087 1094
imp 1078 1095
all 1096
all 1097
all 1098
all 1099
* 142 5
+ 127 1101
* 142 1
+ 17 1103
= 1102 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
+ 17 1101
+ 127 1103
= 1112 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1111 1120
all 1121
all 1122
all 1123
+ 161 924
+ 436 926
= 1125 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1078 1133
all 1134
all 1135
all 1136
all 1137
* 5 599
s 1139
+ 1140 1
= 1141 288
imp 1142 89
all 1143
imp 1144 89
+ 293 1139
= 142 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
imp 281 1153
imp 266 1154
all 1155
all 1156
= 752 249
imp 1158 89
all 1159
imp 1160 89
+ 254 127
= 17 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
imp 1169 89
imp 1157 1170
imp 1171 89
imp 1172 89
imp 262 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
= 1 51
imp 1181 1182
all 1183
all 1184
= 752 889
imp 1186 89
all 1187
imp 1188 89
+ 894 127
= 17 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1189 1195
imp 1196 89
imp 1197 89
imp 883 1198
imp 1199 89
imp 1200 89
imp 262 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
= 184 606
imp 1210 89
all 1211
imp 1212 89
imp 1213 956
all 1214
all 1215
* 650 5
s 1217
= 752 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 127
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
imp 1231 89
imp 1216 1232
imp 1233 89
imp 1234 89
imp 262 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
* 1 127
= 5 1244
imp 1245 89
imp 1243 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1209 1251
all 1252
all 1253
all 1254
= 649 1218
imp 1256 89
all 1257
imp 1258 89
+ 1223 142
= 17 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
imp 1267 89
imp 1216 1268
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
imp 1243 119
imp 1279 1280
all 1281
all 1282
all 1283
all 1284
+ 777 599
= 184 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 1003
all 1291
all 1292
* 282 127
s 1294
+ 1295 1
+ 599 142
s 1297
* 1298 5
s 1299
= 1296 1300
imp 1301 89
all 1302
imp 1303 89
* 1 1300
+ 1305 1294
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1304 1311
imp 1312 89
imp 1313 89
imp 1293 1314
imp 1315 89
imp 1316 89
imp 262 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1017 1325
all 1326
all 1327
imp 875 1328
all 1329
all 1330
all 1331
imp 1243 982
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
+ 606 599
= 184 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 956
all 1343
all 1344
+ 282 142
s 1346
* 1347 5
s 1348
= 752 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 127
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
imp 1362 89
imp 1345 1363
imp 1364 89
imp 1365 89
imp 262 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 982
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 987
imp 1337 1380
all 1381
all 1382
all 1383
all 1384
+ 17 163
+ 17 341
= 1386 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
all 1394
all 1395
* 17 142
+ 1397 924
* 17 127
+ 1399 926
= 1398 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1078 1407
all 1408
all 1409
all 1410
all 1411
+ 282 971
+ 142 973
= 1413 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
+ 127 971
+ 17 973
= 1422 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
+ 1294 971
+ 161 973
= 1431 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1430 1439
imp 1421 1440
all 1441
all 1442
all 1443
all 1444
all 1445
imp 987 1379
imp 1337 1447
all 1448
all 1449
all 1450
all 1451
* 606 599
= 184 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 956
all 1458
all 1459
* 282 142
s 1461
* 1462 5
s 1463
= 752 1464
imp 1465 89
all 1466
imp 1467 89
* 1 1464
+ 1469 127
= 17 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1468 1475
imp 1476 89
imp 1477 89
imp 1460 1478
imp 1479 89
imp 1480 89
imp 262 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 982
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
all 1494
imp 940 1495
all 1496
all 1497
all 1498
imp 510 1035
imp 332 1500
all 1501
= 70 5
imp 1503 89
all 1504
imp 1505 89
imp 987 1506
imp 1502 1507
imp 1337 1508
imp 328 1509
all 1510
all 1511
all 1512
all 1513
imp 1034 1506
imp 1506 1034
imp 1516 89
imp 1515 1517
imp 1518 89
all 1519
imp 1520 89
imp 332 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 940 1526
imp 332 1527
all 1528
all 1529
all 1530
imp 875 332
all 1532
all 1533
imp 332 1534
all 1535
s 606
= 184 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 956
all 1542
all 1543
s 650
* 1545 5
s 1546
= 752 1547
imp 1548 89
all 1549
imp 1550 89
* 1 1547
+ 1552 127
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1551 1558
imp 1559 89
imp 1560 89
imp 1544 1561
imp 1562 89
imp 1563 89
imp 262 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
* 5 127
= 1 1573
imp 1572 1574
imp 1279 1575
all 1576
all 1577
all 1578
all 1579
imp 207 123
imp 1506 1581
all 1582
all 1583
= 48 5
imp 1585 89
all 1586
imp 1587 89
imp 1588 206
all 1589
imp 371 119
imp 1506 1591
all 1592
all 1593
= 59 51
imp 1595 89
all 1596
imp 1597 89
imp 1598 1182
all 1599
= 247 17
imp 1601 89
all 1602
imp 1603 89
imp 1182 89
= 1 17
imp 1605 1606
imp 503 1607
all 1608
imp 1609 89
imp 1604 1610
imp 1611 89
+ 5 51
= 70 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 332
imp 1612 1618
all 1619
all 1620
= 247 127
imp 1622 89
all 1623
imp 1624 89
= 1 127
imp 1605 1626
imp 584 1627
all 1628
imp 1629 89
imp 1625 1630
imp 1631 89
= 341 1613
imp 1633 89
all 1634
imp 1635 89
+ 606 606
= 184 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 1003
all 1642
all 1643
+ 282 282
s 1645
* 1646 5
s 1647
= 752 1648
imp 1649 89
all 1650
imp 1651 89
* 1 1648
+ 1653 127
= 17 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1652 1659
imp 1660 89
imp 1661 89
imp 1644 1662
imp 1663 89
imp 1664 89
imp 262 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 935
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1636 1678
imp 970 1679
imp 1632 1680
all 1681
all 1682
all 1683
all 1684
imp 462 216
imp 132 206
imp 1687 89
imp 1686 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
all 1693
all 1694
imp 231 89
all 1696
imp 1697 89
imp 1698 206
all 1699
= 341 18
imp 1701 89
all 1702
imp 1703 89
= 341 5
imp 1705 89
all 1706
imp 1707 89
imp 1704 1708
imp 345 1709
all 1710
all 1711
all 1712
imp 1704 345
imp 1708 1714
all 1715
all 1716
all 1717
+ 0 341
= 1386 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 1506
all 1727
all 1728
+ 148 924
+ 127 17
+ 1731 926
= 1730 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1078 1739
all 1740
all 1741
all 1742
all 1743
imp 1506 1726
all 1745
all 1746
= 17 246
imp 1748 89
imp 1213 1003
all 1750
all 1751
imp 1752 1232
imp 1753 89
imp 1754 89
imp 262 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 935
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1636 1769
imp 970 1770
imp 1749 1771
imp 1632 1772
all 1773
all 1774
all 1775
all 1776
= 247 5
imp 1778 89
all 1779
imp 1780 89
= 1 5
imp 1605 1782
imp 371 1783
all 1784
imp 1785 89
imp 1781 1786
imp 1787 89
imp 1788 89
imp 1782 89
imp 1790 89
imp 1605 1791
imp 1792 89
imp 1793 89
imp 371 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1789 1799
imp 1781 1800
all 1801
= 5 0
imp 1803 89
imp 207 1804
imp 1506 1805
all 1806
all 1807
imp 466 89
imp 1781 1809
imp 1810 89
imp 1811 89
imp 371 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1789 1817
imp 1781 1818
all 1819
imp 1506 1708
imp 345 1821
all 1822
all 1823
all 1824
* 0 0
+ 1826 1
= 1827 0
imp 1828 89
all 1829
imp 1830 89
* 51 51
= 319 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1831 1837
imp 1838 89
imp 201 89
imp 1840 219
all 1841
all 1842
s 427
+ 1844 1
* 6 6
= 1845 1846
imp 1847 89
all 1848
imp 1849 89
all 1850
+ 427 1
= 1852 427
imp 1853 89
all 1854
imp 1855 89
imp 1850 89
imp 1856 1857
imp 1858 89
all 1859
= 1852 17
imp 1861 89
all 1862
imp 1863 89
= 184 1846
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1864 1869
imp 1870 89
= 1852 386
imp 1872 89
all 1873
imp 1874 89
s 386
+ 1876 1
= 1877 1846
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1875 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1871 1887
all 1888
all 1889
imp 1871 89
all 1891
imp 1892 89
all 1893
= 5 51
imp 1895 89
imp 202 1789
imp 1896 1897
imp 1506 1898
all 1899
all 1900
imp 201 1789
imp 1604 1902
imp 1506 1903
all 1904
all 1905
= 649 127
imp 1907 89
all 1908
imp 1909 89
s 161
+ 1911 1
= 1912 163
imp 1913 89
all 1914
imp 1915 89
imp 123 1916
imp 328 1917
imp 1910 1918
all 1919
all 1920
all 1921
all 1922
= 7 427
imp 1924 89
all 1925
imp 1926 89
imp 1781 1927
all 1928
imp 1871 466
imp 1604 1930
all 1931
all 1932
all 1930
imp 1781 1934
all 1935
* 17 17
+ 1937 1
= 1938 127
imp 1939 89
all 1940
imp 1941 89
= 1852 127
imp 1943 89
all 1944
imp 1945 89
= 752 1846
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1946 1951
imp 1952 89
imp 1953 123
imp 1942 1954
all 1955
all 1956
all 1957
all 1954
imp 371 89
imp 1959 1960
imp 1781 1961
all 1962
imp 1963 89
imp 1781 1964
imp 1965 89
imp 1788 1966
imp 1966 1788
imp 1968 89
imp 1967 1969
imp 1970 89
all 1971
imp 503 89
imp 219 1973
imp 1781 1974
all 1975
imp 1976 1612
imp 1868 1977
imp 1604 1978
all 1979
all 1980
= 247 246
imp 1982 89
all 1983
imp 1984 89
= 59 246
imp 1986 89
all 1987
imp 1988 89
= 1 246
imp 1605 1990
imp 1989 1991
all 1992
imp 1993 89
imp 1985 1994
imp 1995 89
imp 1788 1960
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 1605 2001
all 2002
imp 1506 119
imp 119 1506
imp 2005 89
imp 2004 2006
imp 2007 89
imp 1788 2008
imp 1612 2009
all 2010
all 2011
imp 1598 89
imp 1788 2013
all 2014
imp 371 371
imp 102 2016
all 2017
imp 2018 89
imp 92 2019
imp 2020 89
imp 2021 89
imp 102 2022
imp 2023 89
all 2024
= 17 0
imp 2026 1626
+ 341 5
= 2028 142
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 510 2033
imp 2034 89
imp 580 2035
imp 2036 89
imp 2027 2037
imp 2038 89
imp 1060 2039
all 2040
all 2041
all 2042
all 2043
imp 1803 1606
+ 70 5
= 2046 127
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 466 2051
imp 2052 89
imp 328 2053
imp 2054 89
imp 2045 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
all 2060
all 2061
imp 503 371
imp 584 2063
all 2064
imp 2065 89
imp 371 2066
imp 2067 89
imp 2068 89
imp 503 2069
imp 2070 89
imp 584 371
imp 503 2072
all 2073
imp 2074 89
imp 503 2075
imp 2076 89
imp 2077 89
imp 371 2078
imp 2079 89
imp 2071 2080
all 2081
all 2082
all 2083
= 1103 127
imp 2085 89
all 2086
imp 2087 89
imp 1111 1087
imp 2088 2089
all 2090
all 2091
all 2092
all 2093
imp 455 371
imp 584 2095
all 2096
imp 2097 89
imp 584 2098
imp 2099 89
imp 2100 89
imp 503 2101
imp 2102 89
imp 503 2095
all 2104
imp 2105 89
imp 584 2106
imp 2107 89
imp 2108 89
imp 371 2109
imp 2110 89
imp 2103 2111
imp 1078 2112
all 2113
all 2114
all 2115
all 2116
imp 2026 1803
= 7 142
imp 2119 89
all 2120
imp 2121 89
+ 436 1
= 2123 142
imp 2124 89
imp 2122 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 580 2130
imp 2131 89
imp 2118 2132
imp 2133 89
imp 1060 2134
all 2135
all 2136
all 2137
all 2138
imp 1803 206
imp 328 1063
imp 2141 89
imp 2140 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
all 2147
all 2148
= 752 282
imp 2150 89
all 2151
imp 2152 89
* 142 127
+ 2154 17
= 2155 282
imp 2156 89
imp 2153 2157
imp 2158 89
= 7 282
imp 2160 89
all 2161
imp 2162 89
+ 1101 1
= 2164 282
imp 2165 89
imp 2163 2166
imp 2167 89
= 127 5
= 17 1
imp 2170 89
imp 2169 2171
imp 2172 89
imp 2168 2173
imp 2159 2174
all 2175
all 2176
all 2177
all 2178
all 2179
all 2180
imp 2039 1060
imp 2134 2182
imp 580 2183
all 2184
all 2185
all 2186
all 2187
imp 2039 1057
imp 2134 2189
all 2190
all 2191
all 2192
all 2193
+ 142 341
= 1386 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2057 2202
all 2203
all 2204
all 2205
= 127 0
= 5 17
imp 2207 2208
= 184 142
imp 2210 89
all 2211
imp 2212 89
+ 1103 17
= 2214 127
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2213 2219
imp 2220 89
imp 447 2221
imp 2222 89
imp 2209 2223
imp 2224 89
imp 455 2072
all 2226
imp 2227 89
imp 503 2228
imp 2229 89
imp 2230 89
imp 584 2231
imp 2232 89
imp 2111 2233
imp 2225 2234
all 2235
all 2236
all 2237
all 2238
imp 2071 89
all 2240
imp 2241 89
imp 462 2242
all 2243
all 2244
all 2245
all 2242
all 2247
* 436 1
= 2249 163
imp 2250 89
all 2251
imp 2252 89
imp 1506 2253
all 2254
all 2255
all 2256
imp 2026 89
imp 2253 1506
imp 2258 2259
all 2260
all 2261
all 2262
= 341 282
imp 2264 89
all 2265
imp 2266 89
= 341 142
imp 2268 89
all 2269
imp 2270 89
= 59 599
imp 2272 89
all 2273
imp 2274 89
imp 455 584
imp 2275 2276
all 2277
imp 2278 89
imp 2271 2279
imp 2280 89
imp 2281 89
imp 2267 2282
imp 2283 89
* 17 282
= 59 2285
imp 2286 89
all 2287
imp 2288 89
= 59 1397
imp 2290 89
all 2291
imp 2292 89
= 59 1399
imp 2294 89
all 2295
imp 2296 89
imp 2293 2297
imp 2289 2298
imp 2284 2299
all 2300
all 2301
all 2302
all 2303
all 2304
all 2005
all 2306
imp 371 1182
imp 503 2308
all 2309
= 55 17
imp 2311 89
all 2312
imp 2313 89
imp 371 1598
imp 503 2315
all 2316
imp 2317 89
imp 97 2318
imp 2319 89
imp 2320 89
imp 2314 2321
imp 2322 89
imp 2310 2323
all 2324
all 2325
imp 503 1182
imp 371 2327
all 2328
= 59 436
imp 2330 89
all 2331
imp 2332 89
imp 2333 503
imp 503 2333
imp 2335 89
imp 2334 2336
imp 2337 89
imp 2329 2338
all 2339
all 2340
all 2341
imp 584 1182
imp 371 2343
all 2344
imp 2333 371
imp 371 2333
imp 2347 89
imp 2346 2348
imp 2349 89
imp 2345 2350
all 2351
all 2352
all 2353
= 1103 5
imp 2355 89
all 2356
imp 2357 89
imp 2358 2088
imp 875 2359
all 2360
all 2361
imp 1612 2362
all 2363
all 2364
v n10
* 5 2366
s 2367
+ 2368 1
= 2369 288
imp 2370 89
all 2371
imp 2372 89
+ 293 2367
= 142 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2373 2379
imp 2380 89
imp 281 2381
imp 770 2382
all 2383
all 2384
imp 2385 864
imp 2386 89
imp 2387 89
imp 262 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
= 127 1
imp 2396 2397
all 2398
imp 2399 89
imp 451 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 1506 2405
imp 1243 2406
all 2407
all 2408
all 2409
imp 1788 2410
all 2411
= 184 777
imp 2413 89
all 2414
imp 2415 89
imp 2416 1003
all 2417
all 2418
* 876 5
s 2420
= 649 2421
imp 2422 89
all 2423
imp 2424 89
* 1 2421
+ 2426 142
= 17 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2425 2432
imp 2433 89
imp 2434 89
imp 2419 2435
imp 2436 89
imp 2437 89
imp 262 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 1763 1506
imp 2446 2447
imp 147 2448
all 2449
all 2450
all 2451
all 2452
all 2453
= 247 282
imp 2455 89
all 2456
imp 2457 89
= 1 282
imp 1605 2459
imp 2275 2460
all 2461
imp 2462 89
imp 2458 2463
imp 2464 89
s 777
= 184 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 1003
all 2471
all 2472
+ 650 1
s 876
* 2475 5
s 2476
= 2474 2477
imp 2478 89
all 2479
imp 2480 89
* 1 2477
+ 2482 282
= 17 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2481 2488
imp 2489 89
imp 2490 89
imp 2473 2491
imp 2492 89
imp 2493 89
imp 262 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 1606 89
imp 2503 371
imp 503 2504
imp 2446 2505
imp 2502 2506
imp 2465 2507
all 2508
all 2509
all 2510
all 2511
all 2512
+ 17 142
+ 2514 924
+ 17 127
+ 2516 926
= 2515 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 1078
all 2525
all 2526
all 2527
all 2528
imp 1078 2524
all 2530
all 2531
all 2532
all 2533
+ 1731 1103
= 1102 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 1708
imp 1708 2542
imp 2544 89
imp 2543 2545
imp 2546 89
all 2547
all 2548
all 2549
imp 1078 2358
imp 2358 1078
imp 2552 89
imp 2551 2553
imp 2554 89
imp 120 2555
all 2556
all 2557
all 2558
all 2559
+ 884 971
* 127 142
+ 2562 973
= 2561 2563
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
= 973 163
imp 2571 89
all 2572
imp 2573 89
imp 2574 1506
all 2575
+ 282 69
+ 142 70
= 2577 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2576 2585
imp 2570 2586
all 2587
all 2588
all 2589
all 2590
all 2591
imp 455 2308
all 2593
imp 1407 1078
imp 2594 2595
all 2596
all 2597
all 2598
all 2599
* 5 0
s 2601
+ 2602 1
= 2603 288
imp 2604 89
all 2605
imp 2606 89
+ 293 2601
= 142 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2607 2613
imp 2614 89
imp 281 2615
imp 880 2616
all 2617
all 2618
imp 2619 1198
imp 2620 89
imp 2621 89
imp 262 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 206
all 2631
all 2632
= 319 249
imp 2634 89
all 2635
imp 2636 89
+ 254 0
= 17 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2637 2643
imp 2644 89
= 7 0
imp 2646 89
all 2647
imp 2648 89
s 810
+ 2650 1
= 2651 282
imp 2652 89
all 2653
imp 2654 89
imp 2655 1803
+ 282 1
= 2657 810
imp 2658 89
all 2659
imp 2660 89
+ 777 127
v n12
= 2662 2663
v n17
= 184 2665
imp 2666 89
all 2667
imp 2668 89
* 183 5
s 2670
+ 2671 1
= 2672 288
imp 2673 89
all 2674
imp 2675 89
+ 293 2670
= 142 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2676 2682
imp 2683 89
imp 281 2684
imp 2669 2685
all 2686
all 2687
v n15
s 2689
* 2690 5
s 2691
= 2474 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 282
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
imp 2705 89
imp 2688 2706
imp 2707 89
imp 2708 89
imp 262 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
v n13
= 184 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 2685
all 2723
all 2724
v n11
s 2726
* 2727 5
s 2728
= 649 2729
imp 2730 89
all 2731
imp 2732 89
* 1 2729
+ 2734 142
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2733 2740
imp 2741 89
imp 2742 89
imp 2725 2743
imp 2744 89
imp 2745 89
imp 262 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2416 2685
all 2755
all 2756
= 752 2421
imp 2758 89
all 2759
imp 2760 89
+ 2426 127
= 17 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2761 2767
imp 2768 89
imp 2769 89
imp 2757 2770
imp 2771 89
imp 2772 89
imp 262 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
* 59 282
= 2782 17
imp 2783 89
imp 2781 2784
imp 2785 89
imp 2786 89
imp 2754 2787
imp 2788 89
imp 2789 89
imp 2717 2790
imp 2791 89
imp 2792 89
imp 2664 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2661 2807
imp 2808 89
imp 2656 2809
imp 2810 89
= 184 810
imp 2812 89
all 2813
imp 2814 89
* 5 2663
s 2816
+ 2817 1
= 2818 288
imp 2819 89
all 2820
imp 2821 89
+ 293 2816
= 142 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2822 2828
imp 2829 89
imp 281 2830
imp 2815 2831
all 2832
all 2833
* 1537 5
s 2835
= 752 2836
imp 2837 89
all 2838
imp 2839 89
* 1 2836
+ 2841 127
= 17 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2840 2847
imp 2848 89
imp 2849 89
imp 2834 2850
imp 2851 89
imp 2852 89
imp 262 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
= 17 59
imp 2862 89
imp 2861 2863
imp 2864 89
imp 2865 89
imp 2811 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
s 18
+ 2875 1
* 1876 142
s 2877
= 2876 2878
imp 2879 89
all 2880
imp 2881 89
* 1 2878
+ 2883 18
= 282 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2882 2889
imp 2890 89
imp 2891 89
imp 2874 2892
imp 2893 89
imp 2894 89
imp 556 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2649 2903
all 2904
imp 2905 89
imp 2645 2906
imp 2907 89
imp 2908 89
imp 2645 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
all 2917
all 2918
= 0 0
imp 201 2920
+ 142 127
= 2922 282
= 184 2366
imp 2924 89
all 2925
imp 2926 89
imp 2927 2685
all 2928
all 2929
* 2466 5
s 2931
= 2474 2932
imp 2933 89
all 2934
imp 2935 89
* 1 2932
+ 2937 282
= 17 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2936 2943
imp 2944 89
imp 2945 89
imp 2930 2946
imp 2947 89
imp 2948 89
imp 262 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2815 2685
all 2958
all 2959
= 649 2836
imp 2961 89
all 2962
imp 2963 89
+ 2841 142
= 17 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2964 2970
imp 2971 89
imp 2972 89
imp 2960 2973
imp 2974 89
imp 2975 89
imp 262 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
* 59 0
= 2985 17
imp 2986 89
imp 2781 2987
imp 2988 89
imp 2989 89
imp 2984 2990
imp 2991 89
imp 2992 89
imp 2957 2993
imp 2994 89
imp 2995 89
imp 2923 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 219 3010
imp 3011 89
imp 2921 3012
imp 3013 89
imp 201 3014
all 3015
all 3016
imp 266 2685
all 3018
all 3019
imp 3020 306
imp 3021 89
imp 3022 89
imp 262 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 770 2685
all 3032
all 3033
imp 3034 864
imp 3035 89
imp 3036 89
imp 262 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 880 2685
all 3046
all 3047
* 648 127
s 3049
+ 3050 1
= 3051 889
imp 3052 89
all 3053
imp 3054 89
+ 894 3049
= 17 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 3055 3061
imp 3062 89
imp 3063 89
imp 3048 3064
imp 3065 89
imp 3066 89
imp 262 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3045 3075
all 3076
all 3077
imp 3045 89
all 3079
imp 3080 89
all 3081
+ 282 127
= 3083 599
= 184 2726
imp 3085 89
all 3086
imp 3087 89
imp 3088 2685
all 3089
all 3090
* 2650 5
s 3092
= 2474 3093
imp 3094 89
all 3095
imp 3096 89
* 1 3093
+ 3098 282
= 17 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 3097 3104
imp 3105 89
imp 3106 89
imp 3091 3107
imp 3108 89
imp 3109 89
imp 262 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
= 649 2932
imp 3119 89
all 3120
imp 3121 89
+ 2937 142
= 17 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3122 3128
imp 3129 89
imp 3130 89
imp 2930 3131
imp 3132 89
imp 3133 89
imp 262 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
* 59 142
= 3143 17
+ 1537 1
= 3145 599
imp 3146 89
all 3147
imp 3148 89
= 142 0
imp 3149 3150
+ 599 1
= 3152 606
imp 3153 89
all 3154
imp 3155 89
+ 810 127
= 3157 2366
= 184 2689
imp 3159 89
all 3160
imp 3161 89
imp 3162 2685
all 3163
all 3164
s 2718
* 3166 5
s 3167
= 2474 3168
imp 3169 89
all 3170
imp 3171 89
* 1 3168
+ 3173 282
= 17 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3172 3179
imp 3180 89
imp 3181 89
imp 3165 3182
imp 3183 89
imp 3184 89
imp 262 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
v n14
= 184 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 2685
all 3199
all 3200
s 2663
* 3202 5
s 3203
= 649 3204
imp 3205 89
all 3206
imp 3207 89
* 1 3204
+ 3209 142
= 17 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3208 3215
imp 3216 89
imp 3217 89
imp 3201 3218
imp 3219 89
imp 3220 89
imp 262 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
* 59 777
= 3230 17
imp 3231 89
imp 2781 3232
imp 3233 89
imp 3234 89
imp 3229 3235
imp 3236 89
imp 3237 89
imp 3193 3238
imp 3239 89
imp 3240 89
imp 3158 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3156 3255
imp 3256 89
imp 3151 3257
imp 3258 89
imp 3144 3259
imp 2781 3260
imp 3142 3261
imp 3118 3262
imp 3084 3263
all 3264
all 3265
all 3266
all 3267
all 3268
all 3269
all 3270
= 51 0
imp 2649 3272
+ 0 127
= 3274 142
= 2474 2836
imp 3276 89
all 3277
imp 3278 89
+ 2841 282
= 17 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3279 3285
imp 3286 89
imp 3287 89
imp 2960 3288
imp 3289 89
imp 3290 89
imp 262 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
= 649 249
imp 3300 89
all 3301
imp 3302 89
+ 254 142
= 17 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3303 3309
imp 3310 89
imp 3311 89
imp 3020 3312
imp 3313 89
imp 3314 89
imp 262 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
* 59 51
= 3324 17
imp 3325 89
imp 2781 3326
imp 3327 89
imp 3328 89
imp 3323 3329
imp 3330 89
imp 3331 89
imp 3299 3332
imp 3333 89
imp 3334 89
imp 3275 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 112 3349
imp 3350 89
imp 3273 3351
imp 3352 89
all 3353
imp 3020 1170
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
imp 3365 1182
all 3366
imp 3048 1198
imp 3368 89
imp 3369 89
imp 262 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 1213 2685
all 3379
all 3380
imp 3381 1232
imp 3382 89
imp 3383 89
imp 262 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
* 183 1
= 5 3393
imp 3394 89
imp 3392 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3378 3400
all 3401
all 3402
imp 3381 1268
imp 3404 89
imp 3405 89
imp 262 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3392 119
imp 3414 3415
all 3416
all 3417
all 3418
imp 2781 3144
imp 3142 3420
imp 3118 3421
imp 3084 3422
imp 3259 3423
all 3424
all 3425
all 3426
all 3427
all 3428
all 3429
all 3430
+ 386 17
= 3432 142
= 2474 142
imp 3434 89
all 3435
imp 3436 89
imp 3437 1803
= 143 282
imp 3439 89
all 3440
imp 3441 89
+ 606 127
= 3443 777
= 2474 2729
imp 3445 89
all 3446
imp 3447 89
+ 2734 282
= 17 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3448 3454
imp 3455 89
imp 3456 89
imp 2725 3457
imp 3458 89
imp 3459 89
imp 262 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
= 184 2663
imp 3469 89
all 3470
imp 3471 89
imp 3472 2685
all 3473
all 3474
s 2366
* 3476 5
s 3477
= 649 3478
imp 3479 89
all 3480
imp 3481 89
* 1 3478
+ 3483 142
= 17 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3482 3489
imp 3490 89
imp 3491 89
imp 3475 3492
imp 3493 89
imp 3494 89
imp 262 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 2787
imp 3504 89
imp 3505 89
imp 3468 3506
imp 3507 89
imp 3508 89
imp 3444 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3442 3523
imp 3524 89
imp 3438 3525
imp 3526 89
= 2474 648
imp 3528 89
all 3529
imp 3530 89
imp 3531 206
= 649 282
imp 3533 89
all 3534
imp 3535 89
+ 1537 127
= 3537 777
= 184 3202
imp 3539 89
all 3540
imp 3541 89
imp 3542 2685
all 3543
all 3544
s 3476
* 3546 5
s 3547
= 649 3548
imp 3549 89
all 3550
imp 3551 89
* 1 3548
+ 3553 142
= 17 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3552 3559
imp 3560 89
imp 3561 89
imp 3545 3562
imp 3563 89
imp 3564 89
imp 262 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3144 89
imp 2781 3574
imp 3575 89
imp 3576 89
imp 3573 3577
imp 3578 89
imp 3579 89
imp 3468 3580
imp 3581 89
imp 3582 89
imp 3538 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3536 3597
imp 3598 89
imp 3532 3599
imp 3600 89
+ 1545 1
= 3602 648
imp 3603 89
all 3604
imp 3605 89
imp 3606 231
= 3537 2466
= 184 3166
imp 3609 89
all 3610
imp 3611 89
imp 3612 2685
all 3613
all 3614
s 2727
* 3616 5
s 3617
= 2474 3618
imp 3619 89
all 3620
imp 3621 89
* 1 3618
+ 3623 282
= 17 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3622 3629
imp 3630 89
imp 3631 89
imp 3615 3632
imp 3633 89
imp 3634 89
imp 262 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
* 59 1346
= 3644 17
imp 3645 89
imp 2781 3646
imp 3647 89
imp 3648 89
imp 3573 3649
imp 3650 89
imp 3651 89
imp 3643 3652
imp 3653 89
imp 3654 89
imp 3608 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 654 3669
imp 3670 89
imp 3607 3671
imp 3672 89
imp 3601 3673
imp 3527 3674
imp 3433 3675
all 3676
all 3677
all 3678
all 3679
all 3680
imp 3045 332
all 3682
all 3683
= 752 17
imp 3685 89
all 3686
imp 3687 89
imp 3688 206
imp 3142 3577
imp 3690 89
imp 3691 89
imp 3118 3692
imp 3693 89
imp 3694 89
imp 3084 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 462 3709
imp 3710 89
imp 3689 3711
imp 3712 89
imp 3713 206
imp 3688 3714
all 3715
all 3716
all 3717
imp 1910 1803
= 128 142
imp 3720 89
all 3721
imp 3722 89
+ 599 127
= 3724 606
= 2474 3478
imp 3726 89
all 3727
imp 3728 89
+ 3483 282
= 17 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3729 3735
imp 3736 89
imp 3737 89
imp 3475 3738
imp 3739 89
imp 3740 89
imp 262 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
= 649 3093
imp 3750 89
all 3751
imp 3752 89
+ 3098 142
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 3761 89
imp 3091 3762
imp 3763 89
imp 3764 89
imp 262 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 2787
imp 3774 89
imp 3775 89
imp 3749 3776
imp 3777 89
imp 3778 89
imp 3725 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3723 3793
imp 3794 89
imp 3719 3795
imp 3796 89
imp 1910 206
imp 3773 3577
imp 3799 89
imp 3800 89
imp 3749 3801
imp 3802 89
imp 3803 89
imp 3725 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3723 3818
imp 3819 89
imp 3798 3820
imp 3821 89
imp 3822 119
imp 3797 3823
all 3824
all 3825
all 3826
all 3827
imp 195 3272
= 2922 142
imp 2984 3329
imp 3831 89
imp 3832 89
imp 3299 3833
imp 3834 89
imp 3835 89
imp 3830 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 107 3850
imp 3851 89
imp 3829 3852
imp 3853 89
all 3854
= 649 386
imp 3856 89
all 3857
imp 3858 89
imp 3859 206
= 752 142
imp 3861 89
all 3862
imp 3863 89
+ 876 127
= 3865 606
= 184 2727
imp 3867 89
all 3868
imp 3869 89
imp 3870 2685
all 3871
all 3872
s 2650
* 3874 5
s 3875
= 649 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 142
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
imp 3889 89
imp 3873 3890
imp 3891 89
imp 3892 89
imp 262 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 3577
imp 3902 89
imp 3903 89
imp 3749 3904
imp 3905 89
imp 3906 89
imp 3866 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3864 3921
imp 3922 89
imp 3860 3923
imp 3924 89
+ 887 1
= 3926 386
imp 3927 89
all 3928
imp 3929 89
imp 3930 231
= 752 648
imp 3932 89
all 3933
imp 3934 89
= 3865 1537
= 2474 3548
imp 3937 89
all 3938
imp 3939 89
+ 3553 282
= 17 3941
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 3940 3946
imp 3947 89
imp 3948 89
imp 3545 3949
imp 3950 89
imp 3951 89
imp 262 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3901 3649
imp 3961 89
imp 3962 89
imp 3960 3963
imp 3964 89
imp 3965 89
imp 3936 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3935 3980
imp 3981 89
imp 3931 3982
imp 3983 89
imp 3925 3984
imp 3797 3985
all 3986
all 3987
all 3988
all 3989
imp 3713 89
all 3991
imp 3992 89
all 3993
all 3994
= 7 599
imp 3996 89
all 3997
imp 3998 89
+ 3202 1
= 4000 282
imp 4001 89
all 4002
imp 4003 89
imp 4004 1803
= 2657 2663
imp 4006 89
all 4007
imp 4008 89
= 2662 2689
v n20
= 184 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 2685
all 4016
all 4017
v n18
s 4019
* 4020 5
s 4021
= 2474 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 282
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
imp 4035 89
imp 4018 4036
imp 4037 89
imp 4038 89
imp 262 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 2790
imp 4048 89
imp 4049 89
imp 4010 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4009 4064
imp 4065 89
imp 4005 4066
imp 4067 89
* 5 2689
s 4069
+ 4070 1
= 4071 288
imp 4072 89
all 4073
imp 4074 89
+ 293 4069
= 142 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
imp 281 4083
imp 2815 4084
all 4085
all 4086
imp 4087 2850
imp 4088 89
imp 4089 89
imp 262 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 2863
imp 4099 89
imp 4100 89
imp 4068 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 2892
imp 4110 89
imp 4111 89
imp 556 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 3999 4120
all 4121
imp 4122 89
imp 1267 4123
imp 4124 89
imp 4125 89
imp 2645 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
= 3145 282
imp 4135 89
all 4136
imp 4137 89
imp 4138 1803
= 2657 606
imp 4140 89
all 4141
imp 4142 89
= 2662 2366
imp 3193 2790
imp 4145 89
imp 4146 89
imp 4144 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4143 4161
imp 4162 89
imp 4139 4163
imp 4164 89
imp 2815 2382
all 4166
all 4167
imp 4168 2850
imp 4169 89
imp 4170 89
imp 262 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 2863
imp 4180 89
imp 4181 89
imp 4165 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
s 2922
+ 4191 1
= 4192 1547
imp 4193 89
all 4194
imp 4195 89
+ 1552 2922
= 17 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
= 7 876
imp 4205 89
all 4206
imp 4207 89
imp 4208 4120
all 4209
imp 4210 89
imp 4204 4211
imp 4212 89
imp 4213 89
imp 2645 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4190 4222
imp 4134 4223
all 4224
all 4225
all 4226
all 4227
all 4228
+ 2727 1
= 4230 282
imp 4231 89
all 4232
imp 4233 89
imp 4234 1803
= 2657 2726
imp 4236 89
all 4237
imp 4238 89
= 2662 3194
v n19
= 184 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 2685
all 4246
all 4247
s 2665
* 4249 5
s 4250
= 2474 4251
imp 4252 89
all 4253
imp 4254 89
* 1 4251
+ 4256 282
= 17 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4255 4262
imp 4263 89
imp 4264 89
imp 4248 4265
imp 4266 89
imp 4267 89
imp 262 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 2790
imp 4277 89
imp 4278 89
imp 4240 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4239 4293
imp 4294 89
imp 4235 4295
imp 4296 89
* 5 3194
s 4298
+ 4299 1
= 4300 288
imp 4301 89
all 4302
imp 4303 89
+ 293 4298
= 142 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 4304 4310
imp 4311 89
imp 281 4312
imp 2815 4313
all 4314
all 4315
imp 4316 2850
imp 4317 89
imp 4318 89
imp 262 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 2863
imp 4328 89
imp 4329 89
imp 4297 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 2892
imp 4339 89
imp 4340 89
imp 556 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 2163 4349
all 4350
imp 4351 89
imp 766 4352
imp 4353 89
imp 4354 89
imp 2645 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
all 4366
all 4367
all 4368
= 7 650
imp 4370 89
all 4371
imp 4372 89
imp 4373 4349
all 4374
imp 4375 89
imp 1197 4376
imp 4377 89
imp 4378 89
imp 2645 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
= 7 606
imp 4388 89
all 4389
imp 4390 89
+ 3166 1
= 4392 282
imp 4393 89
all 4394
imp 4395 89
imp 4396 1803
= 2657 2718
imp 4398 89
all 4399
imp 4400 89
v n16
= 2662 4402
v n21
= 184 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 2685
all 4409
all 4410
s 4241
* 4412 5
s 4413
= 2474 4414
imp 4415 89
all 4416
imp 4417 89
* 1 4414
+ 4419 282
= 17 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4418 4425
imp 4426 89
imp 4427 89
imp 4411 4428
imp 4429 89
imp 4430 89
imp 262 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 2790
imp 4440 89
imp 4441 89
imp 4403 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4401 4456
imp 4457 89
imp 4397 4458
imp 4459 89
* 5 4402
s 4461
+ 4462 1
= 4463 288
imp 4464 89
all 4465
imp 4466 89
+ 293 4461
= 142 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4467 4473
imp 4474 89
imp 281 4475
imp 2815 4476
all 4477
all 4478
imp 4479 2850
imp 4480 89
imp 4481 89
imp 262 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 2863
imp 4491 89
imp 4492 89
imp 4460 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 2892
imp 4502 89
imp 4503 89
imp 556 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4391 4512
all 4513
imp 4514 89
imp 2434 4515
imp 4516 89
imp 4517 89
imp 2645 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
+ 2466 1
= 4527 599
imp 4528 89
all 4529
imp 4530 89
imp 4531 1803
= 3152 777
imp 4533 89
all 4534
imp 4535 89
= 3157 2726
= 184 4402
imp 4538 89
all 4539
imp 4540 89
imp 4541 2685
all 4542
all 4543
s 3194
* 4545 5
s 4546
= 2474 4547
imp 4548 89
all 4549
imp 4550 89
* 1 4547
+ 4552 282
= 17 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 4551 4558
imp 4559 89
imp 4560 89
imp 4544 4561
imp 4562 89
imp 4563 89
imp 262 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 3229 2787
imp 4573 89
imp 4574 89
imp 4572 4575
imp 4576 89
imp 4577 89
imp 4537 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4536 4592
imp 4593 89
imp 4532 4594
imp 4595 89
* 5 2726
s 4597
+ 4598 1
= 4599 288
imp 4600 89
all 4601
imp 4602 89
+ 293 4597
= 142 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4603 4609
imp 4610 89
imp 281 4611
imp 2927 4612
all 4613
all 4614
= 752 2932
imp 4616 89
all 4617
imp 4618 89
+ 2937 127
= 17 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4619 4625
imp 4626 89
imp 4627 89
imp 4615 4628
imp 4629 89
imp 4630 89
imp 262 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 2863
imp 4640 89
imp 4641 89
imp 4596 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
= 17 8
imp 4651 89
imp 4650 4652
imp 4653 89
imp 4654 89
imp 4526 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4387 4663
all 4664
all 4665
all 4666
all 4667
+ 3476 1
= 4669 282
imp 4670 89
all 4671
imp 4672 89
imp 4673 1803
= 2657 2366
imp 4675 89
all 4676
imp 4677 89
= 2662 2718
= 184 4019
imp 4680 89
all 4681
imp 4682 89
imp 4683 2685
all 4684
all 4685
s 4402
* 4687 5
s 4688
= 2474 4689
imp 4690 89
all 4691
imp 4692 89
* 1 4689
+ 4694 282
= 17 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4693 4700
imp 4701 89
imp 4702 89
imp 4686 4703
imp 4704 89
imp 4705 89
imp 262 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 2790
imp 4715 89
imp 4716 89
imp 4679 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4678 4731
imp 4732 89
imp 4674 4733
imp 4734 89
* 5 2718
s 4736
+ 4737 1
= 4738 288
imp 4739 89
all 4740
imp 4741 89
+ 293 4736
= 142 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4742 4748
imp 4749 89
imp 281 4750
imp 2815 4751
all 4752
all 4753
imp 4754 2850
imp 4755 89
imp 4756 89
imp 262 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 2863
imp 4766 89
imp 4767 89
imp 4735 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 2892
imp 4777 89
imp 4778 89
imp 556 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 2649 4787
all 4788
imp 4789 89
imp 1169 4790
imp 4791 89
imp 4792 89
imp 2645 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 206
all 4802
all 4803
all 4804
= 2474 0
imp 4806 89
all 4807
imp 4808 89
imp 4809 1803
= 2 282
imp 4811 89
all 4812
imp 4813 89
= 3274 777
imp 3323 2787
imp 4816 89
imp 4817 89
imp 3468 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4814 4835
imp 4836 89
imp 4810 4837
imp 4838 89
imp 266 956
all 4840
all 4841
imp 4842 1170
imp 4843 89
imp 4844 89
imp 262 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 2863
imp 4854 89
imp 4855 89
imp 4839 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 1182
all 4865
all 4866
all 4867
* 246 5
s 4869
= 752 4870
imp 4871 89
all 4872
imp 4873 89
* 1 4870
+ 4875 127
= 17 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 4874 4881
imp 4882 89
= 7 51
imp 4884 89
all 4885
imp 4886 89
imp 4887 4787
all 4888
imp 4889 89
imp 4883 4890
imp 4891 89
imp 4892 89
imp 2645 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 1182
all 4902
all 4903
all 4904
imp 3606 2026
* 59 599
= 4907 17
imp 4908 89
imp 2781 4909
imp 4910 89
imp 4911 89
imp 3573 4912
imp 4913 89
imp 4914 89
imp 3643 4915
imp 4916 89
imp 4917 89
imp 3608 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 654 4932
imp 4933 89
imp 4906 4934
imp 4935 89
imp 3601 4651
imp 3527 4937
imp 4936 4938
all 4939
all 4940
all 4941
all 4942
all 4943
s 2466
+ 4945 1
= 4946 876
imp 4947 89
all 4948
imp 4949 89
imp 4950 1803
+ 876 1
= 4952 2466
imp 4953 89
all 4954
imp 4955 89
+ 2650 127
= 4957 2727
= 184 4687
imp 4959 89
all 4960
imp 4961 89
imp 4962 2685
all 4963
all 4964
s 4545
* 4966 5
s 4967
= 2474 4968
imp 4969 89
all 4970
imp 4971 89
* 1 4968
+ 4973 282
= 17 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 4972 4979
imp 4980 89
imp 4981 89
imp 4965 4982
imp 4983 89
imp 4984 89
imp 262 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
= 184 4545
imp 4994 89
all 4995
imp 4996 89
imp 4997 2685
all 4998
all 4999
s 3202
* 5001 5
s 5002
= 649 5003
imp 5004 89
all 5005
imp 5006 89
* 1 5003
+ 5008 142
= 17 5009
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 5007 5014
imp 5015 89
imp 5016 89
imp 5000 5017
imp 5018 89
imp 5019 89
imp 262 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 2787
imp 5029 89
imp 5030 89
imp 4993 5031
imp 5032 89
imp 5033 89
imp 4958 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 4956 5048
imp 5049 89
imp 4951 5050
imp 5051 89
= 184 3476
imp 5053 89
all 5054
imp 5055 89
imp 5056 4612
all 5057
all 5058
* 4945 5
s 5060
= 752 5061
imp 5062 89
all 5063
imp 5064 89
* 1 5061
+ 5066 127
= 17 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5065 5072
imp 5073 89
imp 5074 89
imp 5059 5075
imp 5076 89
imp 5077 89
imp 262 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
= 142 59
imp 5087 89
imp 5086 5088
imp 5089 89
imp 5090 89
imp 5052 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
= 4527 876
imp 5100 89
all 5101
imp 5102 89
imp 5103 1803
= 4952 777
imp 5105 89
all 5106
imp 5107 89
= 4957 2726
imp 4572 5031
imp 5110 89
imp 5111 89
imp 5109 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5108 5126
imp 5127 89
imp 5104 5128
imp 5129 89
= 127 59
imp 5131 89
imp 5086 5132
imp 5133 89
imp 5134 89
imp 5130 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
+ 5 1103
= 17 5144
imp 4650 5145
imp 5143 5146
imp 5099 5147
all 5148
all 5149
all 5150
all 5151
all 5152
all 5153
= 7 1537
imp 5155 89
all 5156
imp 5157 89
s 3166
+ 5159 1
= 5160 282
imp 5161 89
all 5162
imp 5163 89
imp 5164 1803
= 2657 3166
imp 5166 89
all 5167
imp 5168 89
= 2662 4687
s 4404
= 184 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 2685
all 5176
all 5177
s 4412
* 5179 5
s 5180
= 2474 5181
imp 5182 89
all 5183
imp 5184 89
* 1 5181
+ 5186 282
= 17 5187
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 5185 5192
imp 5193 89
imp 5194 89
imp 5178 5195
imp 5196 89
imp 5197 89
imp 262 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 2790
imp 5207 89
imp 5208 89
imp 5170 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5169 5223
imp 5224 89
imp 5165 5225
imp 5226 89
imp 5227 4493
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 2892
imp 5236 89
imp 5237 89
imp 556 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5158 5246
all 5247
imp 5248 89
imp 2490 5249
imp 5250 89
imp 5251 89
imp 2645 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
= 649 2477
imp 5261 89
all 5262
imp 5263 89
+ 2482 142
= 17 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5264 5270
imp 5271 89
imp 5158 4512
all 5273
imp 5274 89
imp 5272 5275
imp 5276 89
imp 5277 89
imp 2645 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 2769 4515
imp 5287 89
imp 5288 89
imp 2645 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 5145
imp 5286 5298
imp 5260 5299
all 5300
all 5301
all 5302
all 5303
all 5304
all 5305
imp 1231 4123
imp 5307 89
imp 5308 89
imp 2645 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 119
imp 4134 5318
all 5319
all 5320
all 5321
all 5322
all 5323
= 649 17
imp 5325 89
all 5326
imp 5327 89
= 4952 142
imp 5329 89
all 5330
imp 5331 89
imp 5332 1803
= 143 599
imp 5334 89
all 5335
imp 5336 89
= 3443 810
= 2474 3204
imp 5339 89
all 5340
imp 5341 89
+ 3209 282
= 17 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5342 5348
imp 5349 89
imp 5350 89
imp 3201 5351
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
imp 5362 3506
imp 5363 89
imp 5364 89
imp 5338 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5337 5379
imp 5380 89
imp 5333 5381
imp 5382 89
imp 2419 2770
imp 5384 89
imp 5385 89
imp 262 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 2863
imp 5395 89
imp 5396 89
imp 5383 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 206
imp 5328 5406
all 5407
all 5408
all 5409
all 5410
imp 2811 4330
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 2892
imp 5420 89
imp 5421 89
imp 556 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 4373 5430
all 5431
imp 5432 89
imp 1197 5433
imp 5434 89
imp 5435 89
imp 2645 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
* 5 1537
s 5445
+ 5446 1
= 5447 288
imp 5448 89
all 5449
imp 5450 89
+ 293 5445
= 142 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5451 5457
imp 5458 89
imp 281 5459
imp 770 5460
all 5461
all 5462
imp 5463 864
imp 5464 89
imp 5465 89
imp 262 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5444 5474
all 5475
all 5476
all 5477
+ 3083 971
+ 148 973
= 5479 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 1430 5487
imp 1421 5488
all 5489
all 5490
all 5491
all 5492
all 5493
imp 1708 132
imp 3045 5495
all 5496
all 5497
imp 1788 5498
all 5499
imp 3045 1506
imp 328 5501
all 5502
all 5503
imp 1290 2685
all 5505
all 5506
= 752 1300
imp 5508 89
all 5509
imp 5510 89
+ 1305 127
= 17 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5511 5517
imp 5518 89
imp 5519 89
imp 5507 5520
imp 5521 89
imp 5522 89
imp 262 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 1708
all 5532
all 5533
imp 3045 5534
all 5535
all 5536
imp 2757 2435
imp 5538 89
imp 5539 89
imp 262 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 3392 1506
imp 5548 5549
all 5550
all 5551
imp 123 5552
all 5553
all 5554
imp 3045 1708
all 5556
imp 123 5557
imp 328 5558
all 5559
all 5560
= 2657 17
imp 5562 89
all 5563
imp 5564 89
= 1731 5
imp 2213 206
= 143 17
imp 5568 89
all 5569
imp 5570 89
= 3443 282
imp 3503 3577
imp 5573 89
imp 5574 89
imp 2957 5575
imp 5576 89
imp 5577 89
imp 5572 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5571 5592
imp 5593 89
imp 5567 5594
imp 5595 89
= 926 5
imp 5597 89
all 5598
imp 5599 89
imp 5596 5600
imp 5566 5601
imp 5565 5602
imp 2153 5603
imp 3536 5604
imp 2465 5605
all 5606
all 5607
all 5608
all 5609
all 5610
imp 132 120
imp 462 206
imp 5613 89
imp 5612 5614
imp 5615 89
imp 5616 2122
all 5617
imp 827 206
= 3724 282
imp 2957 3801
imp 5621 89
imp 5622 89
imp 5620 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 132 5637
imp 5638 89
imp 5619 5639
imp 5640 89
imp 5641 2358
all 5642
imp 136 5643
imp 5618 5644
imp 827 5645
imp 1632 5646
all 5647
all 5648
all 5649
imp 3713 1708
all 5651
imp 466 5652
imp 207 5653
imp 1612 5654
all 5655
all 5656
= 247 142
imp 5658 89
all 5659
imp 5660 89
= 1 142
imp 1605 5662
imp 455 5663
all 5664
imp 5665 89
imp 5661 5666
imp 5667 89
imp 5405 2358
imp 2213 5669
imp 328 5670
imp 5668 5671
all 5672
all 5673
all 5674
all 5675
imp 4387 934
all 5677
imp 510 5678
all 5679
imp 1612 5680
all 5681
all 5682
= 184 17
imp 5684 89
all 5685
imp 5686 89
imp 5687 206
= 25 17
imp 5689 89
all 5690
imp 5691 89
= 3083 282
imp 2957 3692
imp 5694 89
imp 5695 89
imp 5693 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5692 5710
imp 5711 89
imp 5688 5712
imp 5713 89
imp 5714 1182
all 5715
all 5716
= 4952 599
imp 5718 89
all 5719
imp 5720 89
imp 5721 1803
= 3152 599
imp 5723 89
all 5724
imp 5725 89
= 3157 810
imp 5362 4575
imp 5728 89
imp 5729 89
imp 5727 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5726 5744
imp 5745 89
imp 5722 5746
imp 5747 89
imp 2927 1003
all 5749
all 5750
imp 5751 4628
imp 5752 89
imp 5753 89
imp 262 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5762 5132
imp 5763 89
imp 5764 89
imp 5748 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 2416 860
all 5774
all 5775
imp 5776 2770
imp 5777 89
imp 5778 89
imp 262 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 119
imp 5773 5788
all 5789
all 5790
all 5791
all 5792
imp 2416 5460
all 5794
all 5795
imp 5796 2435
imp 5797 89
imp 5798 89
imp 262 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
+ 183 926
= 1079 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5787 5815
imp 5807 5816
imp 5668 5817
all 5818
all 5819
all 5820
all 5821
imp 1213 1154
all 5823
all 5824
imp 5825 1232
imp 5826 89
imp 5827 89
imp 262 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 1120
all 5837
all 5838
imp 1788 5839
all 5840
imp 2088 89
+ 51 5
= 5843 127
imp 447 5844
= 143 51
imp 5846 89
all 5847
imp 5848 89
imp 5849 1803
imp 5850 89
imp 5845 5851
imp 5852 89
imp 875 934
imp 5853 5854
imp 5842 5855
imp 5668 5856
all 5857
all 5858
all 5859
all 5860
= 184 51
imp 5862 89
all 5863
imp 5864 89
imp 5865 302
all 5866
all 5867
imp 4883 89
imp 5868 5869
imp 5870 89
imp 5871 89
imp 262 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
all 5880
* 5 246
s 5882
+ 5883 1
= 5884 288
imp 5885 89
all 5886
imp 5887 89
+ 293 5882
= 142 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5888 5894
imp 5895 89
imp 281 5896
imp 2416 5897
all 5898
all 5899
imp 5900 2435
imp 5901 89
imp 5902 89
imp 262 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 2267 89
imp 1636 5912
imp 1017 5913
imp 5911 5914
imp 1632 5915
all 5916
all 5917
all 5918
all 5919
all 5920
= 127 246
imp 5922 89
imp 2815 5897
all 5924
all 5925
imp 5926 3288
imp 5927 89
imp 5928 89
imp 262 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 1213 2382
all 5938
all 5939
imp 5940 1268
imp 5941 89
imp 5942 89
imp 262 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
+ 17 51
= 1103 5952
imp 5953 89
all 5954
imp 5955 89
= 184 2650
imp 5957 89
all 5958
imp 5959 89
imp 5960 5897
all 5961
all 5962
s 1537
* 5964 5
s 5965
= 752 5966
imp 5967 89
all 5968
imp 5969 89
* 1 5966
+ 5971 127
= 17 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 5970 5977
imp 5978 89
imp 5979 89
imp 5963 5980
imp 5981 89
imp 5982 89
imp 262 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
+ 64 51
= 142 5992
imp 5993 89
all 5994
imp 5995 89
imp 5991 5996
imp 5956 5997
imp 5951 5998
imp 5937 5999
imp 5923 6000
imp 5668 6001
all 6002
all 6003
all 6004
all 6005
all 6006
all 6007
hyp
mp 923 6009 6009
mp 6008 6010 6009
intro 6011
intro 6012
imp 770 4751
all 6014
all 6015
imp 6016 864
imp 6017 89
imp 6018 89
imp 262 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
* 777 5
+ 17 6028
* 777 1
+ 51 6030
= 6029 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
imp 6027 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 1506
imp 1506 6044
imp 6046 89
imp 6045 6047
imp 6048 89
all 6049
imp 6050 89
imp 332 6051
imp 6052 89
imp 6053 89
all 6054
imp 770 4612
all 6056
all 6057
imp 6058 864
imp 6059 89
imp 6060 89
imp 262 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 982
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 770 2831
all 6075
all 6076
imp 6077 864
imp 6078 89
imp 6079 89
imp 262 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 1029
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 770 4313
all 6094
all 6095
imp 6096 864
imp 6097 89
imp 6098 89
imp 262 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
* 810 5
+ 17 6108
* 810 1
+ 51 6110
= 6109 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6107 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 1506
imp 1506 6124
imp 6126 89
imp 6125 6127
imp 6128 89
all 6129
imp 6130 89
imp 332 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6093 6136
imp 332 6137
imp 875 6039
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
* 2366 5
+ 17 6144
* 2366 1
+ 51 6146
= 6145 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 1017 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 1506
imp 1506 6160
imp 6162 89
imp 6161 6163
imp 6164 89
all 6165
imp 6166 89
imp 332 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6143 6172
imp 332 6173
all 6174
spec 1530 127 6009
spec 6175 282 6176
spec 6138 1 6177
imp 5056 5897
all 6179
all 6180
imp 6181 5075
imp 6182 89
imp 6183 89
imp 262 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 332
imp 770 5897
all 6194
all 6195
imp 6196 864
imp 6197 89
imp 6198 89
imp 262 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 332
all 6208
= 319 246
imp 6210 89
all 6211
imp 6212 89
spec 1535 246 6009
spec 323 51 6009
mp 6213 6214 6215
spec 6209 648 6216
spec 6193 1 6217
mp 5991 6218 6009
mp 332 6178 6219
+ 17 17
+ 127 127
= 6222 1
* 17 246
imp 2927 5897
all 6225
all 6226
= 4952 2932
imp 6228 89
all 6229
imp 6230 89
+ 2937 599
= 17 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6231 6237
imp 6238 89
imp 6239 89
imp 6227 6240
imp 6241 89
imp 6242 89
imp 262 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
* 127 246
= 1 6252
imp 6192 6253
imp 6251 6254
imp 3088 5897
all 6256
all 6257
imp 6258 3762
imp 6259 89
imp 6260 89
imp 262 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 3870 5897
all 6270
all 6271
= 752 3876
imp 6273 89
all 6274
imp 6275 89
+ 3881 127
= 17 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6276 6282
imp 6283 89
imp 6284 89
imp 6272 6285
imp 6286 89
imp 6287 89
imp 262 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
= 1 5882
imp 6296 6297
imp 6269 6298
all 6299
imp 1213 5897
all 6301
all 6302
imp 6303 1268
imp 6304 89
imp 6305 89
imp 262 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 1541 5897
all 6315
all 6316
imp 6317 1561
imp 6318 89
imp 6319 89
imp 262 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 6297
imp 6314 6329
all 6330
all 6331
spec 1579 246 6009
spec 6332 142 6333
spec 6300 17 6334
spec 6255 1 6335
mp 5937 6336 6009
mp 5991 6337 6009
refl 1
law 6339
subst 1782 1 6224 6338 6340
= 6252 1
+ 51 51
* 17 6343
* 127 6343
= 6345 1
* 17 51
+ 6347 6347
* 127 51
+ 6349 6349
= 6350 1
+ 17 6347
+ 127 6349
= 6353 128
spec 53 17 6009
refl 6352
law 6356
subst 6354 6347 17 6355 6357
+ 1 6349
= 6350 6359
refl 6348
law 6361
subst 6360 6347 17 6355 6362
subst 6351 6352 6221 6358 6363
* 127 319
+ 6349 341
= 6365 6366
* 142 8
+ 1101 1103
= 6368 6369
all 6370
spec 74 17 6009
spec 6371 51 6372
spec 6367 51 6373
subst 6346 6348 6221 6364 6374
= 6252 341
= 1 6343
= 6343 1
+ 51 0
s 6379
= 6380 208
add0 51
law 6382
refl 6380
law 6384
subst 6381 6379 51 6383 6385
addS 51 0
law 6387
subst 6378 6380 246 6386 6388
refl 6343
law 6390
subst 6377 6343 246 6389 6391
refl 6224
law 6393
subst 6376 246 6343 6392 6394
subst 6342 6344 6221 6375 6395
subst 6253 6224 6221 6396 6394
subst 6223 6224 1 6341 6397
imp 2416 4612
all 6399
all 6400
imp 6401 2770
imp 6402 89
imp 6403 89
imp 262 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
= 926 1613
imp 6413 89
all 6414
imp 6415 89
+ 810 810
= 184 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 2831
all 6422
all 6423
s 1637
* 6425 5
s 6426
= 752 6427
imp 6428 89
all 6429
imp 6430 89
* 1 6427
+ 6432 127
= 17 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6431 6438
imp 6439 89
imp 6440 89
imp 6424 6441
imp 6442 89
imp 6443 89
imp 262 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 1029
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6416 6457
imp 6412 6458
imp 2465 6459
= 247 599
imp 6461 89
all 6462
imp 6463 89
= 59 606
imp 6465 89
all 6466
imp 6467 89
= 1 599
imp 1605 6469
imp 6468 6470
all 6471
imp 6472 89
imp 6464 6473
imp 6474 89
= 973 1613
imp 6476 89
all 6477
imp 6478 89
imp 1641 4751
all 6480
all 6481
imp 6482 1662
imp 6483 89
imp 6484 89
imp 262 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 6039
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6479 6498
imp 6088 6499
imp 6475 6500
all 6501
imp 1641 4313
all 6503
all 6504
imp 6505 1662
imp 6506 89
imp 6507 89
imp 262 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 935
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 1636 6521
imp 6027 6522
imp 1632 6523
all 6524
all 6525
spec 1684 282 6009
spec 6526 127 6527
spec 6502 17 6528
spec 6460 5 6529
mp 5668 6530 6009
mp 5951 6531 6009
mp 5956 6532 6009
subst 6093 6221 1 6398 6533
mp 6074 6220 6534
* 1 17
+ 6536 51
= 282 6537
imp 6538 89
all 6539
imp 6540 89
= 319 599
imp 6542 89
all 6543
imp 6544 89
= 319 282
imp 6545 6546
= 3152 51
imp 6548 89
all 6549
imp 6550 89
imp 6551 206
imp 6552 89
imp 6547 6553
imp 6554 89
imp 6555 89
all 6556
= 25 606
imp 6558 89
all 6559
imp 6560 89
= 8 599
imp 6561 6562
+ 606 1
= 6564 17
imp 6565 89
all 6566
imp 6567 89
imp 6568 206
imp 6569 89
imp 6563 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
spec 1694 142 6009
spec 6575 51 6576
+ 1244 51
= 599 6578
imp 6579 89
all 6580
imp 6581 89
imp 2927 4751
all 6583
all 6584
imp 6585 4628
imp 6586 89
imp 6587 89
imp 262 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 6039
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
+ 142 51
= 973 6602
imp 6603 89
all 6604
imp 6605 89
= 4952 2836
imp 6607 89
all 6608
imp 6609 89
+ 2841 599
= 17 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6610 6616
imp 6617 89
imp 6618 89
imp 2834 6619
imp 6620 89
imp 6621 89
imp 262 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
= 282 246
imp 6631 89
= 247 606
imp 6633 89
all 6634
imp 6635 89
= 59 777
imp 6637 89
all 6638
imp 6639 89
= 1 606
imp 1605 6641
imp 6640 6642
all 6643
imp 6644 89
imp 6636 6645
imp 6646 89
= 599 246
imp 6648 89
= 1020 1613
imp 6650 89
all 6651
imp 6652 89
imp 3088 4313
all 6654
all 6655
= 752 3093
imp 6657 89
all 6658
imp 6659 89
+ 3098 127
= 17 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6660 6666
imp 6667 89
imp 6668 89
imp 6656 6669
imp 6670 89
imp 6671 89
imp 262 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 6119
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6653 6686
imp 6596 6687
imp 6649 6688
imp 6647 6689
= 247 777
imp 6691 89
all 6692
imp 6693 89
= 59 810
imp 6695 89
all 6696
imp 6697 89
= 1 777
imp 1605 6699
imp 6698 6700
all 6701
imp 6702 89
imp 6694 6703
imp 6704 89
= 606 246
imp 6706 89
= 6030 1613
imp 6708 89
all 6709
imp 6710 89
imp 1213 4084
all 6712
all 6713
imp 6714 1232
imp 6715 89
imp 6716 89
imp 262 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 6155
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6711 6731
imp 6107 6732
imp 6707 6733
imp 6705 6734
all 6735
imp 770 4084
all 6737
all 6738
imp 6739 864
imp 6740 89
imp 6741 89
imp 262 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 1213 4476
all 6751
all 6752
imp 6753 1232
imp 6754 89
imp 6755 89
imp 262 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 935
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 1636 6770
imp 6750 6771
imp 1749 6772
imp 1632 6773
all 6774
all 6775
spec 1776 606 6009
spec 6776 282 6777
spec 6736 142 6778
spec 6690 127 6779
mp 6475 6780 6009
mp 6632 6781 6009
mp 6630 6782 6009
mp 6606 6783 6009
= 70 282
imp 6785 89
all 6786
imp 6787 89
imp 6601 6788
imp 6788 6601
imp 6790 89
imp 6789 6791
imp 6124 1708
imp 1708 6124
imp 6794 89
imp 6793 6795
imp 6796 89
all 6797
imp 6798 89
imp 328 6799
mp 6798 6009 6009
intro 6801
intro 6802
mp 6800 6009 6803
intro 6804
dne 6805
spec 6797 142 6806
mp 6790 6009 6009
intro 6808
intro 6809
mp 6792 6807 6810
intro 6811
dne 6812
imp 2208 89
= 70 127
imp 6815 89
all 6816
imp 6817 89
= 3145 3093
imp 6819 89
all 6820
imp 6821 89
+ 3098 606
= 17 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6822 6828
imp 6829 89
imp 6830 89
imp 6258 6831
imp 6832 89
imp 6833 89
imp 262 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
= 2474 3876
imp 6843 89
all 6844
imp 6845 89
+ 3881 282
= 17 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 6846 6852
imp 6853 89
imp 6854 89
imp 6272 6855
imp 6856 89
imp 6857 89
imp 262 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 3542 5897
all 6867
all 6868
= 4952 3548
imp 6870 89
all 6871
imp 6872 89
+ 3553 599
= 17 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6873 6879
imp 6880 89
imp 6881 89
imp 6869 6882
imp 6883 89
imp 6884 89
imp 262 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 3472 5897
all 6894
all 6895
= 4527 3478
imp 6897 89
all 6898
imp 6899 89
+ 3483 777
= 17 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6900 6906
imp 6907 89
imp 6908 89
imp 6896 6909
imp 6910 89
imp 6911 89
imp 262 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 1626 89
imp 6921 2275
imp 584 6922
imp 6920 6923
imp 6893 6924
imp 1996 6925
imp 3612 5897
all 6927
all 6928
= 3145 3618
imp 6930 89
all 6931
imp 6932 89
+ 3623 606
= 17 6934
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 6933 6939
imp 6940 89
imp 6941 89
imp 6929 6942
imp 6943 89
imp 6944 89
imp 262 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 2722 5897
all 6954
all 6955
imp 6956 2743
imp 6957 89
imp 6958 89
imp 262 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 5662 89
imp 6968 371
imp 455 6969
imp 6967 6970
imp 6953 6971
imp 1996 6972
all 6973
imp 4997 5897
all 6975
all 6976
= 2474 5003
imp 6978 89
all 6979
imp 6980 89
+ 5008 282
= 17 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6981 6987
imp 6988 89
imp 6989 89
imp 6977 6990
imp 6991 89
imp 6992 89
imp 262 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 3198 5897
all 7002
all 7003
imp 7004 3218
imp 7005 89
imp 7006 89
imp 262 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 2505
imp 7001 7016
imp 1996 7017
all 7018
all 7019
imp 2470 5897
all 7021
all 7022
imp 7023 2491
imp 7024 89
imp 7025 89
imp 262 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 5911 2505
imp 7034 7035
imp 1996 7036
all 7037
all 7038
all 7039
spec 2512 246 6009
spec 7040 599 7041
spec 7020 17 7042
spec 6974 142 7043
spec 6926 5 7044
mp 1996 7045 6009
mp 6866 7046 6009
mp 6842 7047 6009
imp 2416 4751
all 7049
all 7050
imp 7051 2770
imp 7052 89
imp 7053 89
imp 262 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 6039
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 6818
imp 6818 7067
imp 7069 89
imp 7068 7070
spec 6797 17 6806
mp 7068 6009 6009
intro 7073
intro 7074
mp 7071 7072 7075
intro 7076
dne 7077
+ 142 142
= 1645 1
* 142 246
= 752 3548
imp 7082 89
all 7083
imp 7084 89
+ 3553 127
= 17 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7085 7091
imp 7092 89
imp 7093 89
imp 6869 7094
imp 7095 89
imp 7096 89
imp 262 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
* 282 246
= 1 7106
imp 7105 7107
imp 6920 7108
= 752 3618
imp 7110 89
all 7111
imp 7112 89
+ 3623 127
= 17 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7113 7119
imp 7120 89
imp 7121 89
imp 6929 7122
imp 7123 89
imp 7124 89
imp 262 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 6297
imp 6967 7134
all 7135
spec 6332 599 6333
spec 7136 142 7137
spec 7109 17 7138
mp 6842 7139 6009
mp 6866 7140 6009
refl 17
law 7142
subst 1626 17 7081 7141 7143
= 7106 1
* 142 6343
* 282 6343
= 7147 1
* 142 51
+ 7149 7149
* 282 51
+ 7151 7151
= 7152 1
+ 142 7149
+ 282 7151
= 7155 2657
spec 53 142 6009
refl 7154
law 7158
subst 7156 7149 142 7157 7159
+ 1 7151
= 7152 7161
refl 7150
law 7163
subst 7162 7149 142 7157 7164
subst 7153 7154 7079 7160 7165
* 282 319
+ 7151 926
= 7167 7168
* 599 8
+ 971 973
= 7170 7171
all 7172
spec 74 142 6009
spec 7173 51 7174
spec 7169 51 7175
subst 7148 7150 7079 7166 7176
= 7106 926
refl 7081
law 7179
subst 7178 246 6343 6392 7180
subst 7145 7146 7079 7177 7181
subst 7107 7081 7079 7182 7180
subst 7080 7081 17 7144 7183
+ 2726 2726
= 184 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 4313
all 7190
all 7191
s 6417
* 7193 5
s 7194
= 752 7195
imp 7196 89
all 7197
imp 7198 89
* 1 7195
+ 7200 127
= 17 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7199 7206
imp 7207 89
imp 7208 89
imp 7192 7209
imp 7210 89
imp 7211 89
imp 262 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 6119
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 6653 7225
imp 6596 7226
imp 6647 7227
imp 1641 4084
all 7229
all 7230
imp 7231 1662
imp 7232 89
imp 7233 89
imp 262 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 6155
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 6711 7247
imp 6107 7248
imp 6705 7249
all 7250
imp 1641 4476
all 7252
all 7253
imp 7254 1662
imp 7255 89
imp 7256 89
imp 262 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 935
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 1636 7270
imp 6750 7271
imp 1632 7272
all 7273
all 7274
spec 1684 606 6009
spec 7275 282 7276
spec 7251 142 7277
spec 7228 127 7278
mp 6475 7279 6009
mp 6630 7280 6009
mp 6606 7281 6009
subst 6124 7079 17 7184 7282
mp 7067 7078 7283
mp 6818 7048 7284
mp 6814 7285 6009
mp 6788 6813 7286
mp 6601 6784 7287
intro 7288
dne 7289
spec 6797 1 6806
mp 6045 6009 6009
intro 7292
intro 7293
mp 6048 7291 7294
intro 7295
dne 7296
imp 6027 89
all 7298
imp 6107 89
all 7300
imp 7301 89
spec 922 606 6009
spec 7302 1 7303
imp 1213 4313
all 7305
all 7306
imp 7307 1232
imp 7308 89
imp 7309 89
imp 262 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 6119
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
spec 7321 1 6009
mp 6027 6009 6009
= 319 606
imp 7326 89
all 7327
imp 7328 89
= 5843 599
imp 7329 7330
= 6564 51
imp 7332 89
all 7333
imp 7334 89
imp 7335 1803
imp 7336 89
imp 7331 7337
imp 7338 89
= 1020 810
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
= 6030 2366
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
= 319 777
imp 7350 89
all 7351
imp 7352 89
+ 51 17
= 7354 606
imp 7353 7355
+ 777 1
= 7357 51
imp 7358 89
all 7359
imp 7360 89
imp 7361 2026
imp 7362 89
imp 7356 7363
imp 7364 89
imp 7318 6118
imp 7365 7366
imp 7349 7367
imp 6705 7368
= 247 810
imp 7370 89
all 7371
imp 7372 89
= 59 2366
imp 7374 89
all 7375
imp 7376 89
= 1 810
imp 1605 7378
imp 7377 7379
all 7380
imp 7381 89
imp 7373 7382
imp 7383 89
= 6110 2726
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
= 319 810
imp 7390 89
all 7391
imp 7392 89
= 5843 777
imp 7393 7394
+ 810 1
= 7396 51
imp 7397 89
all 7398
imp 7399 89
imp 7400 1803
imp 7401 89
imp 7395 7402
imp 7403 89
imp 6750 6154
imp 7404 7405
imp 7389 7406
imp 7384 7407
all 7408
= 247 2366
imp 7410 89
all 7411
imp 7412 89
= 59 2726
imp 7414 89
all 7415
imp 7416 89
= 1 2366
imp 1605 7418
imp 7417 7419
all 7420
imp 7421 89
imp 7413 7422
imp 7423 89
= 6146 127
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
= 319 2366
imp 7430 89
all 7431
imp 7432 89
= 5843 810
imp 7433 7434
+ 2366 1
= 7436 51
imp 7437 89
all 7438
imp 7439 89
imp 7440 1803
imp 7441 89
imp 7435 7442
imp 7443 89
* 2726 5
+ 17 7445
* 2726 1
+ 51 7447
= 7446 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 875 7455
imp 7444 7456
imp 7429 7457
imp 7424 7458
all 7459
all 7460
spec 5860 599 6009
spec 7461 777 7462
spec 7409 5 7463
spec 7369 1 7464
mp 6647 7465 6009
+ 282 51
= 1020 7467
imp 7468 89
all 7469
imp 7470 89
= 3145 2932
imp 7472 89
all 7473
imp 7474 89
+ 2937 606
= 17 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7475 7481
imp 7482 89
imp 7483 89
imp 6585 7484
imp 7485 89
imp 7486 89
imp 262 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
= 2651 2729
imp 7496 89
all 7497
imp 7498 89
+ 2734 810
= 17 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7499 7505
imp 7506 89
imp 7507 89
imp 6956 7508
imp 7509 89
imp 7510 89
imp 262 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 6711 7349
imp 6680 7520
imp 7519 7521
imp 6705 7522
= 6110 1613
imp 7524 89
all 7525
imp 7526 89
imp 7527 7389
imp 6750 7528
imp 7015 7529
imp 7384 7530
all 7531
imp 3162 5897
all 7533
all 7534
= 649 3168
imp 7536 89
all 7537
imp 7538 89
+ 3173 142
= 17 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7539 7545
imp 7546 89
imp 7547 89
imp 7535 7548
imp 7549 89
imp 7550 89
imp 262 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 770 4476
all 7560
all 7561
imp 7562 864
imp 7563 89
imp 7564 89
imp 262 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
= 341 2663
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 1636 7578
imp 7573 7579
imp 7559 7580
imp 1632 7581
all 7582
all 7583
* 5 2665
s 7585
+ 7586 1
= 7587 288
imp 7588 89
all 7589
imp 7590 89
+ 293 7585
= 142 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7591 7597
imp 7598 89
imp 281 7599
imp 770 7600
all 7601
all 7602
imp 7603 864
imp 7604 89
imp 7605 89
imp 262 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
= 341 2718
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 1636 7619
imp 7614 7620
imp 5911 7621
imp 1632 7622
all 7623
all 7624
all 7625
spec 5920 777 6009
spec 7626 606 7627
spec 7584 599 7628
spec 7532 282 7629
spec 7523 142 7630
mp 6647 7631 6009
mp 6920 7632 6009
mp 7495 7633 6009
mp 7471 7634 6009
mp 7344 7466 7635
mp 7339 7636 6009
mp 6027 7637 6009
mp 6038 7325 7638
intro 7639
mp 6041 7324 7640
intro 7641
mp 7323 6009 7642
intro 7643
gen 7644
mp 7299 7304 7645
intro 7646
dne 7647
mp 6044 7297 7648
subst 371 5 17 7290 7649
* 1 142
+ 7651 51
= 606 7652
imp 7653 89
all 7654
imp 7655 89
spec 7654 1 6009
= 606 1
= 7354 1
+ 51 341
+ 51 1101
= 7661 1
+ 51 1244
* 5 142
+ 7664 51
= 1 7665
+ 7664 1
+ 1 7664
= 7667 7668
spec 15 1244 6009
spec 7669 51 7670
refl 6578
law 7672
subst 7666 6578 7663 7671 7673
= 7661 319
= 1103 7651
spec 66 127 6009
spec 7676 1 7677
refl 7660
law 7679
subst 7675 341 1244 7678 7680
subst 7662 7663 6578 7674 7681
= 7354 319
= 1 1101
refl 341
law 7685
subst 7684 341 5 6009 7686
refl 5843
law 7688
subst 7683 5 341 7687 7689
subst 7659 7660 6578 7682 7690
= 1 7354
mp 7331 6009 6009
intro 7693
intro 7694
mp 7338 6009 7695
intro 7696
dne 7697
imp 1781 332
imp 6213 7699
imp 123 332
imp 328 7701
all 7702
spec 140 51 6009
spec 7703 246 7704
spec 7700 599 7705
spec 117 51 6009
mp 6213 7706 7707
mp 6636 6009 6009
intro 7709
intro 7710
mp 6646 6009 7711
intro 7712
dne 7713
mp 6636 7708 7714
mp 7329 7698 7715
subst 7692 5843 599 7716 7689
subst 7658 5843 6578 7691 7717
mp 6579 7657 7718
intro 7719
mp 7656 6009 7720
intro 7721
gen 7722
mp 1707 7650 7723
intro 7724
dne 7725
mp 6582 6009 7726
intro 7727
gen 7728
mp 6557 6577 7729
intro 7730
dne 7731
mp 6541 6009 7732
intro 7733
gen 7734
mp 6055 6535 7735
intro 7736
dne 7737
intro 7738
intro 7739
intro 7740
intro 7741
intro 7742
intro 7743
gen 7744
gen 7745
gen 7746
gen 7747
gen 7748
gen 7749
mp 6008 6013 7750
intro 7751
= 17 51
= 51 17
= 51 1
imp 7755 89
imp 1781 7756
spec 204 51 6009
spec 7757 17 7758
mp 1625 6009 6009
intro 7760
intro 7761
mp 1631 6009 7762
intro 7763
dne 7764
mp 1625 7759 7765
subst 1626 17 51 6009 7143
mp 7754 7766 7767
intro 7768
= 341 51
imp 7770 89
all 7771
imp 7772 89
spec 1599 17 6009
= 1103 17
imp 7775 89
all 7776
imp 7777 89
= 1103 18
imp 7779 89
all 7780
imp 7781 89
imp 7782 2358
imp 7778 7783
= 926 17
imp 7785 89
all 7786
imp 7787 89
= 926 18
imp 7789 89
all 7790
imp 7791 89
imp 7792 5600
imp 7788 7793
all 7794
spec 1712 17 6009
spec 7795 1 7796
spec 7784 51 7797
= 1103 599
imp 7799 89
all 7800
imp 7801 89
= 973 5
imp 7803 89
all 7804
imp 7805 89
imp 7806 2358
imp 7802 7807
imp 1506 5600
imp 7788 7809
all 7810
spec 1824 17 6009
spec 7811 142 7812
spec 7808 1 7813
mp 2267 7814 6009
imp 5865 1003
all 7816
all 7817
= 3145 4870
imp 7819 89
all 7820
imp 7821 89
+ 4875 606
= 17 7823
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7822 7828
imp 7829 89
imp 7830 89
imp 7818 7831
imp 7832 89
imp 7833 89
imp 262 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 5865 2382
all 7843
all 7844
= 4527 4870
imp 7846 89
all 7847
imp 7848 89
+ 4875 777
= 17 7850
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 7849 7855
imp 7856 89
imp 7857 89
imp 7845 7858
imp 7859 89
imp 7860 89
imp 262 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 5940 1232
imp 7870 89
imp 7871 89
imp 262 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 7806
imp 7869 7881
imp 580 7882
imp 5865 4612
all 7884
all 7885
= 649 4870
imp 7887 89
all 7888
imp 7889 89
+ 4875 142
= 17 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7890 7896
imp 7897 89
imp 7898 89
imp 7886 7899
imp 7900 89
imp 7901 89
imp 262 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 6412 1506
imp 7910 7911
imp 447 7912
all 7913
imp 5865 2831
all 7915
all 7916
imp 7917 7899
imp 7918 89
imp 7919 89
imp 262 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 1213 2831
all 7929
all 7930
imp 7931 1232
imp 7932 89
imp 7933 89
imp 262 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 1506
imp 7928 7943
imp 580 7944
all 7945
all 7946
imp 7051 2435
imp 7948 89
imp 7949 89
imp 262 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 1213 4751
all 7959
all 7960
imp 7961 1232
imp 7962 89
imp 7963 89
imp 262 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 1506
imp 7958 7973
imp 147 7974
all 7975
all 7976
all 7977
spec 2453 142 6009
spec 7978 51 7979
spec 7947 5 7980
spec 7914 142 7981
spec 7883 1 7982
imp 5926 2850
imp 7984 89
imp 7985 89
imp 262 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 332
spec 6209 127 6216
spec 7995 5 7996
mp 5911 7997 6009
mp 328 7983 7998
spec 5880 142 6009
mp 7842 7999 8000
mp 1017 8001 6009
mp 5600 7815 8002
mp 1708 7798 8003
mp 1636 8004 6009
mp 7773 7774 8005
mp 7753 7769 8006
intro 8007
intro 8008
intro 8009
intro 8010
intro 8011
gen 8012
gen 8013
gen 8014
gen 8015
gen 8016
mp 5921 7752 8017
intro 8018
imp 5865 1154
all 8020
all 8021
imp 8022 5869
imp 8023 89
imp 8024 89
imp 262 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
spec 56 1 6009
s 2562
+ 8035 1
= 8036 4870
imp 8037 89
all 8038
imp 8039 89
+ 4875 2562
= 17 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 8040 8046
imp 8047 89
imp 8048 89
imp 8022 8049
imp 8050 89
imp 8051 89
imp 262 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 1181 8060
spec 917 1 6009
spec 916 0 8062
spec 8061 51 8063
spec 317 1 6009
mp 317 8064 8065
subst 8033 55 1 8034 8066
gen 8067
mp 5881 8019 8068
intro 8069
+ 7149 926
= 1125 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 455 2343
all 8079
imp 2275 2308
all 8081
+ 1399 971
+ 6347 973
= 8083 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
= 1422 974
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8091 8098
imp 8082 8099
imp 6468 2308
all 8101
+ 1397 1018
+ 1399 1020
= 8103 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
+ 142 1018
+ 127 1020
= 8112 8113
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8111 8120
imp 8102 8121
all 8122
imp 6640 2308
all 8124
+ 1397 6028
+ 1399 6030
= 8126 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
+ 142 6028
+ 127 6030
= 8135 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8134 8143
imp 8125 8144
all 8145
all 8146
spec 2599 127 6009
spec 8147 1 8148
spec 8123 51 8149
spec 8100 17 8150
= 926 142
imp 8152 89
all 8153
imp 8154 89
mp 2462 6009 6009
intro 8156
intro 8157
mp 2464 6009 8158
intro 8159
dne 8160
spec 2461 1 8161
mp 455 8162 6009
mp 1605 8163 6009
subst 455 1 142 8164 6009
mp 8155 6009 8165
intro 8166
dne 8167
intro 8168
intro 8169
gen 8170
mp 8080 8151 8171
+ 7151 973
= 972 8173
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
= 1 163
= 341 1244
spec 66 17 6009
spec 8182 1 8183
refl 70
law 8185
subst 8181 70 6536 8184 8186
= 2561 1423
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
= 1 6349
refl 6347
law 8196
subst 8195 6347 17 6355 8197
= 886 2421
imp 8199 89
all 8200
imp 8201 89
+ 2426 884
= 17 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 8202 8208
imp 8209 89
imp 8210 89
imp 5776 8211
imp 8212 89
imp 8213 89
imp 262 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 2815 956
all 8223
all 8224
imp 8225 2850
imp 8226 89
imp 8227 89
imp 262 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
+ 282 973
= 972 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8236 8244
imp 2927 1154
all 8246
all 8247
imp 8248 4628
imp 8249 89
imp 8250 89
imp 262 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
= 1019 8113
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8259 8266
all 8267
spec 5840 127 6009
mp 5668 8269 6009
spec 8268 17 8270
spec 8245 6536 8271
imp 598 956
all 8273
all 8274
* 142 599
s 8276
+ 8277 1
* 386 5
s 8279
= 8278 8280
imp 8281 89
all 8282
imp 8283 89
* 1 8280
+ 8285 8276
= 17 8286
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 8284 8291
imp 8292 89
imp 8293 89
imp 8275 8294
imp 8295 89
imp 8296 89
imp 262 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
= 183 1
mp 5845 6009 6009
intro 8307
intro 8308
mp 5852 6009 8309
intro 8310
dne 8311
spec 7700 127 7705
mp 6213 8313 7707
mp 5661 6009 6009
intro 8315
intro 8316
mp 5667 6009 8317
intro 8318
dne 8319
mp 5661 8314 8320
mp 447 8312 8321
= 25 42
spec 15 5 6009
spec 8323 51 8324
= 1 5952
= 5952 1
+ 5 0
s 8328
+ 17 0
s 8330
= 8331 208
add0 5
law 8333
refl 8329
law 8335
subst 8332 8328 5 8334 8336
addS 5 0
law 8338
subst 8327 8329 6 8337 8339
refl 1613
law 8341
subst 8326 1613 6 8340 8342
subst 8306 1613 5843 8325 8343
subst 8306 5843 127 8322 8344
* 127 599
s 8346
+ 8347 1
= 8348 1547
imp 8349 89
all 8350
imp 8351 89
+ 1552 8346
= 17 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8352 8358
imp 8359 89
imp 8360 89
imp 1544 8361
imp 8362 89
imp 8363 89
imp 262 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 1243 8372
imp 880 1003
all 8374
all 8375
* 127 606
s 8377
+ 8378 1
= 8379 889
imp 8380 89
all 8381
imp 8382 89
+ 894 8377
= 17 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8383 8389
imp 8390 89
imp 8391 89
imp 8376 8392
imp 8393 89
imp 8394 89
imp 262 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 1017 8403
all 8404
spec 917 17 6009
spec 8405 5 8406
spec 8373 1 8407
mp 875 8408 6009
subst 8305 6 127 8345 8409
mp 8222 8272 8410
subst 8194 17 6347 8198 8411
subst 8180 6536 70 8187 8412
mp 8078 8172 8413
intro 8414
intro 8415
intro 8416
intro 8417
gen 8418
gen 8419
gen 8420
gen 8421
mp 5861 8070 8422
intro 8423
* 5 876
s 8425
+ 8426 1
= 8427 288
imp 8428 89
all 8429
imp 8430 89
+ 293 8425
= 142 8432
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 8431 8437
imp 8438 89
imp 281 8439
imp 1213 8440
all 8441
all 8442
imp 8443 1232
imp 8444 89
imp 8445 89
imp 262 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
+ 386 1103
= 1112 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8454 8462
all 8463
imp 5838 8464
all 8465
imp 770 2616
all 8467
all 8468
imp 8469 864
imp 8470 89
imp 8471 89
imp 262 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 1726
all 8481
ind 5838
= 17 208
imp 8484 89
all 8485
spec 425 5 6009
spec 7700 5 7705
mp 6213 8488 7707
mp 1604 6009 6009
intro 8490
intro 8491
mp 1611 6009 8492
intro 8493
dne 8494
mp 1604 8489 8495
mp 328 8487 8496
+ 0 1103
= 1102 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
+ 0 926
= 925 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
= 184 650
imp 8514 89
all 8515
imp 8516 89
imp 8517 2616
all 8518
all 8519
* 1876 5
s 8521
= 649 8522
imp 8523 89
all 8524
imp 8525 89
* 1 8522
+ 8527 142
= 17 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8526 8533
imp 8534 89
imp 8535 89
imp 8520 8536
imp 8537 89
imp 8538 89
imp 262 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
spec 2632 1 6009
spec 2631 5 8548
imp 598 2616
all 8550
all 8551
= 2474 8280
imp 8553 89
all 8554
imp 8555 89
+ 8285 282
= 17 8557
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
imp 8556 8562
imp 8563 89
imp 8564 89
imp 8552 8565
imp 8566 89
imp 8567 89
imp 262 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
subst 8576 17 208 6009 6009
mp 8547 8549 8577
refl 5
law 8579
subst 1606 5 0 8578 8580
= 925 1080
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
spec 1395 17 6009
spec 8588 0 8589
subst 8513 0 5 8581 8590
mp 8505 6009 8591
intro 8592
gen 8593
mp 8486 8497 8594
intro 8595
dne 8596
intro 8597
gen 8598
mp 8482 8483 8599
imp 5787 89
all 8601
imp 970 89
all 8603
imp 8604 89
spec 922 5 6009
spec 8605 17 8606
+ 648 926
= 1079 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
+ 183 924
= 8616 8608
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
+ 142 971
+ 386 973
= 8624 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
+ 386 971
= 8633 1423
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
= 8624 1423
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 8640 8647
imp 8632 8648
+ 282 1018
= 8650 8113
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
+ 127 1018
+ 17 1020
= 8658 8659
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
= 8650 8659
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8666 8673
imp 8657 8674
all 8675
+ 127 6028
+ 17 6030
= 8677 8678
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
= 8135 8678
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8685 8692
imp 8143 8693
all 8694
all 8695
spec 1099 127 6009
spec 8696 5 8697
spec 8676 208 8698
spec 8649 183 8699
* 5 2466
s 8701
+ 8702 1
= 8703 288
imp 8704 89
all 8705
imp 8706 89
+ 293 8701
= 142 8708
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 8707 8713
imp 8714 89
imp 281 8715
imp 2815 8716
all 8717
all 8718
imp 8719 3288
imp 8720 89
imp 8721 89
imp 262 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
+ 183 973
= 8624 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8236 8738
imp 8730 8739
imp 2465 8740
* 5 2650
s 8742
+ 8743 1
= 8744 288
imp 8745 89
all 8746
imp 8747 89
+ 293 8742
= 142 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8748 8754
imp 8755 89
imp 281 8756
imp 2927 8757
all 8758
all 8759
imp 8760 3131
imp 8761 89
imp 8762 89
imp 262 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
+ 183 1020
= 8658 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 5762 8779
imp 8771 8780
imp 6475 8781
all 8782
imp 3088 5460
all 8784
all 8785
imp 8786 3762
imp 8787 89
imp 8788 89
imp 262 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 3088 860
all 8798
all 8799
imp 8800 6669
imp 8801 89
imp 8802 89
imp 262 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
+ 183 6030
= 8677 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8811 8819
imp 8797 8820
imp 6647 8821
all 8822
all 8823
spec 5821 127 6009
spec 8824 17 8825
spec 8783 5 8826
spec 8741 1 8827
mp 5668 8828 6009
mp 5807 8829 6009
mp 5787 8830 6009
mp 5815 8700 8831
+ 650 973
= 972 8833
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
+ 1 51
= 1613 1
= 1 6
= 6 1
spec 15 1 6009
spec 14 51 8845
= 1 1613
+ 1 0
s 8848
= 8329 208
add0 1
law 8851
refl 8849
law 8853
subst 8850 8848 1 8852 8854
addS 1 0
law 8856
subst 8842 8849 208 8855 8857
refl 8841
law 8859
subst 8847 8841 208 8858 8860
subst 8844 8841 319 8846 8861
refl 208
law 8863
subst 8843 208 319 8862 8864
subst 8842 319 208 8865 8846
+ 127 51
+ 8867 971
= 8868 1423
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
= 8867 1
= 1 386
= 386 1
+ 1 127
= 128 8879
spec 15 17 6009
spec 8880 51 8881
= 1 8867
+ 127 0
s 8884
= 8885 208
add0 17
law 8887
refl 8331
law 8889
subst 8886 8330 17 8888 8890
addS 17 0
law 8892
subst 8876 8331 183 8891 8893
refl 5952
law 8895
subst 8883 5952 183 8894 8896
subst 8878 5952 7354 8882 8897
refl 183
law 8899
subst 8877 183 7354 8898 8900
subst 8876 7354 183 8901 8882
+ 51 924
= 8903 927
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
+ 142 926
= 925 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
= 1422 8237
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
+ 51 971
= 8926 1423
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
+ 282 17
+ 8934 973
= 8868 8935
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8933 8942
imp 8925 8943
+ 599 1020
= 8112 8945
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
+ 2922 1018
+ 599 17
+ 8954 1020
= 8953 8955
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8666 8962
imp 8952 8963
all 8964
+ 282 6028
+ 142 6030
= 8966 8967
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
+ 3083 6028
+ 148 6030
= 8975 8976
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8685 8983
imp 8974 8984
all 8985
all 8986
+ 282 6108
+ 142 6110
= 8988 8989
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
+ 127 6108
+ 17 6110
= 8997 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
+ 3083 6108
+ 148 6110
= 9006 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9005 9014
imp 8996 9015
all 9016
all 9017
all 9018
spec 5493 127 6009
spec 9019 1 9020
spec 8987 17 9021
spec 8965 51 9022
spec 8944 51 9023
spec 8245 1 6009
mp 5787 9025 6009
mp 8918 9024 9026
= 972 1423
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
spec 1395 127 6009
spec 9034 51 9035
mp 8910 9027 9036
subst 8875 5952 183 8902 9037
subst 8840 8841 208 8866 9038
mp 8623 8832 9039
mp 8615 6009 9040
intro 9041
gen 9042
mp 8602 8607 9043
intro 9044
dne 9045
intro 9046
gen 9047
intro 9048
gen 9049
mp 8466 8600 9050
intro 9051
gen 9052
mp 5841 8424 9053
intro 9054
= 7 2466
imp 9056 89
all 9057
imp 9058 89
imp 9059 4120
all 9060
imp 9061 89
imp 5979 9062
imp 9063 89
imp 9064 89
imp 2645 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 2163 4512
all 9076
imp 9077 89
imp 766 9078
imp 9079 89
imp 9080 89
imp 2645 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
+ 4545 1
= 9093 282
imp 9094 89
all 9095
imp 9096 89
imp 9097 1803
= 2657 3194
imp 9099 89
all 9100
imp 9101 89
= 2662 2665
v n22
= 184 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 2685
all 9109
all 9110
s 4011
* 9112 5
s 9113
= 2474 9114
imp 9115 89
all 9116
imp 9117 89
* 1 9114
+ 9119 282
= 17 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 9118 9125
imp 9126 89
imp 9127 89
imp 9111 9128
imp 9129 89
imp 9130 89
imp 262 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9139 2790
imp 9140 89
imp 9141 89
imp 9103 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9102 9156
imp 9157 89
imp 9098 9158
imp 9159 89
imp 9160 4330
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 9168 2892
imp 9169 89
imp 9170 89
imp 556 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 2163 9179
all 9180
imp 9181 89
imp 766 9182
imp 9183 89
imp 9184 89
imp 2645 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
all 9196
spec 4368 127 6009
spec 9197 17 9198
spec 9092 386 9199
= 7 2366
imp 9201 89
all 9202
imp 9203 89
imp 2815 7600
all 9205
all 9206
imp 9207 2850
imp 9208 89
imp 9209 89
imp 262 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 2863
imp 9219 89
imp 9220 89
imp 9160 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 2892
imp 9230 89
imp 9231 89
imp 556 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9204 9240
all 9241
imp 9242 89
imp 3761 9243
imp 9244 89
imp 9245 89
imp 2645 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
= 2651 810
imp 9255 89
all 9256
imp 9257 89
imp 9258 1803
= 7396 810
imp 9260 89
all 9261
imp 9262 89
+ 2663 127
= 9264 2663
= 649 2692
imp 9266 89
all 9267
imp 9268 89
+ 2697 142
= 17 9270
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 9269 9275
imp 9276 89
imp 9277 89
imp 2688 9278
imp 9279 89
imp 9280 89
imp 262 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 2787
imp 9290 89
imp 9291 89
imp 2717 9292
imp 9293 89
imp 9294 89
imp 9265 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9263 9309
imp 9310 89
imp 9259 9311
imp 9312 89
imp 2722 2831
all 9314
all 9315
= 752 2729
imp 9317 89
all 9318
imp 9319 89
+ 2734 127
= 17 9321
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 9320 9326
imp 9327 89
imp 9328 89
imp 9316 9329
imp 9330 89
imp 9331 89
imp 262 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 2863
imp 9341 89
imp 9342 89
imp 9313 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9351 4652
imp 9352 89
imp 9353 89
imp 9254 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
= 7 2650
imp 9362 89
all 9363
imp 9364 89
imp 9365 4512
all 9366
imp 9367 89
imp 5074 9368
imp 9369 89
imp 9370 89
imp 2645 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
= 7 2726
imp 9380 89
all 9381
imp 9382 89
+ 2690 1
= 9384 282
imp 9385 89
all 9386
imp 9387 89
imp 9388 1803
= 2657 2689
imp 9390 89
all 9391
imp 9392 89
= 2662 4019
v n23
= 184 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 2685
all 9400
all 9401
* 5171 5
s 9403
= 2474 9404
imp 9405 89
all 9406
imp 9407 89
* 1 9404
+ 9409 282
= 17 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 9408 9415
imp 9416 89
imp 9417 89
imp 9402 9418
imp 9419 89
imp 9420 89
imp 262 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 2790
imp 9430 89
imp 9431 89
imp 9394 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9393 9446
imp 9447 89
imp 9389 9448
imp 9449 89
* 5 4019
s 9451
+ 9452 1
= 9453 288
imp 9454 89
all 9455
imp 9456 89
+ 293 9451
= 142 9458
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
imp 9457 9463
imp 9464 89
imp 281 9465
imp 2815 9466
all 9467
all 9468
imp 9469 2850
imp 9470 89
imp 9471 89
imp 262 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 2863
imp 9481 89
imp 9482 89
imp 9450 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 2892
imp 9492 89
imp 9493 89
imp 556 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9383 9502
all 9503
imp 9504 89
imp 3491 9505
imp 9506 89
imp 9507 89
imp 2645 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
= 4669 2366
imp 9517 89
all 9518
imp 9519 89
imp 9520 1803
= 7436 2366
imp 9522 89
all 9523
imp 9524 89
+ 2718 127
= 9526 2718
= 649 4689
imp 9528 89
all 9529
imp 9530 89
+ 4694 142
= 17 9532
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 9531 9537
imp 9538 89
imp 9539 89
imp 4686 9540
imp 9541 89
imp 9542 89
imp 262 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 2787
imp 9552 89
imp 9553 89
imp 4714 9554
imp 9555 89
imp 9556 89
imp 9527 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9525 9571
imp 9572 89
imp 9521 9573
imp 9574 89
imp 3198 4751
all 9576
all 9577
= 752 3204
imp 9579 89
all 9580
imp 9581 89
+ 3209 127
= 17 9583
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
imp 9582 9588
imp 9589 89
imp 9590 89
imp 9578 9591
imp 9592 89
imp 9593 89
imp 262 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 2863
imp 9603 89
imp 9604 89
imp 9575 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9613 4652
imp 9614 89
imp 9615 89
imp 9516 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9379 9624
imp 4373 9240
all 9626
imp 9627 89
imp 1197 9628
imp 9629 89
imp 9630 89
imp 2645 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
+ 4687 1
= 9640 282
imp 9641 89
all 9642
imp 9643 89
imp 9644 1803
= 2657 4402
imp 9646 89
all 9647
imp 9648 89
= 2662 4241
v n24
= 184 9651
imp 9652 89
all 9653
imp 9654 89
imp 9655 2685
all 9656
all 9657
s 9104
* 9659 5
s 9660
= 2474 9661
imp 9662 89
all 9663
imp 9664 89
* 1 9661
+ 9666 282
= 17 9667
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
imp 9665 9672
imp 9673 89
imp 9674 89
imp 9658 9675
imp 9676 89
imp 9677 89
imp 262 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 2790
imp 9687 89
imp 9688 89
imp 9650 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9649 9703
imp 9704 89
imp 9645 9705
imp 9706 89
* 5 4241
s 9708
+ 9709 1
= 9710 288
imp 9711 89
all 9712
imp 9713 89
+ 293 9708
= 142 9715
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
imp 9714 9720
imp 9721 89
imp 281 9722
imp 2815 9723
all 9724
all 9725
imp 9726 2850
imp 9727 89
imp 9728 89
imp 262 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 2863
imp 9738 89
imp 9739 89
imp 9707 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 9748 2892
imp 9749 89
imp 9750 89
imp 556 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 4391 9759
all 9760
imp 9761 89
imp 2434 9762
imp 9763 89
imp 9764 89
imp 2645 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
= 4230 599
imp 9774 89
all 9775
imp 9776 89
imp 9777 1803
= 3152 2726
imp 9779 89
all 9780
imp 9781 89
= 3157 3194
imp 4276 4575
imp 9784 89
imp 9785 89
imp 9783 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9782 9800
imp 9801 89
imp 9778 9802
imp 9803 89
imp 2927 4313
all 9805
all 9806
imp 9807 4628
imp 9808 89
imp 9809 89
imp 262 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 2863
imp 9819 89
imp 9820 89
imp 9804 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 4652
imp 9830 89
imp 9831 89
imp 9773 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9639 9840
all 9841
imp 9450 4330
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 2892
imp 9851 89
imp 9852 89
imp 556 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 4373 9861
all 9862
imp 9863 89
imp 1197 9864
imp 9865 89
imp 9866 89
imp 2645 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
+ 4249 1
= 9876 282
imp 9877 89
all 9878
imp 9879 89
imp 9880 1803
= 2657 2665
imp 9882 89
all 9883
imp 9884 89
= 2662 4011
v n25
= 184 9887
imp 9888 89
all 9889
imp 9890 89
imp 9891 2685
all 9892
all 9893
s 9395
* 9895 5
s 9896
= 2474 9897
imp 9898 89
all 9899
imp 9900 89
* 1 9897
+ 9902 282
= 17 9903
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
imp 9901 9908
imp 9909 89
imp 9910 89
imp 9894 9911
imp 9912 89
imp 9913 89
imp 262 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 9922 2790
imp 9923 89
imp 9924 89
imp 9886 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9885 9939
imp 9940 89
imp 9881 9941
imp 9942 89
imp 9943 4493
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 2892
imp 9952 89
imp 9953 89
imp 556 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 4391 9962
all 9963
imp 9964 89
imp 2434 9965
imp 9966 89
imp 9967 89
imp 2645 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
= 4000 599
imp 9977 89
all 9978
imp 9979 89
imp 9980 1803
= 3152 2663
imp 9982 89
all 9983
imp 9984 89
= 3157 2689
imp 4047 4575
imp 9987 89
imp 9988 89
imp 9986 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 9985 10003
imp 10004 89
imp 9981 10005
imp 10006 89
imp 10007 4642
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10015 4652
imp 10016 89
imp 10017 89
imp 9976 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 9875 10026
all 10027
all 10028
spec 4667 142 6009
spec 10029 127 10030
spec 9842 142 10031
spec 9625 1 10032
mp 9073 10033 6009
+ 648 1020
= 8650 10035
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
+ 599 6028
+ 650 6030
= 10043 10044
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
+ 876 6110
= 6109 10052
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
* 5 3476
s 10060
+ 10061 1
= 10062 288
imp 10063 89
all 10064
imp 10065 89
+ 293 10060
= 142 10067
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
imp 10066 10072
imp 10073 89
imp 281 10074
imp 3088 10075
all 10076
all 10077
imp 10078 3107
imp 10079 89
imp 10080 89
imp 262 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10078 6831
imp 10090 89
imp 10091 89
imp 262 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
* 5 2727
s 10101
+ 10102 1
= 10103 288
imp 10104 89
all 10105
imp 10106 89
+ 293 10101
= 142 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 10107 10113
imp 10114 89
imp 281 10115
imp 3472 10116
all 10117
all 10118
imp 10119 6909
imp 10120 89
imp 10121 89
imp 262 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
= 752 3478
imp 10131 89
all 10132
imp 10133 89
+ 3483 127
= 17 10135
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
imp 10134 10140
imp 10141 89
imp 10142 89
imp 10119 10143
imp 10144 89
imp 10145 89
imp 262 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
= 282 1
imp 10154 10155
imp 10130 10156
* 5 3202
s 10158
+ 10159 1
= 10160 288
imp 10161 89
all 10162
imp 10163 89
+ 293 10158
= 142 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10164 10170
imp 10171 89
imp 281 10172
imp 2722 10173
all 10174
all 10175
imp 10176 2743
imp 10177 89
imp 10178 89
imp 262 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10176 9329
imp 10188 89
imp 10189 89
imp 262 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 119
imp 10187 10199
all 10200
* 5 3166
s 10202
+ 10203 1
= 10204 288
imp 10205 89
all 10206
imp 10207 89
+ 293 10202
= 142 10209
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10208 10214
imp 10215 89
imp 281 10216
imp 1213 10217
all 10218
all 10219
imp 10220 1268
imp 10221 89
imp 10222 89
imp 262 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10220 1232
imp 10232 89
imp 10233 89
imp 262 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 119
imp 10231 10243
all 10244
all 10245
spec 1284 650 6009
spec 10246 599 10247
spec 10201 142 10248
spec 10157 17 10249
mp 10100 10250 6009
= 7 3476
imp 10252 89
all 10253
imp 10254 89
imp 10255 9240
all 10256
imp 10257 89
imp 6854 10258
imp 10259 89
imp 10260 89
imp 2645 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
= 7 2727
imp 10270 89
all 10271
imp 10272 89
imp 10273 9502
all 10274
imp 10275 89
imp 7093 10276
imp 10277 89
imp 10278 89
imp 2645 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 10154
imp 2811 9740
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 2892
imp 10297 89
imp 10298 89
imp 556 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 4373 10307
all 10308
imp 10309 89
imp 1197 10310
imp 10311 89
imp 10312 89
imp 2645 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 770 10173
all 10322
all 10323
imp 10324 864
imp 10325 89
imp 10326 89
imp 262 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10321 10335
all 10336
spec 5477 282 6009
spec 10337 599 10338
spec 10288 17 10339
mp 10269 10340 6009
mp 10089 10251 10341
refl 142
law 10343
subst 2459 142 17 10342 10344
subst 1626 17 8 6009 7143
+ 2922 6108
= 10347 8998
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
+ 51 127
= 1 648
= 648 1
+ 1 142
= 143 10358
spec 15 127 6009
spec 10359 51 10360
= 1 6602
= 6602 1
+ 142 0
s 10364
= 10365 208
add0 127
law 10367
refl 8885
law 10369
subst 10366 8884 127 10368 10370
addS 127 0
law 10372
subst 10363 8885 386 10371 10373
refl 8867
law 10375
subst 10362 8867 386 10374 10376
subst 10357 8867 10355 10361 10377
refl 386
law 10379
subst 10356 386 10355 10378 10380
+ 282 6030
= 6029 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
= 8677 6031
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
+ 142 6108
= 10397 6111
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
+ 7354 6110
= 10347 10405
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 9005 10412
imp 10404 10413
+ 282 6144
= 10415 6147
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
+ 127 6144
+ 17 6146
= 10423 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
+ 3083 6144
+ 7354 6146
= 10432 10433
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10431 10440
imp 10422 10441
all 10442
+ 599 7445
+ 142 7447
= 10444 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
+ 127 7445
+ 17 7447
= 10453 10454
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
+ 3724 7445
+ 148 7447
= 10462 10463
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10461 10470
imp 10452 10471
all 10472
all 10473
* 2663 5
+ 282 10475
* 2663 1
+ 142 10477
= 10476 10478
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
+ 127 10475
+ 17 10477
= 10486 10487
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
+ 3083 10475
+ 148 10477
= 10495 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10494 10503
imp 10485 10504
all 10505
all 10506
all 10507
spec 5493 599 6009
spec 10508 5 10509
spec 10474 51 10510
spec 10443 1 10511
spec 10414 127 10512
= 606 208
imp 10514 89
all 10515
spec 425 599 6009
mp 7329 10517 7715
= 2474 8522
imp 10519 89
all 10520
imp 10521 89
+ 8527 282
= 17 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
imp 10522 10528
imp 10529 89
= 7 648
imp 10531 89
all 10532
imp 10533 89
imp 10534 9502
all 10535
imp 10536 89
imp 10530 10537
imp 10538 89
imp 10539 89
imp 2645 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 4373 9759
all 10549
imp 10550 89
imp 1197 10551
imp 10552 89
imp 10553 89
imp 2645 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 6154
= 7 777
imp 10564 89
all 10565
imp 10566 89
= 7 810
imp 10568 89
all 10569
imp 10570 89
* 5 4011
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
imp 2815 10587
all 10588
all 10589
imp 10590 2850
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
imp 10601 2863
imp 10602 89
imp 10603 89
imp 9943 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 2892
imp 10613 89
imp 10614 89
imp 556 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 4373 10623
all 10624
imp 10625 89
imp 1197 10626
imp 10627 89
imp 10628 89
imp 2645 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 7455
all 10638
imp 10571 10639
+ 4020 1
= 10641 282
imp 10642 89
all 10643
imp 10644 89
imp 10645 1803
= 2657 4019
imp 10647 89
all 10648
imp 10649 89
= 2662 4404
v n26
= 184 10652
imp 10653 89
all 10654
imp 10655 89
imp 10656 2685
all 10657
all 10658
s 9651
* 10660 5
s 10661
= 2474 10662
imp 10663 89
all 10664
imp 10665 89
* 1 10662
+ 10667 282
= 17 10668
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
imp 10666 10673
imp 10674 89
imp 10675 89
imp 10659 10676
imp 10677 89
imp 10678 89
imp 262 10679
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 2790
imp 10688 89
imp 10689 89
imp 10651 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10650 10704
imp 10705 89
imp 10646 10706
imp 10707 89
imp 10708 4330
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 2892
imp 10717 89
imp 10718 89
imp 556 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 4373 10727
all 10728
imp 10729 89
imp 1197 10730
imp 10731 89
imp 10732 89
imp 2645 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
+ 17 10475
+ 51 10477
= 10742 10743
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10741 10750
all 10751
imp 9204 10752
all 10753
imp 7384 10754
spec 5682 606 6009
spec 10755 599 10756
mp 6705 10757 6009
spec 10640 1 10758
refl 606
law 10760
subst 6699 606 208 6009 10761
spec 107 208 6009
subst 201 208 606 10762 10763
mp 10567 10759 10764
spec 10563 17 10765
= 4952 8280
imp 10767 89
all 10768
imp 10769 89
+ 8285 599
= 17 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10770 10776
imp 10777 89
imp 2122 9759
all 10779
imp 10780 89
imp 10778 10781
imp 10782 89
imp 10783 89
imp 2645 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
subst 10792 606 208 6009 6009
mp 10548 10766 10793
mp 10404 6009 10794
intro 10795
gen 10796
mp 10516 10518 10797
intro 10798
dne 10799
mp 10396 10513 10800
imp 3088 2382
all 10802
all 10803
= 4952 3093
imp 10805 89
all 10806
imp 10807 89
+ 3098 599
= 17 10809
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
imp 10808 10814
imp 10815 89
imp 10816 89
imp 10804 10817
imp 10818 89
imp 10819 89
imp 262 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 9602 5132
imp 10829 89
imp 10830 89
imp 9575 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 3472 4612
all 10840
all 10841
imp 10842 10143
imp 10843 89
imp 10844 89
imp 262 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 119
imp 10839 10854
= 4230 2726
imp 10856 89
all 10857
imp 10858 89
imp 10859 1803
+ 2726 1
= 10861 2726
imp 10862 89
all 10863
imp 10864 89
+ 3194 127
= 10866 3194
= 649 4251
imp 10868 89
all 10869
imp 10870 89
+ 4256 142
= 17 10872
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 10871 10877
imp 10878 89
imp 10879 89
imp 4248 10880
imp 10881 89
imp 10882 89
imp 262 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 2787
imp 10892 89
imp 10893 89
imp 4276 10894
imp 10895 89
imp 10896 89
imp 10867 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10865 10911
imp 10912 89
imp 10860 10913
imp 10914 89
imp 3162 4313
all 10916
all 10917
= 752 3168
imp 10919 89
all 10920
imp 10921 89
+ 3173 127
= 17 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 10922 10928
imp 10929 89
imp 10930 89
imp 10918 10931
imp 10932 89
imp 10933 89
imp 262 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 5132
imp 10943 89
imp 10944 89
imp 10915 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 9340 119
imp 10953 10954
all 10955
= 4000 2663
imp 10957 89
all 10958
imp 10959 89
imp 10960 1803
+ 2663 1
= 10962 2663
imp 10963 89
all 10964
imp 10965 89
+ 2689 127
= 10967 2689
= 649 4022
imp 10969 89
all 10970
imp 10971 89
+ 4027 142
= 17 10973
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 10972 10978
imp 10979 89
imp 10980 89
imp 4018 10981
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
imp 10992 2787
imp 10993 89
imp 10994 89
imp 4047 10995
imp 10996 89
imp 10997 89
imp 10968 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 10966 11012
imp 11013 89
imp 10961 11014
imp 11015 89
imp 4541 1003
all 11017
all 11018
= 752 4547
imp 11020 89
all 11021
imp 11022 89
+ 4552 127
= 17 11024
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
imp 11023 11029
imp 11030 89
imp 11031 89
imp 11019 11032
imp 11033 89
imp 11034 89
imp 262 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 5132
imp 11044 89
imp 11045 89
imp 11016 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
imp 3198 860
all 11055
all 11056
imp 11057 9591
imp 11058 89
imp 11059 89
imp 262 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 11068 119
imp 11054 11069
all 11070
all 11071
spec 5792 599 6009
spec 11072 282 11073
spec 10956 1 11074
spec 10855 127 11075
mp 9351 11076 6009
mp 10828 11077 6009
= 6109 8998
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
spec 1395 599 6009
spec 11085 1 11086
subst 9005 1 127 11078 11087
mp 10389 10801 11088
subst 10354 10355 386 10381 11089
subst 10059 8 17 10346 11090
subst 10059 17 142 10345 11091
intro 11092
mp 4651 6009 6009
intro 11094
intro 11095
mp 9352 6009 11096
intro 11097
dne 11098
mp 4651 11093 11099
intro 11100
mp 9351 6009 6009
intro 11102
intro 11103
mp 9352 6009 11104
intro 11105
dne 11106
mp 9351 11101 11107
intro 11108
mp 9353 6009 6009
intro 11110
intro 11111
mp 9355 6009 11112
intro 11113
dne 11114
mp 9353 11109 11115
intro 11116
mp 9254 6009 6009
intro 11118
intro 11119
mp 9355 6009 11120
intro 11121
dne 11122
mp 9254 11117 11123
intro 11124
mp 9356 11125 6009
mp 10051 6009 11126
intro 11127
gen 11128
mp 9358 6009 11129
intro 11130
dne 11131
mp 10042 6009 11132
intro 11133
gen 11134
mp 9361 10034 11135
intro 11136
dne 11137
mp 8632 6009 11138
intro 11139
gen 11140
mp 9075 9200 11141
intro 11142
dne 11143
intro 11144
intro 11145
intro 11146
gen 11147
gen 11148
gen 11149
gen 11150
mp 5822 9055 11151
intro 11152
= 127 17
= 142 1
= 69 1
= 248 1
* 51 17
spec 56 17 6009
= 248 55
imp 5751 2946
imp 11161 89
imp 11162 89
imp 262 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 10804 3762
imp 11172 89
imp 11173 89
imp 262 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 10804 6669
imp 11183 89
imp 11184 89
imp 262 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 119
imp 11182 11194
imp 10842 3492
imp 11196 89
imp 11197 89
imp 262 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11206 10854
all 11207
imp 7931 1268
imp 11209 89
imp 11210 89
imp 262 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 7942 119
imp 11219 11220
all 11221
all 11222
spec 1284 142 6009
spec 11223 282 11224
spec 11208 1 11225
spec 11195 17 11226
mp 5762 11227 6009
mp 11171 11228 6009
refl 55
law 11230
subst 11160 1 17 11229 11231
subst 11157 11158 17 11159 11232
= 69 64
= 3145 606
imp 11235 89
all 11236
imp 11237 89
imp 11238 206
= 6564 606
imp 11240 89
all 11241
imp 11242 89
+ 2366 127
= 11244 2366
imp 3165 7548
imp 11246 89
imp 11247 89
imp 262 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11256 3577
imp 11257 89
imp 11258 89
imp 3193 11259
imp 11260 89
imp 11261 89
imp 11245 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11243 11276
imp 11277 89
imp 11239 11278
imp 11279 89
imp 11280 1182
spec 5716 282 6009
spec 11281 5 11282
mp 5748 11283 6009
refl 59
law 11285
subst 11234 5 51 11284 11286
subst 11156 55 17 11233 11287
subst 11155 59 17 11288 6009
intro 11289
mp 5131 6009 6009
intro 11291
intro 11292
mp 5763 6009 11293
intro 11294
dne 11295
mp 5131 11290 11296
intro 11297
mp 5762 6009 6009
intro 11299
intro 11300
mp 5763 6009 11301
intro 11302
dne 11303
mp 5762 11298 11304
intro 11305
mp 5764 6009 6009
intro 11307
intro 11308
mp 5766 6009 11309
intro 11310
dne 11311
mp 5764 11306 11312
intro 11313
mp 5748 6009 6009
intro 11315
intro 11316
mp 5766 6009 11317
intro 11318
dne 11319
mp 5748 11314 11320
intro 11321
mp 5767 11322 6009
mp 11154 6009 11323
intro 11324
gen 11325
mp 5769 6009 11326
intro 11327
dne 11328
mp 37 6009 11329
intro 11330
gen 11331
mp 5772 6009 11332
intro 11333
dne 11334
intro 11335
intro 11336
gen 11337
gen 11338
gen 11339
gen 11340
mp 5793 11153 11341
intro 11342
imp 5687 3272
imp 3142 3329
imp 11345 89
imp 11346 89
imp 2957 11347
imp 11348 89
imp 11349 89
imp 5693 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 5692 11364
imp 11365 89
imp 11344 11366
imp 11367 89
= 752 127
imp 11369 89
all 11370
imp 11371 89
imp 11372 1803
= 128 127
imp 11374 89
all 11375
imp 11376 89
= 3724 599
imp 3118 3776
imp 11379 89
imp 11380 89
imp 11378 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11377 11395
imp 11396 89
imp 11373 11397
imp 11398 89
imp 11372 206
imp 3118 3801
imp 11401 89
imp 11402 89
imp 11378 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11377 11417
imp 11418 89
imp 11400 11419
imp 11420 89
imp 11421 119
imp 11399 11422
= 649 142
imp 11424 89
all 11425
imp 11426 89
imp 11427 1803
= 143 142
imp 11429 89
all 11430
imp 11431 89
= 3443 606
imp 3749 3506
imp 11434 89
imp 11435 89
imp 11433 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11432 11450
imp 11451 89
imp 11428 11452
imp 11453 89
imp 11427 206
imp 3749 5575
imp 11456 89
imp 11457 89
imp 11433 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11432 11472
imp 11473 89
imp 11455 11474
imp 11475 89
imp 11476 119
imp 11454 11477
all 11478
= 2474 127
imp 11480 89
all 11481
imp 11482 89
imp 11483 1803
= 128 282
imp 11485 89
all 11486
imp 11487 89
= 3724 777
imp 3468 3776
imp 11490 89
imp 11491 89
imp 11489 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11488 11506
imp 11507 89
imp 11484 11508
imp 11509 89
imp 11483 206
imp 3468 3801
imp 11512 89
imp 11513 89
imp 11489 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11488 11528
imp 11529 89
imp 11511 11530
imp 11531 89
imp 11532 119
imp 11510 11533
all 11534
all 11535
spec 3827 5 6009
spec 11536 5 11537
spec 11479 1 11538
spec 11423 51 11539
mp 5714 11540 6009
spec 3854 5 6009
mp 11368 11541 11542
intro 11543
gen 11544
gen 11545
mp 5717 11343 11546
intro 11547
s 6
+ 11549 1
= 11550 127
imp 11551 89
all 11552
imp 11553 89
s 887
* 11555 5
s 11556
= 752 11557
imp 11558 89
all 11559
imp 11560 89
* 1 11557
+ 11562 127
= 17 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
imp 11561 11568
imp 11569 89
= 7 1545
imp 11571 89
all 11572
imp 11573 89
imp 11574 4349
all 11575
imp 11576 89
imp 11570 11577
imp 11578 89
imp 11579 89
imp 2645 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
imp 11588 934
all 11589
imp 11554 11590
imp 5679 11591
all 11592
+ 51 1103
= 1112 11594
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 4901 11601
all 11602
imp 328 11603
ind 5679
imp 4887 4349
all 11606
imp 11607 89
imp 4883 11608
imp 11609 89
imp 11610 89
imp 2645 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 11619 1182
imp 4068 4768
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11628 2892
imp 11629 89
imp 11630 89
imp 556 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 4887 11639
all 11640
imp 11641 89
imp 4883 11642
imp 11643 89
imp 11644 89
imp 2645 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11653 1182
all 11654
spec 4904 17 6009
spec 11655 5 11656
spec 11620 1 11657
mp 4901 11658 6009
subst 1782 1 51 11659 6340
spec 8588 51 8589
subst 934 51 1 11660 11661
intro 11662
gen 11663
intro 11664
mp 11604 11605 11665
imp 5086 2863
imp 11667 89
imp 11668 89
imp 5130 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 4652
imp 11678 89
imp 11679 89
imp 5286 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
all 11686
s 1545
* 11688 5
s 11689
= 752 11690
imp 11691 89
all 11692
imp 11693 89
* 1 11690
+ 11695 127
= 17 11696
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 11694 11701
imp 11702 89
= 7 2475
imp 11704 89
all 11705
imp 11706 89
imp 11707 4120
all 11708
imp 11709 89
imp 11703 11710
imp 11711 89
imp 11712 89
imp 2645 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
= 649 5966
imp 11722 89
all 11723
imp 11724 89
+ 5971 142
= 17 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11725 11731
imp 11732 89
imp 9059 9240
all 11734
imp 11735 89
imp 11733 11736
imp 11737 89
imp 11738 89
imp 2645 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
= 2651 1537
imp 11748 89
all 11749
imp 11750 89
imp 11751 1803
= 3145 810
imp 11753 89
all 11754
imp 11755 89
+ 3476 127
= 11757 2663
= 184 2690
imp 11759 89
all 11760
imp 11761 89
imp 11762 2685
all 11763
all 11764
* 5159 5
s 11766
= 649 11767
imp 11768 89
all 11769
imp 11770 89
* 1 11767
+ 11772 142
= 17 11773
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
imp 11771 11778
imp 11779 89
imp 11780 89
imp 11765 11781
imp 11782 89
imp 11783 89
imp 262 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 2787
imp 11793 89
imp 11794 89
imp 2717 11795
imp 11796 89
imp 11797 89
imp 11758 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 11756 11812
imp 11813 89
imp 11752 11814
imp 11815 89
imp 3870 2831
all 11817
all 11818
imp 11819 6285
imp 11820 89
imp 11821 89
imp 262 11822
imp 11823 89
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 11830 2863
imp 11831 89
imp 11832 89
imp 11816 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
imp 11841 4652
imp 11842 89
imp 11843 89
imp 11747 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 11721 11852
imp 4373 4512
all 11854
imp 11855 89
imp 1197 11856
imp 11857 89
imp 11858 89
imp 2645 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 4391 9502
all 11868
imp 11869 89
imp 2434 11870
imp 11871 89
imp 11872 89
imp 2645 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
= 4669 599
imp 11882 89
all 11883
imp 11884 89
imp 11885 1803
= 3152 2366
imp 11887 89
all 11888
imp 11889 89
= 3157 2718
imp 4714 4575
imp 11892 89
imp 11893 89
imp 11891 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11890 11908
imp 11909 89
imp 11886 11910
imp 11911 89
imp 6596 2863
imp 11913 89
imp 11914 89
imp 11912 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
imp 11923 4652
imp 11924 89
imp 11925 89
imp 11881 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11867 11934
all 11935
imp 4373 9179
all 11937
imp 11938 89
imp 1197 11939
imp 11940 89
imp 11941 89
imp 2645 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 9707 4493
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 2892
imp 11959 89
imp 11960 89
imp 556 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 4391 11969
all 11970
imp 11971 89
imp 2434 11972
imp 11973 89
imp 11974 89
imp 2645 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 9804 4642
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 4652
imp 11992 89
imp 11993 89
imp 11983 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 11950 12002
all 12003
all 12004
spec 4667 127 6009
spec 12005 17 12006
spec 11936 6 12007
spec 11853 1 12008
mp 11588 12009 6009
= 8112 1021
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
+ 2922 6028
= 12018 8678
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
+ 0 1020
= 1019 12026
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
= 8658 1021
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
= 8135 6031
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
+ 7354 6030
= 12018 12048
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 8685 12055
imp 12047 12056
= 8988 6111
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
= 9006 10405
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 9005 12071
imp 12064 12072
all 12073
+ 599 6144
+ 142 6146
= 12075 12076
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
+ 3724 6144
+ 148 6146
= 12084 12085
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 10431 12092
imp 12083 12093
all 12094
all 12095
+ 282 7445
= 12097 10445
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
+ 3083 7445
= 12105 10463
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 10461 12112
imp 12104 12113
all 12114
all 12115
all 12116
spec 5493 282 6009
spec 12117 5 12118
spec 12096 51 12119
spec 12074 1 12120
spec 12057 0 12121
imp 5979 11736
imp 12123 89
imp 12124 89
imp 2645 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
imp 12133 6038
= 649 599
imp 12135 89
all 12136
imp 12137 89
= 3926 599
imp 12139 89
all 12140
imp 12141 89
= 649 887
imp 12143 89
all 12144
imp 12145 89
= 2474 1545
imp 12147 89
all 12148
imp 12149 89
= 3602 5
imp 12151 89
all 12152
imp 12153 89
= 2474 5
imp 12155 89
all 12156
imp 12157 89
imp 12154 12158
imp 12150 12159
= 4952 17
imp 12161 89
all 12162
imp 12163 89
= 4952 5
imp 12165 89
all 12166
imp 12167 89
imp 123 12168
imp 12164 12169
all 12170
spec 140 386 6009
spec 12171 1876 12172
spec 12160 282 12173
spec 117 386 6009
mp 12146 12174 12175
mp 12142 12176 6009
mp 12138 6009 12177
spec 12134 5 12178
mp 5286 12179 6009
mp 12040 12122 12180
= 1020 5
imp 12182 89
all 12183
imp 12184 89
+ 0 6030
= 6029 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12185 12193
spec 1746 282 6009
spec 12194 1 12195
= 319 648
imp 12197 89
all 12198
imp 12199 89
= 319 650
imp 12201 89
all 12202
imp 12203 89
= 3602 606
imp 12205 89
all 12206
imp 12207 89
imp 11841 12185
imp 12208 12209
imp 12204 12210
imp 6647 12211
= 4669 142
imp 12213 89
all 12214
imp 12215 89
imp 12216 1803
= 143 2366
imp 12218 89
all 12219
imp 12220 89
= 3443 2718
imp 4714 3506
imp 12223 89
imp 12224 89
imp 12222 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12221 12239
imp 12240 89
imp 12217 12241
imp 12242 89
imp 7062 2863
imp 12244 89
imp 12245 89
imp 12243 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
= 6030 5
imp 12255 89
all 12256
imp 12257 89
imp 12254 12258
imp 2416 12259
imp 328 12260
imp 6705 12261
all 12262
= 4230 142
imp 12264 89
all 12265
imp 12266 89
imp 12267 1803
= 143 2726
imp 12269 89
all 12270
imp 12271 89
= 3443 3194
imp 4276 3506
imp 12274 89
imp 12275 89
imp 12273 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12272 12290
imp 12291 89
imp 12268 12292
imp 12293 89
imp 12294 5397
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
= 6110 5
imp 12303 89
all 12304
imp 12305 89
imp 12302 12306
imp 2815 12307
imp 328 12308
imp 7384 12309
all 12310
all 12311
spec 5675 282 6009
spec 12312 142 12313
spec 12263 386 12314
spec 12212 1 12315
mp 6475 12316 6009
spec 323 127 6009
mp 12200 12317 12318
mp 12142 12319 6009
mp 11677 12320 6009
mp 7806 12196 12321
mp 12033 12181 12322
subst 12025 6379 51 6383 12323
subst 6038 8 17 10346 12324
intro 12325
mp 11678 6009 11096
intro 12327
dne 12328
mp 4651 12326 12329
intro 12330
mp 11677 6009 6009
intro 12332
intro 12333
mp 11678 6009 12334
intro 12335
dne 12336
mp 11677 12331 12337
intro 12338
mp 11679 6009 6009
intro 12340
intro 12341
mp 11681 6009 12342
intro 12343
dne 12344
mp 11679 12339 12345
intro 12346
mp 5286 6009 6009
intro 12348
intro 12349
mp 11681 6009 12350
intro 12351
dne 12352
mp 5286 12347 12353
intro 12354
mp 11682 12355 6009
mp 12017 6009 12356
intro 12357
gen 12358
mp 11684 6009 12359
intro 12360
dne 12361
mp 8098 6009 12362
intro 12363
gen 12364
mp 11687 12010 12365
intro 12366
dne 12367
intro 12368
gen 12369
intro 12370
intro 12371
gen 12372
mp 11593 11666 12373
intro 12374
gen 12375
gen 12376
mp 5683 11548 12377
intro 12378
= 973 127
imp 12380 89
all 12381
imp 12382 89
subst 1626 17 59 6009 7143
= 973 17
imp 12385 89
all 12386
imp 12387 89
= 1020 127
imp 12389 89
all 12390
imp 12391 89
= 1020 163
imp 12393 89
all 12394
imp 12395 89
imp 12392 12396
= 6030 17
imp 12398 89
all 12399
imp 12400 89
= 6030 69
imp 12402 89
all 12403
imp 12404 89
imp 12401 12405
all 12406
spec 352 282 6009
spec 12407 5 12408
spec 12397 1 12409
imp 4138 206
imp 2754 3577
imp 12412 89
imp 12413 89
imp 3193 12414
imp 12415 89
imp 12416 89
imp 4144 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 4143 12431
imp 12432 89
imp 12411 12433
imp 12434 89
imp 12435 12185
imp 2207 89
= 4527 17
imp 12438 89
all 12439
imp 12440 89
imp 12441 206
= 25 777
imp 12443 89
all 12444
imp 12445 89
= 3083 2726
imp 4572 3692
imp 12448 89
imp 12449 89
imp 12447 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 12446 12464
imp 12465 89
imp 12442 12466
imp 12467 89
imp 12468 12258
all 12469
imp 4391 12470
imp 207 12471
imp 6647 12472
spec 5656 282 6009
spec 12473 127 12474
mp 6475 12475 6009
= 0 127
= 0 1
imp 12478 89
imp 332 12479
spec 204 0 6009
spec 12480 127 12481
mp 447 12482 6009
refl 127
law 12484
subst 5662 127 0 6009 12485
mp 12477 12483 12486
intro 12487
mp 12437 12476 12488
mp 12138 12489 6009
spec 12436 5 12490
mp 5383 12491 6009
mp 12388 12410 12492
subst 12185 59 17 12384 12493
intro 12494
mp 2862 6009 6009
intro 12496
intro 12497
mp 5395 6009 12498
intro 12499
dne 12500
mp 2862 12495 12501
intro 12502
mp 5394 6009 6009
intro 12504
intro 12505
mp 5395 6009 12506
intro 12507
dne 12508
mp 5394 12503 12509
intro 12510
mp 5396 6009 6009
intro 12512
intro 12513
mp 5398 6009 12514
intro 12515
dne 12516
mp 5396 12511 12517
intro 12518
mp 5383 6009 6009
intro 12520
intro 12521
mp 5398 6009 12522
intro 12523
dne 12524
mp 5383 12519 12525
intro 12526
mp 5399 12527 6009
mp 12383 6009 12528
intro 12529
gen 12530
mp 5401 6009 12531
intro 12532
dne 12533
mp 7788 6009 12534
intro 12535
gen 12536
mp 5404 6009 12537
intro 12538
dne 12539
intro 12540
intro 12541
intro 12542
intro 12543
gen 12544
gen 12545
gen 12546
gen 12547
mp 5676 12379 12548
intro 12549
imp 1690 510
all 12551
imp 5616 2163
all 12553
imp 5641 5600
all 12555
imp 722 12556
imp 12554 12557
imp 2213 12558
imp 5668 12559
all 12560
spec 5649 5 6009
spec 12561 1 12562
spec 5647 5 12563
mp 1612 12564 6009
mp 466 12565 6009
+ 5843 1
= 12567 127
imp 12568 89
all 12569
imp 12570 89
= 7 5843
imp 12572 89
all 12573
imp 12574 89
= 184 7354
imp 12576 89
all 12577
imp 12578 89
+ 7354 1
= 12580 5
imp 12581 89
all 12582
imp 12583 89
imp 12584 201
imp 12579 12585
= 752 5
imp 12587 89
all 12588
imp 12589 89
imp 123 12590
imp 3688 12591
all 12592
spec 140 208 6009
spec 12593 319 12594
spec 12586 17 12595
= 208 319
imp 8844 201
spec 125 208 6009
spec 12598 319 12599
mp 12597 12600 8862
mp 12575 12596 12601
= 19 127
imp 12603 89
all 12604
imp 12605 89
= 12567 18
imp 12607 89
all 12608
imp 12609 89
= 12580 1731
imp 12611 89
all 12612
imp 12613 89
+ 1731 1
= 12615 5
imp 12616 89
all 12617
imp 12618 89
imp 12619 12584
imp 12614 12620
+ 10355 1
= 12622 17
imp 12623 89
all 12624
imp 12625 89
= 12622 5
imp 12627 89
all 12628
imp 12629 89
imp 123 12630
imp 12626 12631
all 12632
spec 140 319 6009
spec 12633 8 12634
spec 12621 17 12635
= 12580 150
imp 12637 89
all 12638
imp 12639 89
imp 123 12640
imp 580 12641
+ 142 5
= 12580 12643
imp 12644 89
all 12645
imp 12646 89
imp 123 12647
imp 447 12648
all 12649
all 12642
all 12651
spec 159 51 6009
spec 12652 5 12653
spec 12650 1 12654
spec 12642 1 12655
= 0 5
imp 12657 89
= 2 17
imp 12659 89
all 12660
imp 12661 89
imp 12479 332
imp 112 12663
spec 225 0 6009
spec 12664 5 12665
spec 112 5 6009
mp 12662 12666 12667
refl 0
law 12669
subst 206 0 5 6009 12670
mp 1803 6009 12671
intro 12672
mp 12658 12668 12673
mp 328 12656 12674
spec 107 1 6009
mp 107 12675 12676
mp 12610 12636 12677
= 18 1
imp 12679 12619
spec 125 8 6009
spec 12680 17 12681
mp 1686 6009 6009
intro 12683
intro 12684
mp 1689 6009 12685
intro 12686
dne 12687
= 25 183
imp 12689 89
all 12690
imp 12691 89
= 128 386
imp 12693 89
all 12694
imp 12695 89
imp 12590 136
imp 12696 12697
imp 123 722
imp 5571 12699
all 12700
spec 140 5 6009
spec 12701 6 12702
spec 12698 17 12703
spec 117 5 6009
mp 12692 12704 12705
mp 827 12706 6009
mp 462 12688 12707
mp 216 12682 12708
mp 12606 12678 12709
mp 12571 12602 12710
intro 12711
gen 12712
mp 12552 12566 12713
spec 107 5 6009
mp 5692 12714 12715
intro 12716
intro 12717
intro 12718
gen 12719
gen 12720
mp 5657 12550 12721
intro 12722
imp 147 129
imp 3723 206
imp 12725 89
imp 12724 12726
imp 12727 89
imp 12728 89
all 12729
= 25 142
imp 12731 89
all 12732
imp 12733 89
imp 12734 364
imp 5571 206
imp 12736 89
imp 12735 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
spec 1694 5 6009
spec 12742 17 12743
imp 3864 1803
= 3443 599
imp 3118 3506
imp 12747 89
imp 12748 89
imp 12746 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 147 12763
imp 12764 89
imp 12745 12765
imp 12766 89
= 2657 127
imp 12768 89
all 12769
imp 12770 89
= 2474 599
imp 12772 89
all 12773
imp 12774 89
= 3152 142
imp 12776 89
all 12777
imp 12778 89
= 12643 127
imp 3536 206
= 2657 142
imp 12782 89
all 12783
imp 12784 89
= 2662 606
imp 3749 12414
imp 12787 89
imp 12788 89
imp 12786 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12785 12803
imp 12804 89
imp 12781 12805
imp 12806 89
imp 12807 7806
imp 12780 12808
imp 12779 12809
imp 770 12810
imp 12775 12811
imp 6475 12812
= 4952 606
imp 12814 89
all 12815
imp 12816 89
= 752 606
imp 12818 89
all 12819
imp 12820 89
= 8934 5
imp 770 206
= 3152 17
imp 12824 89
all 12825
imp 12826 89
= 3157 282
imp 3229 3577
imp 12829 89
imp 12830 89
imp 2957 12831
imp 12832 89
imp 12833 89
imp 12828 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 12827 12848
imp 12849 89
imp 12823 12850
imp 12851 89
imp 12852 12185
imp 12822 12853
imp 6568 12854
imp 12821 12855
imp 12817 12856
imp 6647 12857
all 12858
= 3145 777
imp 12860 89
all 12861
imp 12862 89
= 752 777
imp 12864 89
all 12865
imp 12866 89
= 7357 17
imp 12868 89
all 12869
imp 12870 89
= 8954 5
imp 1213 206
= 11244 282
imp 2957 11259
imp 12875 89
imp 12876 89
imp 12874 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 6568 12891
imp 12892 89
imp 12873 12893
imp 12894 89
imp 12895 12258
imp 12872 12896
imp 12871 12897
imp 12867 12898
imp 12863 12899
imp 6705 12900
all 12901
all 12902
= 649 810
imp 12904 89
all 12905
imp 12906 89
= 752 810
imp 12908 89
all 12909
imp 12910 89
= 7396 17
imp 12912 89
all 12913
imp 12914 89
imp 5596 12306
imp 5566 12916
imp 12915 12917
imp 12911 12918
imp 12907 12919
imp 7384 12920
all 12921
all 12922
all 12923
spec 5610 142 6009
spec 12924 127 12925
spec 12903 1 12926
spec 12859 17 12927
spec 12813 5 12928
mp 2465 12929 6009
mp 3536 12930 6009
imp 12785 144
imp 3442 206
imp 12933 89
imp 12932 12934
imp 12935 89
imp 12936 3999
spec 12937 1 6009
mp 12728 12938 6009
mp 2163 12931 12939
mp 12771 12940 6009
mp 12724 6009 6009
intro 12942
intro 12943
mp 12727 6009 12944
intro 12945
dne 12946
= 143 648
imp 12948 89
all 12949
imp 12950 89
= 2657 650
imp 12952 89
all 12953
imp 12954 89
= 2657 5
imp 12956 89
all 12957
imp 12958 89
imp 12158 12959
imp 12955 12960
= 3152 5
imp 12962 89
all 12963
imp 12964 89
imp 123 12965
imp 12827 12966
all 12967
spec 140 127 6009
spec 12968 386 12969
spec 12961 17 12970
spec 117 127 6009
mp 12951 12971 12972
imp 12965 12158
imp 12775 12974
spec 12171 142 12172
spec 12975 17 12976
mp 3536 12977 6009
mp 12771 12978 6009
mp 1910 12973 12979
mp 147 12947 12980
mp 129 12941 12981
mp 12767 12982 6009
mp 7788 6009 12983
intro 12984
gen 12985
mp 12730 12744 12986
intro 12987
dne 12988
intro 12989
gen 12990
intro 12991
intro 12992
intro 12993
intro 12994
gen 12995
gen 12996
gen 12997
mp 5650 12723 12998
intro 12999
imp 3392 89
all 13001
spec 3081 5 6009
imp 2930 4628
imp 13004 89
imp 13005 89
imp 262 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
all 13015
spec 3081 142 6009
= 6030 142
imp 13018 89
all 13019
imp 13020 89
= 6030 1101
imp 13022 89
all 13023
imp 13024 89
imp 13025 13021
imp 13021 13025
imp 13027 89
imp 13026 13028
imp 6698 2308
all 13030
* 282 17
= 59 13032
imp 13033 89
all 13034
imp 13035 89
imp 13036 455
imp 455 13036
imp 13038 89
imp 13037 13039
imp 13040 89
imp 2329 13041
* 599 17
= 59 13043
imp 13044 89
all 13045
imp 13046 89
imp 13047 2275
imp 2275 13047
imp 13049 89
imp 13048 13050
imp 13051 89
imp 2329 13052
all 13053
spec 2341 127 6009
spec 13054 1 13055
spec 13042 606 13056
= 6110 17
imp 13058 89
all 13059
imp 13060 89
spec 196 599 6009
= 7396 606
imp 13063 89
all 13064
imp 13065 89
= 4527 2366
imp 13067 89
all 13068
imp 13069 89
= 7436 5
imp 13071 89
all 13072
imp 13073 89
= 4527 5
imp 13075 89
all 13076
imp 13077 89
imp 13074 13078
imp 13070 13079
= 2651 17
imp 13081 89
all 13082
imp 13083 89
= 2651 5
imp 13085 89
all 13086
imp 13087 89
imp 123 13088
imp 13084 13089
all 13090
spec 140 876 6009
spec 13091 777 13092
spec 13080 599 13093
mp 11756 13094 6009
imp 3475 10143
imp 13096 89
imp 13097 89
imp 262 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
= 6146 5
imp 13107 89
all 13108
imp 13109 89
= 7436 777
imp 13111 89
all 13112
imp 13113 89
imp 13110 13114
imp 13106 13115
= 7447 5
imp 13117 89
all 13118
imp 13119 89
= 10861 17
imp 13121 89
all 13122
imp 13123 89
imp 13120 13124
imp 3045 13125
all 13126
spec 5499 777 6009
mp 7384 13128 6009
spec 13127 599 13129
spec 13116 5 13130
mp 3773 13131 6009
mp 13061 13132 6009
mp 13066 13095 13133
mp 11238 13062 13134
intro 13135
mp 7381 6009 6009
intro 13137
intro 13138
mp 7383 6009 13139
intro 13140
dne 13141
spec 7380 1 13142
mp 6698 13143 6009
mp 1605 13144 6009
subst 503 1 777 13145 6009
mp 13061 13136 13146
intro 13147
dne 13148
intro 13149
intro 13150
gen 13151
mp 13031 13057 13152
mp 13026 6009 6009
intro 13154
intro 13155
mp 13029 13153 13156
intro 13157
dne 13158
* 1101 17
= 6030 13160
imp 13161 89
all 13162
imp 13163 89
imp 13164 13025
imp 13025 13164
imp 13166 89
imp 13165 13167
imp 6698 2327
all 13169
* 13032 127
= 59 13171
imp 13172 89
all 13173
imp 13174 89
imp 13175 13036
imp 13036 13175
imp 13177 89
imp 13176 13178
imp 13179 89
imp 2345 13180
* 599 127
* 13182 17
= 59 13183
imp 13184 89
all 13185
imp 13186 89
= 59 13182
imp 13188 89
all 13189
imp 13190 89
imp 13187 13191
imp 13191 13187
imp 13193 89
imp 13192 13194
imp 13195 89
imp 2329 13196
all 13197
spec 2341 341 6009
spec 13198 5 13199
spec 13181 606 13200
= 6110 127
imp 13202 89
all 13203
imp 13204 89
= 4527 777
imp 13206 89
all 13207
imp 13208 89
spec 196 606 6009
= 7396 777
imp 13211 89
all 13212
imp 13213 89
= 4527 810
imp 13215 89
all 13216
imp 13217 89
= 2651 2366
imp 13219 89
all 13220
imp 13221 89
imp 13074 13088
imp 13222 13223
= 4669 17
imp 13225 89
all 13226
imp 13227 89
= 4669 5
imp 13229 89
all 13230
imp 13231 89
imp 123 13232
imp 13228 13233
all 13234
spec 140 1537 6009
spec 13235 777 13236
spec 13224 606 13237
mp 13218 13238 6009
imp 2725 9329
imp 13240 89
imp 13241 89
imp 262 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
= 7436 810
imp 13251 89
all 13252
imp 13253 89
imp 13110 13254
imp 13250 13255
spec 13127 606 13129
spec 13256 17 13257
mp 3749 13258 6009
mp 13205 13259 6009
mp 13214 13239 13260
mp 13209 13210 13261
intro 13262
subst 584 1 777 13145 6009
mp 13205 13263 13264
intro 13265
dne 13266
intro 13267
intro 13268
gen 13269
mp 13170 13201 13270
mp 13165 6009 6009
intro 13272
intro 13273
mp 13168 13271 13274
intro 13275
dne 13276
* 59 127
* 341 5
* 69 142
= 13280 1
* 1 1573
= 1 13160
= 13160 1
* 1244 5
* 7664 17
= 13286 1
* 1 163
* 5 161
= 13289 59
spec 7676 5 7677
refl 13288
law 13292
subst 13290 163 1573 13291 13293
* 7664 1
* 5 1103
= 13295 13296
spec 86 1 6009
spec 85 127 13298
spec 13297 5 13299
subst 13287 13288 13282 13294 13300
= 13160 6536
refl 13279
law 13303
subst 13302 341 1244 7678 13304
subst 13284 13285 13282 13301 13305
subst 13283 13279 13282 13306 13304
* 64 127
* 5 17
* 13309 1
* 5 70
= 13310 13311
spec 85 5 13298
spec 13312 127 13313
= 13280 7651
= 70 6536
spec 66 5 6009
spec 13316 1 13317
refl 13278
law 13319
subst 13315 59 64 13318 13320
subst 13281 13308 13282 13314 13321
subst 13281 13282 13279 13307 13322
= 1 13280
+ 599 282
= 13325 142
= 2474 606
imp 13327 89
all 13328
imp 13329 89
imp 13330 2207
= 6564 282
imp 13332 89
all 13333
imp 13334 89
= 11244 777
* 59 606
= 13337 17
imp 13338 89
imp 2781 13339
imp 13340 89
imp 13341 89
imp 11256 13342
imp 13343 89
imp 13344 89
imp 3468 13345
imp 13346 89
imp 13347 89
imp 13336 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
imp 13335 13362
imp 13363 89
imp 13331 13364
imp 13365 89
imp 5108 3150
= 7357 599
imp 13368 89
all 13369
imp 13370 89
+ 2726 127
= 13372 810
= 649 4547
imp 13374 89
all 13375
imp 13376 89
+ 4552 142
= 17 13378
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 13377 13383
imp 13384 89
imp 13385 89
imp 4544 13386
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
imp 13397 3235
imp 13398 89
imp 13399 89
imp 5362 13400
imp 13401 89
imp 13402 89
imp 13373 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13371 13417
imp 13418 89
imp 13367 13419
imp 13420 89
= 1338 282
imp 2930 6240
imp 13423 89
imp 13424 89
imp 262 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 3091 6669
imp 13434 89
imp 13435 89
imp 262 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
* 70 142
= 13445 127
imp 13444 13446
imp 3749 13447
imp 13433 13448
imp 13422 13449
imp 13421 13450
= 282 0
imp 11756 13452
= 9264 2366
* 59 810
= 13455 17
imp 13456 89
imp 2781 13457
imp 13458 89
imp 13459 89
imp 9289 13460
imp 13461 89
imp 13462 89
imp 3193 13463
imp 13464 89
imp 13465 89
imp 13454 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13066 13480
imp 13481 89
imp 13453 13482
imp 13483 89
+ 777 606
= 13485 599
imp 3091 6831
imp 13487 89
imp 13488 89
imp 262 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
= 2782 142
imp 13106 13498
imp 2754 13499
imp 13497 13500
imp 13486 13501
imp 13484 13502
all 13503
= 599 0
imp 13070 13505
= 9526 2726
* 59 2366
= 13508 17
imp 13509 89
imp 2781 13510
imp 13511 89
imp 13512 89
imp 9551 13513
imp 13514 89
imp 13515 89
imp 4572 13516
imp 13517 89
imp 13518 89
imp 13507 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13114 13533
imp 13534 89
imp 13506 13535
imp 13536 89
+ 810 777
= 13538 606
imp 13250 4908
imp 3229 13540
imp 3749 13541
imp 13539 13542
imp 13537 13543
all 13544
all 13545
= 2651 2726
imp 13547 89
all 13548
imp 13549 89
= 606 0
imp 13550 13551
= 10861 810
imp 13553 89
all 13554
imp 13555 89
= 10866 2663
* 59 2726
= 13558 17
imp 13559 89
imp 2781 13560
imp 13561 89
imp 13562 89
imp 10891 13563
imp 13564 89
imp 13565 89
imp 2717 13566
imp 13567 89
imp 13568 89
imp 13557 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13556 13583
imp 13584 89
imp 13552 13585
imp 13586 89
imp 2781 13338
imp 11256 13588
imp 3468 13589
imp 13336 13590
imp 13587 13591
all 13592
all 13593
all 13594
= 4669 2663
imp 13596 89
all 13597
imp 13598 89
imp 13599 3150
= 10962 2366
imp 13601 89
all 13602
imp 13603 89
= 10967 2718
imp 10992 3235
imp 13606 89
imp 13607 89
imp 4714 13608
imp 13609 89
imp 13610 89
imp 13605 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13604 13625
imp 13626 89
imp 13600 13627
imp 13628 89
imp 13397 3420
imp 5362 13630
imp 13373 13631
imp 13629 13632
all 13633
all 13634
all 13635
all 13636
imp 9777 3150
imp 4276 3238
imp 13639 89
imp 13640 89
imp 9783 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 9782 13655
imp 13656 89
imp 13638 13657
imp 13658 89
= 3083 2366
imp 3193 3421
imp 13660 13661
imp 13659 13662
all 13663
all 13664
all 13665
all 13666
all 13667
spec 3430 142 6009
spec 13668 599 13669
spec 13637 127 13670
spec 13595 282 13671
spec 13546 17 13672
spec 13504 5 13673
spec 13451 1 13674
mp 13366 13675 6009
mp 13326 13676 6009
mp 3299 13677 6009
mp 3773 13678 6009
mp 13014 13679 6009
subst 13324 13278 17 13680 13320
imp 13014 12306
= 7357 282
imp 13683 89
all 13684
imp 13685 89
= 7396 5
imp 13687 89
all 13688
imp 13689 89
imp 3045 13110
all 13691
imp 13690 13692
imp 7393 13693
spec 5560 606 6009
spec 13694 142 13695
spec 7700 606 7705
mp 6213 13697 7707
mp 6694 6009 6009
intro 13699
intro 13700
mp 6704 6009 13701
intro 13702
dne 13703
mp 6694 13698 13704
mp 7353 13696 13705
mp 13686 13706 6009
spec 13682 17 13707
mp 3299 13708 6009
subst 12306 17 13278 13681 13709
subst 12306 13278 13279 13323 13710
mp 13164 13277 13711
mp 13025 13159 13712
mp 13021 6009 13713
intro 13714
gen 13715
mp 13016 13017 13716
intro 13717
dne 13718
mp 12392 6009 13719
intro 13720
gen 13721
mp 13016 13017 13722
intro 13723
dne 13724
mp 12388 6009 13725
intro 13726
gen 13727
mp 13002 13003 13728
intro 13729
dne 13730
intro 13731
intro 13732
intro 13733
intro 13734
intro 13735
intro 13736
gen 13737
gen 13738
gen 13739
gen 13740
gen 13741
mp 5611 13000 13742
intro 13743
imp 2781 89
all 13745
spec 3081 17 6009
imp 1506 7806
imp 12388 13748
all 13749
spec 1824 127 6009
spec 13750 1 13751
spec 7810 5 13752
imp 6546 89
all 13754
imp 13755 89
imp 2960 2850
imp 13757 89
imp 13758 89
imp 262 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 5600
imp 13756 13768
spec 5503 127 6009
spec 13769 1 13770
mp 447 13771 6009
mp 2781 13772 6009
mp 2358 13753 13773
imp 2781 1506
imp 2984 13775
imp 13767 1506
imp 3142 13777
all 13778
imp 3773 5549
all 13780
all 13781
imp 12959 13782
spec 5554 127 6009
spec 13783 17 13784
mp 147 13785 6009
spec 13779 1 13786
spec 13776 5 13787
mp 2781 13788 6009
mp 3414 13789 6009
mp 371 13774 13790
mp 7778 6009 13791
intro 13792
gen 13793
mp 13746 13747 13794
intro 13795
dne 13796
intro 13797
gen 13798
intro 13799
intro 13800
gen 13801
gen 13802
mp 5561 13744 13803
intro 13804
+ 810 282
= 184 13806
imp 13807 89
all 13808
imp 13809 89
imp 13810 2685
all 13811
all 13812
s 3443
* 13814 5
s 13815
= 649 13816
imp 13817 89
all 13818
imp 13819 89
* 1 13816
+ 13821 142
= 17 13822
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
imp 13820 13827
imp 13828 89
imp 13829 89
imp 13813 13830
imp 13831 89
imp 13832 89
imp 262 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
+ 2366 599
= 184 13842
imp 13843 89
all 13844
imp 13845 89
imp 13846 2685
all 13847
all 13848
+ 777 142
s 13850
* 13851 5
s 13852
= 752 13853
imp 13854 89
all 13855
imp 13856 89
* 1 13853
+ 13858 127
= 17 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 13857 13864
imp 13865 89
imp 13866 89
imp 13849 13867
imp 13868 89
imp 13869 89
imp 262 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
imp 13878 2358
+ 2726 599
= 184 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 2685
all 13885
all 13886
+ 810 142
s 13888
* 13889 5
s 13890
= 752 13891
imp 13892 89
all 13893
imp 13894 89
* 1 13891
+ 13896 127
= 17 13897
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
imp 13895 13902
imp 13903 89
imp 13904 89
imp 13887 13905
imp 13906 89
imp 13907 89
imp 262 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13916 5600
all 13917
+ 2663 599
= 184 13919
imp 13920 89
all 13921
imp 13922 89
imp 13923 2685
all 13924
all 13925
+ 2366 142
s 13927
* 13928 5
s 13929
= 752 13930
imp 13931 89
all 13932
imp 13933 89
* 1 13930
+ 13935 127
= 17 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13934 13941
imp 13942 89
imp 13943 89
imp 13926 13944
imp 13945 89
imp 13946 89
imp 262 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13955 1708
all 13956
all 13957
imp 13014 13958
spec 5536 142 6009
spec 13959 17 13960
mp 3299 13961 6009
spec 13918 1 13962
spec 13879 5 13963
imp 598 2685
all 13965
all 13966
imp 13967 8565
imp 13968 89
imp 13969 89
imp 262 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
= 1 562
refl 143
law 13980
subst 13979 143 127 6009 13981
subst 13978 127 143 13982 6009
mp 13841 13964 13983
mp 345 6009 13984
intro 13985
gen 13986
mp 146 6009 13987
intro 13988
dne 13989
intro 13990
intro 13991
gen 13992
gen 13993
intro 13994
gen 13995
gen 13996
mp 5555 13805 13997
intro 13998
+ 777 876
= 184 14000
imp 14001 89
all 14002
imp 14003 89
imp 14004 2685
all 14005
all 14006
+ 599 648
s 14008
* 14009 5
s 14010
= 752 14011
imp 14012 89
all 14013
imp 14014 89
* 1 14011
+ 14016 127
= 17 14017
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
imp 14015 14022
imp 14023 89
imp 14024 89
imp 14007 14025
imp 14026 89
imp 14027 89
imp 262 14028
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
imp 14036 1708
all 14037
imp 5533 14038
all 14039
+ 606 0
= 184 14041
imp 14042 89
all 14043
imp 14044 89
imp 14045 2685
all 14046
all 14047
+ 282 0
s 14049
* 14050 5
s 14051
= 752 14052
imp 14053 89
all 14054
imp 14055 89
* 1 14052
+ 14057 127
= 17 14058
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 14056 14063
imp 14064 89
imp 14065 89
imp 14048 14066
imp 14067 89
imp 14068 89
imp 262 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 14077 1506
all 14078
ind 5533
imp 2170 1708
spec 2306 5 6009
spec 14081 1 14082
= 2474 2421
imp 14084 89
all 14085
imp 14086 89
+ 2426 282
= 17 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
imp 14087 14093
imp 14094 89
imp 14095 89
imp 2757 14096
imp 14097 89
imp 14098 89
imp 262 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 2781 2170
imp 14107 14108
imp 13767 119
imp 2984 14110
all 14111
spec 3418 17 6009
spec 14112 5 14113
spec 14109 1 14114
mp 3414 14115 6009
= 649 8280
imp 14117 89
all 14118
imp 14119 89
+ 8285 142
= 17 14121
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 14120 14126
imp 14127 89
imp 14128 89
imp 13967 14129
imp 14130 89
imp 14131 89
imp 262 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
subst 14140 8330 17 8888 6009
mp 3392 14116 14141
mp 119 14083 14142
intro 14143
gen 14144
mp 14079 14080 14145
+ 810 606
= 184 14147
imp 14148 89
all 14149
imp 14150 89
imp 14151 2685
all 14152
all 14153
+ 606 282
s 14155
* 14156 5
s 14157
= 752 14158
imp 14159 89
all 14160
imp 14161 89
* 1 14158
+ 14163 127
= 17 14164
imp 14165 89
all 14166
imp 14167 89
imp 14168 89
imp 14162 14169
imp 14170 89
imp 14171 89
imp 14154 14172
imp 14173 89
imp 14174 89
imp 262 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
s 148
* 14184 1
= 5 14185
imp 14186 89
imp 14183 14187
imp 14188 89
imp 14189 89
all 14190
s 1286
= 184 14192
imp 14193 89
all 14194
imp 14195 89
imp 14196 2685
all 14197
all 14198
s 1298
* 14200 5
s 14201
= 752 14202
imp 14203 89
all 14204
imp 14205 89
* 1 14202
+ 14207 127
= 17 14208
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
imp 14206 14213
imp 14214 89
imp 14215 89
imp 14199 14216
imp 14217 89
imp 14218 89
imp 262 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
s 14147
= 184 14228
imp 14229 89
all 14230
imp 14231 89
imp 14232 2685
all 14233
all 14234
s 14156
* 14236 5
s 14237
= 752 14238
imp 14239 89
all 14240
imp 14241 89
* 1 14238
+ 14243 127
= 17 14244
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 14242 14249
imp 14250 89
imp 14251 89
imp 14235 14252
imp 14253 89
imp 14254 89
imp 262 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
+ 2366 777
= 184 14264
imp 14265 89
all 14266
imp 14267 89
imp 14268 2685
all 14269
all 14270
* 14192 5
s 14272
= 752 14273
imp 14274 89
all 14275
imp 14276 89
* 1 14273
+ 14278 127
= 17 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 14277 14284
imp 14285 89
imp 14286 89
imp 14271 14287
imp 14288 89
imp 14289 89
imp 262 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
s 3083
* 14299 1
= 5 14300
imp 14301 89
imp 14298 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 14263 14307
spec 3402 150 6009
spec 14308 1 14309
+ 127 6
s 150
+ 142 183
= 14313 1
+ 5 127
+ 51 14315
= 1 14184
= 14184 1
+ 14315 51
+ 2514 51
= 14320 1
+ 5 10355
+ 17 319
+ 51 25
= 14323 14324
+ 127 8
+ 5 128
= 14326 14327
all 14328
spec 34 5 6009
spec 14329 51 14330
spec 14325 127 14331
+ 5 8867
+ 17 6602
= 14334 25
refl 14333
law 14336
subst 14335 8867 10355 10361 14337
+ 2514 1
+ 17 143
= 14339 14340
= 174 14326
all 14342
spec 23 5 6009
spec 14343 127 14344
spec 14341 51 14345
subst 14321 14333 14322 14338 14346
subst 14321 14322 14316 14332 14347
s 14315
= 1 14320
+ 14315 0
s 14351
+ 2514 0
s 14353
= 14354 208
add0 14315
law 14356
refl 14352
law 14358
subst 14355 14351 14315 14357 14359
addS 14315 0
law 14361
subst 14321 14352 14349 14360 14362
refl 14319
law 14364
subst 14350 14319 14349 14363 14365
= 14184 208
spec 10359 5 10360
refl 14312
law 14369
subst 14367 150 14315 14368 14370
subst 14318 14349 14319 14366 14371
subst 14318 14319 14316 14348 14372
subst 14317 14312 14316 14373 14370
+ 127 5843
+ 142 7354
= 14376 1
+ 51 150
+ 51 148
= 14379 319
refl 14378
law 14381
subst 14380 150 14315 14368 14382
+ 142 319
+ 51 143
= 14384 14385
+ 282 8
+ 5 2657
= 14387 14388
all 14389
spec 34 127 6009
spec 14390 51 14391
spec 14386 5 14392
subst 14377 14378 14316 14383 14393
= 14313 143
refl 14311
law 14396
subst 14395 6 5843 8344 14397
subst 14314 14375 14316 14394 14398
subst 14314 14316 14312 14374 14399
subst 14140 14311 14312 14400 6009
mp 14227 14310 14401
subst 1606 5 14185 6009 8580
* 1 14184
* 5 14299
= 14405 1
+ 6536 7651
+ 1 14407
* 14299 5
= 1 14409
= 14409 1
+ 51 2514
* 14412 1
+ 127 282
+ 51 14414
* 14415 5
= 14416 1
* 2514 1
+ 55 14418
* 14414 5
+ 248 14420
= 14421 1
+ 1 14418
+ 5 14420
= 14424 8
= 14420 1
+ 70 1103
+ 163 924
= 14428 1
+ 6536 1103
+ 1573 924
+ 1573 1
= 14431 14432
* 1 282
= 926 14434
spec 66 142 6009
spec 14435 1 14436
refl 14430
law 14438
subst 14433 1103 7651 14437 14439
+ 1 924
= 14428 14441
refl 14427
law 14443
subst 14442 70 6536 8184 14444
subst 14429 14430 14407 14440 14445
* 14414 1
+ 341 926
= 14447 14448
* 12643 1
+ 1103 59
= 14450 14451
all 14452
spec 80 17 6009
spec 14453 142 14454
spec 14449 1 14455
subst 14426 14427 14407 14446 14456
refl 14423
law 14458
subst 14425 14418 14407 14457 14459
+ 1 14420
= 14421 14461
refl 14419
law 14463
subst 14462 55 1 8034 14464
subst 14422 14423 14408 14460 14465
* 14415 1
+ 55 14447
= 14467 14468
* 5843 1
+ 55 59
= 14470 14471
all 14472
spec 80 51 6009
spec 14473 2514 14474
spec 14469 1 14475
subst 14417 14419 14408 14466 14476
= 14409 64
= 14299 1
+ 14414 51
= 14480 1
+ 51 142
+ 17 14482
+ 127 319
+ 51 128
= 14484 14485
+ 142 8
+ 5 143
= 14487 14488
all 14489
spec 34 17 6009
spec 14490 51 14491
spec 14486 142 14492
+ 127 7467
= 14494 128
+ 1 282
= 2657 14496
spec 15 142 6009
spec 14497 51 14498
refl 14334
law 14500
subst 14495 6602 14482 14499 14501
+ 14414 1
+ 127 2657
= 14503 14504
+ 12643 1
= 14506 14487
all 14507
spec 23 17 6009
spec 14508 142 14509
spec 14505 51 14510
subst 14481 14334 14483 14502 14511
subst 14481 14483 14412 14493 14512
s 2514
= 1 14480
+ 14414 0
s 14516
= 14517 208
add0 2514
law 14519
refl 14354
law 14521
subst 14518 14353 2514 14520 14522
addS 2514 0
law 14524
subst 14481 14354 14514 14523 14525
refl 14320
law 14527
subst 14515 14320 14514 14526 14528
= 14299 208
spec 14497 17 14498
refl 14184
law 14532
subst 14530 148 2514 14531 14533
subst 14479 14514 14320 14529 14534
subst 14479 14320 14412 14513 14535
refl 14185
law 14537
subst 14478 14184 14412 14536 14538
subst 14411 14413 14408 14477 14539
subst 14410 14185 14408 14540 14538
* 1 14412
* 5 14415
= 14543 1
* 1 2514
+ 52 14545
* 5 51
* 5 14414
+ 14547 14548
= 14549 1
+ 1 14545
+ 5 14548
= 14552 8
* 5 128
+ 1573 59
= 14554 14555
spec 74 1 6009
spec 73 17 14557
spec 14556 142 14558
refl 14551
law 14560
subst 14553 14545 14407 14559 14561
+ 1 14548
= 14549 14563
spec 53 1 6009
refl 14546
law 14566
subst 14564 52 1 14565 14567
subst 14550 14551 14408 14562 14568
* 5 319
+ 14547 59
= 14570 14571
spec 73 51 14557
spec 14572 2514 14573
subst 14544 14546 14408 14569 14574
= 14405 59
refl 14404
law 14577
subst 14576 14184 14412 14536 14578
subst 14406 14542 14408 14575 14579
subst 14406 14408 14185 14541 14580
= 926 69
imp 14582 89
all 14583
imp 14584 89
imp 7788 14585
= 973 69
imp 14587 89
all 14588
imp 14589 89
imp 12388 14590
all 14591
spec 352 127 6009
spec 14592 1 14593
spec 14586 14184 14594
imp 14298 5600
spec 14596 1 6009
mp 14183 14597 6009
mp 2358 14595 14598
subst 5600 14404 14185 14581 14599
subst 5600 14185 5 14403 14600
intro 14601
mp 14186 6009 6009
intro 14603
intro 14604
mp 14188 6009 14605
intro 14606
dne 14607
mp 14186 14602 14608
intro 14609
mp 14183 6009 6009
intro 14611
intro 14612
mp 14188 6009 14613
intro 14614
dne 14615
mp 14183 14610 14616
intro 14617
mp 14189 14618 6009
mp 7778 6009 14619
intro 14620
gen 14621
mp 14191 14402 14622
intro 14623
dne 14624
intro 14625
gen 14626
intro 14627
gen 14628
mp 14040 14146 14629
intro 14630
gen 14631
gen 14632
mp 5537 13999 14633
intro 14634
mp 328 8487 6009
= 17 58
imp 14637 89
imp 3045 14638
imp 14639 89
imp 14640 89
all 14641
imp 8517 2685
all 14643
all 14644
imp 14645 8536
imp 14646 89
imp 14647 89
imp 262 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
spec 3402 1 6009
spec 3401 5 14657
subst 13978 17 208 6009 6009
mp 14656 14658 14659
spec 2086 1 6009
= 1101 1
subst 1626 17 58 6009 7143
= 1101 64
subst 14664 127 6 6009 7686
subst 14662 58 17 14663 14665
mp 342 14661 14666
intro 14667
intro 14668
mp 14637 6009 6009
intro 14670
intro 14671
mp 14639 6009 14672
intro 14673
dne 14674
mp 14637 14669 14675
intro 14676
mp 3045 6009 6009
intro 14678
intro 14679
mp 14639 6009 14680
intro 14681
dne 14682
mp 3045 14677 14683
intro 14684
mp 14640 14685 6009
mp 2088 6009 14686
intro 14687
gen 14688
mp 14642 14660 14689
intro 14690
dne 14691
mp 345 6009 14692
intro 14693
gen 14694
mp 8486 14636 14695
intro 14696
dne 14697
intro 14698
intro 14699
gen 14700
gen 14701
mp 5504 14635 14702
intro 14703
= 128 183
imp 14705 89
all 14706
imp 14707 89
imp 1708 14708
imp 3378 14709
all 14710
imp 5497 14711
all 14712
= 25 0
imp 14714 89
all 14715
imp 14716 89
imp 1506 14717
imp 3365 14718
all 14719
ind 5497
= 70 51
imp 14722 89
all 14723
imp 14724 89
spec 2014 5 6009
mp 1612 14726 6009
spec 3366 1 6009
mp 3365 14728 6009
subst 1708 1 51 14729 6009
mp 14725 14727 14730
intro 14731
dne 14732
intro 14733
intro 14734
gen 14735
mp 14720 14721 14736
imp 1541 2685
all 14738
all 14739
imp 14740 1561
imp 14741 89
imp 14742 89
imp 262 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
= 5 391
imp 14752 89
imp 2781 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
imp 14751 14758
spec 3402 5 6009
spec 14759 1 14760
mp 3378 14761 6009
= 143 386
imp 14763 89
all 14764
imp 14765 89
= 1103 386
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 722 12959
imp 12785 14772
spec 12968 17 12969
spec 14773 183 14774
imp 5600 12785
imp 2781 14776
spec 14777 1 6009
mp 3392 14778 6009
= 1103 8279
imp 14780 89
all 14781
imp 14782 89
imp 14783 2358
imp 2358 14783
imp 14785 89
imp 14784 14786
= 59 648
imp 14788 89
all 14789
imp 14790 89
imp 14791 1182
imp 455 14792
all 14793
= 59 650
imp 14795 89
all 14796
imp 14797 89
imp 14798 1182
imp 371 14799
all 14800
* 648 17
= 59 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 371
imp 371 14806
imp 14808 89
imp 14807 14809
imp 14810 89
imp 14801 14811
= 59 876
imp 14813 89
all 14814
imp 14815 89
imp 14816 1182
imp 371 14817
all 14818
* 650 17
= 59 14820
imp 14821 89
all 14822
imp 14823 89
imp 14824 371
imp 371 14824
imp 14826 89
imp 14825 14827
imp 14828 89
imp 14819 14829
all 14830
spec 2353 183 6009
spec 14831 1 14832
spec 14812 127 14833
= 926 648
imp 14835 89
all 14836
imp 14837 89
subst 14798 1 142 8164 6009
mp 14838 6009 14839
intro 14840
dne 14841
intro 14842
intro 14843
gen 14844
mp 14794 14834 14845
mp 14784 6009 6009
intro 14847
intro 14848
mp 14787 14846 14849
intro 14850
dne 14851
subst 5600 5 3393 6009 6009
mp 14783 14852 14853
mp 2358 14779 14854
mp 147 14775 14855
spec 117 17 6009
mp 12696 14856 14857
mp 14766 6009 14858
intro 14859
= 183 0
imp 14861 89
imp 207 12959
imp 5600 14863
spec 1583 127 6009
spec 14864 183 14865
mp 14770 14866 6009
nz 17
law 14868
mp 14862 14867 14869
mp 14766 6009 14870
intro 14871
mp 14771 14860 14872
intro 14873
dne 14874
intro 14875
mp 3394 6009 6009
intro 14877
intro 14878
mp 3396 6009 14879
intro 14880
dne 14881
mp 3394 14876 14882
intro 14883
mp 3392 6009 6009
intro 14885
intro 14886
mp 3396 6009 14887
intro 14888
dne 14889
mp 3392 14884 14890
intro 14891
mp 3397 14892 6009
mp 14766 6009 14893
intro 14894
gen 14895
mp 3399 14762 14896
intro 14897
dne 14898
intro 14899
intro 14900
gen 14901
intro 14902
gen 14903
mp 14713 14737 14904
intro 14905
gen 14906
mp 5500 14704 14907
intro 14908
+ 2922 971
= 14910 5480
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
+ 2922 973
= 5479 14918
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
+ 1297 1018
+ 1346 1020
= 14926 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
+ 1346 1018
= 14935 8659
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
= 14926 8659
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14942 14949
imp 14934 14950
+ 14155 6028
= 14952 8136
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
= 14952 8678
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 8685 14966
imp 14959 14967
all 14968
+ 127 6110
= 10397 14970
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
= 10397 8998
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
imp 9005 14984
imp 14977 14985
all 14986
all 14987
spec 1099 142 6009
spec 14988 150 14989
spec 14969 18 14990
spec 14951 25 14991
+ 599 1018
+ 282 1020
= 14993 14994
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
+ 8954 1018
+ 8934 1020
= 15002 15003
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 15001 15010
+ 606 6028
= 15012 8136
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
+ 606 17
+ 15020 6028
+ 1731 6030
= 15021 15022
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
imp 15019 15029
all 15030
+ 148 6108
+ 1731 6110
= 15032 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
imp 14977 15040
all 15041
all 15042
spec 1743 142 6009
spec 15043 127 15044
spec 15031 17 15045
spec 15011 5 15046
mp 1421 15047 6009
mp 14925 14992 15048
+ 2514 1018
+ 2516 1020
= 15050 15051
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 8120 15058
= 8966 8136
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
+ 17 282
+ 15067 6028
+ 2516 6030
= 15068 15069
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15066 15076
all 15077
+ 2514 6108
+ 2516 6110
= 15079 15080
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 14977 15087
all 15088
all 15089
spec 2533 142 6009
spec 15090 5 15091
spec 15078 1 15092
spec 15059 17 15093
mp 1430 15094 6009
mp 14917 15049 15095
intro 15096
intro 15097
gen 15098
gen 15099
gen 15100
gen 15101
gen 15102
mp 5494 14909 15103
intro 15104
+ 3874 1
= 15106 282
imp 15107 89
all 15108
imp 15109 89
imp 15110 1803
= 2657 2650
imp 15112 89
all 15113
imp 15114 89
= 2662 3202
= 184 4249
imp 15117 89
all 15118
imp 15119 89
imp 15120 2685
all 15121
all 15122
s 2690
* 15124 5
s 15125
= 2474 15126
imp 15127 89
all 15128
imp 15129 89
* 1 15126
+ 15131 282
= 17 15132
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
imp 15130 15137
imp 15138 89
imp 15139 89
imp 15123 15140
imp 15141 89
imp 15142 89
imp 262 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 15151 2790
imp 15152 89
imp 15153 89
imp 15116 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
imp 15115 15168
imp 15169 89
imp 15111 15170
imp 15171 89
imp 15172 4330
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
imp 15180 2892
imp 15181 89
imp 15182 89
imp 556 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 11574 15191
all 15192
imp 15193 89
imp 11570 15194
imp 15195 89
imp 15196 89
imp 2645 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
imp 880 5460
all 15206
all 15207
imp 15208 1198
imp 15209 89
imp 15210 89
imp 262 15211
imp 15212 89
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 15205 15219
all 15220
imp 5476 15221
all 15222
imp 13756 1803
= 2657 0
imp 15225 89
all 15226
imp 15227 89
= 2662 0
= 2474 249
imp 15230 89
all 15231
imp 15232 89
+ 254 282
= 17 15234
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
imp 15233 15239
imp 15240 89
imp 15241 89
imp 3020 15242
imp 15243 89
imp 15244 89
imp 262 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
imp 15253 2790
imp 15254 89
imp 15255 89
imp 15229 15256
imp 15257 89
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 15228 15270
imp 15271 89
imp 15224 15272
imp 15273 89
imp 15274 4768
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 2892
imp 15283 89
imp 15284 89
imp 556 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
imp 4887 15293
all 15294
imp 15295 89
imp 4883 15296
imp 15297 89
imp 15298 89
imp 2645 15299
imp 15300 89
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
all 15305
imp 15306 89
imp 266 8440
all 15308
all 15309
imp 15310 1170
imp 15311 89
imp 15312 89
imp 262 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 15307 15321
all 15322
ind 5476
imp 266 5460
all 15325
all 15326
imp 15327 1170
imp 15328 89
imp 15329 89
imp 262 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 15274 4330
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15346 2892
imp 15347 89
imp 15348 89
imp 556 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
imp 4887 15357
all 15358
imp 15359 89
imp 4883 15360
imp 15361 89
imp 15362 89
imp 2645 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 1182
imp 15307 1182
all 15373
spec 4904 0 6009
spec 15374 5 15375
spec 15372 1 15376
mp 15307 15377 6009
subst 1782 1 51 15378 6340
spec 317 6 6009
subst 15338 51 1 15379 15380
intro 15381
gen 15382
mp 15323 15324 15383
imp 4735 4101
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 15392 2892
imp 15393 89
imp 15394 89
imp 556 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
imp 4208 15403
all 15404
imp 15405 89
imp 1560 15406
imp 15407 89
imp 15408 89
imp 2645 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
all 15418
imp 4297 4493
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 15427 2892
imp 15428 89
imp 15429 89
imp 556 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
all 15436
imp 15437 89
imp 2163 15438
all 15439
imp 15440 89
imp 766 15441
imp 15442 89
imp 15443 89
imp 2645 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 4068 4330
imp 15456 89
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
all 15461
imp 15462 89
imp 15463 2892
imp 15464 89
imp 15465 89
imp 556 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 2163 15474
all 15475
imp 15476 89
imp 766 15477
imp 15478 89
imp 15479 89
imp 2645 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
all 15491
spec 4368 5 6009
spec 15492 17 15493
spec 15455 6 15494
imp 1541 8716
all 15496
all 15497
= 649 1547
imp 15499 89
all 15500
imp 15501 89
+ 1552 142
= 17 15503
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
imp 15502 15508
imp 15509 89
imp 15510 89
imp 15498 15511
imp 15512 89
imp 15513 89
imp 262 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
s 2475
* 15523 5
s 15524
= 752 15525
imp 15526 89
all 15527
imp 15528 89
* 1 15525
+ 15530 127
= 17 15531
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
imp 15529 15536
imp 15537 89
= 7 5964
imp 15539 89
all 15540
imp 15541 89
imp 15542 15438
all 15543
imp 15544 89
imp 15538 15545
imp 15546 89
imp 15547 89
imp 2645 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
all 15557
imp 4068 9221
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 15566 2892
imp 15567 89
imp 15568 89
imp 556 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 2163 15577
all 15578
imp 15579 89
imp 766 15580
imp 15581 89
imp 15582 89
imp 2645 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
all 15589
imp 15590 89
imp 15591 89
all 15592
imp 15593 89
imp 4460 4330
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
imp 15602 2892
imp 15603 89
imp 15604 89
imp 556 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
all 15611
imp 15612 89
imp 2163 15613
all 15614
imp 15615 89
imp 766 15616
imp 15617 89
imp 15618 89
imp 2645 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
all 15628
imp 15629 89
all 15630
spec 4368 17 6009
spec 15631 127 15632
spec 15594 286 15633
imp 2470 8757
all 15635
all 15636
imp 15637 2491
imp 15638 89
imp 15639 89
imp 262 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
= 649 5061
imp 15649 89
all 15650
imp 15651 89
+ 5066 142
= 17 15653
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
imp 15652 15658
imp 15659 89
imp 4460 9483
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
imp 15668 2892
imp 15669 89
imp 15670 89
imp 556 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
imp 9365 15679
all 15680
imp 15681 89
imp 15660 15682
imp 15683 89
imp 15684 89
imp 2645 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
all 15691
imp 15692 89
= 4527 2466
imp 15694 89
all 15695
imp 15696 89
imp 15697 1803
+ 2727 127
= 15699 2726
= 649 4968
imp 15701 89
all 15702
imp 15703 89
+ 4973 142
= 17 15705
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
imp 15704 15710
imp 15711 89
imp 15712 89
imp 4965 15713
imp 15714 89
imp 15715 89
imp 262 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
all 15722
imp 15723 89
imp 15724 2787
imp 15725 89
imp 15726 89
imp 4572 15727
imp 15728 89
imp 15729 89
imp 15700 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 13209 15744
imp 15745 89
imp 15698 15746
imp 15747 89
imp 3542 4751
all 15749
all 15750
imp 15751 7094
imp 15752 89
imp 15753 89
imp 262 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
imp 15762 2863
imp 15763 89
imp 15764 89
imp 15748 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 15773 4652
imp 15774 89
imp 15775 89
imp 15693 15776
imp 15777 89
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
all 15782
s 5964
* 15784 5
s 15785
= 752 15786
imp 15787 89
all 15788
imp 15789 89
* 1 15786
+ 15791 127
= 17 15792
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
imp 15790 15797
imp 15798 89
= 7 4945
imp 15800 89
all 15801
imp 15802 89
imp 15803 15577
all 15804
imp 15805 89
imp 15799 15806
imp 15807 89
imp 15808 89
imp 2645 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 9160 9740
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
imp 15825 2892
imp 15826 89
imp 15827 89
imp 556 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 10255 15836
all 15837
imp 15838 89
imp 3889 15839
imp 15840 89
imp 15841 89
imp 2645 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
= 2651 2650
imp 15851 89
all 15852
imp 15853 89
imp 15854 1803
+ 3202 127
= 15856 2663
= 649 15126
imp 15858 89
all 15859
imp 15860 89
+ 15131 142
= 17 15862
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
imp 15861 15867
imp 15868 89
imp 15869 89
imp 15123 15870
imp 15871 89
imp 15872 89
imp 262 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 15881 2787
imp 15882 89
imp 15883 89
imp 2717 15884
imp 15885 89
imp 15886 89
imp 15857 15887
imp 15888 89
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 9258 15901
imp 15902 89
imp 15855 15903
imp 15904 89
imp 3612 4313
all 15906
all 15907
imp 15908 7122
imp 15909 89
imp 15910 89
imp 262 15911
imp 15912 89
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
imp 15919 2863
imp 15920 89
imp 15921 89
imp 15905 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 4652
imp 15931 89
imp 15932 89
imp 15850 15933
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
imp 15938 89
all 15939
imp 15940 89
imp 15817 15941
imp 4373 15679
all 15943
imp 15944 89
imp 1197 15945
imp 15946 89
imp 15947 89
imp 2645 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 9450 10604
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
imp 15964 2892
imp 15965 89
imp 15966 89
imp 556 15967
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
all 15973
imp 15974 89
imp 4391 15975
all 15976
imp 15977 89
imp 2434 15978
imp 15979 89
imp 15980 89
imp 2645 15981
imp 15982 89
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
all 15987
imp 15988 89
imp 2927 4084
all 15990
all 15991
imp 15992 4628
imp 15993 89
imp 15994 89
imp 262 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 16003 2863
imp 16004 89
imp 16005 89
imp 11912 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 4652
imp 16015 89
imp 16016 89
imp 15989 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
imp 15956 16025
all 16026
spec 12005 142 12006
spec 16027 386 16028
spec 15942 1 16029
mp 15556 16030 6009
imp 5960 10075
all 16032
all 16033
= 4952 5966
imp 16035 89
all 16036
imp 16037 89
+ 5971 599
= 17 16039
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
imp 16038 16044
imp 16045 89
imp 16046 89
imp 16034 16047
imp 16048 89
imp 16049 89
imp 262 16050
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 5056 10116
all 16059
all 16060
= 3145 5061
imp 16062 89
all 16063
imp 16064 89
+ 5066 606
= 17 16066
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
imp 16065 16071
imp 16072 89
imp 16073 89
imp 16061 16074
imp 16075 89
imp 16076 89
imp 262 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
imp 3870 10173
all 16086
all 16087
imp 16088 6285
imp 16089 89
imp 16090 89
imp 262 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
* 127 876
+ 17 13182
* 606 142
+ 127 16102
= 16103 1
+ 127 13182
+ 142 16102
= 16106 1
+ 127 8346
* 142 1537
= 1 16109
= 16109 1
+ 51 599
* 127 16112
+ 51 606
* 142 16114
= 16115 1
+ 6349 8346
* 142 606
+ 7149 16118
+ 1 16118
= 16119 16120
spec 53 127 6009
refl 16117
law 16123
subst 16121 6349 127 16122 16124
* 142 319
+ 7149 1103
= 16126 16127
* 282 8
+ 924 926
= 16129 16130
all 16131
spec 74 127 6009
spec 16132 51 16133
spec 16128 599 16134
subst 16116 16117 16108 16125 16135
= 16109 1103
= 1537 1
+ 599 51
+ 1 606
= 6564 16140
spec 15 599 6009
spec 16141 51 16142
+ 606 51
= 1 16144
= 16144 1
+ 599 0
s 16147
s 14041
= 16149 208
add0 599
law 16151
refl 16148
law 16153
subst 16150 16147 599 16152 16154
addS 599 0
law 16156
subst 16146 16148 876 16155 16157
refl 16139
law 16159
subst 16145 16139 876 16158 16160
subst 16138 16139 16112 16143 16161
refl 16100
law 16163
subst 16137 876 16112 16162 16164
subst 16111 16113 16108 16136 16165
subst 16110 16100 16108 16166 16164
= 16106 143
* 1 606
= 1020 16169
spec 66 599 6009
spec 16170 127 16171
refl 16105
law 16173
subst 16168 13182 8346 16172 16174
subst 16107 16108 16100 16167 16175
+ 1 16102
= 16103 16177
= 12643 1
= 12643 143
= 4952 876
imp 16181 89
all 16182
imp 16183 89
= 3145 1537
imp 16185 89
all 16186
imp 16187 89
imp 15930 206
imp 16188 16189
imp 2416 4084
all 16191
all 16192
imp 16193 2770
imp 16194 89
imp 16195 89
imp 262 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
imp 16204 2863
imp 16205 89
imp 16206 89
imp 12243 16207
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
all 16213
imp 16214 89
imp 16215 206
imp 12441 16216
all 16217
imp 12302 206
imp 13084 16219
all 16220
all 16221
spec 5410 282 6009
spec 16222 599 16223
spec 16218 650 16224
spec 16190 1 16225
spec 107 650 6009
mp 16184 16226 16227
mp 15773 16228 6009
refl 128
law 16230
subst 16180 1 0 16229 16231
subst 16179 8884 127 10368 16232
= 18 13
= 4952 5061
imp 16235 89
all 16236
imp 16237 89
+ 5066 599
= 17 16239
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
imp 16238 16244
imp 16245 89
imp 16246 15682
imp 16247 89
imp 16248 89
imp 2645 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 6854 15839
imp 16258 89
imp 16259 89
imp 2645 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 6284 15839
imp 16269 89
imp 16270 89
imp 2645 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
imp 16279 2170
imp 16268 16280
imp 10273 15975
all 16282
imp 16283 89
imp 3561 16284
imp 16285 89
imp 16286 89
imp 2645 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
imp 7093 16284
imp 16296 89
imp 16297 89
imp 2645 16298
imp 16299 89
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 16306 119
imp 16295 16307
all 16308
* 5 4404
s 16310
+ 16311 1
= 16312 288
imp 16313 89
all 16314
imp 16315 89
+ 293 16310
= 142 16317
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
imp 16316 16322
imp 16323 89
imp 281 16324
imp 2815 16325
all 16326
all 16327
imp 16328 2850
imp 16329 89
imp 16330 89
imp 262 16331
imp 16332 89
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
all 16337
imp 16338 89
imp 16339 2863
imp 16340 89
imp 16341 89
imp 9707 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 16350 2892
imp 16351 89
imp 16352 89
imp 556 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
imp 3999 16361
all 16362
imp 16363 89
imp 1267 16364
imp 16365 89
imp 16366 89
imp 2645 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 1231 16364
imp 16376 89
imp 16377 89
imp 2645 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
all 16384
imp 16385 89
imp 16386 119
imp 16375 16387
all 16388
all 16389
imp 9943 4101
imp 16391 89
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
all 16396
imp 16397 89
imp 16398 2892
imp 16399 89
imp 16400 89
imp 556 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 3999 16409
all 16410
imp 16411 89
imp 1267 16412
imp 16413 89
imp 16414 89
imp 2645 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
imp 1231 16412
imp 16424 89
imp 16425 89
imp 2645 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 16434 119
imp 16423 16435
all 16436
all 16437
all 16438
spec 5323 282 6009
spec 16439 599 16440
spec 16390 650 16441
spec 16309 5 16442
spec 16281 127 16443
mp 15693 16444 6009
mp 16257 16445 6009
refl 8
law 16447
subst 16234 5 127 16446 16448
subst 12679 128 127 16233 16449
subst 2397 8 127 16450 6009
refl 16101
law 16452
subst 16178 17 127 16451 16453
subst 16104 16105 16100 16176 16454
s 4945
* 16456 5
s 16457
= 2474 16458
imp 16459 89
all 16460
imp 16461 89
* 1 16458
+ 16463 282
= 17 16464
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
imp 16462 16469
imp 16470 89
= 7 3874
imp 16472 89
all 16473
imp 16474 89
imp 16475 15679
all 16476
imp 16477 89
imp 16471 16478
imp 16479 89
imp 16480 89
imp 2645 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
= 3145 16458
imp 16490 89
all 16491
imp 16492 89
+ 16463 606
= 17 16494
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
imp 16493 16499
imp 16500 89
imp 5227 9483
imp 16502 89
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
all 16507
imp 16508 89
imp 16509 2892
imp 16510 89
imp 16511 89
imp 556 16512
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16475 16520
all 16521
imp 16522 89
imp 16501 16523
imp 16524 89
imp 16525 89
imp 2645 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
s 3874
* 16535 5
s 16536
= 4527 16537
imp 16538 89
all 16539
imp 16540 89
* 1 16537
+ 16542 777
= 17 16543
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
imp 16541 16548
imp 16549 89
= 7 3546
imp 16551 89
all 16552
imp 16553 89
+ 4966 1
= 16555 282
imp 16556 89
all 16557
imp 16558 89
imp 16559 1803
= 2657 4545
imp 16561 89
all 16562
imp 16563 89
= 2662 4249
= 184 9659
imp 16566 89
all 16567
imp 16568 89
imp 16569 2685
all 16570
all 16571
s 9112
* 16573 5
s 16574
= 2474 16575
imp 16576 89
all 16577
imp 16578 89
* 1 16575
+ 16580 282
= 17 16581
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
imp 16579 16586
imp 16587 89
imp 16588 89
imp 16572 16589
imp 16590 89
imp 16591 89
imp 262 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
all 16598
imp 16599 89
imp 16600 2790
imp 16601 89
imp 16602 89
imp 16565 16603
imp 16604 89
imp 16605 89
all 16606
imp 16607 89
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
all 16615
imp 16616 89
imp 16564 16617
imp 16618 89
imp 16560 16619
imp 16620 89
imp 16621 9740
imp 16622 89
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 16629 2892
imp 16630 89
imp 16631 89
imp 556 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
imp 16554 16640
all 16641
imp 16642 89
imp 16550 16643
imp 16644 89
imp 16645 89
imp 2645 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
all 16652
imp 16653 89
= 4952 16537
imp 16655 89
all 16656
imp 16657 89
+ 16542 599
= 17 16659
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
imp 16658 16664
imp 16665 89
imp 16554 15836
all 16667
imp 16668 89
imp 16666 16669
imp 16670 89
imp 16671 89
imp 2645 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
all 16678
imp 16679 89
= 282 8113
imp 16279 16681
imp 16680 16682
imp 16654 16683
s 3546
* 16685 5
s 16686
= 2651 16687
imp 16688 89
all 16689
imp 16690 89
* 1 16687
+ 16692 810
= 17 16693
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
imp 16691 16698
imp 16699 89
= 7 3616
imp 16701 89
all 16702
imp 16703 89
+ 15124 1
= 16705 282
imp 16706 89
all 16707
imp 16708 89
imp 16709 1803
= 2657 2690
imp 16711 89
all 16712
imp 16713 89
= 2662 4020
= 184 9895
imp 16716 89
all 16717
imp 16718 89
imp 16719 2685
all 16720
all 16721
s 5171
* 16723 5
s 16724
= 2474 16725
imp 16726 89
all 16727
imp 16728 89
* 1 16725
+ 16730 282
= 17 16731
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
imp 16729 16736
imp 16737 89
imp 16738 89
imp 16722 16739
imp 16740 89
imp 16741 89
imp 262 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 16750 2790
imp 16751 89
imp 16752 89
imp 16715 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 16714 16767
imp 16768 89
imp 16710 16769
imp 16770 89
imp 16771 10604
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
imp 16779 2892
imp 16780 89
imp 16781 89
imp 556 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16704 16790
all 16791
imp 16792 89
imp 16700 16793
imp 16794 89
imp 16795 89
imp 2645 16796
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
= 649 16687
imp 16805 89
all 16806
imp 16807 89
+ 16692 142
= 17 16809
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
imp 16808 16814
imp 16815 89
imp 16704 15975
all 16817
imp 16818 89
imp 16816 16819
imp 16820 89
imp 16821 89
imp 2645 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
+ 5 6030
= 599 16831
imp 16306 16832
imp 16830 16833
imp 16804 16834
all 16835
s 3616
* 16837 5
s 16838
= 2474 16839
imp 16840 89
all 16841
imp 16842 89
* 1 16839
+ 16844 282
= 17 16845
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
imp 16843 16850
imp 16851 89
= 7 5001
imp 16853 89
all 16854
imp 16855 89
s 4687
+ 16857 1
= 16858 282
imp 16859 89
all 16860
imp 16861 89
imp 16862 1803
= 2657 4687
imp 16864 89
all 16865
imp 16866 89
= 2662 4412
= 184 10660
imp 16869 89
all 16870
imp 16871 89
imp 16872 2685
all 16873
all 16874
s 9659
* 16876 5
s 16877
= 2474 16878
imp 16879 89
all 16880
imp 16881 89
* 1 16878
+ 16883 282
= 17 16884
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
imp 16882 16889
imp 16890 89
imp 16891 89
imp 16875 16892
imp 16893 89
imp 16894 89
imp 262 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
all 16901
imp 16902 89
imp 16903 2790
imp 16904 89
imp 16905 89
imp 16868 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 16867 16920
imp 16921 89
imp 16863 16922
imp 16923 89
imp 16924 16342
imp 16925 89
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
imp 16932 2892
imp 16933 89
imp 16934 89
imp 556 16935
imp 16936 89
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
all 16941
imp 16942 89
imp 16856 16943
all 16944
imp 16945 89
imp 16852 16946
imp 16947 89
imp 16948 89
imp 2645 16949
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
all 16955
imp 16956 89
= 649 16839
imp 16958 89
all 16959
imp 16960 89
+ 16844 142
= 17 16962
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
imp 16961 16967
imp 16968 89
imp 16856 16361
all 16970
imp 16971 89
imp 16969 16972
imp 16973 89
imp 16974 89
imp 2645 16975
imp 16976 89
imp 16977 89
all 16978
imp 16979 89
imp 16980 89
all 16981
imp 16982 89
= 7 3202
imp 16984 89
all 16985
imp 16986 89
imp 16987 16361
all 16988
imp 16989 89
imp 7121 16990
imp 16991 89
imp 16992 89
imp 2645 16993
imp 16994 89
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
all 16999
imp 17000 89
+ 5 6110
= 17 17002
imp 17001 17003
imp 16983 17004
imp 16957 17005
all 17006
all 17007
s 4249
+ 17009 1
= 17010 282
imp 17011 89
all 17012
imp 17013 89
imp 17014 1803
= 2657 4249
imp 17016 89
all 17017
imp 17018 89
= 2662 9112
s 9887
= 184 17021
imp 17022 89
all 17023
imp 17024 89
imp 17025 2685
all 17026
all 17027
s 9895
* 17029 5
s 17030
= 2474 17031
imp 17032 89
all 17033
imp 17034 89
* 1 17031
+ 17036 282
= 17 17037
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
imp 17035 17042
imp 17043 89
imp 17044 89
imp 17028 17045
imp 17046 89
imp 17047 89
imp 262 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
all 17054
imp 17055 89
imp 17056 2790
imp 17057 89
imp 17058 89
imp 17020 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 17019 17073
imp 17074 89
imp 17015 17075
imp 17076 89
* 5 9104
s 17078
+ 17079 1
= 17080 288
imp 17081 89
all 17082
imp 17083 89
+ 293 17078
= 142 17085
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
imp 17084 17090
imp 17091 89
imp 281 17092
imp 2815 17093
all 17094
all 17095
imp 17096 2850
imp 17097 89
imp 17098 89
imp 262 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 17107 2863
imp 17108 89
imp 17109 89
imp 17077 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17118 2892
imp 17119 89
imp 17120 89
imp 556 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
imp 5158 17129
all 17130
imp 17131 89
imp 2490 17132
imp 17133 89
imp 17134 89
imp 2645 17135
imp 17136 89
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
imp 9943 17110
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 17151 2892
imp 17152 89
imp 17153 89
imp 556 17154
imp 17155 89
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
imp 5158 17162
all 17163
imp 17164 89
imp 5272 17165
imp 17166 89
imp 17167 89
imp 2645 17168
imp 17169 89
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
all 17174
imp 17175 89
imp 4391 17162
all 17177
imp 17178 89
imp 2769 17179
imp 17180 89
imp 17181 89
imp 2645 17182
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
+ 5 6146
= 17 17191
imp 17190 17192
imp 17176 17193
imp 17143 17194
all 17195
all 17196
all 17197
s 4020
+ 17199 1
= 17200 282
imp 17201 89
all 17202
imp 17203 89
imp 17204 1803
= 2657 4020
imp 17206 89
all 17207
imp 17208 89
= 2662 5171
s 10652
= 184 17211
imp 17212 89
all 17213
imp 17214 89
imp 17215 2685
all 17216
all 17217
s 10660
* 17219 5
s 17220
= 2474 17221
imp 17222 89
all 17223
imp 17224 89
* 1 17221
+ 17226 282
= 17 17227
imp 17228 89
all 17229
imp 17230 89
imp 17231 89
imp 17225 17232
imp 17233 89
imp 17234 89
imp 17218 17235
imp 17236 89
imp 17237 89
imp 262 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 17246 2790
imp 17247 89
imp 17248 89
imp 17210 17249
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
imp 17209 17263
imp 17264 89
imp 17205 17265
imp 17266 89
imp 17267 4493
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 17275 2892
imp 17276 89
imp 17277 89
imp 556 17278
imp 17279 89
imp 17280 89
all 17281
imp 17282 89
imp 17283 89
all 17284
imp 17285 89
imp 5158 17286
all 17287
imp 17288 89
imp 2490 17289
imp 17290 89
imp 17291 89
imp 2645 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
all 17298
imp 17299 89
imp 10708 4493
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 17308 2892
imp 17309 89
imp 17310 89
imp 556 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 5158 17319
all 17320
imp 17321 89
imp 5272 17322
imp 17323 89
imp 17324 89
imp 2645 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 4391 17319
all 17334
imp 17335 89
imp 2769 17336
imp 17337 89
imp 17338 89
imp 2645 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
all 17345
imp 17346 89
imp 17347 5145
imp 17333 17348
imp 17300 17349
all 17350
all 17351
all 17352
all 17353
spec 5305 282 6009
spec 17354 599 17355
spec 17198 650 17356
spec 17008 142 17357
spec 16836 17 17358
spec 16684 127 17359
mp 16534 17360 6009
mp 16489 17361 6009
mp 16257 17362 6009
subst 10155 16101 16100 16455 17363
subst 2459 142 16100 17364 10344
imp 2927 10116
all 17366
all 17367
imp 17368 6240
imp 17369 89
imp 17370 89
imp 262 17371
imp 17372 89
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
imp 3088 10173
all 17380
all 17381
imp 17382 6669
imp 17383 89
imp 17384 89
imp 262 17385
imp 17386 89
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
all 17391
imp 17392 89
* 127 3476
s 17394
+ 17395 1
= 17396 3876
imp 17397 89
all 17398
imp 17399 89
+ 3881 17394
= 17 17401
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
imp 17400 17406
imp 17407 89
imp 17408 89
imp 16088 17409
imp 17410 89
imp 17411 89
imp 262 17412
imp 17413 89
imp 17414 89
all 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
imp 17393 17420
imp 770 10217
all 17422
all 17423
imp 17424 864
imp 17425 89
imp 17426 89
imp 262 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
imp 880 10217
all 17436
all 17437
* 127 2727
s 17439
+ 17440 1
= 17441 889
imp 17442 89
all 17443
imp 17444 89
+ 894 17439
= 17 17446
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
imp 17445 17451
imp 17452 89
imp 17453 89
imp 17438 17454
imp 17455 89
imp 17456 89
imp 262 17457
imp 17458 89
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
all 17463
imp 17464 89
imp 17435 17465
all 17466
spec 917 876 6009
spec 17467 282 17468
spec 17421 127 17469
imp 16279 17393
spec 17471 127 6009
mp 16257 17472 6009
mp 17379 17470 17473
subst 16099 16100 142 17365 17474
intro 17475
mp 15774 6009 11096
intro 17477
dne 17478
mp 4651 17476 17479
intro 17480
mp 15773 6009 6009
intro 17482
intro 17483
mp 15774 6009 17484
intro 17485
dne 17486
mp 15773 17481 17487
intro 17488
mp 15775 6009 6009
intro 17490
intro 17491
mp 15777 6009 17492
intro 17493
dne 17494
mp 15775 17489 17495
intro 17496
mp 15693 6009 6009
intro 17498
intro 17499
mp 15777 6009 17500
intro 17501
dne 17502
mp 15693 17497 17503
intro 17504
mp 15778 17505 6009
mp 16085 6009 17506
intro 17507
gen 17508
mp 15780 6009 17509
intro 17510
dne 17511
mp 16058 6009 17512
intro 17513
gen 17514
mp 15783 16031 17515
intro 17516
dne 17517
mp 15648 6009 17518
intro 17519
gen 17520
mp 15558 15634 17521
intro 17522
dne 17523
mp 15522 6009 17524
intro 17525
gen 17526
mp 15419 15495 17527
intro 17528
dne 17529
intro 17530
gen 17531
intro 17532
gen 17533
mp 15223 15384 17534
gen 17535
mp 5478 15105 17536
intro 17537
spec 49 1 6009
imp 12435 206
imp 4138 17540
imp 12468 206
imp 12441 17542
all 17543
spec 3717 282 6009
spec 17544 127 17545
spec 17541 5 17546
mp 5332 17547 6009
mp 5383 17548 6009
subst 11234 5 0 17549 11286
subst 11156 48 0 17539 17550
subst 2397 59 0 17551 6009
intro 17552
mp 2862 17553 12501
intro 17554
mp 5394 17555 12509
intro 17556
mp 5396 17557 12517
intro 17558
mp 5383 17559 12525
intro 17560
mp 5399 17561 6009
mp 2026 6009 17562
intro 17563
gen 17564
mp 5401 6009 17565
intro 17566
dne 17567
mp 1803 6009 17568
intro 17569
gen 17570
mp 5404 6009 17571
intro 17572
dne 17573
intro 17574
intro 17575
gen 17576
gen 17577
gen 17578
gen 17579
mp 5411 17538 17580
intro 17581
imp 15510 4211
imp 17583 89
imp 17584 89
imp 2645 17585
imp 17586 89
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
all 17591
imp 17592 89
imp 1560 4211
imp 17594 89
imp 17595 89
imp 2645 17596
imp 17597 89
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
imp 17604 119
imp 17593 17605
all 17606
all 17607
imp 5321 17608
all 17609
imp 2649 4349
all 17611
imp 17612 89
imp 3311 17613
imp 17614 89
imp 17615 89
imp 2645 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 1169 17613
imp 17625 89
imp 17626 89
imp 2645 17627
imp 17628 89
imp 17629 89
all 17630
imp 17631 89
imp 17632 89
all 17633
imp 17634 89
imp 17635 119
imp 17624 17636
all 17637
all 17638
ind 5321
imp 2649 4120
all 17641
imp 17642 89
imp 1169 17643
imp 17644 89
imp 17645 89
imp 2645 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
imp 17654 206
imp 4460 4768
imp 17656 89
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 17663 2892
imp 17664 89
imp 17665 89
imp 556 17666
imp 17667 89
imp 17668 89
all 17669
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
imp 2649 17674
all 17675
imp 17676 89
imp 1169 17677
imp 17678 89
imp 17679 89
imp 2645 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
all 17686
imp 17687 89
imp 17688 206
all 17689
spec 4804 127 6009
spec 17690 17 17691
spec 17655 1 17692
mp 17635 17693 6009
subst 1782 1 0 17694 6340
spec 17655 5 17692
mp 17624 17696 6009
subst 2170 0 1 17695 17697
intro 17698
intro 17699
gen 17700
gen 17701
mp 17639 17640 17702
imp 10567 9240
all 17704
imp 17705 89
imp 2972 17706
imp 17707 89
imp 17708 89
imp 2645 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
= 2651 606
imp 17718 89
all 17719
imp 17720 89
imp 17721 1803
= 6564 810
imp 17723 89
all 17724
imp 17725 89
= 11244 2663
imp 11256 2787
imp 17728 89
imp 17729 89
imp 2717 17730
imp 17731 89
imp 17732 89
imp 17727 17733
imp 17734 89
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
all 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
imp 17726 17747
imp 17748 89
imp 17722 17749
imp 17750 89
imp 3088 2831
all 17752
all 17753
imp 17754 6669
imp 17755 89
imp 17756 89
imp 262 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
all 17763
imp 17764 89
imp 17765 2863
imp 17766 89
imp 17767 89
imp 17751 17768
imp 17769 89
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
all 17774
imp 17775 89
= 127 8
imp 17777 89
imp 17776 17778
imp 17779 89
imp 17780 89
imp 17717 17781
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
all 17787
= 752 2477
imp 17789 89
all 17790
imp 17791 89
+ 2482 127
= 17 17793
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
imp 17792 17798
imp 17799 89
imp 17800 5275
imp 17801 89
imp 17802 89
imp 2645 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
imp 10571 9502
all 17812
imp 17813 89
imp 3130 17814
imp 17815 89
imp 17816 89
imp 2645 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
= 4669 777
imp 17826 89
all 17827
imp 17828 89
imp 17829 1803
= 7357 2366
imp 17831 89
all 17832
imp 17833 89
= 13372 2718
imp 13397 2787
imp 17836 89
imp 17837 89
imp 4714 17838
imp 17839 89
imp 17840 89
imp 17835 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 17834 17855
imp 17856 89
imp 17830 17857
imp 17858 89
imp 3472 4751
all 17860
all 17861
imp 17862 10143
imp 17863 89
imp 17864 89
imp 262 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 17873 2863
imp 17874 89
imp 17875 89
imp 17859 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 17884 4652
imp 17885 89
imp 17886 89
imp 17825 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17811 17895
spec 9842 17 10031
spec 17896 5 17897
mp 17593 17898 6009
imp 9204 9759
all 17900
imp 17901 89
imp 3761 17902
imp 17903 89
imp 17904 89
imp 2645 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
imp 17910 89
all 17911
imp 17912 89
= 4230 810
imp 17914 89
all 17915
imp 17916 89
imp 17917 1803
= 7396 2726
imp 17919 89
all 17920
imp 17921 89
= 9264 3194
imp 4276 9292
imp 17924 89
imp 17925 89
imp 17923 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
imp 17922 17940
imp 17941 89
imp 17918 17942
imp 17943 89
imp 2722 4313
all 17945
all 17946
imp 17947 9329
imp 17948 89
imp 17949 89
imp 262 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 17958 2863
imp 17959 89
imp 17960 89
imp 17944 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
= 142 8
imp 17970 89
imp 17969 17971
imp 17972 89
imp 17973 89
imp 17913 17974
imp 17975 89
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
all 17980
= 2474 5966
imp 17982 89
all 17983
imp 17984 89
+ 5971 282
= 17 17986
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
imp 17985 17991
imp 17992 89
imp 17993 11736
imp 17994 89
imp 17995 89
imp 2645 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 9365 9502
all 18005
imp 18006 89
imp 5074 18007
imp 18008 89
imp 18009 89
imp 2645 18010
imp 18011 89
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 9383 10623
all 18019
imp 18020 89
imp 3491 18021
imp 18022 89
imp 18023 89
imp 2645 18024
imp 18025 89
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
= 4000 2366
imp 18033 89
all 18034
imp 18035 89
imp 18036 1803
= 7436 2663
imp 18038 89
all 18039
imp 18040 89
= 9526 2689
imp 4047 9554
imp 18043 89
imp 18044 89
imp 18042 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
imp 18041 18059
imp 18060 89
imp 18037 18061
imp 18062 89
imp 3198 4084
all 18064
all 18065
imp 18066 9591
imp 18067 89
imp 18068 89
imp 262 18069
imp 18070 89
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
all 18075
imp 18076 89
imp 18077 2863
imp 18078 89
imp 18079 89
imp 18063 18080
imp 18081 89
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 18088 4652
imp 18089 89
imp 18090 89
imp 18032 18091
imp 18092 89
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
imp 18018 18099
imp 10708 16342
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
imp 18108 2892
imp 18109 89
imp 18110 89
imp 556 18111
imp 18112 89
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 4391 18119
all 18120
imp 18121 89
imp 2434 18122
imp 18123 89
imp 18124 89
imp 2645 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
= 4392 599
imp 18134 89
all 18135
imp 18136 89
imp 18137 1803
= 3152 2718
imp 18139 89
all 18140
imp 18141 89
= 3157 4402
imp 4439 4575
imp 18144 89
imp 18145 89
imp 18143 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 18142 18160
imp 18161 89
imp 18138 18162
imp 18163 89
imp 2927 4476
all 18165
all 18166
imp 18167 4628
imp 18168 89
imp 18169 89
imp 262 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18178 2863
imp 18179 89
imp 18180 89
imp 18164 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
all 18187
imp 18188 89
imp 18189 4652
imp 18190 89
imp 18191 89
imp 18133 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
imp 10562 18200
all 18201
imp 9943 4330
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
all 18208
imp 18209 89
imp 18210 2892
imp 18211 89
imp 18212 89
imp 556 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 4373 18221
all 18222
imp 18223 89
imp 1197 18224
imp 18225 89
imp 18226 89
imp 2645 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
all 18233
imp 18234 89
+ 4412 1
= 18236 282
imp 18237 89
all 18238
imp 18239 89
imp 18240 1803
= 2657 4241
imp 18242 89
all 18243
imp 18244 89
= 2662 9104
v n27
= 184 18247
imp 18248 89
all 18249
imp 18250 89
imp 18251 2685
all 18252
all 18253
* 17021 5
s 18255
= 2474 18256
imp 18257 89
all 18258
imp 18259 89
* 1 18256
+ 18261 282
= 17 18262
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
imp 18260 18267
imp 18268 89
imp 18269 89
imp 18254 18270
imp 18271 89
imp 18272 89
imp 262 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
all 18279
imp 18280 89
imp 18281 2790
imp 18282 89
imp 18283 89
imp 18246 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
imp 18245 18298
imp 18299 89
imp 18241 18300
imp 18301 89
imp 18302 4493
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 18310 2892
imp 18311 89
imp 18312 89
imp 556 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
imp 18318 89
all 18319
imp 18320 89
imp 4391 18321
all 18322
imp 18323 89
imp 2434 18324
imp 18325 89
imp 18326 89
imp 2645 18327
imp 18328 89
imp 18329 89
all 18330
imp 18331 89
imp 18332 89
all 18333
imp 18334 89
= 9093 599
imp 18336 89
all 18337
imp 18338 89
imp 18339 1803
= 3152 3194
imp 18341 89
all 18342
imp 18343 89
= 3157 2665
imp 9139 4575
imp 18346 89
imp 18347 89
imp 18345 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
imp 18356 89
all 18357
imp 18358 89
imp 18359 89
all 18360
imp 18361 89
imp 18344 18362
imp 18363 89
imp 18340 18364
imp 18365 89
imp 18366 4642
imp 18367 89
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
imp 18374 4652
imp 18375 89
imp 18376 89
imp 18335 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
all 18383
imp 18384 89
imp 18235 18385
all 18386
all 18387
spec 4667 599 6009
spec 18388 282 18389
spec 18202 142 18390
spec 18100 17 18391
mp 18004 18392 6009
= 142 127
= 282 142
= 599 1
= 2922 1
subst 2459 142 8 6009 10344
= 8879 18
imp 10816 17902
imp 18400 89
imp 18401 89
imp 2645 18402
imp 18403 89
imp 18404 89
all 18405
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
= 3145 3478
imp 18411 89
all 18412
imp 18413 89
+ 3483 606
= 17 18415
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
imp 18414 18420
imp 18421 89
imp 18422 18021
imp 18423 89
imp 18424 89
imp 2645 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 10142 18021
imp 18434 89
imp 18435 89
imp 2645 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18444 11155
imp 18433 18445
= 7 2663
imp 18447 89
all 18448
imp 18449 89
imp 18450 18119
all 18451
imp 18452 89
imp 2742 18453
imp 18454 89
imp 18455 89
imp 2645 18456
imp 18457 89
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
all 18462
imp 18463 89
imp 9328 18453
imp 18465 89
imp 18466 89
imp 2645 18467
imp 18468 89
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 18475 119
imp 18464 18476
all 18477
spec 18478 127 6009
spec 18446 5 18479
mp 18410 18480 6009
mp 17913 18481 6009
subst 5662 127 5 18482 12485
= 25 18
imp 17958 5088
imp 18485 89
imp 18486 89
imp 17944 18487
imp 18488 89
imp 18489 89
all 18490
imp 18491 89
imp 18492 89
all 18493
= 142 17
= 4392 2726
imp 18496 89
all 18497
imp 18498 89
imp 18499 1803
= 10861 2718
imp 18501 89
all 18502
imp 18503 89
= 10866 4402
imp 4439 10894
imp 18506 89
imp 18507 89
imp 18505 18508
imp 18509 89
imp 18510 89
all 18511
imp 18512 89
imp 18513 89
all 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 18504 18522
imp 18523 89
imp 18500 18524
imp 18525 89
imp 3162 4476
all 18527
all 18528
imp 18529 10931
imp 18530 89
imp 18531 89
imp 262 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 18540 5088
imp 18541 89
imp 18542 89
imp 18526 18543
imp 18544 89
imp 18545 89
all 18546
imp 18547 89
imp 18548 89
all 18549
= 282 127
= 599 142
= 2154 1
= 1399 1
subst 2459 142 59 6009 10344
= 1399 70
imp 18529 3182
imp 18557 89
imp 18558 89
imp 262 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
imp 18564 89
all 18565
imp 18566 89
imp 4541 7600
all 18568
all 18569
= 4952 4547
imp 18571 89
all 18572
imp 18573 89
+ 4552 599
= 17 18575
imp 18576 89
all 18577
imp 18578 89
imp 18579 89
imp 18574 18580
imp 18581 89
imp 18582 89
imp 18570 18583
imp 18584 89
imp 18585 89
imp 262 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18570 11032
imp 18595 89
imp 18596 89
imp 262 18597
imp 18598 89
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 18605 2397
imp 18594 18606
imp 2669 9466
all 18608
all 18609
imp 18610 9278
imp 18611 89
imp 18612 89
imp 262 18613
imp 18614 89
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
= 752 2692
imp 18622 89
all 18623
imp 18624 89
+ 2697 127
= 17 18626
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
imp 18625 18631
imp 18632 89
imp 18633 89
imp 18610 18634
imp 18635 89
imp 18636 89
imp 262 18637
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
imp 18645 119
imp 18621 18646
all 18647
imp 1213 9723
all 18649
all 18650
imp 18651 1268
imp 18652 89
imp 18653 89
imp 262 18654
imp 18655 89
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
all 18660
imp 18661 89
imp 18651 1232
imp 18663 89
imp 18664 89
imp 262 18665
imp 18666 89
imp 18667 89
all 18668
imp 18669 89
imp 18670 89
all 18671
imp 18672 89
imp 18673 119
imp 18662 18674
all 18675
all 18676
spec 1284 2726 6009
spec 18677 2366 18678
spec 18648 17 18679
spec 18607 1 18680
mp 18567 18681 6009
mp 18540 18682 6009
refl 13309
law 18684
subst 18556 17 1 18683 18685
subst 18554 59 142 18555 18686
= 2154 1244
imp 18499 2207
imp 10891 13342
imp 18690 89
imp 18691 89
imp 4439 18692
imp 18693 89
imp 18694 89
imp 18505 18695
imp 18696 89
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18504 18709
imp 18710 89
imp 18689 18711
imp 18712 89
= 9093 2663
imp 18714 89
all 18715
imp 18716 89
imp 18717 3150
= 10962 3194
imp 18719 89
all 18720
imp 18721 89
= 10967 2665
imp 9139 13608
imp 18724 89
imp 18725 89
imp 18723 18726
imp 18727 89
imp 18728 89
all 18729
imp 18730 89
imp 18731 89
all 18732
imp 18733 89
imp 18734 89
all 18735
imp 18736 89
imp 18737 89
all 18738
imp 18739 89
imp 18722 18740
imp 18741 89
imp 18718 18742
imp 18743 89
imp 18717 206
imp 10992 3577
imp 18746 89
imp 18747 89
imp 9139 18748
imp 18749 89
imp 18750 89
imp 18723 18751
imp 18752 89
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
all 18757
imp 18758 89
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
all 18763
imp 18764 89
imp 18722 18765
imp 18766 89
imp 18745 18767
imp 18768 89
imp 18769 11155
imp 18744 18770
= 9384 2718
imp 18772 89
all 18773
imp 18774 89
imp 18775 1803
+ 2718 1
= 18777 2689
imp 18778 89
all 18779
imp 18780 89
+ 4402 127
= 18782 4019
= 649 4414
imp 18784 89
all 18785
imp 18786 89
+ 4419 142
= 17 18788
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
imp 18787 18793
imp 18794 89
imp 18795 89
imp 4411 18796
imp 18797 89
imp 18798 89
imp 262 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
imp 18807 2787
imp 18808 89
imp 18809 89
imp 9429 18810
imp 18811 89
imp 18812 89
imp 18783 18813
imp 18814 89
imp 18815 89
all 18816
imp 18817 89
imp 18818 89
all 18819
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
all 18825
imp 18826 89
imp 18781 18827
imp 18828 89
imp 18776 18829
imp 18830 89
imp 18775 206
imp 18807 3577
imp 18833 89
imp 18834 89
imp 9429 18835
imp 18836 89
imp 18837 89
imp 18783 18838
imp 18839 89
imp 18840 89
all 18841
imp 18842 89
imp 18843 89
all 18844
imp 18845 89
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
all 18850
imp 18851 89
imp 18781 18852
imp 18853 89
imp 18832 18854
imp 18855 89
imp 18856 119
imp 18831 18857
all 18858
= 9640 127
imp 18860 89
all 18861
imp 18862 89
imp 18863 1803
= 128 4402
imp 18865 89
all 18866
imp 18867 89
= 3724 4241
imp 9686 3776
imp 18870 89
imp 18871 89
imp 18869 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
imp 18868 18886
imp 18887 89
imp 18864 18888
imp 18889 89
imp 18863 206
imp 9686 3801
imp 18892 89
imp 18893 89
imp 18869 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
all 18903
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
imp 18868 18908
imp 18909 89
imp 18891 18910
imp 18911 89
imp 18912 119
imp 18890 18913
all 18914
all 18915
spec 3827 2663 6009
spec 18916 2366 18917
spec 18859 127 18918
spec 18771 5 18919
mp 18713 18920 6009
mp 18526 18921 6009
refl 436
law 18923
subst 18688 127 5 18922 18924
subst 18553 13309 142 18687 18925
subst 7658 436 142 18926 6009
intro 18927
mp 5087 6009 6009
intro 18929
intro 18930
mp 18541 6009 18931
intro 18932
dne 18933
mp 5087 18928 18934
intro 18935
mp 18540 6009 6009
intro 18937
intro 18938
mp 18541 6009 18939
intro 18940
dne 18941
mp 18540 18936 18942
intro 18943
mp 18542 6009 6009
intro 18945
intro 18946
mp 18544 6009 18947
intro 18948
dne 18949
mp 18542 18944 18950
intro 18951
mp 18526 6009 6009
intro 18953
intro 18954
mp 18544 6009 18955
intro 18956
dne 18957
mp 18526 18952 18958
intro 18959
mp 18545 18960 6009
mp 18552 6009 18961
intro 18962
gen 18963
mp 18547 6009 18964
intro 18965
dne 18966
mp 18551 6009 18967
intro 18968
gen 18969
mp 18550 6009 18970
intro 18971
dne 18972
intro 18973
mp 18485 6009 18931
intro 18975
dne 18976
mp 5087 18974 18977
intro 18978
mp 17958 6009 6009
intro 18980
intro 18981
mp 18485 6009 18982
intro 18983
dne 18984
mp 17958 18979 18985
intro 18986
mp 18486 6009 6009
intro 18988
intro 18989
mp 18488 6009 18990
intro 18991
dne 18992
mp 18486 18987 18993
intro 18994
mp 17944 6009 6009
intro 18996
intro 18997
mp 18488 6009 18998
intro 18999
dne 19000
mp 17944 18995 19001
intro 19002
mp 18489 19003 6009
mp 18495 6009 19004
intro 19005
gen 19006
mp 18491 6009 19007
intro 19008
dne 19009
mp 2169 6009 19010
intro 19011
gen 19012
mp 18494 6009 19013
intro 19014
dne 19015
subst 1626 17 1 19016 7143
subst 18484 1 17 19017 16448
subst 18399 5 127 18483 19018
subst 18397 8 142 18398 19019
subst 18396 1731 142 19020 6009
intro 19021
mp 17970 6009 6009
intro 19023
intro 19024
mp 17972 6009 19025
intro 19026
dne 19027
mp 17970 19022 19028
intro 19029
mp 17969 6009 6009
intro 19031
intro 19032
mp 17972 6009 19033
intro 19034
dne 19035
mp 17969 19030 19036
intro 19037
mp 17973 6009 6009
intro 19039
intro 19040
mp 17975 6009 19041
intro 19042
dne 19043
mp 17973 19038 19044
intro 19045
mp 17913 6009 6009
intro 19047
intro 19048
mp 17975 6009 19049
intro 19050
dne 19051
mp 17913 19046 19052
intro 19053
mp 17976 19054 6009
mp 18395 6009 19055
intro 19056
gen 19057
mp 17978 6009 19058
intro 19059
dne 19060
mp 18394 6009 19061
intro 19062
gen 19063
mp 17981 18393 19064
intro 19065
dne 19066
intro 19067
mp 17777 6009 6009
intro 19069
intro 19070
mp 17779 6009 19071
intro 19072
dne 19073
mp 17777 19068 19074
intro 19075
mp 17776 6009 6009
intro 19077
intro 19078
mp 17779 6009 19079
intro 19080
dne 19081
mp 17776 19076 19082
intro 19083
mp 17780 6009 6009
intro 19085
intro 19086
mp 17782 6009 19087
intro 19088
dne 19089
mp 17780 19084 19090
intro 19091
mp 17717 6009 6009
intro 19093
intro 19094
mp 17782 6009 19095
intro 19096
dne 19097
mp 17717 19092 19098
intro 19099
mp 17783 19100 6009
mp 11154 6009 19101
intro 19102
gen 19103
mp 17785 6009 19104
intro 19105
dne 19106
mp 37 6009 19107
intro 19108
gen 19109
mp 17788 17899 19110
intro 19111
dne 19112
intro 19113
intro 19114
gen 19115
gen 19116
intro 19117
gen 19118
mp 17610 17703 19119
gen 19120
gen 19121
mp 5324 17582 19122
intro 19123
= 2474 15525
imp 19125 89
all 19126
imp 19127 89
+ 15530 282
= 17 19129
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
imp 19128 19134
imp 19135 89
imp 15542 5246
all 19137
imp 19138 89
imp 19136 19139
imp 19140 89
imp 19141 89
imp 2645 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
= 649 15525
imp 19151 89
all 19152
imp 19153 89
+ 15530 142
= 17 19155
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
imp 19154 19160
imp 19161 89
imp 15542 4512
all 19163
imp 19164 89
imp 19162 19165
imp 19166 89
imp 19167 89
imp 2645 19168
imp 19169 89
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
all 19174
imp 19175 89
imp 17811 5145
imp 19176 19177
imp 19150 19178
all 19179
all 19180
all 19181
imp 5303 19182
all 19183
= 2474 4870
imp 19185 89
all 19186
imp 19187 89
+ 4875 282
= 17 19189
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
imp 19188 19194
imp 19195 89
+ 5001 1
= 19197 282
imp 19198 89
all 19199
imp 19200 89
imp 19201 1803
= 2657 3202
imp 19203 89
all 19204
imp 19205 89
= 2662 2690
= 184 9112
imp 19208 89
all 19209
imp 19210 89
imp 19211 2685
all 19212
all 19213
* 17199 5
s 19215
= 2474 19216
imp 19217 89
all 19218
imp 19219 89
* 1 19216
+ 19221 282
= 17 19222
imp 19223 89
all 19224
imp 19225 89
imp 19226 89
imp 19220 19227
imp 19228 89
imp 19229 89
imp 19214 19230
imp 19231 89
imp 19232 89
imp 262 19233
imp 19234 89
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
all 19239
imp 19240 89
imp 19241 2790
imp 19242 89
imp 19243 89
imp 19207 19244
imp 19245 89
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 19206 19258
imp 19259 89
imp 19202 19260
imp 19261 89
imp 19262 4101
imp 19263 89
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
all 19268
imp 19269 89
imp 19270 2892
imp 19271 89
imp 19272 89
imp 556 19273
imp 19274 89
imp 19275 89
all 19276
imp 19277 89
imp 19278 89
all 19279
imp 19280 89
imp 4887 19281
all 19282
imp 19283 89
imp 19196 19284
imp 19285 89
imp 19286 89
imp 2645 19287
imp 19288 89
imp 19289 89
all 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
imp 4887 4120
all 19296
imp 19297 89
imp 7898 19298
imp 19299 89
imp 19300 89
imp 2645 19301
imp 19302 89
imp 19303 89
all 19304
imp 19305 89
imp 19306 89
all 19307
imp 19308 89
+ 5 341
= 17 19310
imp 17654 19311
imp 19309 19312
imp 19295 19313
all 19314
all 19315
all 19316
ind 5303
* 127 0
+ 51 19319
* 142 0
+ 51 19321
= 19322 1
+ 5 19319
+ 17 19321
= 19325 1104
imp 2649 4512
all 19327
imp 19328 89
imp 1169 19329
imp 19330 89
imp 19331 89
imp 2645 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
imp 19337 89
all 19338
imp 19339 89
imp 19340 206
imp 9160 4768
imp 19342 89
imp 19343 89
all 19344
imp 19345 89
imp 19346 89
all 19347
imp 19348 89
imp 19349 2892
imp 19350 89
imp 19351 89
imp 556 19352
imp 19353 89
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
all 19358
imp 19359 89
imp 2649 19360
all 19361
imp 19362 89
imp 1169 19363
imp 19364 89
imp 19365 89
imp 2645 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
all 19372
imp 19373 89
imp 19374 206
all 19375
spec 4804 142 6009
spec 19376 127 19377
spec 19341 1 19378
mp 17654 19379 6009
subst 1782 1 0 19380 6340
refl 19324
law 19382
subst 19326 0 1 19381 19383
+ 1 19321
= 19322 19385
imp 4887 4512
all 19387
imp 19388 89
imp 4883 19389
imp 19390 89
imp 19391 89
imp 2645 19392
imp 19393 89
imp 19394 89
all 19395
imp 19396 89
imp 19397 89
all 19398
imp 19399 89
imp 19400 1182
imp 4887 19360
all 19402
imp 19403 89
imp 4883 19404
imp 19405 89
imp 19406 89
imp 2645 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 19415 1182
all 19416
spec 4904 142 6009
spec 19417 127 19418
spec 19401 5 19419
mp 19309 19420 6009
subst 1606 5 51 19421 8580
refl 19320
law 19423
subst 19386 51 5 19422 19424
subst 19323 19324 19310 19384 19425
= 1 19322
= 19322 319
mul0 127
law 19429
subst 19428 19319 0 19430 19424
subst 19323 6379 51 6383 19431
subst 19427 19320 51 19432 19424
subst 7755 19320 19310 19426 19433
imp 4887 5246
all 19435
imp 19436 89
imp 4883 19437
imp 19438 89
imp 19439 89
imp 2645 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
imp 19448 1182
imp 16621 4768
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
imp 19454 89
all 19455
imp 19456 89
imp 19457 2892
imp 19458 89
imp 19459 89
imp 556 19460
imp 19461 89
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
all 19466
imp 19467 89
imp 4887 19468
all 19469
imp 19470 89
imp 4883 19471
imp 19472 89
imp 19473 89
imp 2645 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
all 19480
imp 19481 89
imp 19482 1182
all 19483
spec 4904 648 6009
spec 19484 127 19485
spec 19449 17 19486
mp 19295 19487 6009
subst 2397 51 19310 19434 19488
intro 19489
intro 19490
intro 19491
gen 19492
gen 19493
gen 19494
mp 19317 19318 19495
imp 16771 9483
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
all 19502
imp 19503 89
imp 19504 2892
imp 19505 89
imp 19506 89
imp 556 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 9365 19515
all 19516
imp 19517 89
imp 15660 19518
imp 19519 89
imp 19520 89
imp 2645 19521
imp 19522 89
imp 19523 89
all 19524
imp 19525 89
imp 19526 89
all 19527
imp 19528 89
+ 3546 1
= 19530 2466
imp 19531 89
all 19532
imp 19533 89
imp 19534 1803
= 4527 3476
imp 19536 89
all 19537
imp 19538 89
= 15699 3166
= 184 4020
imp 19541 89
all 19542
imp 19543 89
imp 19544 2685
all 19545
all 19546
* 16857 5
s 19548
= 2474 19549
imp 19550 89
all 19551
imp 19552 89
* 1 19549
+ 19554 282
= 17 19555
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
imp 19553 19560
imp 19561 89
imp 19562 89
imp 19547 19563
imp 19564 89
imp 19565 89
imp 262 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
imp 19574 15727
imp 19575 89
imp 19576 89
imp 19540 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
all 19589
imp 19590 89
imp 19539 19591
imp 19592 89
imp 19535 19593
imp 19594 89
imp 19595 15765
imp 19596 89
imp 19597 89
all 19598
imp 19599 89
imp 19600 89
all 19601
imp 19602 89
imp 19603 17971
imp 19604 89
imp 19605 89
imp 19529 19606
imp 19607 89
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
all 19612
imp 16621 9221
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 19621 2892
imp 19622 89
imp 19623 89
imp 556 19624
imp 19625 89
imp 19626 89
all 19627
imp 19628 89
imp 19629 89
all 19630
imp 19631 89
imp 15803 19632
all 19633
imp 19634 89
imp 15799 19635
imp 19636 89
imp 19637 89
imp 2645 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
all 19644
imp 19645 89
imp 16924 9740
imp 19647 89
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
all 19652
imp 19653 89
imp 19654 2892
imp 19655 89
imp 19656 89
imp 556 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
all 19663
imp 19664 89
imp 10255 19665
all 19666
imp 19667 89
imp 3889 19668
imp 19669 89
imp 19670 89
imp 2645 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
all 19677
imp 19678 89
+ 3616 1
= 19680 2650
imp 19681 89
all 19682
imp 19683 89
imp 19684 1803
= 2651 2727
imp 19686 89
all 19687
imp 19688 89
= 15856 4545
= 184 4412
imp 19691 89
all 19692
imp 19693 89
imp 19694 2685
all 19695
all 19696
* 17009 5
s 19698
= 2474 19699
imp 19700 89
all 19701
imp 19702 89
* 1 19699
+ 19704 282
= 17 19705
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
imp 19703 19710
imp 19711 89
imp 19712 89
imp 19697 19713
imp 19714 89
imp 19715 89
imp 262 19716
imp 19717 89
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
all 19722
imp 19723 89
imp 19724 15884
imp 19725 89
imp 19726 89
imp 19690 19727
imp 19728 89
imp 19729 89
all 19730
imp 19731 89
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
all 19736
imp 19737 89
imp 19738 89
all 19739
imp 19740 89
imp 19689 19741
imp 19742 89
imp 19685 19743
imp 19744 89
imp 19745 15922
imp 19746 89
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
all 19751
imp 19752 89
imp 19753 4652
imp 19754 89
imp 19755 89
imp 19679 19756
imp 19757 89
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
imp 19646 19764
imp 4373 19515
all 19766
imp 19767 89
imp 1197 19768
imp 19769 89
imp 19770 89
imp 2645 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
all 19777
imp 19778 89
imp 17077 10604
imp 19780 89
imp 19781 89
all 19782
imp 19783 89
imp 19784 89
all 19785
imp 19786 89
imp 19787 2892
imp 19788 89
imp 19789 89
imp 556 19790
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
all 19796
imp 19797 89
imp 4391 19798
all 19799
imp 19800 89
imp 2434 19801
imp 19802 89
imp 19803 89
imp 2645 19804
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
= 19197 599
imp 19813 89
all 19814
imp 19815 89
imp 19816 1803
= 3152 3202
imp 19818 89
all 19819
imp 19820 89
= 3157 2690
imp 19241 4575
imp 19823 89
imp 19824 89
imp 19822 19825
imp 19826 89
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
imp 19821 19839
imp 19840 89
imp 19817 19841
imp 19842 89
imp 19843 16006
imp 19844 89
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
all 19849
imp 19850 89
imp 19851 4652
imp 19852 89
imp 19853 89
imp 19812 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
imp 19859 89
all 19860
imp 19861 89
imp 19779 19862
all 19863
imp 16924 4330
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 19869 89
all 19870
imp 19871 89
imp 19872 2892
imp 19873 89
imp 19874 89
imp 556 19875
imp 19876 89
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 4373 19883
all 19884
imp 19885 89
imp 1197 19886
imp 19887 89
imp 19888 89
imp 2645 19889
imp 19890 89
imp 19891 89
all 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
imp 4391 17286
all 19898
imp 19899 89
imp 2434 19900
imp 19901 89
imp 19902 89
imp 2645 19903
imp 19904 89
imp 19905 89
all 19906
imp 19907 89
imp 19908 89
all 19909
imp 19910 89
= 5160 599
imp 19912 89
all 19913
imp 19914 89
imp 19915 1803
= 3152 3166
imp 19917 89
all 19918
imp 19919 89
= 3157 4687
imp 5206 4575
imp 19922 89
imp 19923 89
imp 19921 19924
imp 19925 89
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
all 19930
imp 19931 89
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
all 19936
imp 19937 89
imp 19920 19938
imp 19939 89
imp 19916 19940
imp 19941 89
imp 19942 4642
imp 19943 89
imp 19944 89
all 19945
imp 19946 89
imp 19947 89
all 19948
imp 19949 89
imp 19950 4652
imp 19951 89
imp 19952 89
imp 19911 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
all 19959
imp 19960 89
imp 19897 19961
all 19962
all 19963
spec 4667 650 6009
spec 19964 142 19965
spec 19864 386 19966
spec 19765 17 19967
mp 19150 19968 6009
= 127 925
+ 127 13043
= 142 19971
imp 10273 10623
all 19973
imp 19974 89
imp 3561 19975
imp 19976 89
imp 19977 89
imp 2645 19978
imp 19979 89
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
all 19984
imp 19985 89
= 4000 3476
imp 19987 89
all 19988
imp 19989 89
imp 19990 1803
+ 3166 127
= 19992 2689
= 649 19549
imp 19994 89
all 19995
imp 19996 89
+ 19554 142
= 17 19998
imp 19999 89
all 20000
imp 20001 89
imp 20002 89
imp 19997 20003
imp 20004 89
imp 20005 89
imp 19547 20006
imp 20007 89
imp 20008 89
imp 262 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
all 20015
imp 20016 89
imp 20017 2787
imp 20018 89
imp 20019 89
imp 4047 20020
imp 20021 89
imp 20022 89
imp 19993 20023
imp 20024 89
imp 20025 89
all 20026
imp 20027 89
imp 20028 89
all 20029
imp 20030 89
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
imp 13599 20037
imp 20038 89
imp 19991 20039
imp 20040 89
imp 4997 4084
all 20042
all 20043
= 752 5003
imp 20045 89
all 20046
imp 20047 89
+ 5008 127
= 17 20049
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
imp 20048 20054
imp 20055 89
imp 20056 89
imp 20044 20057
imp 20058 89
imp 20059 89
imp 262 20060
imp 20061 89
imp 20062 89
all 20063
imp 20064 89
imp 20065 89
all 20066
imp 20067 89
imp 20068 2863
imp 20069 89
imp 20070 89
imp 20041 20071
imp 20072 89
imp 20073 89
all 20074
imp 20075 89
imp 20076 89
all 20077
imp 20078 89
= 282 8
imp 20080 89
imp 20079 20081
imp 20082 89
imp 20083 89
imp 19986 20084
imp 20085 89
imp 20086 89
all 20087
imp 20088 89
imp 20089 89
all 20090
= 4952 16458
imp 20092 89
all 20093
imp 20094 89
+ 16463 599
= 17 20096
imp 20097 89
all 20098
imp 20099 89
imp 20100 89
imp 20095 20101
imp 20102 89
imp 16475 9502
all 20104
imp 20105 89
imp 20103 20106
imp 20107 89
imp 20108 89
imp 2645 20109
imp 20110 89
imp 20111 89
all 20112
imp 20113 89
imp 20114 89
all 20115
imp 20116 89
= 752 16537
imp 20118 89
all 20119
imp 20120 89
+ 16542 127
= 17 20122
imp 20123 89
all 20124
imp 20125 89
imp 20126 89
imp 20121 20127
imp 20128 89
imp 16554 9759
all 20130
imp 20131 89
imp 20129 20132
imp 20133 89
imp 20134 89
imp 2645 20135
imp 20136 89
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
all 20141
imp 20142 89
= 649 3618
imp 20144 89
all 20145
imp 20146 89
+ 3623 142
= 17 20148
imp 20149 89
all 20150
imp 20151 89
imp 20152 89
imp 20147 20153
imp 20154 89
imp 16987 18119
all 20156
imp 20157 89
imp 20155 20158
imp 20159 89
imp 20160 89
imp 2645 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
= 4392 2727
imp 20170 89
all 20171
imp 20172 89
imp 20173 1803
= 4230 2718
imp 20175 89
all 20176
imp 20177 89
+ 4545 127
= 20179 4402
= 649 19699
imp 20181 89
all 20182
imp 20183 89
+ 19704 142
= 17 20185
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
imp 20184 20190
imp 20191 89
imp 20192 89
imp 19697 20193
imp 20194 89
imp 20195 89
imp 262 20196
imp 20197 89
imp 20198 89
all 20199
imp 20200 89
imp 20201 89
all 20202
imp 20203 89
imp 20204 2787
imp 20205 89
imp 20206 89
imp 4439 20207
imp 20208 89
imp 20209 89
imp 20180 20210
imp 20211 89
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
all 20222
imp 20223 89
imp 20178 20224
imp 20225 89
imp 20174 20226
imp 20227 89
imp 11762 4476
all 20229
all 20230
= 752 11767
imp 20232 89
all 20233
imp 20234 89
+ 11772 127
= 17 20236
imp 20237 89
all 20238
imp 20239 89
imp 20240 89
imp 20235 20241
imp 20242 89
imp 20243 89
imp 20231 20244
imp 20245 89
imp 20246 89
imp 262 20247
imp 20248 89
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20255 2863
imp 20256 89
imp 20257 89
imp 20228 20258
imp 20259 89
imp 20260 89
all 20261
imp 20262 89
imp 20263 89
all 20264
imp 20265 89
imp 20266 4652
imp 20267 89
imp 20268 89
imp 20169 20269
imp 20270 89
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
all 20275
imp 20276 89
imp 20143 20277
imp 18302 17110
imp 20279 89
imp 20280 89
all 20281
imp 20282 89
imp 20283 89
all 20284
imp 20285 89
imp 20286 2892
imp 20287 89
imp 20288 89
imp 556 20289
imp 20290 89
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
all 20295
imp 20296 89
imp 4391 20297
all 20298
imp 20299 89
imp 2434 20300
imp 20301 89
imp 20302 89
imp 2645 20303
imp 20304 89
imp 20305 89
all 20306
imp 20307 89
imp 20308 89
all 20309
imp 20310 89
imp 2927 7600
all 20312
all 20313
imp 20314 4628
imp 20315 89
imp 20316 89
imp 262 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
all 20323
imp 20324 89
imp 20325 2863
imp 20326 89
imp 20327 89
imp 18366 20328
imp 20329 89
imp 20330 89
all 20331
imp 20332 89
imp 20333 89
all 20334
imp 20335 89
imp 20336 4652
imp 20337 89
imp 20338 89
imp 20311 20339
imp 20340 89
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
all 20345
imp 20346 89
imp 10637 20347
all 20348
+ 9112 1
= 20350 282
imp 20351 89
all 20352
imp 20353 89
imp 20354 1803
= 2657 4011
imp 20356 89
all 20357
imp 20358 89
= 2662 9395
v n28
= 184 20361
imp 20362 89
all 20363
imp 20364 89
imp 20365 2685
all 20366
all 20367
* 17211 5
s 20369
= 2474 20370
imp 20371 89
all 20372
imp 20373 89
* 1 20370
+ 20375 282
= 17 20376
imp 20377 89
all 20378
imp 20379 89
imp 20380 89
imp 20374 20381
imp 20382 89
imp 20383 89
imp 20368 20384
imp 20385 89
imp 20386 89
imp 262 20387
imp 20388 89
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
all 20393
imp 20394 89
imp 20395 2790
imp 20396 89
imp 20397 89
imp 20360 20398
imp 20399 89
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
all 20404
imp 20405 89
imp 20406 89
all 20407
imp 20408 89
imp 20409 89
all 20410
imp 20411 89
imp 20359 20412
imp 20413 89
imp 20355 20414
imp 20415 89
imp 20416 4493
imp 20417 89
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
all 20422
imp 20423 89
imp 20424 2892
imp 20425 89
imp 20426 89
imp 556 20427
imp 20428 89
imp 20429 89
all 20430
imp 20431 89
imp 20432 89
all 20433
imp 20434 89
imp 4391 20435
all 20436
imp 20437 89
imp 2434 20438
imp 20439 89
imp 20440 89
imp 2645 20441
imp 20442 89
imp 20443 89
all 20444
imp 20445 89
imp 20446 89
all 20447
imp 20448 89
= 9384 599
imp 20450 89
all 20451
imp 20452 89
imp 20453 1803
= 3152 2689
imp 20455 89
all 20456
imp 20457 89
= 3157 4019
imp 9429 4575
imp 20460 89
imp 20461 89
imp 20459 20462
imp 20463 89
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
imp 20473 89
all 20474
imp 20475 89
imp 20458 20476
imp 20477 89
imp 20454 20478
imp 20479 89
imp 20480 4642
imp 20481 89
imp 20482 89
all 20483
imp 20484 89
imp 20485 89
all 20486
imp 20487 89
imp 20488 4652
imp 20489 89
imp 20490 89
imp 20449 20491
imp 20492 89
imp 20493 89
all 20494
imp 20495 89
imp 20496 89
all 20497
imp 20498 89
imp 10741 20499
all 20500
all 20501
spec 4667 606 6009
spec 20502 599 20503
spec 20349 650 20504
spec 20278 127 20505
mp 20117 20506 6009
* 606 127
+ 142 20508
= 282 20509
* 777 142
+ 282 20511
= 599 20512
= 7 2718
imp 20514 89
all 20515
imp 20516 89
imp 20517 20297
all 20518
imp 20519 89
imp 3217 20520
imp 20521 89
imp 20522 89
imp 2645 20523
imp 20524 89
imp 20525 89
all 20526
imp 20527 89
imp 20528 89
all 20529
imp 20530 89
imp 18717 1803
imp 9139 10995
imp 20533 89
imp 20534 89
imp 18723 20535
imp 20536 89
imp 20537 89
all 20538
imp 20539 89
imp 20540 89
all 20541
imp 20542 89
imp 20543 89
all 20544
imp 20545 89
imp 20546 89
all 20547
imp 20548 89
imp 18722 20549
imp 20550 89
imp 20532 20551
imp 20552 89
imp 18605 2863
imp 20554 89
imp 20555 89
imp 20553 20556
imp 20557 89
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
all 20562
imp 20563 89
= 599 8
imp 20565 89
imp 20564 20566
imp 20567 89
imp 20568 89
imp 20531 20569
imp 20570 89
imp 20571 89
all 20572
imp 20573 89
imp 20574 89
all 20575
= 3145 3548
imp 20577 89
all 20578
imp 20579 89
+ 3553 606
= 17 20581
imp 20582 89
all 20583
imp 20584 89
imp 20585 89
imp 20580 20586
imp 20587 89
imp 20588 19975
imp 20589 89
imp 20590 89
imp 2645 20591
imp 20592 89
imp 20593 89
all 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
imp 7121 20158
imp 20600 89
imp 20601 89
imp 2645 20602
imp 20603 89
imp 20604 89
all 20605
imp 20606 89
imp 20607 89
all 20608
imp 20609 89
= 7 3194
imp 20611 89
all 20612
imp 20613 89
* 5 9395
s 20615
+ 20616 1
= 20617 288
imp 20618 89
all 20619
imp 20620 89
+ 293 20615
= 142 20622
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
imp 20621 20627
imp 20628 89
imp 281 20629
imp 2815 20630
all 20631
all 20632
imp 20633 2850
imp 20634 89
imp 20635 89
imp 262 20636
imp 20637 89
imp 20638 89
all 20639
imp 20640 89
imp 20641 89
all 20642
imp 20643 89
imp 20644 2863
imp 20645 89
imp 20646 89
imp 20416 20647
imp 20648 89
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
imp 20655 2892
imp 20656 89
imp 20657 89
imp 556 20658
imp 20659 89
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
all 20664
imp 20665 89
imp 20614 20666
all 20667
imp 20668 89
imp 7547 20669
imp 20670 89
imp 20671 89
imp 2645 20672
imp 20673 89
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
all 20678
imp 20679 89
imp 18645 2863
imp 20681 89
imp 20682 89
imp 18831 20683
imp 20684 89
imp 20685 89
all 20686
imp 20687 89
imp 20688 89
all 20689
imp 20690 89
imp 20691 4652
imp 20692 89
imp 20693 89
imp 20680 20694
imp 20695 89
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
all 20700
imp 20701 89
imp 20610 20702
imp 4373 20297
all 20704
imp 20705 89
imp 1197 20706
imp 20707 89
imp 20708 89
imp 2645 20709
imp 20710 89
imp 20711 89
all 20712
imp 20713 89
imp 20714 89
all 20715
imp 20716 89
+ 5171 1
= 20718 282
imp 20719 89
all 20720
imp 20721 89
imp 20722 1803
= 2657 4404
imp 20724 89
all 20725
imp 20726 89
= 2662 9651
v n29
= 184 20729
imp 20730 89
all 20731
imp 20732 89
imp 20733 2685
all 20734
all 20735
s 18247
* 20737 5
s 20738
= 2474 20739
imp 20740 89
all 20741
imp 20742 89
* 1 20739
+ 20744 282
= 17 20745
imp 20746 89
all 20747
imp 20748 89
imp 20749 89
imp 20743 20750
imp 20751 89
imp 20752 89
imp 20736 20753
imp 20754 89
imp 20755 89
imp 262 20756
imp 20757 89
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
all 20762
imp 20763 89
imp 20764 2790
imp 20765 89
imp 20766 89
imp 20728 20767
imp 20768 89
imp 20769 89
all 20770
imp 20771 89
imp 20772 89
all 20773
imp 20774 89
imp 20775 89
all 20776
imp 20777 89
imp 20778 89
all 20779
imp 20780 89
imp 20727 20781
imp 20782 89
imp 20723 20783
imp 20784 89
* 5 9651
s 20786
+ 20787 1
= 20788 288
imp 20789 89
all 20790
imp 20791 89
+ 293 20786
= 142 20793
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
imp 20792 20798
imp 20799 89
imp 281 20800
imp 2815 20801
all 20802
all 20803
imp 20804 2850
imp 20805 89
imp 20806 89
imp 262 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 20815 2863
imp 20816 89
imp 20817 89
imp 20785 20818
imp 20819 89
imp 20820 89
all 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 20826 2892
imp 20827 89
imp 20828 89
imp 556 20829
imp 20830 89
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
imp 4391 20837
all 20838
imp 20839 89
imp 2434 20840
imp 20841 89
imp 20842 89
imp 2645 20843
imp 20844 89
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
all 20849
imp 20850 89
= 9640 599
imp 20852 89
all 20853
imp 20854 89
imp 20855 1803
= 3152 4402
imp 20857 89
all 20858
imp 20859 89
= 3157 4241
imp 9686 4575
imp 20862 89
imp 20863 89
imp 20861 20864
imp 20865 89
imp 20866 89
all 20867
imp 20868 89
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
all 20873
imp 20874 89
imp 20875 89
all 20876
imp 20877 89
imp 20860 20878
imp 20879 89
imp 20856 20880
imp 20881 89
imp 2927 9723
all 20883
all 20884
imp 20885 4628
imp 20886 89
imp 20887 89
imp 262 20888
imp 20889 89
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
imp 20896 2863
imp 20897 89
imp 20898 89
imp 20882 20899
imp 20900 89
imp 20901 89
all 20902
imp 20903 89
imp 20904 89
all 20905
imp 20906 89
imp 20907 4652
imp 20908 89
imp 20909 89
imp 20851 20910
imp 20911 89
imp 20912 89
all 20913
imp 20914 89
imp 20915 89
all 20916
imp 20917 89
imp 20717 20918
all 20919
imp 20416 4330
imp 20921 89
imp 20922 89
all 20923
imp 20924 89
imp 20925 89
all 20926
imp 20927 89
imp 20928 2892
imp 20929 89
imp 20930 89
imp 556 20931
imp 20932 89
imp 20933 89
all 20934
imp 20935 89
imp 20936 89
all 20937
imp 20938 89
imp 4373 20939
all 20940
imp 20941 89
imp 1197 20942
imp 20943 89
imp 20944 89
imp 2645 20945
imp 20946 89
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
+ 9659 1
= 20954 282
imp 20955 89
all 20956
imp 20957 89
imp 20958 1803
= 2657 9104
imp 20960 89
all 20961
imp 20962 89
= 2662 9887
v n30
= 184 20965
imp 20966 89
all 20967
imp 20968 89
imp 20969 2685
all 20970
all 20971
s 20361
* 20973 5
s 20974
= 2474 20975
imp 20976 89
all 20977
imp 20978 89
* 1 20975
+ 20980 282
= 17 20981
imp 20982 89
all 20983
imp 20984 89
imp 20985 89
imp 20979 20986
imp 20987 89
imp 20988 89
imp 20972 20989
imp 20990 89
imp 20991 89
imp 262 20992
imp 20993 89
imp 20994 89
all 20995
imp 20996 89
imp 20997 89
all 20998
imp 20999 89
imp 21000 2790
imp 21001 89
imp 21002 89
imp 20964 21003
imp 21004 89
imp 21005 89
all 21006
imp 21007 89
imp 21008 89
all 21009
imp 21010 89
imp 21011 89
all 21012
imp 21013 89
imp 21014 89
all 21015
imp 21016 89
imp 20963 21017
imp 21018 89
imp 20959 21019
imp 21020 89
imp 21021 4493
imp 21022 89
imp 21023 89
all 21024
imp 21025 89
imp 21026 89
all 21027
imp 21028 89
imp 21029 2892
imp 21030 89
imp 21031 89
imp 556 21032
imp 21033 89
imp 21034 89
all 21035
imp 21036 89
imp 21037 89
all 21038
imp 21039 89
imp 4391 21040
all 21041
imp 21042 89
imp 2434 21043
imp 21044 89
imp 21045 89
imp 2645 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
all 21052
imp 21053 89
= 9876 599
imp 21055 89
all 21056
imp 21057 89
imp 21058 1803
= 3152 2665
imp 21060 89
all 21061
imp 21062 89
= 3157 4011
imp 9922 4575
imp 21065 89
imp 21066 89
imp 21064 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
imp 21063 21081
imp 21082 89
imp 21059 21083
imp 21084 89
imp 21085 4642
imp 21086 89
imp 21087 89
all 21088
imp 21089 89
imp 21090 89
all 21091
imp 21092 89
imp 21093 4652
imp 21094 89
imp 21095 89
imp 21054 21096
imp 21097 89
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
all 21102
imp 21103 89
imp 20953 21104
all 21105
all 21106
spec 4667 810 6009
spec 21107 777 21108
spec 20920 606 21109
spec 20703 142 21110
mp 20599 21111 6009
* 810 282
+ 599 21113
= 606 21114
* 2366 599
+ 606 21116
= 777 21117
= 810 1
= 13325 1
+ 10423 142
* 2726 17
+ 142 21122
+ 21123 282
= 21124 1
+ 10423 10424
+ 21123 10453
= 21127 1
* 2366 8
+ 1731 21129
* 2726 18
+ 2922 21131
= 21132 1
+ 606 21129
+ 777 21131
+ 777 7447
= 21135 21136
refl 599
law 21138
subst 6641 599 8 6009 21139
refl 21134
law 21141
subst 21137 8 599 21140 21142
+ 1 21131
= 21132 21144
subst 6699 606 1731 6009 10761
refl 21130
law 21147
subst 21145 1731 606 21146 21148
subst 21133 21134 21117 21143 21149
* 1 2366
+ 2367 2516
+ 21151 21152
= 1 21132
+ 21151 2367
+ 2516 21155
+ 127 142
* 17 2726
+ 4597 21158
+ 21157 21159
= 21160 1
+ 2367 127
+ 21151 21162
+ 17 21163
+ 21158 142
+ 4597 21165
+ 127 21166
= 21167 1
+ 17 21162
+ 21151 21169
+ 127 21165
+ 4597 21171
+ 4597 1
= 21172 21173
+ 21158 1
+ 127 21175
+ 21158 128
= 21176 21177
spec 14490 2367 14491
spec 21178 127 21179
refl 21170
law 21181
subst 21174 21169 21152 21180 21182
+ 127 21173
+ 4597 128
= 21184 21185
spec 14490 21151 14491
spec 21186 21162 21187
subst 21168 21170 21153 21183 21188
+ 127 21155
+ 17 21190
+ 142 21159
+ 127 21192
= 21193 128
= 21192 1
+ 127 2367
+ 21151 21196
+ 142 21158
+ 4597 21198
= 21199 21173
spec 10359 2367 10360
refl 21197
law 21202
subst 21200 21196 21162 21201 21203
+ 142 21173
+ 4597 143
= 21205 21206
spec 14390 21151 14391
spec 21207 2367 21208
subst 21195 21197 21163 21204 21209
refl 21191
law 21211
subst 21194 21190 21163 21210 21212
+ 21157 1
+ 127 143
= 21214 21215
spec 14508 127 14509
spec 21216 21155 21217
subst 21161 21191 21164 21213 21218
subst 21161 21164 21153 21189 21219
+ 2516 21129
+ 21157 21131
= 21222 21214
= 21131 1
* 2366 13
+ 5 17
* 2726 21226
= 21227 1
+ 6146 6144
+ 7445 21122
= 21230 1
+ 21151 6144
+ 4597 21122
= 21233 21173
* 1 2726
= 7447 21235
spec 66 2366 6009
spec 21236 5 21237
refl 21232
law 21239
subst 21234 6144 2367 21238 21240
+ 1 21122
= 21230 21242
spec 21236 1 21237
refl 21229
law 21245
subst 21243 6146 21151 21244 21246
subst 21231 21232 21155 21241 21247
* 2726 8
+ 7445 7447
= 21249 21250
* 2663 8
+ 10475 10477
= 21252 21253
all 21254
spec 74 2366 6009
spec 21255 1 21256
spec 21251 5 21257
subst 21228 21229 21155 21248 21258
= 21131 7447
spec 8323 1 8324
refl 21129
law 21262
subst 21260 8 13 21261 21263
subst 21224 21225 21155 21259 21264
refl 21221
law 21266
subst 21223 21129 21155 21265 21267
spec 10359 17 10360
subst 21145 1731 2516 21269 21148
subst 21133 21221 21156 21268 21270
subst 21133 21156 21153 21220 21271
subst 21154 21130 21153 21272 21148
+ 21151 17
+ 21162 21274
+ 4597 127
+ 21165 21276
= 21277 1
+ 21151 2516
+ 2367 21279
+ 21158 21173
+ 4597 21175
= 21281 21282
* 127 2663
+ 21284 8
+ 21284 1
+ 5 21286
= 21285 21287
all 21288
spec 34 2367 6009
spec 21289 21151 21290
spec 21283 2516 21291
+ 127 21274
+ 2367 21293
+ 142 21276
+ 21158 21295
= 21296 21175
= 21295 1
+ 21151 1731
+ 4597 2922
= 21300 21173
refl 21299
law 21302
subst 21301 1731 2516 21269 21303
spec 21207 17 21208
subst 21298 21299 21279 21304 21305
refl 21294
law 21307
subst 21297 21293 21279 21306 21308
+ 21165 1
+ 21158 143
= 21310 21311
+ 21284 5
+ 21313 1
= 21314 21285
all 21315
spec 23 2367 6009
spec 21316 127 21317
spec 21312 21274 21318
subst 21278 21294 21280 21309 21319
subst 21278 21280 21153 21292 21320
+ 21162 10424
+ 21165 10453
= 21323 21310
= 10453 1
+ 17 21151
spec 8880 21151 8881
= 10453 128
refl 10424
law 21329
subst 21328 6146 21151 21244 21330
subst 21325 21326 21274 21327 21331
refl 21322
law 21333
subst 21324 10424 21274 21332 21334
+ 1 10453
= 21127 21336
= 21123 1
= 21123 143
refl 10423
law 21340
subst 21339 6144 2367 21238 21341
subst 21338 21196 21162 21201 21342
refl 21126
law 21344
subst 21337 10423 21162 21343 21345
subst 21128 21322 21275 21335 21346
subst 21128 21275 21153 21321 21347
subst 21128 21153 21130 21273 21348
subst 21128 21130 21117 21150 21349
+ 21123 1
= 21124 21351
= 9093 3202
imp 21353 89
all 21354
imp 21355 89
imp 21356 1803
= 4000 3194
imp 21358 89
all 21359
imp 21360 89
+ 2690 127
= 21362 2665
= 649 19216
imp 21364 89
all 21365
imp 21366 89
+ 19221 142
= 17 21368
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 21367 21373
imp 21374 89
imp 21375 89
imp 19214 21376
imp 21377 89
imp 21378 89
imp 262 21379
imp 21380 89
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
all 21385
imp 21386 89
imp 21387 2787
imp 21388 89
imp 21389 89
imp 9139 21390
imp 21391 89
imp 21392 89
imp 21363 21393
imp 21394 89
imp 21395 89
all 21396
imp 21397 89
imp 21398 89
all 21399
imp 21400 89
imp 21401 89
all 21402
imp 21403 89
imp 21404 89
all 21405
imp 21406 89
imp 21361 21407
imp 21408 89
imp 21357 21409
imp 21410 89
imp 4962 7600
all 21412
all 21413
= 752 4968
imp 21415 89
all 21416
imp 21417 89
+ 4973 127
= 17 21419
imp 21420 89
all 21421
imp 21422 89
imp 21423 89
imp 21418 21424
imp 21425 89
imp 21426 89
imp 21414 21427
imp 21428 89
imp 21429 89
imp 262 21430
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
imp 21435 89
all 21436
imp 21437 89
imp 21438 5088
imp 21439 89
imp 21440 89
imp 21411 21441
imp 21442 89
imp 21443 89
all 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
= 16555 3202
imp 21450 89
all 21451
imp 21452 89
imp 21453 1803
= 4000 4545
imp 21455 89
all 21456
imp 21457 89
= 21362 4249
imp 16600 21390
imp 21460 89
imp 21461 89
imp 21459 21462
imp 21463 89
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
all 21471
imp 21472 89
imp 21473 89
all 21474
imp 21475 89
imp 21458 21476
imp 21477 89
imp 21454 21478
imp 21479 89
= 599 59
imp 21481 89
imp 21438 21482
imp 21483 89
imp 21484 89
imp 21480 21485
imp 21486 89
imp 21487 89
all 21488
imp 21489 89
imp 21490 89
all 21491
imp 21492 89
= 16705 3166
imp 21494 89
all 21495
imp 21496 89
imp 21497 1803
= 4392 2690
imp 21499 89
all 21500
imp 21501 89
+ 4687 127
= 21503 4020
= 649 5181
imp 21505 89
all 21506
imp 21507 89
+ 5186 142
= 17 21509
imp 21510 89
all 21511
imp 21512 89
imp 21513 89
imp 21508 21514
imp 21515 89
imp 21516 89
imp 5178 21517
imp 21518 89
imp 21519 89
imp 262 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 21528 2787
imp 21529 89
imp 21530 89
imp 16750 21531
imp 21532 89
imp 21533 89
imp 21504 21534
imp 21535 89
imp 21536 89
all 21537
imp 21538 89
imp 21539 89
all 21540
imp 21541 89
imp 21542 89
all 21543
imp 21544 89
imp 21545 89
all 21546
imp 21547 89
imp 21502 21548
imp 21549 89
imp 21498 21550
imp 21551 89
imp 15120 9466
all 21553
all 21554
= 752 15126
imp 21556 89
all 21557
imp 21558 89
+ 15131 127
= 17 21560
imp 21561 89
all 21562
imp 21563 89
imp 21564 89
imp 21559 21565
imp 21566 89
imp 21567 89
imp 21555 21568
imp 21569 89
imp 21570 89
imp 262 21571
imp 21572 89
imp 21573 89
all 21574
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
= 606 59
imp 21580 89
imp 21579 21581
imp 21582 89
imp 21583 89
imp 21552 21584
imp 21585 89
imp 21586 89
all 21587
imp 21588 89
imp 21589 89
all 21590
imp 21591 89
= 9384 3166
imp 21593 89
all 21594
imp 21595 89
imp 21596 1803
= 4392 2689
imp 21598 89
all 21599
imp 21600 89
= 21503 4019
imp 9429 21531
imp 21603 89
imp 21604 89
imp 21602 21605
imp 21606 89
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
all 21611
imp 21612 89
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
all 21617
imp 21618 89
imp 21601 21619
imp 21620 89
imp 21597 21621
imp 21622 89
= 282 59
imp 21624 89
imp 21579 21625
imp 21626 89
imp 21627 89
imp 21623 21628
imp 21629 89
imp 21630 89
all 21631
imp 21632 89
imp 21633 89
all 21634
imp 21635 89
+ 127 7447
= 282 21637
imp 20691 21638
imp 21636 21639
imp 21592 21640
= 16858 4545
imp 21642 89
all 21643
imp 21644 89
imp 21645 1803
= 9093 4687
imp 21647 89
all 21648
imp 21649 89
+ 4249 127
= 21651 4412
= 649 16575
imp 21653 89
all 21654
imp 21655 89
+ 16580 142
= 17 21657
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
imp 21656 21662
imp 21663 89
imp 21664 89
imp 16572 21665
imp 21666 89
imp 21667 89
imp 262 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
imp 21673 89
all 21674
imp 21675 89
imp 21676 2787
imp 21677 89
imp 21678 89
imp 16903 21679
imp 21680 89
imp 21681 89
imp 21652 21682
imp 21683 89
imp 21684 89
all 21685
imp 21686 89
imp 21687 89
all 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
imp 21650 21696
imp 21697 89
imp 21646 21698
imp 21699 89
imp 19544 9723
all 21701
all 21702
= 752 19549
imp 21704 89
all 21705
imp 21706 89
+ 19554 127
= 17 21708
imp 21709 89
all 21710
imp 21711 89
imp 21712 89
imp 21707 21713
imp 21714 89
imp 21715 89
imp 21703 21716
imp 21717 89
imp 21718 89
imp 262 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
all 21725
imp 21726 89
= 777 59
imp 21728 89
imp 21727 21729
imp 21730 89
imp 21731 89
imp 21700 21732
imp 21733 89
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
all 21738
imp 21739 89
= 9640 4545
imp 21741 89
all 21742
imp 21743 89
imp 21744 1803
= 9093 4402
imp 21746 89
all 21747
imp 21748 89
= 21651 4241
imp 9686 21679
imp 21751 89
imp 21752 89
imp 21750 21753
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
imp 21758 89
all 21759
imp 21760 89
imp 21761 89
all 21762
imp 21763 89
imp 21764 89
all 21765
imp 21766 89
imp 21749 21767
imp 21768 89
imp 21745 21769
imp 21770 89
imp 21727 5132
imp 21772 89
imp 21773 89
imp 21771 21774
imp 21775 89
imp 21776 89
all 21777
imp 21778 89
imp 21779 89
all 21780
imp 21781 89
= 9640 3194
imp 21783 89
all 21784
imp 21785 89
imp 21786 1803
+ 3194 1
= 21788 4402
imp 21789 89
all 21790
imp 21791 89
+ 2665 127
= 21793 4241
= 649 9114
imp 21795 89
all 21796
imp 21797 89
+ 9119 142
= 17 21799
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
imp 21798 21804
imp 21805 89
imp 21806 89
imp 9111 21807
imp 21808 89
imp 21809 89
imp 262 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
imp 21815 89
all 21816
imp 21817 89
imp 21818 2787
imp 21819 89
imp 21820 89
imp 9686 21821
imp 21822 89
imp 21823 89
imp 21794 21824
imp 21825 89
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
all 21830
imp 21831 89
imp 21832 89
all 21833
imp 21834 89
imp 21835 89
all 21836
imp 21837 89
imp 21792 21838
imp 21839 89
imp 21787 21840
imp 21841 89
imp 4683 9723
all 21843
all 21844
= 752 4689
imp 21846 89
all 21847
imp 21848 89
+ 4694 127
= 17 21850
imp 21851 89
all 21852
imp 21853 89
imp 21854 89
imp 21849 21855
imp 21856 89
imp 21857 89
imp 21845 21858
imp 21859 89
imp 21860 89
imp 262 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
imp 21869 2863
imp 21870 89
imp 21871 89
imp 21842 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
+ 5 10477
= 599 21881
imp 21880 21882
imp 21782 21883
imp 21740 21884
all 21885
= 17010 2690
imp 21887 89
all 21888
imp 21889 89
imp 21890 1803
= 9384 4249
imp 21892 89
all 21893
imp 21894 89
+ 4020 127
= 21896 9112
= 649 16725
imp 21898 89
all 21899
imp 21900 89
+ 16730 142
= 17 21902
imp 21903 89
all 21904
imp 21905 89
imp 21906 89
imp 21901 21907
imp 21908 89
imp 21909 89
imp 16722 21910
imp 21911 89
imp 21912 89
imp 262 21913
imp 21914 89
imp 21915 89
all 21916
imp 21917 89
imp 21918 89
all 21919
imp 21920 89
imp 21921 2787
imp 21922 89
imp 21923 89
imp 17056 21924
imp 21925 89
imp 21926 89
imp 21897 21927
imp 21928 89
imp 21929 89
all 21930
imp 21931 89
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
imp 21938 89
all 21939
imp 21940 89
imp 21895 21941
imp 21942 89
imp 21891 21943
imp 21944 89
imp 19694 10587
all 21946
all 21947
= 752 19699
imp 21949 89
all 21950
imp 21951 89
+ 19704 127
= 17 21953
imp 21954 89
all 21955
imp 21956 89
imp 21957 89
imp 21952 21958
imp 21959 89
imp 21960 89
imp 21948 21961
imp 21962 89
imp 21963 89
imp 262 21964
imp 21965 89
imp 21966 89
all 21967
imp 21968 89
imp 21969 89
all 21970
imp 21971 89
imp 21972 5088
imp 21973 89
imp 21974 89
imp 21945 21975
imp 21976 89
imp 21977 89
all 21978
imp 21979 89
imp 21980 89
all 21981
imp 21982 89
= 9876 2690
imp 21984 89
all 21985
imp 21986 89
imp 21987 1803
= 9384 2665
imp 21989 89
all 21990
imp 21991 89
= 21896 4011
imp 9922 21924
imp 21994 89
imp 21995 89
imp 21993 21996
imp 21997 89
imp 21998 89
all 21999
imp 22000 89
imp 22001 89
all 22002
imp 22003 89
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
all 22008
imp 22009 89
imp 21992 22010
imp 22011 89
imp 21988 22012
imp 22013 89
imp 21972 5132
imp 22015 89
imp 22016 89
imp 22014 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
imp 22022 89
all 22023
imp 22024 89
= 9876 2689
imp 22026 89
all 22027
imp 22028 89
imp 22029 1803
+ 2689 1
= 22031 2665
imp 22032 89
all 22033
imp 22034 89
+ 4019 127
= 22036 4011
= 649 9404
imp 22038 89
all 22039
imp 22040 89
+ 9409 142
= 17 22042
imp 22043 89
all 22044
imp 22045 89
imp 22046 89
imp 22041 22047
imp 22048 89
imp 22049 89
imp 9402 22050
imp 22051 89
imp 22052 89
imp 262 22053
imp 22054 89
imp 22055 89
all 22056
imp 22057 89
imp 22058 89
all 22059
imp 22060 89
imp 22061 2787
imp 22062 89
imp 22063 89
imp 9922 22064
imp 22065 89
imp 22066 89
imp 22037 22067
imp 22068 89
imp 22069 89
all 22070
imp 22071 89
imp 22072 89
all 22073
imp 22074 89
imp 22075 89
all 22076
imp 22077 89
imp 22078 89
all 22079
imp 22080 89
imp 22035 22081
imp 22082 89
imp 22030 22083
imp 22084 89
imp 4245 10587
all 22086
all 22087
= 752 4251
imp 22089 89
all 22090
imp 22091 89
+ 4256 127
= 17 22093
imp 22094 89
all 22095
imp 22096 89
imp 22097 89
imp 22092 22098
imp 22099 89
imp 22100 89
imp 22088 22101
imp 22102 89
imp 22103 89
imp 262 22104
imp 22105 89
imp 22106 89
all 22107
imp 22108 89
imp 22109 89
all 22110
imp 22111 89
imp 22112 2863
imp 22113 89
imp 22114 89
imp 22085 22115
imp 22116 89
imp 22117 89
all 22118
imp 22119 89
imp 22120 89
all 22121
imp 22122 89
* 2718 1
+ 5 22124
= 17 22125
imp 22123 22126
imp 22025 22127
imp 21983 22128
all 22129
all 22130
= 17200 876
imp 22132 89
all 22133
imp 22134 89
imp 22135 1803
= 4952 4020
imp 22137 89
all 22138
imp 22139 89
= 4957 5171
imp 17246 5031
imp 22142 89
imp 22143 89
imp 22141 22144
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
all 22150
imp 22151 89
imp 22152 89
all 22153
imp 22154 89
imp 22155 89
all 22156
imp 22157 89
imp 22140 22158
imp 22159 89
imp 22136 22160
imp 22161 89
imp 5056 16325
all 22163
all 22164
imp 22165 5075
imp 22166 89
imp 22167 89
imp 262 22168
imp 22169 89
imp 22170 89
all 22171
imp 22172 89
imp 22173 89
all 22174
imp 22175 89
imp 22176 5088
imp 22177 89
imp 22178 89
imp 22162 22179
imp 22180 89
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
all 22185
imp 22186 89
= 10641 876
imp 22188 89
all 22189
imp 22190 89
imp 22191 1803
= 4952 4019
imp 22193 89
all 22194
imp 22195 89
= 4957 4404
imp 10687 5031
imp 22198 89
imp 22199 89
imp 22197 22200
imp 22201 89
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
imp 22208 89
all 22209
imp 22210 89
imp 22211 89
all 22212
imp 22213 89
imp 22196 22214
imp 22215 89
imp 22192 22216
imp 22217 89
imp 22176 5132
imp 22219 89
imp 22220 89
imp 22218 22221
imp 22222 89
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
all 22227
imp 22228 89
= 10641 599
imp 22230 89
all 22231
imp 22232 89
imp 22233 1803
= 3152 4019
imp 22235 89
all 22236
imp 22237 89
= 3157 4404
imp 10687 4575
imp 22240 89
imp 22241 89
imp 22239 22242
imp 22243 89
imp 22244 89
all 22245
imp 22246 89
imp 22247 89
all 22248
imp 22249 89
imp 22250 89
all 22251
imp 22252 89
imp 22253 89
all 22254
imp 22255 89
imp 22238 22256
imp 22257 89
imp 22234 22258
imp 22259 89
imp 2927 16325
all 22261
all 22262
imp 22263 4628
imp 22264 89
imp 22265 89
imp 262 22266
imp 22267 89
imp 22268 89
all 22269
imp 22270 89
imp 22271 89
all 22272
imp 22273 89
imp 22274 2863
imp 22275 89
imp 22276 89
imp 22260 22277
imp 22278 89
imp 22279 89
all 22280
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
* 3194 1
+ 5 22286
= 17 22287
imp 22285 22288
imp 22229 22289
imp 22187 22290
all 22291
all 22292
all 22293
+ 5179 1
= 22295 876
imp 22296 89
all 22297
imp 22298 89
imp 22299 1803
= 4952 4412
imp 22301 89
all 22302
imp 22303 89
= 4957 9659
= 184 20737
imp 22306 89
all 22307
imp 22308 89
imp 22309 2685
all 22310
all 22311
s 17021
* 22313 5
s 22314
= 2474 22315
imp 22316 89
all 22317
imp 22318 89
* 1 22315
+ 22320 282
= 17 22321
imp 22322 89
all 22323
imp 22324 89
imp 22325 89
imp 22319 22326
imp 22327 89
imp 22328 89
imp 22312 22329
imp 22330 89
imp 22331 89
imp 262 22332
imp 22333 89
imp 22334 89
all 22335
imp 22336 89
imp 22337 89
all 22338
imp 22339 89
imp 22340 5031
imp 22341 89
imp 22342 89
imp 22305 22343
imp 22344 89
imp 22345 89
all 22346
imp 22347 89
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 22354 89
all 22355
imp 22356 89
imp 22304 22357
imp 22358 89
imp 22300 22359
imp 22360 89
imp 22361 5091
imp 22362 89
imp 22363 89
all 22364
imp 22365 89
imp 22366 89
all 22367
imp 22368 89
= 18236 876
imp 22370 89
all 22371
imp 22372 89
imp 22373 1803
= 4952 4241
imp 22375 89
all 22376
imp 22377 89
= 4957 9104
imp 18281 5031
imp 22380 89
imp 22381 89
imp 22379 22382
imp 22383 89
imp 22384 89
all 22385
imp 22386 89
imp 22387 89
all 22388
imp 22389 89
imp 22390 89
all 22391
imp 22392 89
imp 22393 89
all 22394
imp 22395 89
imp 22378 22396
imp 22397 89
imp 22374 22398
imp 22399 89
imp 22400 5135
imp 22401 89
imp 22402 89
all 22403
imp 22404 89
imp 22405 89
all 22406
imp 22407 89
= 18236 599
imp 22409 89
all 22410
imp 22411 89
imp 22412 1803
= 3152 4241
imp 22414 89
all 22415
imp 22416 89
= 3157 9104
imp 18281 4575
imp 22419 89
imp 22420 89
imp 22418 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
imp 22426 89
all 22427
imp 22428 89
imp 22429 89
all 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 22417 22435
imp 22436 89
imp 22413 22437
imp 22438 89
imp 22439 4642
imp 22440 89
imp 22441 89
all 22442
imp 22443 89
imp 22444 89
all 22445
imp 22446 89
imp 22447 5145
imp 22408 22448
imp 22369 22449
all 22450
all 22451
all 22452
all 22453
spec 5153 2726 6009
spec 22454 2366 22455
spec 22294 810 22456
spec 22131 142 22457
spec 21886 17 22458
spec 21641 1 22459
mp 21493 22460 6009
mp 21449 22461 6009
mp 20564 22462 6009
refl 21121
law 22464
subst 21352 142 10424 22463 22465
subst 21125 21126 21117 21350 22466
= 13325 14496
= 4952 5003
imp 22469 89
all 22470
imp 22471 89
+ 5008 599
= 17 22473
imp 22474 89
all 22475
imp 22476 89
imp 22477 89
imp 22472 22478
imp 22479 89
= 7 3166
imp 22481 89
all 22482
imp 22483 89
imp 22484 20297
all 22485
imp 22486 89
imp 22480 22487
imp 22488 89
imp 22489 89
imp 2645 22490
imp 22491 89
imp 22492 89
all 22493
imp 22494 89
imp 22495 89
all 22496
imp 22497 89
= 4527 5003
imp 22499 89
all 22500
imp 22501 89
+ 5008 777
= 17 22503
imp 22504 89
all 22505
imp 22506 89
imp 22507 89
imp 22502 22508
imp 22509 89
= 22295 282
imp 22511 89
all 22512
imp 22513 89
imp 22514 1803
= 2657 4412
imp 22516 89
all 22517
imp 22518 89
= 2662 9659
imp 22340 2790
imp 22521 89
imp 22522 89
imp 22520 22523
imp 22524 89
imp 22525 89
all 22526
imp 22527 89
imp 22528 89
all 22529
imp 22530 89
imp 22531 89
all 22532
imp 22533 89
imp 22534 89
all 22535
imp 22536 89
imp 22519 22537
imp 22538 89
imp 22515 22539
imp 22540 89
imp 22541 17110
imp 22542 89
imp 22543 89
all 22544
imp 22545 89
imp 22546 89
all 22547
imp 22548 89
imp 22549 2892
imp 22550 89
imp 22551 89
imp 556 22552
imp 22553 89
imp 22554 89
all 22555
imp 22556 89
imp 22557 89
all 22558
imp 22559 89
imp 22484 22560
all 22561
imp 22562 89
imp 22510 22563
imp 22564 89
imp 22565 89
imp 2645 22566
imp 22567 89
imp 22568 89
all 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
= 2651 11767
imp 22575 89
all 22576
imp 22577 89
+ 11772 810
= 17 22579
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
imp 22578 22584
imp 22585 89
= 7 4545
imp 22587 89
all 22588
imp 22589 89
+ 16573 1
= 22591 282
imp 22592 89
all 22593
imp 22594 89
imp 22595 1803
= 2657 9112
imp 22597 89
all 22598
imp 22599 89
= 2662 9895
= 184 20973
imp 22602 89
all 22603
imp 22604 89
imp 22605 2685
all 22606
all 22607
s 17211
* 22609 5
s 22610
= 2474 22611
imp 22612 89
all 22613
imp 22614 89
* 1 22611
+ 22616 282
= 17 22617
imp 22618 89
all 22619
imp 22620 89
imp 22621 89
imp 22615 22622
imp 22623 89
imp 22624 89
imp 22608 22625
imp 22626 89
imp 22627 89
imp 262 22628
imp 22629 89
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 22636 2790
imp 22637 89
imp 22638 89
imp 22601 22639
imp 22640 89
imp 22641 89
all 22642
imp 22643 89
imp 22644 89
all 22645
imp 22646 89
imp 22647 89
all 22648
imp 22649 89
imp 22650 89
all 22651
imp 22652 89
imp 22600 22653
imp 22654 89
imp 22596 22655
imp 22656 89
imp 22657 20647
imp 22658 89
imp 22659 89
all 22660
imp 22661 89
imp 22662 89
all 22663
imp 22664 89
imp 22665 2892
imp 22666 89
imp 22667 89
imp 556 22668
imp 22669 89
imp 22670 89
all 22671
imp 22672 89
imp 22673 89
all 22674
imp 22675 89
imp 22590 22676
all 22677
imp 22678 89
imp 22586 22679
imp 22680 89
imp 22681 89
imp 2645 22682
imp 22683 89
imp 22684 89
all 22685
imp 22686 89
imp 22687 89
all 22688
imp 22689 89
= 3145 11767
imp 22691 89
all 22692
imp 22693 89
+ 11772 606
= 17 22695
imp 22696 89
all 22697
imp 22698 89
imp 22699 89
imp 22694 22700
imp 22701 89
imp 22590 20666
all 22703
imp 22704 89
imp 22702 22705
imp 22706 89
imp 22707 89
imp 2645 22708
imp 22709 89
imp 22710 89
all 22711
imp 22712 89
imp 22713 89
all 22714
imp 22715 89
imp 10930 20669
imp 22717 89
imp 22718 89
imp 2645 22719
imp 22720 89
imp 22721 89
all 22722
imp 22723 89
imp 22724 89
all 22725
imp 22726 89
= 599 10445
imp 22727 22728
imp 22716 22729
imp 22690 22730
= 4669 4968
imp 22732 89
all 22733
imp 22734 89
+ 4973 2366
= 17 22736
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
imp 22735 22741
imp 22742 89
= 7 2690
imp 22744 89
all 22745
imp 22746 89
+ 16723 1
= 22748 282
imp 22749 89
all 22750
imp 22751 89
imp 22752 1803
= 2657 5171
imp 22754 89
all 22755
imp 22756 89
= 2662 10660
s 20729
= 184 22759
imp 22760 89
all 22761
imp 22762 89
imp 22763 2685
all 22764
all 22765
s 20737
* 22767 5
s 22768
= 2474 22769
imp 22770 89
all 22771
imp 22772 89
* 1 22769
+ 22774 282
= 17 22775
imp 22776 89
all 22777
imp 22778 89
imp 22779 89
imp 22773 22780
imp 22781 89
imp 22782 89
imp 22766 22783
imp 22784 89
imp 22785 89
imp 262 22786
imp 22787 89
imp 22788 89
all 22789
imp 22790 89
imp 22791 89
all 22792
imp 22793 89
imp 22794 2790
imp 22795 89
imp 22796 89
imp 22758 22797
imp 22798 89
imp 22799 89
all 22800
imp 22801 89
imp 22802 89
all 22803
imp 22804 89
imp 22805 89
all 22806
imp 22807 89
imp 22808 89
all 22809
imp 22810 89
imp 22757 22811
imp 22812 89
imp 22753 22813
imp 22814 89
imp 22815 20818
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
all 22821
imp 22822 89
imp 22823 2892
imp 22824 89
imp 22825 89
imp 556 22826
imp 22827 89
imp 22828 89
all 22829
imp 22830 89
imp 22831 89
all 22832
imp 22833 89
imp 22747 22834
all 22835
imp 22836 89
imp 22743 22837
imp 22838 89
imp 22839 89
imp 2645 22840
imp 22841 89
imp 22842 89
all 22843
imp 22844 89
imp 22845 89
all 22846
imp 22847 89
imp 22747 20837
all 22849
imp 22850 89
imp 15712 22851
imp 22852 89
imp 22853 89
imp 2645 22854
imp 22855 89
imp 22856 89
all 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
= 7 2689
imp 22863 89
all 22864
imp 22865 89
imp 22866 20837
all 22867
imp 22868 89
imp 11031 22869
imp 22870 89
imp 22871 89
imp 2645 22872
imp 22873 89
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
= 606 21881
imp 22880 22881
imp 22862 22882
imp 22848 22883
all 22884
= 7 4687
imp 22886 89
all 22887
imp 22888 89
+ 16876 1
= 22890 282
imp 22891 89
all 22892
imp 22893 89
imp 22894 1803
= 2657 9659
imp 22896 89
all 22897
imp 22898 89
= 2662 17021
s 20965
= 184 22901
imp 22902 89
all 22903
imp 22904 89
imp 22905 2685
all 22906
all 22907
s 20973
* 22909 5
s 22910
= 2474 22911
imp 22912 89
all 22913
imp 22914 89
* 1 22911
+ 22916 282
= 17 22917
imp 22918 89
all 22919
imp 22920 89
imp 22921 89
imp 22915 22922
imp 22923 89
imp 22924 89
imp 22908 22925
imp 22926 89
imp 22927 89
imp 262 22928
imp 22929 89
imp 22930 89
all 22931
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
imp 22936 2790
imp 22937 89
imp 22938 89
imp 22900 22939
imp 22940 89
imp 22941 89
all 22942
imp 22943 89
imp 22944 89
all 22945
imp 22946 89
imp 22947 89
all 22948
imp 22949 89
imp 22950 89
all 22951
imp 22952 89
imp 22899 22953
imp 22954 89
imp 22895 22955
imp 22956 89
* 5 9887
s 22958
+ 22959 1
= 22960 288
imp 22961 89
all 22962
imp 22963 89
+ 293 22958
= 142 22965
imp 22966 89
all 22967
imp 22968 89
imp 22969 89
imp 22964 22970
imp 22971 89
imp 281 22972
imp 2815 22973
all 22974
all 22975
imp 22976 2850
imp 22977 89
imp 22978 89
imp 262 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
imp 22984 89
all 22985
imp 22986 89
imp 22987 2863
imp 22988 89
imp 22989 89
imp 22957 22990
imp 22991 89
imp 22992 89
all 22993
imp 22994 89
imp 22995 89
all 22996
imp 22997 89
imp 22998 2892
imp 22999 89
imp 23000 89
imp 556 23001
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
imp 23006 89
all 23007
imp 23008 89
imp 22889 23009
all 23010
imp 23011 89
imp 15139 23012
imp 23013 89
imp 23014 89
imp 2645 23015
imp 23016 89
imp 23017 89
all 23018
imp 23019 89
imp 23020 89
all 23021
imp 23022 89
imp 21021 22990
imp 23024 89
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
all 23029
imp 23030 89
imp 23031 2892
imp 23032 89
imp 23033 89
imp 556 23034
imp 23035 89
imp 23036 89
all 23037
imp 23038 89
imp 23039 89
all 23040
imp 23041 89
imp 22889 23042
all 23043
imp 23044 89
imp 15869 23045
imp 23046 89
imp 23047 89
imp 2645 23048
imp 23049 89
imp 23050 89
all 23051
imp 23052 89
imp 23053 89
all 23054
imp 23055 89
= 7 4402
imp 23057 89
all 23058
imp 23059 89
imp 23060 23042
all 23061
imp 23062 89
imp 18633 23063
imp 23064 89
imp 23065 89
imp 2645 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
imp 23074 22126
imp 23056 23075
imp 23023 23076
all 23077
all 23078
spec 23079 282 6009
spec 22885 127 23080
spec 22731 5 23081
mp 22574 23082 6009
mp 22498 23083 6009
mp 20531 23084 6009
refl 1346
law 23086
subst 22468 282 10423 23085 23087
subst 21120 21121 21117 22467 23088
subst 21119 1346 21117 23089 6009
intro 23090
mp 20565 6009 6009
intro 23092
intro 23093
mp 20567 6009 23094
intro 23095
dne 23096
mp 20565 23091 23097
intro 23098
mp 20564 6009 6009
intro 23100
intro 23101
mp 20567 6009 23102
intro 23103
dne 23104
mp 20564 23099 23105
intro 23106
mp 20568 6009 6009
intro 23108
intro 23109
mp 20570 6009 23110
intro 23111
dne 23112
mp 20568 23107 23113
intro 23114
mp 20531 6009 6009
intro 23116
intro 23117
mp 20570 6009 23118
intro 23119
dne 23120
mp 20531 23115 23121
intro 23122
mp 20571 23123 6009
mp 21118 6009 23124
intro 23125
gen 23126
mp 20573 6009 23127
intro 23128
dne 23129
mp 21115 6009 23130
intro 23131
gen 23132
mp 20576 21112 23133
intro 23134
dne 23135
intro 23136
mp 20080 6009 6009
intro 23138
intro 23139
mp 20082 6009 23140
intro 23141
dne 23142
mp 20080 23137 23143
intro 23144
mp 20079 6009 6009
intro 23146
intro 23147
mp 20082 6009 23148
intro 23149
dne 23150
mp 20079 23145 23151
intro 23152
mp 20083 6009 6009
intro 23154
intro 23155
mp 20085 6009 23156
intro 23157
dne 23158
mp 20083 23153 23159
intro 23160
mp 19986 6009 6009
intro 23162
intro 23163
mp 20085 6009 23164
intro 23165
dne 23166
mp 19986 23161 23167
intro 23168
mp 20086 23169 6009
mp 20513 6009 23170
intro 23171
gen 23172
mp 20088 6009 23173
intro 23174
dne 23175
mp 20510 6009 23176
intro 23177
gen 23178
mp 20091 20507 23179
intro 23180
dne 23181
intro 23182
mp 19604 6009 19025
intro 23184
dne 23185
mp 17970 23183 23186
intro 23187
mp 19603 6009 6009
intro 23189
intro 23190
mp 19604 6009 23191
intro 23192
dne 23193
mp 19603 23188 23194
intro 23195
mp 19605 6009 6009
intro 23197
intro 23198
mp 19607 6009 23199
intro 23200
dne 23201
mp 19605 23196 23202
intro 23203
mp 19529 6009 6009
intro 23205
intro 23206
mp 19607 6009 23207
intro 23208
dne 23209
mp 19529 23204 23210
intro 23211
mp 19608 23212 6009
mp 19972 6009 23213
intro 23214
gen 23215
mp 19610 6009 23216
intro 23217
dne 23218
mp 19970 6009 23219
intro 23220
gen 23221
mp 19613 19969 23222
intro 23223
dne 23224
intro 23225
intro 23226
intro 23227
gen 23228
gen 23229
gen 23230
intro 23231
gen 23232
mp 19184 19496 23233
gen 23234
gen 23235
mp 5306 19124 23236
intro 23237
= 4669 2466
imp 23239 89
all 23240
imp 23241 89
imp 23242 1803
= 15699 2718
imp 4714 15727
imp 23245 89
imp 23246 89
imp 23244 23247
imp 23248 89
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
all 23253
imp 23254 89
imp 23255 89
all 23256
imp 23257 89
imp 23258 89
all 23259
imp 23260 89
imp 13070 23261
imp 23262 89
imp 23243 23263
imp 23264 89
imp 15762 21625
imp 23266 89
imp 23267 89
imp 23265 23268
imp 23269 89
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
all 23274
imp 18077 21482
imp 23276 89
imp 23277 89
imp 18063 23278
imp 23279 89
imp 23280 89
all 23281
imp 23282 89
imp 23283 89
all 23284
* 599 282
= 23286 1
* 14315 142
* 2514 282
= 23289 1
+ 2562 7664
* 142 282
+ 23292 2285
= 23293 1
+ 436 7664
+ 2154 2285
= 23296 1
* 5 21151
+ 436 23298
* 17 4597
+ 2154 23300
= 23301 1
* 2366 59
+ 436 23303
* 2726 69
+ 2154 23305
= 23306 1
+ 606 23303
+ 777 23305
= 23309 21136
subst 6641 599 59 6009 21139
refl 23308
law 23312
subst 23310 59 599 23311 23313
+ 1 23305
= 23306 23315
subst 6699 606 436 6009 10761
refl 23304
law 23318
subst 23316 436 606 23317 23319
subst 23307 23308 21117 23314 23320
* 1 2367
+ 23322 1399
= 1 23306
+ 1399 23322
+ 2562 1
+ 1 2562
= 23326 23327
spec 15 1399 6009
spec 23328 23322 23329
+ 1399 23303
+ 2562 23305
= 23332 23326
= 23305 1
* 2366 64
* 2726 13309
= 23336 1
* 1 6144
* 5 21122
= 23339 59
refl 23338
law 23341
subst 23340 6144 2367 21238 23342
* 21151 5
* 4597 1
* 5 7447
= 23345 23346
spec 85 2366 13298
spec 23347 5 23348
* 6146 5
* 7445 17
= 23351 6536
refl 23350
law 23353
subst 23352 6146 21151 21244 23354
= 1 23351
* 7445 1
* 2726 59
= 23357 23358
* 10475 1
* 2663 59
= 23360 23361
all 23362
spec 86 2366 6009
spec 23363 1 23364
spec 23359 5 23365
subst 23356 23350 23335 23366 23354
subst 23337 23350 23344 23355 23367
subst 23337 23344 23338 23349 23368
subst 23337 23338 23322 23343 23369
= 23305 7447
refl 23303
law 23372
subst 23371 59 64 13318 23373
subst 23334 23335 23322 23370 23374
refl 23331
law 23376
subst 23333 23303 23322 23375 23377
spec 7676 17 7677
subst 23316 436 1399 23379 23319
subst 23307 23331 23325 23378 23380
subst 23307 23325 23323 23330 23381
subst 23324 23304 23323 23382 23319
+ 1399 23298
+ 2562 23300
= 23385 23326
= 23300 1
* 64 2366
spec 13312 2366 13313
* 69 2726
= 23390 21235
refl 13508
law 23392
subst 23391 59 64 13318 23393
= 1 23390
* 163 1
* 127 59
= 23396 23397
all 23398
spec 86 5 6009
spec 23399 1 23400
spec 84 2366 23401
subst 23395 13508 23298 23402 23393
subst 23387 13508 23388 23394 23403
subst 23387 23388 23322 23389 23404
refl 23384
law 23406
subst 23386 23298 23322 23405 23407
+ 1 23300
= 23301 23409
refl 23299
law 23411
subst 23410 436 1399 23379 23412
subst 23302 23384 23325 23408 23413
subst 23302 23325 23323 23330 23414
subst 23302 23323 23304 23383 23415
subst 23302 23304 21117 23321 23416
+ 2154 70
= 23296 23418
= 3145 5003
imp 23420 89
all 23421
imp 23422 89
+ 5008 606
= 17 23424
imp 23425 89
all 23426
imp 23427 89
imp 23428 89
imp 23423 23429
imp 23430 89
imp 23431 89
imp 20044 23432
imp 23433 89
imp 23434 89
imp 262 23435
imp 23436 89
imp 23437 89
all 23438
imp 23439 89
imp 23440 89
all 23441
imp 23442 89
imp 18529 7548
imp 23444 89
imp 23445 89
imp 262 23446
imp 23447 89
imp 23448 89
all 23449
imp 23450 89
imp 23451 89
all 23452
imp 23453 89
= 1 4597
imp 20255 23455
imp 23454 23456
imp 18570 13386
imp 23458 89
imp 23459 89
imp 262 23460
imp 23461 89
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
all 23466
imp 23467 89
= 1 2816
imp 21438 23469
imp 23468 23470
all 23471
imp 1213 9466
all 23473
all 23474
imp 23475 1268
imp 23476 89
imp 23477 89
imp 262 23478
imp 23479 89
imp 23480 89
all 23481
imp 23482 89
imp 23483 89
all 23484
imp 23485 89
imp 1541 9466
all 23487
all 23488
imp 23489 1561
imp 23490 89
imp 23491 89
imp 262 23492
imp 23493 89
imp 23494 89
all 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
= 1 4736
imp 23500 23501
imp 23486 23502
all 23503
all 23504
spec 1579 2366 6009
spec 23505 810 23506
spec 23472 1 23507
spec 23457 142 23508
mp 18077 23509 6009
mp 23443 23510 6009
refl 23295
law 23512
subst 23419 142 21151 23511 23513
subst 23297 23299 21117 23417 23514
+ 1103 2285
= 23293 23516
imp 20044 6990
imp 23518 89
imp 23519 89
imp 262 23520
imp 23521 89
imp 23522 89
all 23523
imp 23524 89
imp 23525 89
all 23526
imp 23527 89
= 4527 11767
imp 23529 89
all 23530
imp 23531 89
+ 11772 777
= 17 23533
imp 23534 89
all 23535
imp 23536 89
imp 23537 89
imp 23532 23538
imp 23539 89
imp 23540 89
imp 20231 23541
imp 23542 89
imp 23543 89
imp 262 23544
imp 23545 89
imp 23546 89
all 23547
imp 23548 89
imp 23549 89
all 23550
imp 23551 89
imp 20255 10155
imp 23552 23553
imp 21414 15713
imp 23555 89
imp 23556 89
imp 262 23557
imp 23558 89
imp 23559 89
all 23560
imp 23561 89
imp 23562 89
all 23563
imp 23564 89
imp 21438 119
imp 23565 23566
all 23567
imp 23475 1232
imp 23569 89
imp 23570 89
imp 262 23571
imp 23572 89
imp 23573 89
all 23574
imp 23575 89
imp 23576 89
all 23577
imp 23578 89
imp 23579 119
imp 23486 23580
all 23581
all 23582
spec 1284 2366 6009
spec 23583 2650 23584
spec 23568 142 23585
spec 23554 17 23586
mp 23443 23587 6009
mp 23528 23588 6009
refl 23291
law 23590
subst 23517 142 17 23589 23591
subst 23294 23295 21117 23515 23592
+ 7664 2562
= 1 23293
+ 23292 1
+ 1 23292
= 23596 23597
spec 15 2562 6009
spec 23598 7664 23599
subst 23595 23291 23594 23600 23591
= 14418 14427
* 150 1
+ 341 59
= 23603 23604
all 23605
spec 80 5 6009
spec 23606 127 23607
spec 23602 142 23608
subst 23290 23594 23291 23601 23609
subst 23290 23291 21117 23593 23610
= 23286 14434
imp 19990 2207
imp 20017 13342
imp 23614 89
imp 23615 89
imp 4047 23616
imp 23617 89
imp 23618 89
imp 19993 23619
imp 23620 89
imp 23621 89
all 23622
imp 23623 89
imp 23624 89
all 23625
imp 23626 89
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
all 23631
imp 23632 89
imp 13599 23633
imp 23634 89
imp 23613 23635
imp 23636 89
= 19197 3476
imp 23638 89
all 23639
imp 23640 89
imp 23641 13452
= 4669 3202
imp 23643 89
all 23644
imp 23645 89
= 19992 2690
imp 20017 13460
imp 23648 89
imp 23649 89
imp 19241 23650
imp 23651 89
imp 23652 89
imp 23647 23653
imp 23654 89
imp 23655 89
all 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
imp 23661 89
all 23662
imp 23663 89
imp 23664 89
all 23665
imp 23666 89
imp 23646 23667
imp 23668 89
imp 23642 23669
imp 23670 89
= 5160 2727
imp 23672 89
all 23673
imp 23674 89
imp 23675 13505
= 4230 3166
imp 23677 89
all 23678
imp 23679 89
= 20179 4687
imp 20204 13513
imp 23682 89
imp 23683 89
imp 5206 23684
imp 23685 89
imp 23686 89
imp 23681 23687
imp 23688 89
imp 23689 89
all 23690
imp 23691 89
imp 23692 89
all 23693
imp 23694 89
imp 23695 89
all 23696
imp 23697 89
imp 23698 89
all 23699
imp 23700 89
imp 23680 23701
imp 23702 89
imp 23676 23703
imp 23704 89
imp 18499 2026
imp 10891 4912
imp 23707 89
imp 23708 89
imp 4439 23709
imp 23710 89
imp 23711 89
imp 18505 23712
imp 23713 89
imp 23714 89
all 23715
imp 23716 89
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
imp 18504 23726
imp 23727 89
imp 23706 23728
imp 23729 89
imp 20173 206
imp 20204 3577
imp 23732 89
imp 23733 89
imp 4439 23734
imp 23735 89
imp 23736 89
imp 20180 23737
imp 23738 89
imp 23739 89
all 23740
imp 23741 89
imp 23742 89
all 23743
imp 23744 89
imp 23745 89
all 23746
imp 23747 89
imp 23748 89
all 23749
imp 23750 89
imp 20178 23751
imp 23752 89
imp 23731 23753
imp 23754 89
= 599 25
imp 23755 23756
imp 23730 23757
imp 23705 23758
imp 21453 13551
imp 21387 13563
imp 23761 89
imp 23762 89
imp 16600 23763
imp 23764 89
imp 23765 89
imp 21459 23766
imp 23767 89
imp 23768 89
all 23769
imp 23770 89
imp 23771 89
all 23772
imp 23773 89
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
imp 21458 23780
imp 23781 89
imp 23760 23782
imp 23783 89
imp 21356 206
imp 21387 3577
imp 23786 89
imp 23787 89
imp 9139 23788
imp 23789 89
imp 23790 89
imp 21363 23791
imp 23792 89
imp 23793 89
all 23794
imp 23795 89
imp 23796 89
all 23797
imp 23798 89
imp 23799 89
all 23800
imp 23801 89
imp 23802 89
all 23803
imp 23804 89
imp 21361 23805
imp 23806 89
imp 23785 23807
imp 23808 89
= 606 8
imp 23809 23810
imp 20553 23811
imp 23784 23812
all 23813
imp 21497 2026
imp 21528 4912
imp 23816 89
imp 23817 89
imp 16750 23818
imp 23819 89
imp 23820 89
imp 21504 23821
imp 23822 89
imp 23823 89
all 23824
imp 23825 89
imp 23826 89
all 23827
imp 23828 89
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
all 23833
imp 23834 89
imp 21502 23835
imp 23836 89
imp 23815 23837
imp 23838 89
imp 21596 206
imp 21528 3577
imp 23841 89
imp 23842 89
imp 9429 23843
imp 23844 89
imp 23845 89
imp 21602 23846
imp 23847 89
imp 23848 89
all 23849
imp 23850 89
imp 23851 89
all 23852
imp 23853 89
imp 23854 89
all 23855
imp 23856 89
imp 23857 89
all 23858
imp 23859 89
imp 21601 23860
imp 23861 89
imp 23840 23862
imp 23863 89
imp 23864 4651
imp 18831 23865
imp 23839 23866
all 23867
all 23868
= 16858 648
imp 23870 89
all 23871
imp 23872 89
imp 23873 2026
= 649 4687
imp 23875 89
all 23876
imp 23877 89
= 3537 4412
imp 16903 4915
imp 23880 89
imp 23881 89
imp 23879 23882
imp 23883 89
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
all 23888
imp 23889 89
imp 23890 89
all 23891
imp 23892 89
imp 23893 89
all 23894
imp 23895 89
imp 23878 23896
imp 23897 89
imp 23874 23898
imp 23899 89
= 9640 142
imp 23901 89
all 23902
imp 23903 89
imp 23904 1803
= 143 4402
imp 23906 89
all 23907
imp 23908 89
= 3443 4241
imp 9686 3506
imp 23911 89
imp 23912 89
imp 23910 23913
imp 23914 89
imp 23915 89
all 23916
imp 23917 89
imp 23918 89
all 23919
imp 23920 89
imp 23921 89
all 23922
imp 23923 89
imp 23924 89
all 23925
imp 23926 89
imp 23909 23927
imp 23928 89
imp 23905 23929
imp 23930 89
= 9640 648
imp 23932 89
all 23933
imp 23934 89
imp 23935 206
= 649 4402
imp 23937 89
all 23938
imp 23939 89
= 3537 4241
imp 9686 3580
imp 23942 89
imp 23943 89
imp 23941 23944
imp 23945 89
imp 23946 89
all 23947
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
imp 23952 89
all 23953
imp 23954 89
imp 23955 89
all 23956
imp 23957 89
imp 23940 23958
imp 23959 89
imp 23936 23960
imp 23961 89
imp 23962 4651
imp 23931 23963
imp 23900 23964
all 23965
all 23966
all 23967
spec 4943 2726 6009
spec 23968 810 23969
spec 23869 282 23970
spec 23814 5 23971
spec 23759 127 23972
mp 23671 23973 6009
mp 18063 23974 6009
mp 23637 23975 6009
refl 1461
law 23977
subst 23612 282 14315 23976 23978
subst 23287 23288 21117 23611 23979
subst 21119 1461 21117 23980 6009
intro 23981
mp 21481 6009 6009
intro 23983
intro 23984
mp 23276 6009 23985
intro 23986
dne 23987
mp 21481 23982 23988
intro 23989
mp 18077 6009 6009
intro 23991
intro 23992
mp 23276 6009 23993
intro 23994
dne 23995
mp 18077 23990 23996
intro 23997
mp 23277 6009 6009
intro 23999
intro 24000
mp 23279 6009 24001
intro 24002
dne 24003
mp 23277 23998 24004
intro 24005
mp 18063 6009 6009
intro 24007
intro 24008
mp 23279 6009 24009
intro 24010
dne 24011
mp 18063 24006 24012
intro 24013
mp 23280 24014 6009
mp 21118 6009 24015
intro 24016
gen 24017
mp 23282 6009 24018
intro 24019
dne 24020
mp 21115 6009 24021
intro 24022
gen 24023
mp 23285 6009 24024
intro 24025
dne 24026
intro 24027
mp 21624 6009 6009
intro 24029
intro 24030
mp 23266 6009 24031
intro 24032
dne 24033
mp 21624 24028 24034
intro 24035
mp 15762 6009 6009
intro 24037
intro 24038
mp 23266 6009 24039
intro 24040
dne 24041
mp 15762 24036 24042
intro 24043
mp 23267 6009 6009
intro 24045
intro 24046
mp 23269 6009 24047
intro 24048
dne 24049
mp 23267 24044 24050
intro 24051
mp 23265 6009 6009
intro 24053
intro 24054
mp 23269 6009 24055
intro 24056
dne 24057
mp 23265 24052 24058
intro 24059
mp 23270 24060 6009
mp 20513 6009 24061
intro 24062
gen 24063
mp 23272 6009 24064
intro 24065
dne 24066
mp 20510 6009 24067
intro 24068
gen 24069
mp 23275 6009 24070
intro 24071
dne 24072
intro 24073
mp 5089 6009 18931
intro 24075
dne 24076
mp 5087 24074 24077
intro 24078
mp 5086 6009 6009
intro 24080
intro 24081
mp 5089 6009 24082
intro 24083
dne 24084
mp 5086 24079 24085
intro 24086
mp 5090 6009 6009
intro 24088
intro 24089
mp 5092 6009 24090
intro 24091
dne 24092
mp 5090 24087 24093
intro 24094
mp 5052 6009 6009
intro 24096
intro 24097
mp 5092 6009 24098
intro 24099
dne 24100
mp 5052 24095 24101
intro 24102
mp 5093 24103 6009
mp 19972 6009 24104
intro 24105
gen 24106
mp 5095 6009 24107
intro 24108
dne 24109
mp 19970 6009 24110
intro 24111
gen 24112
mp 5098 6009 24113
intro 24114
dne 24115
intro 24116
intro 24117
intro 24118
gen 24119
gen 24120
gen 24121
gen 24122
gen 24123
gen 24124
mp 5154 23238 24125
intro 24126
+ 2475 1
= 24128 650
imp 24129 89
all 24130
imp 24131 89
imp 24132 2207
= 2474 876
imp 24134 89
all 24135
imp 24136 89
+ 2466 127
= 24138 2650
imp 5000 6990
imp 24140 89
imp 24141 89
imp 262 24142
imp 24143 89
imp 24144 89
all 24145
imp 24146 89
imp 24147 89
all 24148
imp 24149 89
imp 20155 89
imp 3615 24151
imp 24152 89
imp 24153 89
imp 262 24154
imp 24155 89
imp 24156 89
all 24157
imp 24158 89
imp 24159 89
all 24160
imp 24161 89
imp 24162 13342
imp 24163 89
imp 24164 89
imp 24150 24165
imp 24166 89
imp 24167 89
imp 24139 24168
imp 24169 89
imp 24170 89
all 24171
imp 24172 89
imp 24173 89
all 24174
imp 24175 89
imp 24176 89
all 24177
imp 24178 89
imp 24179 89
all 24180
imp 24181 89
imp 24137 24182
imp 24183 89
imp 24133 24184
imp 24185 89
imp 24132 206
imp 24162 3577
imp 24188 89
imp 24189 89
imp 24150 24190
imp 24191 89
imp 24192 89
imp 24139 24193
imp 24194 89
imp 24195 89
all 24196
imp 24197 89
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
all 24202
imp 24203 89
imp 24204 89
all 24205
imp 24206 89
imp 24137 24207
imp 24208 89
imp 24187 24209
imp 24210 89
imp 24211 2397
imp 24186 24212
+ 5964 1
= 24214 876
imp 24215 89
all 24216
imp 24217 89
imp 24218 1803
= 4952 1537
imp 24220 89
all 24221
imp 24222 89
= 4957 3476
= 2474 11767
imp 24225 89
all 24226
imp 24227 89
+ 11772 282
= 17 24229
imp 24230 89
all 24231
imp 24232 89
imp 24233 89
imp 24228 24234
imp 24235 89
imp 24236 89
imp 11765 24237
imp 24238 89
imp 24239 89
imp 262 24240
imp 24241 89
imp 24242 89
all 24243
imp 24244 89
imp 24245 89
all 24246
imp 24247 89
imp 24248 5031
imp 24249 89
imp 24250 89
imp 24224 24251
imp 24252 89
imp 24253 89
all 24254
imp 24255 89
imp 24256 89
all 24257
imp 24258 89
imp 24259 89
all 24260
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
imp 24223 24265
imp 24266 89
imp 24219 24267
imp 24268 89
imp 24218 206
imp 5028 3577
imp 24271 89
imp 24272 89
imp 24248 24273
imp 24274 89
imp 24275 89
imp 24224 24276
imp 24277 89
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
all 24282
imp 24283 89
imp 24284 89
all 24285
imp 24286 89
imp 24287 89
all 24288
imp 24289 89
imp 24223 24290
imp 24291 89
imp 24270 24292
imp 24293 89
imp 24294 119
imp 24269 24295
all 24296
= 4946 127
imp 24298 89
all 24299
imp 24300 89
imp 24301 1803
= 128 2466
imp 24303 89
all 24304
imp 24305 89
= 3724 2727
imp 4993 3776
imp 24308 89
imp 24309 89
imp 24307 24310
imp 24311 89
imp 24312 89
all 24313
imp 24314 89
imp 24315 89
all 24316
imp 24317 89
imp 24318 89
all 24319
imp 24320 89
imp 24321 89
all 24322
imp 24323 89
imp 24306 24324
imp 24325 89
imp 24302 24326
imp 24327 89
imp 24301 206
imp 4993 3801
imp 24330 89
imp 24331 89
imp 24307 24332
imp 24333 89
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
all 24338
imp 24339 89
imp 24340 89
all 24341
imp 24342 89
imp 24343 89
all 24344
imp 24345 89
imp 24306 24346
imp 24347 89
imp 24329 24348
imp 24349 89
imp 24350 119
imp 24328 24351
all 24352
all 24353
spec 3827 648 6009
spec 24354 386 24355
spec 24297 17 24356
spec 24213 8 24357
mp 4936 24358 6009
= 4952 282
imp 24360 89
all 24361
imp 24362 89
imp 24363 2026
= 2657 599
imp 24365 89
all 24366
imp 24367 89
= 2662 810
imp 2754 4912
imp 24370 89
imp 24371 89
imp 5362 24372
imp 24373 89
imp 24374 89
imp 24369 24375
imp 24376 89
imp 24377 89
all 24378
imp 24379 89
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
all 24384
imp 24385 89
imp 24386 89
all 24387
imp 24388 89
imp 24368 24389
imp 24390 89
imp 24364 24391
imp 24392 89
= 4952 650
imp 24394 89
all 24395
imp 24396 89
imp 24397 206
= 24138 810
imp 5362 24190
imp 24400 89
imp 24401 89
imp 24399 24402
imp 24403 89
imp 24404 89
all 24405
imp 24406 89
imp 24407 89
all 24408
imp 24409 89
imp 24410 89
all 24411
imp 24412 89
imp 24413 89
all 24414
imp 24415 89
imp 12775 24416
imp 24417 89
imp 24398 24418
imp 24419 89
imp 24132 14714
* 59 1297
= 24422 17
imp 24423 89
imp 2781 24424
imp 24425 89
imp 24426 89
imp 24162 24427
imp 24428 89
imp 24429 89
imp 24150 24430
imp 24431 89
imp 24432 89
imp 24139 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
imp 24438 89
all 24439
imp 24440 89
imp 24441 89
all 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
imp 24137 24447
imp 24448 89
imp 24421 24449
imp 24450 89
imp 24420 24451
imp 24393 24452
imp 3149 1803
imp 3193 4575
imp 24455 89
imp 24456 89
imp 3158 24457
imp 24458 89
imp 24459 89
all 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
imp 24465 89
all 24466
imp 24467 89
imp 24468 89
all 24469
imp 24470 89
imp 3156 24471
imp 24472 89
imp 24454 24473
imp 24474 89
= 3145 876
imp 24476 89
all 24477
imp 24478 89
imp 24479 206
= 4957 2366
imp 3193 24273
imp 24482 89
imp 24483 89
imp 24481 24484
imp 24485 89
imp 24486 89
all 24487
imp 24488 89
imp 24489 89
all 24490
imp 24491 89
imp 24492 89
all 24493
imp 24494 89
imp 24495 89
all 24496
imp 24497 89
imp 12817 24498
imp 24499 89
imp 24480 24500
imp 24501 89
imp 24218 231
imp 5028 3649
imp 24504 89
imp 24505 89
imp 24248 24506
imp 24507 89
imp 24508 89
imp 24224 24509
imp 24510 89
imp 24511 89
all 24512
imp 24513 89
imp 24514 89
all 24515
imp 24516 89
imp 24517 89
all 24518
imp 24519 89
imp 24520 89
all 24521
imp 24522 89
imp 24223 24523
imp 24524 89
imp 24503 24525
imp 24526 89
imp 24502 24527
imp 24475 24528
all 24529
= 4527 127
imp 24531 89
all 24532
imp 24533 89
imp 24534 1803
= 128 777
imp 24536 89
all 24537
imp 24538 89
= 3724 2726
imp 4572 3776
imp 24541 89
imp 24542 89
imp 24540 24543
imp 24544 89
imp 24545 89
all 24546
imp 24547 89
imp 24548 89
all 24549
imp 24550 89
imp 24551 89
all 24552
imp 24553 89
imp 24554 89
all 24555
imp 24556 89
imp 24539 24557
imp 24558 89
imp 24535 24559
imp 24560 89
= 4527 386
imp 24562 89
all 24563
imp 24564 89
imp 24565 206
= 3865 2726
imp 4572 3904
imp 24568 89
imp 24569 89
imp 24567 24570
imp 24571 89
imp 24572 89
all 24573
imp 24574 89
imp 24575 89
all 24576
imp 24577 89
imp 24578 89
all 24579
imp 24580 89
imp 24581 89
all 24582
imp 24583 89
imp 12867 24584
imp 24585 89
imp 24566 24586
imp 24587 89
= 4946 386
imp 24589 89
all 24590
imp 24591 89
imp 24592 231
= 752 2466
imp 24594 89
all 24595
imp 24596 89
= 3865 2727
imp 4993 3963
imp 24599 89
imp 24600 89
imp 24598 24601
imp 24602 89
imp 24603 89
all 24604
imp 24605 89
imp 24606 89
all 24607
imp 24608 89
imp 24609 89
all 24610
imp 24611 89
imp 24612 89
all 24613
imp 24614 89
imp 24597 24615
imp 24616 89
imp 24593 24617
imp 24618 89
imp 24588 24619
imp 24561 24620
all 24621
all 24622
spec 3989 142 6009
spec 24623 127 24624
spec 24530 5 24625
spec 24453 1 24626
mp 3527 24627 6009
mp 3601 24628 6009
mp 3673 24359 24629
intro 24630
intro 24631
intro 24632
gen 24633
gen 24634
gen 24635
gen 24636
gen 24637
mp 4944 24127 24638
intro 24639
imp 3311 17643
imp 24641 89
imp 24642 89
imp 2645 24643
imp 24644 89
imp 24645 89
all 24646
imp 24647 89
imp 24648 89
all 24649
imp 24650 89
= 3145 0
imp 24652 89
all 24653
imp 24654 89
imp 24655 1803
= 2 606
imp 24657 89
all 24658
imp 24659 89
= 3274 2366
imp 3193 4818
imp 24662 89
imp 24663 89
imp 24661 24664
imp 24665 89
imp 24666 89
all 24667
imp 24668 89
imp 24669 89
all 24670
imp 24671 89
imp 24672 89
all 24673
imp 24674 89
imp 24675 89
all 24676
imp 24677 89
imp 24660 24678
imp 24679 89
imp 24656 24680
imp 24681 89
imp 266 2382
all 24683
all 24684
imp 24685 1170
imp 24686 89
imp 24687 89
imp 262 24688
imp 24689 89
imp 24690 89
all 24691
imp 24692 89
imp 24693 89
all 24694
imp 24695 89
imp 24696 2863
imp 24697 89
imp 24698 89
imp 24682 24699
imp 24700 89
imp 24701 89
all 24702
imp 24703 89
imp 24704 89
all 24705
imp 24706 89
imp 24707 4652
imp 24708 89
imp 24709 89
imp 24651 24710
imp 24711 89
imp 24712 89
all 24713
imp 24714 89
imp 24715 89
all 24716
imp 3311 19329
imp 24718 89
imp 24719 89
imp 2645 24720
imp 24721 89
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
all 24726
imp 24727 89
= 4527 0
imp 24729 89
all 24730
imp 24731 89
imp 24732 1803
= 2 777
imp 24734 89
all 24735
imp 24736 89
= 3274 2726
imp 4572 4818
imp 24739 89
imp 24740 89
imp 24738 24741
imp 24742 89
imp 24743 89
all 24744
imp 24745 89
imp 24746 89
all 24747
imp 24748 89
imp 24749 89
all 24750
imp 24751 89
imp 24752 89
all 24753
imp 24754 89
imp 24737 24755
imp 24756 89
imp 24733 24757
imp 24758 89
imp 266 4612
all 24760
all 24761
imp 24762 1170
imp 24763 89
imp 24764 89
imp 262 24765
imp 24766 89
imp 24767 89
all 24768
imp 24769 89
imp 24770 89
all 24771
imp 24772 89
imp 24773 2863
imp 24774 89
imp 24775 89
imp 24759 24776
imp 24777 89
imp 24778 89
all 24779
imp 24780 89
imp 24781 89
all 24782
imp 24783 89
imp 24784 4652
imp 24785 89
imp 24786 89
imp 24728 24787
imp 24788 89
imp 24789 89
all 24790
imp 24791 89
imp 24792 89
all 24793
imp 24794 89
imp 11619 24795
imp 4373 4120
all 24797
imp 24798 89
imp 1197 24799
imp 24800 89
imp 24801 89
imp 2645 24802
imp 24803 89
imp 24804 89
all 24805
imp 24806 89
imp 24807 89
all 24808
imp 24809 89
imp 4391 9240
all 24811
imp 24812 89
imp 2434 24813
imp 24814 89
imp 24815 89
imp 2645 24816
imp 24817 89
imp 24818 89
all 24819
imp 24820 89
imp 24821 89
all 24822
imp 24823 89
= 2651 599
imp 24825 89
all 24826
imp 24827 89
imp 24828 1803
= 3152 810
imp 24830 89
all 24831
imp 24832 89
= 3157 2663
imp 2717 4575
imp 24835 89
imp 24836 89
imp 24834 24837
imp 24838 89
imp 24839 89
all 24840
imp 24841 89
imp 24842 89
all 24843
imp 24844 89
imp 24845 89
all 24846
imp 24847 89
imp 24848 89
all 24849
imp 24850 89
imp 24833 24851
imp 24852 89
imp 24829 24853
imp 24854 89
imp 2927 2831
all 24856
all 24857
imp 24858 4628
imp 24859 89
imp 24860 89
imp 262 24861
imp 24862 89
imp 24863 89
all 24864
imp 24865 89
imp 24866 89
all 24867
imp 24868 89
imp 24869 2863
imp 24870 89
imp 24871 89
imp 24855 24872
imp 24873 89
imp 24874 89
all 24875
imp 24876 89
imp 24877 89
all 24878
imp 24879 89
imp 24880 4652
imp 24881 89
imp 24882 89
imp 24824 24883
imp 24884 89
imp 24885 89
all 24886
imp 24887 89
imp 24888 89
all 24889
imp 24890 89
imp 24810 24891
all 24892
imp 4373 15613
all 24894
imp 24895 89
imp 1197 24896
imp 24897 89
imp 24898 89
imp 2645 24899
imp 24900 89
imp 24901 89
all 24902
imp 24903 89
imp 24904 89
all 24905
imp 24906 89
imp 9450 4493
imp 24908 89
imp 24909 89
all 24910
imp 24911 89
imp 24912 89
all 24913
imp 24914 89
imp 24915 2892
imp 24916 89
imp 24917 89
imp 556 24918
imp 24919 89
imp 24920 89
all 24921
imp 24922 89
imp 24923 89
all 24924
imp 24925 89
imp 4391 24926
all 24927
imp 24928 89
imp 2434 24929
imp 24930 89
imp 24931 89
imp 2645 24932
imp 24933 89
imp 24934 89
all 24935
imp 24936 89
imp 24937 89
all 24938
imp 24939 89
imp 11912 4642
imp 24941 89
imp 24942 89
all 24943
imp 24944 89
imp 24945 89
all 24946
imp 24947 89
imp 24948 4652
imp 24949 89
imp 24950 89
imp 24940 24951
imp 24952 89
imp 24953 89
all 24954
imp 24955 89
imp 24956 89
all 24957
imp 24958 89
imp 24907 24959
all 24960
all 24961
spec 4667 17 6009
spec 24962 5 24963
spec 24893 0 24964
spec 24796 1 24965
mp 4901 24966 6009
+ 0 5
= 24968 1
+ 0 51
spec 3 51 6009
= 24968 2
imp 24784 1182
= 2651 0
imp 24974 89
all 24975
imp 24976 89
imp 24977 1803
= 2 810
imp 24979 89
all 24980
imp 24981 89
= 3274 2663
imp 2717 4818
imp 24984 89
imp 24985 89
imp 24983 24986
imp 24987 89
imp 24988 89
all 24989
imp 24990 89
imp 24991 89
all 24992
imp 24993 89
imp 24994 89
all 24995
imp 24996 89
imp 24997 89
all 24998
imp 24999 89
imp 24982 25000
imp 25001 89
imp 24978 25002
imp 25003 89
imp 25004 4856
imp 25005 89
imp 25006 89
all 25007
imp 25008 89
imp 25009 89
all 25010
imp 25011 89
imp 25012 1182
all 25013
spec 4867 142 6009
spec 25014 127 25015
spec 24973 1 25016
mp 24707 25017 6009
refl 2
law 25019
subst 24972 1 51 25018 25020
subst 24969 24970 51 24971 25021
spec 19341 5 19378
mp 24651 25023 6009
subst 16234 5 0 25024 16448
subst 12679 2 51 25022 25025
subst 2397 8 51 25026 6009
intro 25027
mp 24708 6009 11096
intro 25029
dne 25030
mp 4651 25028 25031
intro 25032
mp 24707 6009 6009
intro 25034
intro 25035
mp 24708 6009 25036
intro 25037
dne 25038
mp 24707 25033 25039
intro 25040
mp 24709 6009 6009
intro 25042
intro 25043
mp 24711 6009 25044
intro 25045
dne 25046
mp 24709 25041 25047
intro 25048
mp 24651 6009 6009
intro 25050
intro 25051
mp 24711 6009 25052
intro 25053
dne 25054
mp 24651 25049 25055
intro 25056
mp 24712 25057 6009
mp 7753 6009 25058
intro 25059
gen 25060
mp 24714 6009 25061
intro 25062
dne 25063
mp 1895 6009 25064
intro 25065
gen 25066
mp 24717 24967 25067
intro 25068
dne 25069
intro 25070
gen 25071
gen 25072
gen 25073
mp 4905 24640 25074
intro 25075
spec 56 51 6009
imp 266 1003
all 25078
all 25079
imp 25080 1170
imp 25081 89
imp 25082 89
imp 262 25083
imp 25084 89
imp 25085 89
all 25086
imp 25087 89
imp 25088 89
all 25089
imp 25090 89
imp 25091 1182
spec 1184 127 6009
spec 25092 1 25093
mp 4853 25094 6009
subst 11160 1 51 25095 11231
subst 11157 1832 51 25077 25096
imp 4809 3272
imp 3468 3332
imp 25099 89
imp 25100 89
imp 4815 25101
imp 25102 89
imp 25103 89
all 25104
imp 25105 89
imp 25106 89
all 25107
imp 25108 89
imp 25109 89
all 25110
imp 25111 89
imp 25112 89
all 25113
imp 25114 89
imp 4814 25115
imp 25116 89
imp 25098 25117
imp 25118 89
= 4952 0
imp 25120 89
all 25121
imp 25122 89
imp 25123 2026
= 2 599
imp 25125 89
all 25126
imp 25127 89
= 3274 810
imp 3323 4912
imp 25130 89
imp 25131 89
imp 5362 25132
imp 25133 89
imp 25134 89
imp 25129 25135
imp 25136 89
imp 25137 89
all 25138
imp 25139 89
imp 25140 89
all 25141
imp 25142 89
imp 25143 89
all 25144
imp 25145 89
imp 25146 89
all 25147
imp 25148 89
imp 25128 25149
imp 25150 89
imp 25124 25151
imp 25152 89
imp 25123 206
imp 3323 3577
imp 25155 89
imp 25156 89
imp 5362 25157
imp 25158 89
imp 25159 89
imp 25129 25160
imp 25161 89
imp 25162 89
all 25163
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
all 25169
imp 25170 89
imp 25171 89
all 25172
imp 25173 89
imp 25128 25174
imp 25175 89
imp 25154 25176
imp 25177 89
imp 25178 2170
imp 25153 25179
imp 24655 206
imp 3193 25157
imp 25182 89
imp 25183 89
imp 24661 25184
imp 25185 89
imp 25186 89
all 25187
imp 25188 89
imp 25189 89
all 25190
imp 25191 89
imp 25192 89
all 25193
imp 25194 89
imp 25195 89
all 25196
imp 25197 89
imp 24660 25198
imp 25199 89
imp 25181 25200
imp 25201 89
imp 25202 119
imp 24682 25203
all 25204
imp 24534 206
imp 4572 3801
imp 25207 89
imp 25208 89
imp 24540 25209
imp 25210 89
imp 25211 89
all 25212
imp 25213 89
imp 25214 89
all 25215
imp 25216 89
imp 25217 89
all 25218
imp 25219 89
imp 25220 89
all 25221
imp 25222 89
imp 24539 25223
imp 25224 89
imp 25206 25225
imp 25226 89
imp 25227 119
imp 24561 25228
all 25229
all 25230
spec 3827 142 6009
spec 25231 0 25232
spec 25205 5 25233
spec 25180 51 25234
mp 4839 25235 6009
spec 3353 142 6009
mp 25119 25236 25237
subst 11234 5 51 25238 11286
subst 11156 55 51 25097 25239
subst 2397 59 51 25240 6009
intro 25241
mp 4854 6009 12498
intro 25243
dne 25244
mp 2862 25242 25245
intro 25246
mp 4853 6009 6009
intro 25248
intro 25249
mp 4854 6009 25250
intro 25251
dne 25252
mp 4853 25247 25253
intro 25254
mp 4855 6009 6009
intro 25256
intro 25257
mp 4857 6009 25258
intro 25259
dne 25260
mp 4855 25255 25261
intro 25262
mp 4839 6009 6009
intro 25264
intro 25265
mp 4857 6009 25266
intro 25267
dne 25268
mp 4839 25263 25269
intro 25270
mp 4858 25271 6009
mp 7753 6009 25272
intro 25273
gen 25274
mp 4860 6009 25275
intro 25276
dne 25277
mp 1895 6009 25278
intro 25279
gen 25280
mp 4863 6009 25281
intro 25282
dne 25283
intro 25284
gen 25285
gen 25286
gen 25287
mp 4868 25076 25288
intro 25289
s 11158
= 649 25291
imp 25292 89
all 25293
imp 25294 89
* 1 25291
+ 25296 142
= 127 25297
imp 25298 89
all 25299
imp 25300 89
imp 25301 89
imp 25295 25302
imp 25303 89
= 7 25291
imp 25305 89
all 25306
imp 25307 89
+ 25296 5
= 127 25309
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
imp 25308 25314
imp 25315 89
imp 25316 2397
imp 25304 25317
* 51 127
s 25319
= 184 25320
imp 25321 89
all 25322
imp 25323 89
* 1 25320
+ 25325 17
= 142 25326
imp 25327 89
all 25328
imp 25329 89
imp 25330 89
imp 25324 25331
imp 25332 89
= 7 25320
imp 25334 89
all 25335
imp 25336 89
+ 25325 5
= 142 25338
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
imp 25337 25343
imp 25344 89
imp 25345 119
imp 25333 25346
all 25347
= 599 549
imp 25349 89
all 25350
imp 25351 89
imp 25352 89
imp 547 25353
imp 25354 89
= 599 704
imp 25356 89
all 25357
imp 25358 89
imp 25359 89
imp 703 25360
imp 25361 89
imp 25362 119
imp 25355 25363
all 25364
all 25365
all 25366
spec 717 5 6009
spec 25367 1 25368
spec 715 0 25369
spec 25348 17 25370
spec 25318 0 25371
mp 1169 25372 6009
mp 2645 25373 6009
intro 25374
mp 4789 6009 6009
intro 25376
intro 25377
mp 4791 6009 25378
intro 25379
dne 25380
mp 4789 25375 25381
intro 25382
mp 1169 6009 6009
intro 25384
intro 25385
mp 4791 6009 25386
intro 25387
dne 25388
mp 1169 25383 25389
intro 25390
mp 4792 6009 6009
intro 25392
intro 25393
mp 4794 6009 25394
intro 25395
dne 25396
mp 4792 25391 25397
intro 25398
mp 2645 6009 6009
intro 25400
intro 25401
mp 4794 6009 25402
intro 25403
dne 25404
mp 2645 25399 25405
intro 25406
mp 4795 25407 6009
mp 2026 6009 25408
intro 25409
gen 25410
mp 4797 6009 25411
intro 25412
dne 25413
mp 1803 6009 25414
intro 25415
gen 25416
mp 4800 6009 25417
intro 25418
dne 25419
intro 25420
gen 25421
gen 25422
gen 25423
mp 4805 25290 25424
intro 25425
imp 17788 89
imp 17884 17971
imp 25428 89
imp 25429 89
imp 17825 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
imp 25435 89
all 25436
imp 25437 89
* 876 127
s 25439
= 184 25440
imp 25441 89
all 25442
imp 25443 89
* 1 25440
+ 25445 17
= 142 25446
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
imp 25444 25451
imp 25452 89
* 2475 127
s 25454
= 2876 25455
imp 25456 89
all 25457
imp 25458 89
* 1 25455
+ 25460 18
= 142 25461
imp 25462 89
all 25463
imp 25464 89
imp 25465 89
imp 25459 25466
imp 25467 89
imp 25468 89
imp 17884 25469
imp 25470 89
imp 25471 89
imp 25453 25472
imp 25473 89
imp 25474 89
all 25475
imp 25476 89
imp 25477 89
all 25478
= 649 648
imp 25480 89
all 25481
imp 25482 89
spec 4374 127 6009
spec 107 386 6009
mp 25483 25484 25485
imp 17969 20081
imp 25487 89
imp 25488 89
imp 17913 25489
imp 25490 89
imp 25491 89
all 25492
imp 25493 89
imp 25494 89
all 25495
imp 25496 89
imp 18088 20566
imp 25498 89
imp 25499 89
imp 18032 25500
imp 25501 89
imp 25502 89
all 25503
imp 25504 89
imp 25505 89
all 25506
imp 25507 89
imp 3106 17902
imp 25509 89
imp 25510 89
imp 2645 25511
imp 25512 89
imp 25513 89
all 25514
imp 25515 89
imp 25516 89
all 25517
imp 25518 89
= 282 25
imp 25520 89
imp 17969 25521
imp 25522 89
imp 25523 89
imp 25519 25524
imp 25525 89
imp 25526 89
all 25527
imp 25528 89
spec 25506 5 6009
spec 25527 1 6009
= 282 2638
imp 25532 89
all 25533
imp 25534 89
imp 25535 89
imp 2637 25536
imp 25537 89
= 282 2842
imp 25539 89
all 25540
imp 25541 89
imp 25542 89
imp 2840 25543
imp 25544 89
= 777 549
imp 25546 89
all 25547
imp 25548 89
imp 25549 89
imp 547 25550
imp 25551 89
= 777 2884
imp 25553 89
all 25554
imp 25555 89
imp 25556 89
imp 2882 25557
imp 25558 89
imp 25559 89
imp 9229 25560
imp 25561 89
imp 25562 89
imp 25552 25563
imp 25564 89
imp 25565 89
all 25566
imp 25567 89
imp 25568 89
all 25569
imp 25570 89
imp 10567 25571
all 25572
imp 25573 89
imp 25545 25574
imp 25575 89
imp 25576 89
imp 25538 25577
imp 25578 89
imp 25579 89
all 25580
imp 25581 89
spec 17823 127 6009
= 319 25320
imp 25584 89
all 25585
imp 25586 89
+ 25325 0
= 142 25588
imp 25589 89
all 25590
imp 25591 89
imp 25592 89
imp 25587 25593
imp 25594 89
* 386 599
s 25596
= 184 25597
imp 25598 89
all 25599
imp 25600 89
* 1 25597
+ 25602 17
= 606 25603
imp 25604 89
all 25605
imp 25606 89
imp 25607 89
imp 25601 25608
imp 25609 89
* 1876 599
s 25611
= 2876 25612
imp 25613 89
all 25614
imp 25615 89
* 1 25612
+ 25617 18
= 606 25618
imp 25619 89
all 25620
imp 25621 89
imp 25622 89
imp 25616 25623
imp 25624 89
imp 25625 89
imp 4501 25626
imp 25627 89
imp 25628 89
imp 25610 25629
imp 25630 89
imp 25631 89
all 25632
imp 25633 89
imp 25634 89
all 25635
imp 25636 89
imp 4391 25637
all 25638
imp 25639 89
imp 25453 25640
imp 25641 89
imp 25642 89
imp 25595 25643
imp 25644 89
spec 25580 17 6009
mp 25595 6009 6009
mp 25453 6009 6009
* 386 606
s 25649
= 184 25650
imp 25651 89
all 25652
imp 25653 89
* 1 25650
+ 25655 17
= 777 25656
imp 25657 89
all 25658
imp 25659 89
imp 25660 89
imp 25654 25661
imp 25662 89
* 1876 606
s 25664
= 2876 25665
imp 25666 89
all 25667
imp 25668 89
* 1 25665
+ 25670 18
= 777 25671
imp 25672 89
all 25673
imp 25674 89
imp 25675 89
imp 25669 25676
imp 25677 89
imp 25678 89
imp 9229 25679
imp 25680 89
imp 25681 89
imp 25663 25682
imp 25683 89
imp 25684 89
all 25685
imp 25686 89
imp 25687 89
all 25688
imp 25689 89
imp 9059 25690
spec 25691 1 6009
= 6564 1537
imp 25693 89
all 25694
imp 25695 89
= 7357 5
imp 25697 89
all 25698
imp 25699 89
imp 25700 201
imp 2416 25701
spec 12593 599 12594
spec 25702 876 25703
mp 4391 25704 6009
spec 117 599 6009
mp 25696 25705 25706
mp 5158 25692 25707
intro 25708
gen 25709
mp 25639 25648 25710
intro 25711
mp 25642 25647 25712
intro 25713
mp 25645 25646 25714
intro 25715
mp 25582 25583 25716
intro 25717
mp 17825 6009 25718
mp 17884 6009 6009
= 2474 25455
imp 25721 89
all 25722
imp 25723 89
+ 25460 282
= 142 25725
imp 25726 89
all 25727
imp 25728 89
imp 25729 89
imp 25724 25730
imp 25731 89
* 5964 142
s 25733
= 4952 25734
imp 25735 89
all 25736
imp 25737 89
* 1 25734
+ 25739 599
= 282 25740
imp 25741 89
all 25742
imp 25743 89
imp 25744 89
imp 25738 25745
imp 25746 89
= 7 25734
imp 25748 89
all 25749
imp 25750 89
+ 25739 5
= 282 25752
imp 25753 89
all 25754
imp 25755 89
imp 25756 89
imp 25751 25757
imp 25758 89
imp 25759 10155
imp 25747 25760
* 4945 282
s 25762
= 184 25763
imp 25764 89
all 25765
imp 25766 89
* 1 25763
+ 25768 17
= 599 25769
imp 25770 89
all 25771
imp 25772 89
imp 25773 89
imp 25767 25774
imp 25775 89
= 7 25763
imp 25777 89
all 25778
imp 25779 89
+ 25768 5
= 599 25781
imp 25782 89
all 25783
imp 25784 89
imp 25785 89
imp 25780 25786
imp 25787 89
imp 25788 119
imp 25776 25789
all 25790
= 7 25597
imp 25792 89
all 25793
imp 25794 89
+ 25602 5
= 606 25796
imp 25797 89
all 25798
imp 25799 89
imp 25800 89
imp 25795 25801
imp 25802 89
imp 25803 119
imp 25610 25804
all 25805
all 25806
= 777 704
imp 25808 89
all 25809
imp 25810 89
imp 25811 89
imp 703 25812
imp 25813 89
imp 25814 119
imp 25552 25815
all 25816
all 25817
all 25818
spec 717 127 6009
spec 25819 17 25820
spec 25807 650 25821
spec 25791 142 25822
spec 25761 8 25823
mp 25732 25824 6009
mp 25468 25825 6009
mp 17970 25720 25826
intro 25827
mp 25429 25719 25828
intro 25829
mp 25432 25531 25830
intro 25831
mp 25529 25530 25832
intro 25833
intro 25834
mp 25468 6009 6009
intro 25836
intro 25837
mp 25470 6009 25838
intro 25839
dne 25840
mp 25468 25835 25841
intro 25842
intro 25720
intro 25844
mp 25470 6009 25845
intro 25846
dne 25847
mp 17884 25843 25848
intro 25849
mp 25471 6009 6009
intro 25851
intro 25852
mp 25473 6009 25853
intro 25854
dne 25855
mp 25471 25850 25856
intro 25857
intro 25648
intro 25859
mp 25473 6009 25860
intro 25861
dne 25862
mp 25453 25858 25863
intro 25864
mp 25474 25865 6009
mp 25508 6009 25866
intro 25867
gen 25868
mp 25476 6009 25869
intro 25870
dne 25871
mp 25497 6009 25872
intro 25873
gen 25874
mp 25479 25486 25875
intro 25876
dne 25877
intro 25878
mp 4375 6009 6009
intro 25880
intro 25881
mp 4377 6009 25882
intro 25883
dne 25884
mp 4375 25879 25885
intro 25886
mp 1197 6009 6009
intro 25888
intro 25889
mp 4377 6009 25890
intro 25891
dne 25892
mp 1197 25887 25893
intro 25894
mp 4378 6009 6009
intro 25896
intro 25897
mp 4380 6009 25898
intro 25899
dne 25900
mp 4378 25895 25901
intro 25902
mp 4380 6009 25402
intro 25904
dne 25905
mp 2645 25903 25906
intro 25907
mp 4381 25908 6009
mp 25438 6009 25909
intro 25910
gen 25911
mp 4383 6009 25912
intro 25913
dne 25914
mp 25427 6009 25915
intro 25916
gen 25917
mp 4386 6009 25918
intro 25919
dne 25920
intro 25921
gen 25922
gen 25923
gen 25924
gen 25925
mp 4668 25426 25926
intro 25927
imp 4387 89
all 25929
imp 25930 89
imp 4366 25931
all 25932
imp 4801 89
all 25934
imp 25935 89
ind 4366
spec 25934 0 6009
imp 4735 2866
imp 25939 89
imp 25940 89
all 25941
imp 25942 89
imp 25943 89
all 25944
imp 25945 89
imp 25946 2892
imp 25947 89
imp 25948 89
imp 556 25949
imp 25950 89
imp 25951 89
all 25952
imp 25953 89
imp 25954 89
all 25955
imp 25956 89
imp 2649 25957
all 25958
imp 25959 89
imp 2645 25960
imp 25961 89
imp 25962 89
imp 2645 25963
imp 25964 89
imp 25965 89
all 25966
imp 25967 89
imp 25968 89
all 25969
imp 25970 89
spec 2918 5 6009
spec 25971 1 25972
mp 2917 25938 25973
intro 25974
mp 25936 25937 25975
imp 17604 89
all 25977
imp 25978 89
imp 4190 89
all 25980
imp 11532 89
all 25982
imp 12164 206
= 25 599
imp 25985 89
all 25986
imp 25987 89
= 3083 810
imp 5362 3692
imp 25990 89
imp 25991 89
imp 25989 25992
imp 25993 89
imp 25994 89
all 25995
imp 25996 89
imp 25997 89
all 25998
imp 25999 89
imp 26000 89
all 26001
imp 26002 89
imp 26003 89
all 26004
imp 26005 89
imp 25988 26006
imp 26007 89
imp 25984 26008
imp 26009 89
imp 26010 89
all 26011
imp 26012 89
spec 3994 127 6009
spec 26013 5 26014
imp 4650 89
all 26016
imp 26017 89
imp 5394 89
all 26019
imp 2396 89
all 26021
imp 26022 89
spec 922 127 6009
spec 26023 17 26024
imp 17776 89
all 26026
imp 26027 89
= 436 59
imp 26029 89
imp 4639 26030
imp 26031 89
imp 26032 89
imp 4596 26033
imp 26034 89
imp 26035 89
all 26036
imp 26037 89
imp 26038 89
all 26039
imp 26040 89
spec 26026 59 6009
imp 4138 2026
imp 3193 24372
imp 26044 89
imp 26045 89
imp 4144 26046
imp 26047 89
imp 26048 89
all 26049
imp 26050 89
imp 26051 89
all 26052
imp 26053 89
imp 26054 89
all 26055
imp 26056 89
imp 26057 89
all 26058
imp 26059 89
imp 4143 26060
imp 26061 89
imp 26043 26062
imp 26063 89
= 69 70
imp 26065 89
imp 4179 26066
imp 26067 89
imp 26068 89
imp 26064 26069
imp 26070 89
imp 26071 89
all 26072
imp 26073 89
spec 26039 5 6009
= 59 59
imp 26076 89
imp 5394 26077
imp 26078 89
imp 26079 89
imp 5383 26080
imp 26081 89
spec 26072 1 6009
mp 26076 12504 11286
intro 26084
mp 26079 12520 26085
intro 26086
mp 26082 26083 26087
intro 26088
mp 26074 26075 26089
intro 26090
mp 26041 26042 26091
intro 26092
mp 26028 6009 26093
intro 26094
gen 26095
mp 26020 26025 26096
intro 26097
dne 26098
mp 26018 6009 26099
intro 26100
gen 26101
mp 25983 26015 26102
intro 26103
dne 26104
imp 17811 89
all 26106
imp 26107 89
spec 26106 8 6009
imp 14095 4515
imp 26110 89
imp 26111 89
imp 2645 26112
imp 26113 89
imp 26114 89
all 26115
imp 26116 89
imp 26117 89
all 26118
imp 26119 89
+ 14299 1
= 26121 2477
imp 26122 89
all 26123
imp 26124 89
+ 2482 3083
= 17 26126
imp 26127 89
all 26128
imp 26129 89
imp 26130 89
imp 26125 26131
imp 26132 89
imp 26133 5275
imp 26134 89
imp 26135 89
imp 2645 26136
imp 26137 89
imp 26138 89
all 26139
imp 26140 89
imp 26141 89
all 26142
imp 26143 89
imp 4650 26144
imp 26120 26145
= 4192 5966
imp 26147 89
all 26148
imp 26149 89
+ 5971 2922
= 17 26151
imp 26152 89
all 26153
imp 26154 89
imp 26155 89
imp 26150 26156
imp 26157 89
imp 26158 11736
imp 26159 89
imp 26160 89
imp 2645 26161
imp 26162 89
imp 26163 89
all 26164
imp 26165 89
imp 26166 89
all 26167
imp 26168 89
imp 17776 26169
imp 17717 26170
all 26171
imp 3999 9502
all 26173
imp 26174 89
imp 1267 26175
imp 26176 89
imp 26177 89
imp 2645 26178
imp 26179 89
imp 26180 89
all 26181
imp 26182 89
imp 26183 89
all 26184
imp 26185 89
imp 4208 9502
all 26187
imp 26188 89
imp 4204 26189
imp 26190 89
imp 26191 89
imp 2645 26192
imp 26193 89
imp 26194 89
all 26195
imp 26196 89
imp 26197 89
all 26198
imp 26199 89
imp 4776 26200
imp 26186 26201
all 26202
all 26203
imp 9707 4101
imp 26205 89
imp 26206 89
all 26207
imp 26208 89
imp 26209 89
all 26210
imp 26211 89
imp 26212 2892
imp 26213 89
imp 26214 89
imp 556 26215
imp 26216 89
imp 26217 89
all 26218
imp 26219 89
imp 26220 89
all 26221
imp 26222 89
imp 3999 26223
all 26224
imp 26225 89
imp 1267 26226
imp 26227 89
imp 26228 89
imp 2645 26229
imp 26230 89
imp 26231 89
all 26232
imp 26233 89
imp 26234 89
all 26235
imp 26236 89
imp 4297 4182
imp 26238 89
imp 26239 89
all 26240
imp 26241 89
imp 26242 89
all 26243
imp 26244 89
imp 4208 26223
all 26246
imp 26247 89
imp 4204 26248
imp 26249 89
imp 26250 89
imp 2645 26251
imp 26252 89
imp 26253 89
all 26254
imp 26255 89
imp 26256 89
all 26257
imp 26258 89
imp 26245 26259
imp 26237 26260
all 26261
all 26262
all 26263
spec 4228 142 6009
spec 26264 127 26265
spec 26204 17 26266
spec 26172 5 26267
spec 26146 1 26268
mp 4134 26269 6009
mp 4190 26270 6009
mp 4222 26109 26271
intro 26272
mp 26108 6009 26273
intro 26274
gen 26275
mp 25981 26105 26276
intro 26277
dne 26278
mp 25979 6009 26279
intro 26280
gen 26281
mp 4365 6009 26282
intro 26283
dne 26284
intro 26285
gen 26286
mp 25933 25976 26287
gen 26288
gen 26289
mp 4369 25928 26290
intro 26291
+ 1347 1
= 26293 2477
imp 26294 89
all 26295
imp 26296 89
+ 2482 1346
= 17 26298
imp 26299 89
all 26300
imp 26301 89
imp 26302 89
imp 26297 26303
imp 26304 89
imp 26305 5275
imp 26306 89
imp 26307 89
imp 2645 26308
imp 26309 89
imp 26310 89
all 26311
imp 26312 89
imp 26313 89
all 26314
imp 26315 89
s 13325
+ 26317 1
= 26318 5966
imp 26319 89
all 26320
imp 26321 89
+ 5971 13325
= 17 26323
imp 26324 89
all 26325
imp 26326 89
imp 26327 89
imp 26322 26328
imp 26329 89
imp 26330 11736
imp 26331 89
imp 26332 89
imp 2645 26333
imp 26334 89
imp 26335 89
all 26336
imp 26337 89
imp 26338 89
all 26339
imp 26340 89
= 7 468
imp 26342 89
all 26343
imp 26344 89
* 1 468
+ 26346 5
= 599 26347
imp 26348 89
all 26349
imp 26350 89
imp 26351 89
imp 26345 26352
imp 26353 89
imp 26354 281
imp 5960 26355
all 26356
all 26357
imp 26358 89
imp 26330 26359
imp 26360 89
imp 26361 89
all 26362
imp 26363 89
imp 26364 89
all 26365
imp 615 281
imp 5056 26367
all 26368
all 26369
imp 26370 89
imp 5074 26371
imp 26372 89
imp 26373 89
all 26374
imp 26375 89
imp 26376 89
all 26377
imp 26378 89
= 810 779
imp 26380 89
all 26381
imp 26382 89
imp 26383 89
imp 776 26384
imp 26385 89
imp 26386 281
imp 770 26387
all 26388
all 26389
imp 26390 89
imp 766 26391
imp 26392 89
imp 26393 89
all 26394
imp 26395 89
imp 26396 89
all 26397
imp 26398 89
all 26399
all 26400
spec 802 5 6009
spec 26401 1 26402
spec 800 648 26403
spec 26379 1731 26404
s 1338
+ 26406 1
= 26407 5061
imp 26408 89
all 26409
imp 26410 89
+ 5066 1338
= 17 26412
imp 26413 89
all 26414
imp 26415 89
imp 26416 89
imp 26411 26417
imp 26418 89
imp 26419 18007
imp 26420 89
imp 26421 89
imp 2645 26422
imp 26423 89
imp 26424 89
all 26425
imp 26426 89
imp 26427 89
all 26428
imp 26429 89
s 13485
+ 26431 1
= 26432 3876
imp 26433 89
all 26434
imp 26435 89
+ 3881 13485
= 17 26437
imp 26438 89
all 26439
imp 26440 89
imp 26441 89
imp 26436 26442
imp 26443 89
imp 10255 9759
all 26445
imp 26446 89
imp 26444 26447
imp 26448 89
imp 26449 89
imp 2645 26450
imp 26451 89
imp 26452 89
all 26453
imp 26454 89
imp 26455 89
all 26456
imp 26457 89
= 127 2638
imp 26459 89
all 26460
imp 26461 89
imp 26462 89
imp 2637 26463
imp 26464 89
= 127 26412
imp 26466 89
all 26467
imp 26468 89
imp 26469 89
imp 26411 26470
imp 26471 89
= 599 2884
imp 26473 89
all 26474
imp 26475 89
imp 26476 89
imp 2882 26477
imp 26478 89
imp 26479 89
imp 9491 26480
imp 26481 89
imp 26482 89
imp 25355 26483
imp 26484 89
imp 26485 89
all 26486
imp 26487 89
imp 26488 89
all 26489
imp 26490 89
imp 9365 26491
all 26492
imp 26493 89
imp 26472 26494
imp 26495 89
imp 26496 89
imp 26465 26497
imp 26498 89
imp 26499 89
all 26500
imp 26501 89
spec 26456 5 6009
spec 26500 1 6009
= 319 1537
imp 26505 89
all 26506
imp 26507 89
= 319 2466
imp 26509 89
all 26510
imp 26511 89
* 51 142
s 26513
= 7 26514
imp 26515 89
all 26516
imp 26517 89
* 1 26514
+ 26519 5
= 282 26520
imp 26521 89
all 26522
imp 26523 89
imp 26524 89
imp 26518 26525
imp 26526 89
imp 26527 25316
imp 26512 26528
spec 26357 0 6009
spec 26529 0 26530
spec 323 599 6009
mp 26508 26531 26532
mp 25595 26533 6009
mp 2645 6009 26534
mp 26330 6009 6009
imp 6641 89
imp 9229 25626
imp 26538 89
imp 26539 89
imp 25610 26540
imp 26541 89
imp 26542 89
all 26543
imp 26544 89
imp 26545 89
all 26546
imp 9491 25679
imp 26548 89
imp 26549 89
imp 25663 26550
imp 26551 89
imp 26552 89
all 26553
imp 26554 89
imp 26555 89
all 26556
imp 26557 89
imp 10571 26558
spec 26559 1 6009
mp 10567 26560 6009
* 648 282
s 26562
= 184 26563
imp 26564 89
all 26565
imp 26566 89
* 1 26563
+ 26568 17
= 599 26569
imp 26570 89
all 26571
imp 26572 89
imp 26573 89
imp 26567 26574
imp 26575 89
imp 2927 9466
all 26577
all 26578
imp 26579 4628
imp 26580 89
imp 26581 89
imp 262 26582
imp 26583 89
imp 26584 89
all 26585
imp 26586 89
imp 26587 89
all 26588
imp 26589 89
imp 26590 2863
imp 26591 89
imp 26592 89
imp 20480 26593
imp 26594 89
imp 26595 89
all 26596
imp 26597 89
imp 26598 89
all 26599
imp 26600 89
* 887 282
s 26602
= 2876 26603
imp 26604 89
all 26605
imp 26606 89
* 1 26603
+ 26608 18
= 599 26609
imp 26610 89
all 26611
imp 26612 89
imp 26613 89
imp 26607 26614
imp 26615 89
imp 26616 89
imp 26601 26617
imp 26618 89
imp 26619 89
imp 26576 26620
imp 26621 89
imp 26622 89
all 26623
imp 26624 89
imp 26625 89
all 26626
imp 26627 89
* 650 599
s 26629
= 184 26630
imp 26631 89
all 26632
imp 26633 89
* 1 26630
+ 26635 17
= 606 26636
imp 26637 89
all 26638
imp 26639 89
imp 26640 89
imp 26634 26641
imp 26642 89
= 9640 606
imp 26644 89
all 26645
imp 26646 89
imp 26647 1803
= 6564 4402
imp 26649 89
all 26650
imp 26651 89
= 11244 4241
imp 9686 17730
imp 26654 89
imp 26655 89
imp 26653 26656
imp 26657 89
imp 26658 89
all 26659
imp 26660 89
imp 26661 89
all 26662
imp 26663 89
imp 26664 89
all 26665
imp 26666 89
imp 26667 89
all 26668
imp 26669 89
imp 26652 26670
imp 26671 89
imp 26648 26672
imp 26673 89
imp 3088 9723
all 26675
all 26676
imp 26677 6669
imp 26678 89
imp 26679 89
imp 262 26680
imp 26681 89
imp 26682 89
all 26683
imp 26684 89
imp 26685 89
all 26686
imp 26687 89
imp 26688 2863
imp 26689 89
imp 26690 89
imp 26674 26691
imp 26692 89
imp 26693 89
all 26694
imp 26695 89
imp 26696 89
all 26697
imp 26698 89
* 1545 599
s 26700
= 2876 26701
imp 26702 89
all 26703
imp 26704 89
* 1 26701
+ 26706 18
= 606 26707
imp 26708 89
all 26709
imp 26710 89
imp 26711 89
imp 26705 26712
imp 26713 89
imp 26714 89
imp 26699 26715
imp 26716 89
imp 26717 89
imp 26643 26718
imp 26719 89
imp 26720 89
all 26721
imp 26722 89
imp 26723 89
all 26724
imp 26725 89
= 752 26563
imp 26727 89
all 26728
imp 26729 89
+ 26568 127
= 599 26731
imp 26732 89
all 26733
imp 26734 89
imp 26735 89
imp 26730 26736
imp 26737 89
+ 14312 1
= 26739 26603
imp 26740 89
all 26741
imp 26742 89
+ 26608 150
= 599 26744
imp 26745 89
all 26746
imp 26747 89
imp 26748 89
imp 26743 26749
imp 26750 89
imp 26751 89
imp 26601 26752
imp 26753 89
imp 26754 89
imp 26738 26755
imp 26756 89
imp 26757 89
all 26758
imp 26759 89
spec 26724 5 6009
spec 26758 1 6009
= 752 3476
imp 26763 89
all 26764
imp 26765 89
= 649 2727
imp 26767 89
all 26768
imp 26769 89
* 648 606
s 26771
= 7 26772
imp 26773 89
all 26774
imp 26775 89
* 1 26772
+ 26777 5
= 777 26778
imp 26779 89
all 26780
imp 26781 89
imp 26782 89
imp 26776 26783
imp 26784 89
= 7 26563
imp 26786 89
all 26787
imp 26788 89
+ 26568 5
= 599 26790
imp 26791 89
all 26792
imp 26793 89
imp 26794 89
imp 26789 26795
imp 26796 89
imp 26785 26797
imp 26770 26798
imp 3542 820
all 26800
spec 26801 17 6009
spec 26799 5 26802
mp 26766 26803 6009
mp 25610 26804 6009
mp 556 6009 26805
mp 9229 6009 6009
= 1877 3476
imp 26808 89
all 26809
imp 26810 89
= 3926 2727
imp 26812 89
all 26813
imp 26814 89
* 887 606
s 26816
= 7 26817
imp 26818 89
all 26819
imp 26820 89
* 1 26817
+ 26822 5
= 777 26823
imp 26824 89
all 26825
imp 26826 89
imp 26827 89
imp 26821 26828
imp 26829 89
= 7 26603
imp 26831 89
all 26832
imp 26833 89
+ 26608 5
= 599 26835
imp 26836 89
all 26837
imp 26838 89
imp 26839 89
imp 26834 26840
imp 26841 89
imp 26830 26842
imp 26815 26843
spec 26801 183 6009
spec 26844 8 26845
= 752 2366
imp 26847 89
all 26848
imp 26849 89
= 649 5
imp 26851 89
all 26852
imp 26853 89
= 3926 6
imp 26855 89
all 26856
imp 26857 89
imp 26854 26858
spec 190 183 6009
spec 26859 810 26860
mp 26850 26861 6009
mp 26811 26846 26862
mp 25625 26863 6009
mp 2891 26807 26864
intro 26865
mp 9231 26806 26866
intro 26867
mp 9234 26762 26868
intro 26869
mp 26760 26761 26870
intro 26871
intro 26872
mp 25625 6009 6009
intro 26874
intro 26875
mp 26538 6009 26876
intro 26877
dne 26878
mp 25625 26873 26879
intro 26880
intro 26807
intro 26882
mp 26538 6009 26883
intro 26884
dne 26885
mp 9229 26881 26886
intro 26887
mp 26539 6009 6009
intro 26889
intro 26890
mp 26541 6009 26891
intro 26892
dne 26893
mp 26539 26888 26894
intro 26895
mp 25610 6009 6009
intro 26897
intro 26898
mp 26541 6009 26899
intro 26900
dne 26901
mp 25610 26896 26902
intro 26903
mp 26542 26904 6009
mp 26726 6009 26905
intro 26906
gen 26907
mp 26544 6009 26908
intro 26909
dne 26910
mp 26628 6009 26911
intro 26912
gen 26913
mp 26547 26561 26914
intro 26915
dne 26916
intro 26917
= 8 777
imp 26919 89
all 26920
imp 26921 89
spec 225 1 6009
spec 224 606 26923
spec 355 1 6009
spec 354 606 26925
mp 9059 26926 6009
mp 26922 26924 26927
mp 26537 26928 6009
mp 10567 26918 26929
mp 9240 6009 26930
intro 26931
= 184 471
imp 26933 89
all 26934
imp 26935 89
* 1 471
+ 26937 17
= 599 26938
imp 26939 89
all 26940
imp 26941 89
imp 26942 89
imp 26936 26943
imp 26944 89
* 1876 282
s 26946
= 2876 26947
imp 26948 89
all 26949
imp 26950 89
* 1 26947
+ 26952 18
= 599 26953
imp 26954 89
all 26955
imp 26956 89
imp 26957 89
imp 26951 26958
imp 26959 89
imp 26960 89
imp 9491 26961
imp 26962 89
imp 26963 89
imp 26945 26964
imp 26965 89
imp 26966 89
all 26967
imp 26968 89
imp 26969 89
all 26970
imp 26971 89
subst 1782 1 606 6009 6340
* 2650 127
s 26974
= 4527 26975
imp 26976 89
all 26977
imp 26978 89
* 1 26975
+ 26980 777
= 142 26981
imp 26982 89
all 26983
imp 26984 89
imp 26985 89
imp 26979 26986
imp 26987 89
imp 18540 2863
imp 26989 89
imp 26990 89
imp 18526 26991
imp 26992 89
imp 26993 89
all 26994
imp 26995 89
imp 26996 89
all 26997
imp 26998 89
+ 777 5
s 27000
+ 27001 1
* 3874 127
s 27003
= 27002 27004
imp 27005 89
all 27006
imp 27007 89
* 1 27004
+ 27009 27000
= 142 27010
imp 27011 89
all 27012
imp 27013 89
imp 27014 89
imp 27008 27015
imp 27016 89
imp 27017 89
imp 26999 27018
imp 27019 89
imp 27020 89
imp 26988 27021
imp 27022 89
imp 27023 89
all 27024
imp 27025 89
* 3476 142
s 27027
= 184 27028
imp 27029 89
all 27030
imp 27031 89
* 1 27028
+ 27033 17
= 282 27034
imp 27035 89
all 27036
imp 27037 89
imp 27038 89
imp 27032 27039
imp 27040 89
* 3546 142
s 27042
= 2876 27043
imp 27044 89
all 27045
imp 27046 89
* 1 27043
+ 27048 18
= 282 27049
imp 27050 89
all 27051
imp 27052 89
imp 27053 89
imp 27047 27054
imp 27055 89
imp 27056 89
imp 20564 27057
imp 27058 89
imp 27059 89
imp 27041 27060
imp 27061 89
imp 27062 89
all 27063
imp 27064 89
imp 27065 89
spec 27066 599 6009
* 2466 17
s 27068
= 3145 27069
imp 27070 89
all 27071
imp 27072 89
* 1 27069
+ 27074 606
= 127 27075
imp 27076 89
all 27077
imp 27078 89
imp 27079 89
imp 27073 27080
imp 27081 89
imp 18077 21581
imp 27083 89
imp 27084 89
imp 18063 27085
imp 27086 89
imp 27087 89
all 27088
imp 27089 89
imp 27090 89
all 27091
imp 27092 89
* 4945 17
s 27094
= 26407 27095
imp 27096 89
all 27097
imp 27098 89
* 1 27095
+ 27100 1338
= 127 27101
imp 27102 89
all 27103
imp 27104 89
imp 27105 89
imp 27099 27106
imp 27107 89
imp 27108 89
imp 27093 27109
imp 27110 89
imp 27111 89
imp 27082 27112
imp 27113 89
spec 27024 282 6009
* 2466 142
s 27116
= 3145 27117
imp 27118 89
all 27119
imp 27120 89
* 1 27117
+ 27122 606
= 282 27123
imp 27124 89
all 27125
imp 27126 89
imp 27127 89
imp 27121 27128
imp 27129 89
* 2650 282
s 27131
= 7 27132
imp 27133 89
all 27134
imp 27135 89
* 1 27132
+ 27137 5
= 599 27138
imp 27139 89
all 27140
imp 27141 89
imp 27142 89
imp 27136 27143
imp 27144 89
= 7 26975
imp 27146 89
all 27147
imp 27148 89
+ 26980 5
= 142 27150
imp 27151 89
all 27152
imp 27153 89
imp 27154 89
imp 27149 27155
imp 27156 89
imp 27145 27157
imp 15854 27158
imp 615 834
imp 5056 27160
all 27161
spec 27162 606 6009
spec 27159 599 27163
spec 107 1537 6009
mp 15697 27164 27165
mp 27130 27166 6009
mp 27082 6009 27167
mp 27093 6009 6009
mp 27108 27169 6009
intro 27170
mp 27111 27168 27171
intro 27172
mp 27114 27115 27173
intro 27174
mp 27026 27067 27175
intro 27176
subst 26972 606 1 26973 27177
mp 9240 6009 27178
intro 27179
mp 26537 26932 27180
intro 27181
dne 27182
intro 27183
gen 27184
mp 11735 26536 27185
intro 27186
mp 26332 26535 27187
intro 27188
mp 26335 26504 27189
intro 27190
mp 26502 26503 27191
intro 27192
intro 27193
mp 26358 6009 6009
intro 27195
intro 27196
mp 26360 6009 27197
intro 27198
dne 27199
mp 26358 27194 27200
intro 27201
intro 26536
intro 27203
mp 26360 6009 27204
intro 27205
dne 27206
mp 26330 27202 27207
intro 27208
mp 26361 27209 6009
mp 26458 6009 27210
intro 27211
gen 27212
mp 26363 6009 27213
intro 27214
dne 27215
mp 26430 6009 27216
intro 27217
gen 27218
mp 26366 26405 27219
intro 27220
dne 27221
intro 27222
mp 4122 6009 6009
intro 27224
intro 27225
mp 4124 6009 27226
intro 27227
dne 27228
mp 4122 27223 27229
intro 27230
mp 1267 6009 6009
intro 27232
intro 27233
mp 4124 6009 27234
intro 27235
dne 27236
mp 1267 27231 27237
intro 27238
mp 4125 6009 6009
intro 27240
intro 27241
mp 4127 6009 27242
intro 27243
dne 27244
mp 4125 27239 27245
intro 27246
mp 4127 6009 25402
intro 27248
dne 27249
mp 2645 27247 27250
intro 27251
mp 4128 27252 6009
mp 26341 6009 27253
intro 27254
gen 27255
mp 4130 6009 27256
intro 27257
dne 27258
mp 26316 6009 27259
intro 27260
gen 27261
mp 4133 6009 27262
intro 27263
dne 27264
intro 27265
intro 27266
gen 27267
gen 27268
gen 27269
gen 27270
gen 27271
mp 4229 26292 27272
intro 27273
= 1877 17
imp 27275 89
all 27276
imp 27277 89
imp 27278 206
= 25 386
imp 27280 89
all 27281
imp 27282 89
= 3083 876
imp 3873 6855
imp 27285 89
imp 27286 89
imp 262 27287
imp 27288 89
imp 27289 89
all 27290
imp 27291 89
imp 27292 89
all 27293
imp 27294 89
imp 27295 3692
imp 27296 89
imp 27297 89
imp 27284 27298
imp 27299 89
imp 27300 89
all 27301
imp 27302 89
imp 27303 89
all 27304
imp 27305 89
imp 27306 89
all 27307
imp 27308 89
imp 27309 89
all 27310
imp 27311 89
imp 27283 27312
imp 27313 89
imp 27279 27314
imp 27315 89
imp 27316 89
all 27317
imp 27318 89
all 27319
imp 3994 27320
all 27321
imp 328 206
= 3083 0
imp 15253 3692
imp 27325 89
imp 27326 89
imp 27324 27327
imp 27328 89
imp 27329 89
all 27330
imp 27331 89
imp 27332 89
all 27333
imp 27334 89
imp 27335 89
all 27336
imp 27337 89
imp 27338 89
all 27339
imp 27340 89
imp 14717 27341
imp 27342 89
imp 27323 27343
imp 27344 89
imp 27345 89
all 27346
imp 27347 89
all 27348
ind 3994
imp 332 2920
= 2922 0
imp 15253 2993
imp 27353 89
imp 27354 89
imp 27352 27355
imp 27356 89
imp 27357 89
all 27358
imp 27359 89
imp 27360 89
all 27361
imp 27362 89
imp 27363 89
all 27364
imp 27365 89
imp 27366 89
all 27367
imp 27368 89
imp 1698 27369
imp 27370 89
imp 27351 27371
imp 27372 89
spec 27346 0 6009
imp 332 27373
spec 3016 0 6009
spec 27375 1 27376
spec 12664 1 12665
spec 112 1 6009
mp 112 27378 27379
subst 206 0 1 6009 12670
mp 206 6009 27381
intro 27382
mp 12479 27380 27383
mp 332 27377 27384
mp 27373 27374 27385
intro 27386
mp 27348 6009 27387
intro 27388
imp 332 3272
imp 15253 3833
imp 27391 89
imp 27392 89
imp 27352 27393
imp 27394 89
imp 27395 89
all 27396
imp 27397 89
imp 27398 89
all 27399
imp 27400 89
imp 27401 89
all 27402
imp 27403 89
imp 27404 89
all 27405
imp 27406 89
imp 1698 27407
imp 27408 89
imp 27390 27409
imp 27410 89
spec 27346 51 6009
subst 1782 1 0 6009 6340
spec 3353 0 6009
subst 27411 0 1 27413 27414
mp 27411 27412 27415
intro 27416
mp 27348 6009 27417
intro 27418
mp 207 27389 27419
intro 27420
dne 27421
gen 27422
mp 27349 27350 27423
spec 213 1 6009
mp 207 27425 6009
= 3926 127
imp 27427 89
all 27428
imp 27429 89
imp 27430 206
= 128 648
imp 27432 89
all 27433
imp 27434 89
= 3724 1537
imp 3960 3801
imp 27437 89
imp 27438 89
imp 27436 27439
imp 27440 89
imp 27441 89
all 27442
imp 27443 89
imp 27444 89
all 27445
imp 27446 89
imp 27447 89
all 27448
imp 27449 89
imp 27450 89
all 27451
imp 27452 89
imp 27435 27453
imp 27454 89
imp 27431 27455
imp 27456 89
imp 27457 89
all 27458
imp 27459 89
imp 5328 206
= 3083 606
imp 3749 3692
imp 27463 89
imp 27464 89
imp 27462 27465
imp 27466 89
imp 27467 89
all 27468
imp 27469 89
imp 27470 89
all 27471
imp 27472 89
imp 27473 89
all 27474
imp 27475 89
imp 27476 89
all 27477
imp 27478 89
imp 12734 27479
imp 27480 89
imp 27461 27481
imp 27482 89
imp 27483 89
all 27484
= 2474 17
imp 27486 89
all 27487
imp 27488 89
imp 27489 206
= 25 282
imp 27491 89
all 27492
imp 27493 89
= 3083 777
imp 3468 3692
imp 27496 89
imp 27497 89
imp 27495 27498
imp 27499 89
imp 27500 89
all 27501
imp 27502 89
imp 27503 89
all 27504
imp 27505 89
imp 27506 89
all 27507
imp 27508 89
imp 27509 89
all 27510
imp 27511 89
imp 27494 27512
imp 27513 89
imp 27490 27514
imp 27515 89
imp 27516 89
all 27517
imp 27518 89
spec 27519 1 6009
= 3602 142
imp 27521 89
all 27522
imp 27523 89
imp 27524 206
= 143 650
imp 27526 89
all 27527
imp 27528 89
= 3443 2466
imp 3643 5575
imp 27531 89
imp 27532 89
imp 27530 27533
imp 27534 89
imp 27535 89
all 27536
imp 27537 89
imp 27538 89
all 27539
imp 27540 89
imp 27541 89
all 27542
imp 27543 89
imp 27544 89
all 27545
imp 27546 89
imp 27529 27547
imp 27548 89
imp 27525 27549
imp 27550 89
imp 27551 89
all 27552
imp 27553 89
= 2474 386
imp 27555 89
all 27556
imp 27557 89
imp 27558 206
= 3865 777
imp 3468 3904
imp 27561 89
imp 27562 89
imp 27560 27563
imp 27564 89
imp 27565 89
all 27566
imp 27567 89
imp 27568 89
all 27569
imp 27570 89
imp 27571 89
all 27572
imp 27573 89
imp 27574 89
all 27575
imp 27576 89
imp 2153 27577
imp 27578 89
imp 27559 27579
imp 27580 89
imp 27581 89
all 27582
spec 26013 6 6009
= 24128 282
imp 27585 89
all 27586
imp 27587 89
imp 27588 206
= 2657 876
imp 27590 89
all 27591
imp 27592 89
= 2662 2650
imp 24150 12414
imp 27595 89
imp 27596 89
imp 27594 27597
imp 27598 89
imp 27599 89
all 27600
imp 27601 89
imp 27602 89
all 27603
imp 27604 89
imp 27605 89
all 27606
imp 27607 89
imp 27608 89
all 27609
imp 27610 89
imp 27593 27611
imp 27612 89
imp 27589 27613
imp 27614 89
imp 27615 89
all 27616
imp 27617 89
imp 27524 231
imp 3503 3649
imp 27620 89
imp 27621 89
imp 3643 27622
imp 27623 89
imp 27624 89
imp 27530 27625
imp 27626 89
imp 27627 89
all 27628
imp 27629 89
imp 27630 89
all 27631
imp 27632 89
imp 27633 89
all 27634
imp 27635 89
imp 27636 89
all 27637
imp 27638 89
imp 27529 27639
imp 27640 89
imp 27619 27641
imp 27642 89
spec 27616 8 6009
= 24128 5
imp 27645 89
all 27646
imp 27647 89
= 18 0
imp 27648 27649
= 8 876
imp 27651 89
all 27652
imp 27653 89
= 2922 2650
* 59 13325
= 27656 17
imp 27657 89
imp 2781 27658
imp 27659 89
imp 27660 89
imp 2984 27661
imp 27662 89
imp 27663 89
imp 24150 27664
imp 27665 89
imp 27666 89
imp 27655 27667
imp 27668 89
imp 27669 89
all 27670
imp 27671 89
imp 27672 89
all 27673
imp 27674 89
imp 27675 89
all 27676
imp 27677 89
imp 27678 89
all 27679
imp 27680 89
imp 27654 27681
imp 27682 89
imp 27650 27683
imp 27684 89
subst 5662 127 183 6009 12485
imp 5332 2026
imp 3503 4912
imp 27688 89
imp 27689 89
imp 5362 27690
imp 27691 89
imp 27692 89
imp 5338 27693
imp 27694 89
imp 27695 89
all 27696
imp 27697 89
imp 27698 89
all 27699
imp 27700 89
imp 27701 89
all 27702
imp 27703 89
imp 27704 89
all 27705
imp 27706 89
imp 5337 27707
imp 27708 89
imp 27687 27709
imp 27710 89
= 4952 648
imp 27712 89
all 27713
imp 27714 89
imp 27715 206
= 3537 810
imp 5362 3580
imp 27718 89
imp 27719 89
imp 27717 27720
imp 27721 89
imp 27722 89
all 27723
imp 27724 89
imp 27725 89
all 27726
imp 27727 89
imp 27728 89
all 27729
imp 27730 89
imp 27731 89
all 27732
imp 27733 89
imp 12138 27734
imp 27735 89
imp 27716 27736
imp 27737 89
= 24128 648
imp 27739 89
all 27740
imp 27741 89
imp 27742 14714
= 649 876
imp 27744 89
all 27745
imp 27746 89
= 3537 2650
imp 3573 24427
imp 27749 89
imp 27750 89
imp 24150 27751
imp 27752 89
imp 27753 89
imp 27748 27754
imp 27755 89
imp 27756 89
all 27757
imp 27758 89
imp 27759 89
all 27760
imp 27761 89
imp 27762 89
all 27763
imp 27764 89
imp 27765 89
all 27766
imp 27767 89
imp 27747 27768
imp 27769 89
imp 27743 27770
imp 27771 89
imp 27738 27772
imp 27711 27773
= 3145 650
imp 27775 89
all 27776
imp 27777 89
imp 27778 206
= 24138 2366
imp 3193 24190
imp 27781 89
imp 27782 89
imp 27780 27783
imp 27784 89
imp 27785 89
all 27786
imp 27787 89
imp 27788 89
all 27789
imp 27790 89
imp 27791 89
all 27792
imp 27793 89
imp 27794 89
all 27795
imp 27796 89
imp 13330 27797
imp 27798 89
imp 27779 27799
imp 27800 89
= 24214 650
imp 27802 89
all 27803
imp 27804 89
imp 27805 231
= 2474 1537
imp 27807 89
all 27808
imp 27809 89
= 24138 3476
imp 24162 3649
imp 27812 89
imp 27813 89
imp 24248 27814
imp 27815 89
imp 27816 89
imp 27811 27817
imp 27818 89
imp 27819 89
all 27820
imp 27821 89
imp 27822 89
all 27823
imp 27824 89
imp 27825 89
all 27826
imp 27827 89
imp 27828 89
all 27829
imp 27830 89
imp 27810 27831
imp 27832 89
imp 27806 27833
imp 27834 89
imp 27801 27835
imp 4165 27836
all 27837
spec 24623 17 24624
spec 27838 5 27839
spec 27774 1 27840
mp 11510 27841 6009
mp 27581 27842 6009
subst 27685 183 127 27686 27843
mp 27643 27644 27844
intro 27845
mp 27618 6009 27846
intro 27847
gen 27848
mp 27583 27584 27849
intro 27850
dne 27851
mp 27554 6009 27852
intro 27853
gen 27854
mp 27485 27520 27855
intro 27856
dne 27857
mp 27460 6009 27858
intro 27859
gen 27860
mp 211 27426 27861
intro 27862
dne 27863
mp 27319 6009 27864
intro 27865
+ 286 1
= 27867 5
imp 27868 89
all 27869
imp 27870 89
imp 27871 3272
= 8 183
imp 27873 89
all 27874
imp 27875 89
= 2922 650
imp 5056 2685
all 27878
all 27879
= 2474 5061
imp 27881 89
all 27882
imp 27883 89
+ 5066 282
= 17 27885
imp 27886 89
all 27887
imp 27888 89
imp 27889 89
imp 27884 27890
imp 27891 89
imp 27892 89
imp 27880 27893
imp 27894 89
imp 27895 89
imp 262 27896
imp 27897 89
imp 27898 89
all 27899
imp 27900 89
imp 27901 89
all 27902
imp 27903 89
imp 27904 3833
imp 27905 89
imp 27906 89
imp 27877 27907
imp 27908 89
imp 27909 89
all 27910
imp 27911 89
imp 27912 89
all 27913
imp 27914 89
imp 27915 89
all 27916
imp 27917 89
imp 27918 89
all 27919
imp 27920 89
imp 27876 27921
imp 27922 89
imp 27872 27923
imp 27924 89
spec 27317 51 6009
= 1877 5
imp 27927 89
all 27928
imp 27929 89
imp 27930 3272
= 8 386
imp 27932 89
all 27933
imp 27934 89
= 2922 876
imp 27295 3833
imp 27937 89
imp 27938 89
imp 27936 27939
imp 27940 89
imp 27941 89
all 27942
imp 27943 89
imp 27944 89
all 27945
imp 27946 89
imp 27947 89
all 27948
imp 27949 89
imp 27950 89
all 27951
imp 27952 89
imp 27935 27953
imp 27954 89
imp 27931 27955
imp 27956 89
spec 3353 6 6009
subst 27957 0 1 27413 27958
mp 27925 27926 27959
intro 27960
mp 27319 6009 27961
intro 27962
mp 207 27866 27963
intro 27964
dne 27965
gen 27966
intro 27967
gen 27968
mp 27322 27424 27969
mp 3995 27274 27970
intro 27971
imp 1910 89
imp 11154 89
= 17 127
imp 27975 89
imp 2397 89
imp 27977 26854
imp 722 27978
spec 225 17 6009
spec 27979 127 27980
imp 12158 89
= 8 282
imp 27983 89
all 27984
imp 27985 89
imp 27982 27986
spec 1842 127 6009
spec 27987 17 27988
mp 27973 27989 6009
mp 3723 27981 27990
subst 1626 17 127 6009 7143
mp 11154 6009 27992
intro 27993
mp 27976 27991 27994
imp 3606 27649
imp 3573 27661
imp 27997 89
imp 27998 89
imp 3643 27999
imp 28000 89
imp 28001 89
imp 3608 28002
imp 28003 89
imp 28004 89
all 28005
imp 28006 89
imp 28007 89
all 28008
imp 28009 89
imp 28010 89
all 28011
imp 28012 89
imp 28013 89
all 28014
imp 28015 89
imp 654 28016
imp 28017 89
imp 27996 28018
imp 28019 89
imp 3531 1803
imp 3573 2787
imp 28022 89
imp 28023 89
imp 3468 28024
imp 28025 89
imp 28026 89
imp 3538 28027
imp 28028 89
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
all 28033
imp 28034 89
imp 28035 89
all 28036
imp 28037 89
imp 28038 89
all 28039
imp 28040 89
imp 3536 28041
imp 28042 89
imp 28021 28043
imp 28044 89
imp 3437 2026
imp 3468 27690
imp 28047 89
imp 28048 89
imp 3444 28049
imp 28050 89
imp 28051 89
all 28052
imp 28053 89
imp 28054 89
all 28055
imp 28056 89
imp 28057 89
all 28058
imp 28059 89
imp 28060 89
all 28061
imp 28062 89
imp 3442 28063
imp 28064 89
imp 28046 28065
imp 28066 89
+ 648 5
= 28068 282
imp 24363 2207
imp 2754 13342
imp 28071 89
imp 28072 89
imp 5362 28073
imp 28074 89
imp 28075 89
imp 24369 28076
imp 28077 89
imp 28078 89
all 28079
imp 28080 89
imp 28081 89
all 28082
imp 28083 89
imp 28084 89
all 28085
imp 28086 89
imp 28087 89
all 28088
imp 28089 89
imp 24368 28090
imp 28091 89
imp 28070 28092
imp 28093 89
= 128 0
imp 24132 28095
+ 606 142
* 59 28097
= 28098 17
imp 28099 89
imp 2781 28100
imp 28101 89
imp 28102 89
imp 24162 28103
imp 28104 89
imp 28105 89
imp 24150 28106
imp 28107 89
imp 28108 89
imp 24139 28109
imp 28110 89
imp 28111 89
all 28112
imp 28113 89
imp 28114 89
all 28115
imp 28116 89
imp 28117 89
all 28118
imp 28119 89
imp 28120 89
all 28121
imp 28122 89
imp 24137 28123
imp 28124 89
imp 28096 28125
imp 28126 89
imp 24420 28127
imp 28094 28128
imp 28069 28129
+ 650 17
= 28131 599
imp 28132 24529
all 28133
+ 876 17
= 28135 606
= 4527 606
imp 28137 89
all 28138
imp 28139 89
imp 28140 1803
= 6564 777
imp 28142 89
all 28143
imp 28144 89
= 11244 2726
imp 4572 17730
imp 28147 89
imp 28148 89
imp 28146 28149
imp 28150 89
imp 28151 89
all 28152
imp 28153 89
imp 28154 89
all 28155
imp 28156 89
imp 28157 89
all 28158
imp 28159 89
imp 28160 89
all 28161
imp 28162 89
imp 28145 28163
imp 28164 89
imp 28141 28165
imp 28166 89
= 4527 1537
imp 28168 89
all 28169
imp 28170 89
imp 28171 206
= 11757 2726
imp 11792 3577
imp 28174 89
imp 28175 89
imp 4572 28176
imp 28177 89
imp 28178 89
imp 28173 28179
imp 28180 89
imp 28181 89
all 28182
imp 28183 89
imp 28184 89
all 28185
imp 28186 89
imp 28187 89
all 28188
imp 28189 89
imp 28190 89
all 28191
imp 28192 89
imp 12863 28193
imp 28194 89
imp 28172 28195
imp 28196 89
= 4946 1537
imp 28198 89
all 28199
imp 28200 89
imp 28201 231
= 3145 2466
imp 28203 89
all 28204
imp 28205 89
= 11757 2727
imp 11792 3649
imp 28208 89
imp 28209 89
imp 4993 28210
imp 28211 89
imp 28212 89
imp 28207 28213
imp 28214 89
imp 28215 89
all 28216
imp 28217 89
imp 28218 89
all 28219
imp 28220 89
imp 28221 89
all 28222
imp 28223 89
imp 28224 89
all 28225
imp 28226 89
imp 28206 28227
imp 28228 89
imp 28202 28229
imp 28230 89
imp 28197 28231
imp 28167 28232
imp 28136 28233
all 28234
all 28235
= 3432 777
= 2651 142
imp 28238 89
all 28239
imp 28240 89
imp 28241 1803
= 143 810
imp 28243 89
all 28244
imp 28245 89
= 3443 2663
imp 2717 3506
imp 28248 89
imp 28249 89
imp 28247 28250
imp 28251 89
imp 28252 89
all 28253
imp 28254 89
imp 28255 89
all 28256
imp 28257 89
imp 28258 89
all 28259
imp 28260 89
imp 28261 89
all 28262
imp 28263 89
imp 28246 28264
imp 28265 89
imp 28242 28266
imp 28267 89
= 2651 648
imp 28269 89
all 28270
imp 28271 89
imp 28272 206
= 3537 2663
imp 2717 3580
imp 28275 89
imp 28276 89
imp 28274 28277
imp 28278 89
imp 28279 89
all 28280
imp 28281 89
imp 28282 89
all 28283
imp 28284 89
imp 28285 89
all 28286
imp 28287 89
imp 28288 89
all 28289
imp 28290 89
imp 12907 28291
imp 28292 89
imp 28273 28293
imp 28294 89
= 15106 648
imp 28296 89
all 28297
imp 28298 89
imp 28299 231
= 649 2650
imp 28301 89
all 28302
imp 28303 89
= 3537 3202
imp 15151 3652
imp 28306 89
imp 28307 89
imp 28305 28308
imp 28309 89
imp 28310 89
all 28311
imp 28312 89
imp 28313 89
all 28314
imp 28315 89
imp 28316 89
all 28317
imp 28318 89
imp 28319 89
all 28320
imp 28321 89
imp 28304 28322
imp 28323 89
imp 28300 28324
imp 28325 89
imp 28295 28326
imp 28268 28327
imp 28237 28328
all 28329
all 28330
all 28331
spec 3680 142 6009
spec 28332 127 28333
spec 28236 1 28334
spec 28134 17 28335
spec 28130 5 28336
mp 3861 28337 6009
mp 28067 28338 6009
mp 28045 28339 6009
mp 28020 6009 28340
intro 28341
gen 28342
mp 3863 27995 28343
intro 28344
dne 28345
mp 3984 6009 28346
intro 28347
imp 3606 206
imp 3643 3580
imp 28350 89
imp 28351 89
imp 3608 28352
imp 28353 89
imp 28354 89
all 28355
imp 28356 89
imp 28357 89
all 28358
imp 28359 89
imp 28360 89
all 28361
imp 28362 89
imp 28363 89
all 28364
imp 28365 89
imp 654 28366
imp 28367 89
imp 28349 28368
imp 28369 89
= 1 18
= 13 51
imp 11372 3272
imp 3773 3329
imp 28374 89
imp 28375 89
imp 3118 28376
imp 28377 89
imp 28378 89
imp 11378 28379
imp 28380 89
imp 28381 89
all 28382
imp 28383 89
imp 28384 89
all 28385
imp 28386 89
imp 28387 89
all 28388
imp 28389 89
imp 28390 89
all 28391
imp 28392 89
imp 11377 28393
imp 28394 89
imp 28373 28395
imp 28396 89
imp 11427 2026
imp 3749 27690
imp 28399 89
imp 28400 89
imp 11433 28401
imp 28402 89
imp 28403 89
all 28404
imp 28405 89
imp 28406 89
all 28407
imp 28408 89
imp 28409 89
all 28410
imp 28411 89
imp 28412 89
all 28413
imp 28414 89
imp 11432 28415
imp 28416 89
imp 28398 28417
imp 28418 89
imp 11476 2170
imp 28419 28420
= 2474 282
imp 28422 89
all 28423
imp 28424 89
imp 28425 1803
= 2657 282
imp 28427 89
all 28428
imp 28429 89
= 2662 777
imp 3468 2790
imp 28432 89
imp 28433 89
imp 28431 28434
imp 28435 89
imp 28436 89
all 28437
imp 28438 89
imp 28439 89
all 28440
imp 28441 89
imp 28442 89
all 28443
imp 28444 89
imp 28445 89
all 28446
imp 28447 89
imp 28430 28448
imp 28449 89
imp 28426 28450
imp 28451 89
imp 28425 206
imp 3468 12414
imp 28454 89
imp 28455 89
imp 28431 28456
imp 28457 89
imp 28458 89
all 28459
imp 28460 89
imp 28461 89
all 28462
imp 28463 89
imp 28464 89
all 28465
imp 28466 89
imp 28467 89
all 28468
imp 28469 89
imp 28430 28470
imp 28471 89
imp 28453 28472
imp 28473 89
imp 28474 119
imp 28452 28475
all 28476
= 4952 127
imp 28478 89
all 28479
imp 28480 89
imp 28481 1803
= 128 599
imp 28483 89
all 28484
imp 28485 89
= 3724 810
imp 5362 3776
imp 28488 89
imp 28489 89
imp 28487 28490
imp 28491 89
imp 28492 89
all 28493
imp 28494 89
imp 28495 89
all 28496
imp 28497 89
imp 28498 89
all 28499
imp 28500 89
imp 28501 89
all 28502
imp 28503 89
imp 28486 28504
imp 28505 89
imp 28482 28506
imp 28507 89
imp 28481 206
imp 5362 3801
imp 28510 89
imp 28511 89
imp 28487 28512
imp 28513 89
imp 28514 89
all 28515
imp 28516 89
imp 28517 89
all 28518
imp 28519 89
imp 28520 89
all 28521
imp 28522 89
imp 28523 89
all 28524
imp 28525 89
imp 28486 28526
imp 28527 89
imp 28509 28528
imp 28529 89
imp 28530 119
imp 28508 28531
all 28532
all 28533
spec 3827 17 6009
spec 28534 17 28535
spec 28477 5 28536
spec 28421 51 28537
imp 2122 2026
= 3443 142
imp 3299 27690
imp 28541 89
imp 28542 89
imp 28540 28543
imp 28544 89
imp 28545 89
all 28546
imp 28547 89
imp 28548 89
all 28549
imp 28550 89
imp 28551 89
all 28552
imp 28553 89
imp 28554 89
all 28555
imp 28556 89
imp 722 28557
imp 28558 89
imp 28539 28559
imp 28560 89
subst 28561 127 17 6009 6009
mp 11399 28538 28562
spec 3854 17 6009
mp 28397 28563 28564
subst 1606 5 51 28565 8580
= 319 51
imp 3601 206
imp 3531 28568
imp 26010 206
imp 12164 28570
all 28571
spec 3717 127 6009
spec 28572 183 28573
spec 28569 1 28574
subst 5662 127 17 6009 12485
spec 107 183 6009
subst 10534 17 127 28576 28577
mp 3859 28575 28578
mp 3925 28579 6009
subst 1782 1 0 28580 6340
subst 28567 0 1 28581 6383
subst 28372 51 5 28566 28582
subst 28371 8 51 28583 16448
imp 10534 3272
= 3537 142
imp 3573 3329
imp 28587 89
imp 28588 89
imp 3299 28589
imp 28590 89
imp 28591 89
imp 28586 28592
imp 28593 89
imp 28594 89
all 28595
imp 28596 89
imp 28597 89
all 28598
imp 28599 89
imp 28600 89
all 28601
imp 28602 89
imp 28603 89
all 28604
imp 28605 89
imp 26854 28606
imp 28607 89
imp 28585 28608
imp 28609 89
= 386 208
subst 28611 17 127 28576 8900
spec 3854 183 6009
subst 28610 183 386 28612 28613
subst 28370 51 8 28584 28614
mp 3984 6009 28615
intro 28616
mp 27974 28348 28617
intro 28618
dne 28619
mp 3984 6009 28620
intro 28621
= 13 0
imp 3437 206
imp 3468 5575
imp 28625 89
imp 28626 89
imp 3444 28627
imp 28628 89
imp 28629 89
all 28630
imp 28631 89
imp 28632 89
all 28633
imp 28634 89
imp 28635 89
all 28636
imp 28637 89
imp 28638 89
all 28639
imp 28640 89
imp 3442 28641
imp 28642 89
imp 28624 28643
imp 28644 89
imp 28645 206
imp 3437 28646
spec 28572 17 28573
spec 28647 5 28648
mp 1910 28649 6009
mp 3797 28650 6009
subst 1606 5 0 28651 8580
= 2 0
imp 722 12158
imp 3437 28654
spec 12171 17 12172
spec 28655 183 28656
mp 1910 28657 6009
mp 12696 28658 14857
mp 3859 28575 28659
mp 3925 28660 6009
subst 1782 1 0 28661 6340
add0 0
law 28663
subst 28653 0 1 28662 28664
subst 28623 0 5 28652 28665
subst 28371 8 0 28666 16448
imp 12154 2920
= 8 650
imp 28669 89
all 28670
imp 28671 89
= 2922 2466
imp 3643 2993
imp 28674 89
imp 28675 89
imp 28673 28676
imp 28677 89
imp 28678 89
all 28679
imp 28680 89
imp 28681 89
all 28682
imp 28683 89
imp 28684 89
all 28685
imp 28686 89
imp 28687 89
all 28688
imp 28689 89
imp 28672 28690
imp 28691 89
imp 28668 28692
imp 28693 89
imp 12154 28694
spec 3016 386 6009
spec 28695 183 28696
= 3602 6
imp 28698 89
all 28699
imp 28700 89
imp 12158 28701
spec 190 386 6009
spec 28702 17 28703
mp 1910 28704 6009
mp 3930 28697 28705
subst 28370 0 8 28667 28706
mp 3984 6009 28707
intro 28708
mp 27973 28622 28709
intro 28710
dne 28711
intro 28712
intro 28713
gen 28714
gen 28715
gen 28716
gen 28717
mp 3990 27972 28718
intro 28719
spec 3081 1 6009
* 52 51
= 28722 1
= 8328 5
= 8330 17
= 3324 5
imp 28726 28397
imp 3365 28727
imp 3414 28728
imp 3414 28729
imp 28725 28730
= 8884 127
imp 11427 3272
imp 3503 3329
imp 28734 89
imp 28735 89
imp 3749 28736
imp 28737 89
imp 28738 89
imp 11433 28739
imp 28740 89
imp 28741 89
all 28742
imp 28743 89
imp 28744 89
all 28745
imp 28746 89
imp 28747 89
all 28748
imp 28749 89
imp 28750 89
all 28751
imp 28752 89
imp 11432 28753
imp 28754 89
imp 28733 28755
imp 28756 89
imp 3325 28757
imp 3365 28758
imp 5548 28759
imp 14107 28760
imp 28732 28761
all 28762
= 10364 142
imp 28425 3272
imp 2754 3329
imp 28766 89
imp 28767 89
imp 3468 28768
imp 28769 89
imp 28770 89
imp 28431 28771
imp 28772 89
imp 28773 89
all 28774
imp 28775 89
imp 28776 89
all 28777
imp 28778 89
imp 28779 89
all 28780
imp 28781 89
imp 28782 89
all 28783
imp 28784 89
imp 28430 28785
imp 28786 89
imp 28765 28787
imp 28788 89
imp 3325 28789
imp 3365 28790
imp 2984 28791
imp 3299 28792
imp 28764 28793
all 28794
all 28795
imp 5721 3272
imp 3229 3329
imp 28798 89
imp 28799 89
imp 5362 28800
imp 28801 89
imp 28802 89
imp 5727 28803
imp 28804 89
imp 28805 89
all 28806
imp 28807 89
imp 28808 89
all 28809
imp 28810 89
imp 28811 89
all 28812
imp 28813 89
imp 28814 89
all 28815
imp 28816 89
imp 5726 28817
imp 28818 89
imp 28797 28819
imp 28820 89
imp 3325 28821
imp 2781 28822
imp 3142 28823
imp 2957 28824
imp 5693 28825
all 28826
all 28827
all 28828
imp 11238 3150
imp 11256 3235
imp 28831 89
imp 28832 89
imp 3193 28833
imp 28834 89
imp 28835 89
imp 11245 28836
imp 28837 89
imp 28838 89
all 28839
imp 28840 89
imp 28841 89
all 28842
imp 28843 89
imp 28844 89
all 28845
imp 28846 89
imp 28847 89
all 28848
imp 28849 89
imp 11243 28850
imp 28851 89
imp 28830 28852
imp 28853 89
imp 3144 28854
imp 2781 28855
imp 3773 28856
imp 3118 28857
imp 11378 28858
all 28859
all 28860
all 28861
all 28862
imp 4531 3150
imp 4572 3238
imp 28865 89
imp 28866 89
imp 4537 28867
imp 28868 89
imp 28869 89
all 28870
imp 28871 89
imp 28872 89
all 28873
imp 28874 89
imp 28875 89
all 28876
imp 28877 89
imp 28878 89
all 28879
imp 28880 89
imp 4536 28881
imp 28882 89
imp 28864 28883
imp 28884 89
imp 3144 28885
imp 2781 28886
imp 3142 28887
imp 3749 28888
imp 27462 28889
all 28890
all 28891
all 28892
all 28893
all 28894
spec 3270 5 6009
spec 28895 5 28896
spec 28863 51 28897
spec 28829 0 28898
spec 28796 1 28899
spec 28763 1 28900
spec 28731 51 28901
mp 28724 28902 8334
mp 3045 28903 6009
mp 3045 28904 6009
mp 3031 28905 6009
* 14547 51
= 28907 1
= 28907 52
refl 28722
law 28910
subst 28909 52 1 14565 28911
subst 28908 52 1 14565 28912
mp 28723 28906 28913
mp 11368 6009 28914
intro 28915
gen 28916
mp 3080 28721 28917
intro 28918
dne 28919
gen 28920
mp 3855 28720 28921
intro 28922
= 69 208
imp 28924 89
all 28925
spec 213 59 6009
= 0 59
spec 12480 59 12481
= 319 163
imp 28930 89
all 28931
imp 28932 89
imp 332 28933
imp 580 28934
spec 339 5 6009
spec 28935 1 28936
imp 13106 332
spec 3683 599 6009
spec 28938 5 28939
mp 3773 28940 6009
mp 328 28937 28941
imp 13767 332
spec 3683 127 6009
spec 28943 1 28944
mp 2781 28945 6009
mp 332 28942 28946
mp 336 28929 28947
= 1 69
subst 28949 59 0 6009 11286
mp 28928 28948 28950
intro 28951
mp 100 28927 28952
= 599 282
* 599 208
* 282 208
= 28955 28956
* 606 208
= 28958 28955
= 606 599
imp 28959 28960
* 777 208
= 28962 236
= 777 5
imp 28963 28964
all 28965
spec 244 599 6009
spec 28966 282 28967
spec 28961 1 28968
= 1020 973
* 606 436
= 28971 1
* 69 599
* 282 69
* 436 606
= 28975 1
* 69 282
* 436 599
= 28978 1
* 5 2285
* 599 436
= 1 28981
= 28981 1
* 282 13309
* 599 1399
= 28985 1
* 5 13032
* 17 13182
= 28988 70
* 1 599
= 973 28990
spec 66 282 6009
spec 28991 17 28992
refl 28987
law 28994
subst 28989 13032 2285 28993 28995
* 283 17
* 17 599
* 28998 1
* 17 973
= 28999 29000
spec 23399 282 23400
spec 29001 17 29002
* 924 17
* 13043 127
= 29005 1244
spec 28991 5 28992
refl 29004
law 29008
subst 29006 924 283 29007 29009
= 1 29005
* 13043 1
* 599 70
= 29012 29013
* 1018 1
* 606 59
= 29015 29016
all 29017
spec 86 282 6009
spec 29018 5 29019
spec 29014 17 29020
subst 29011 29004 28984 29021 29009
subst 28986 29004 28997 29010 29022
subst 28986 28997 28987 29003 29023
subst 28986 28987 28980 28996 29024
= 28981 973
spec 8182 5 8183
refl 28974
law 29028
subst 29026 69 13309 29027 29029
subst 28983 28984 28980 29025 29030
subst 28982 28974 28980 29031 29029
* 13309 282
* 1399 1
* 17 341
= 29034 29035
spec 23399 17 23400
spec 29036 282 29037
= 28978 28990
refl 28977
law 29040
subst 29039 69 13309 29027 29041
subst 28979 29033 28980 29038 29042
subst 28979 28980 28974 29032 29043
= 1 28978
= 4952 2729
imp 29046 89
all 29047
imp 29048 89
+ 2734 599
= 17 29050
imp 29051 89
all 29052
imp 29053 89
imp 29054 89
imp 29049 29055
imp 29056 89
imp 29057 89
imp 2725 29058
imp 29059 89
imp 29060 89
imp 262 29061
imp 29062 89
imp 29063 89
all 29064
imp 29065 89
imp 29066 89
all 29067
imp 29068 89
= 28097 777
= 2651 777
imp 29071 89
all 29072
imp 29073 89
imp 29074 13452
= 7357 810
imp 29076 89
all 29077
imp 29078 89
= 13372 2663
imp 13397 13460
imp 29081 89
imp 29082 89
imp 2717 29083
imp 29084 89
imp 29085 89
imp 29080 29086
imp 29087 89
imp 29088 89
all 29089
imp 29090 89
imp 29091 89
all 29092
imp 29093 89
imp 29094 89
all 29095
imp 29096 89
imp 29097 89
all 29098
imp 29099 89
imp 29079 29100
imp 29101 89
imp 29075 29102
imp 29103 89
= 4669 810
imp 29105 89
all 29106
imp 29107 89
imp 29108 13505
= 7396 2366
imp 29110 89
all 29111
imp 29112 89
= 9264 2718
imp 9289 13513
imp 29115 89
imp 29116 89
imp 4714 29117
imp 29118 89
imp 29119 89
imp 29114 29120
imp 29121 89
imp 29122 89
all 29123
imp 29124 89
imp 29125 89
all 29126
imp 29127 89
imp 29128 89
all 29129
imp 29130 89
imp 29131 89
all 29132
imp 29133 89
imp 29113 29134
imp 29135 89
imp 29109 29136
imp 29137 89
+ 777 282
= 29139 810
= 3145 3204
imp 29141 89
all 29142
imp 29143 89
+ 3209 606
= 17 29145
imp 29146 89
all 29147
imp 29148 89
imp 29149 89
imp 29144 29150
imp 29151 89
imp 29152 89
imp 3201 29153
imp 29154 89
imp 29155 89
imp 262 29156
imp 29157 89
imp 29158 89
all 29159
imp 29160 89
imp 29161 89
all 29162
imp 29163 89
* 341 599
= 29165 142
imp 13014 29166
imp 29069 29167
imp 29164 29168
imp 29140 29169
imp 29138 29170
= 4230 2366
imp 29172 89
all 29173
imp 29174 89
imp 29175 13551
= 7436 2726
imp 29177 89
all 29178
imp 29179 89
= 9526 3194
imp 9551 13563
imp 29182 89
imp 29183 89
imp 4276 29184
imp 29185 89
imp 29186 89
imp 29181 29187
imp 29188 89
imp 29189 89
all 29190
imp 29191 89
imp 29192 89
all 29193
imp 29194 89
imp 29195 89
all 29196
imp 29197 89
imp 29198 89
all 29199
imp 29200 89
imp 29180 29201
imp 29202 89
imp 29176 29203
imp 29204 89
+ 810 599
= 29206 2366
= 4527 3168
imp 29208 89
all 29209
imp 29210 89
+ 3173 777
= 17 29212
imp 29213 89
all 29214
imp 29215 89
imp 29216 89
imp 29211 29217
imp 29218 89
imp 29219 89
imp 3165 29220
imp 29221 89
imp 29222 89
imp 262 29223
imp 29224 89
imp 29225 89
all 29226
imp 29227 89
imp 29228 89
all 29229
imp 29230 89
= 13337 282
imp 13444 29232
imp 3229 29233
imp 29231 29234
imp 29207 29235
imp 29205 29236
all 29237
= 4000 2726
imp 29239 89
all 29240
imp 29241 89
= 777 0
imp 29242 29243
= 10861 2663
imp 29245 89
all 29246
imp 29247 89
= 10866 2689
* 59 2663
= 29250 17
imp 29251 89
imp 2781 29252
imp 29253 89
imp 29254 89
imp 10891 29255
imp 29256 89
imp 29257 89
imp 4047 29258
imp 29259 89
imp 29260 89
imp 29249 29261
imp 29262 89
imp 29263 89
all 29264
imp 29265 89
imp 29266 89
all 29267
imp 29268 89
imp 29269 89
all 29270
imp 29271 89
imp 29272 89
all 29273
imp 29274 89
imp 29248 29275
imp 29276 89
imp 29244 29277
imp 29278 89
+ 2366 606
= 29280 2726
imp 13106 3231
imp 11256 29282
imp 4572 29283
imp 29281 29284
imp 29279 29285
all 29286
all 29287
= 4392 2663
imp 29289 89
all 29290
imp 29291 89
= 810 0
imp 29292 29293
= 10962 2718
imp 29295 89
all 29296
imp 29297 89
= 10967 4402
* 59 2718
= 29300 17
imp 29301 89
imp 2781 29302
imp 29303 89
imp 29304 89
imp 10992 29305
imp 29306 89
imp 29307 89
imp 4439 29308
imp 29309 89
imp 29310 89
imp 29299 29311
imp 29312 89
imp 29313 89
all 29314
imp 29315 89
imp 29316 89
all 29317
imp 29318 89
imp 29319 89
all 29320
imp 29321 89
imp 29322 89
all 29323
imp 29324 89
imp 29298 29325
imp 29326 89
imp 29294 29327
imp 29328 89
imp 2781 13456
imp 13397 29330
imp 2717 29331
imp 29080 29332
imp 29329 29333
all 29334
all 29335
all 29336
= 9093 2718
imp 29338 89
all 29339
imp 29340 89
imp 29341 3150
= 18777 3194
imp 29343 89
all 29344
imp 29345 89
= 18782 2665
imp 18807 3235
imp 29348 89
imp 29349 89
imp 9139 29350
imp 29351 89
imp 29352 89
imp 29347 29353
imp 29354 89
imp 29355 89
all 29356
imp 29357 89
imp 29358 89
all 29359
imp 29360 89
imp 29361 89
all 29362
imp 29363 89
imp 29364 89
all 29365
imp 29366 89
imp 29346 29367
imp 29368 89
imp 29342 29369
imp 29370 89
imp 9289 3420
imp 4714 29372
imp 29114 29373
imp 29371 29374
all 29375
all 29376
all 29377
all 29378
imp 20453 3150
imp 9429 3238
imp 29381 89
imp 29382 89
imp 20459 29383
imp 29384 89
imp 29385 89
all 29386
imp 29387 89
imp 29388 89
all 29389
imp 29390 89
imp 29391 89
all 29392
imp 29393 89
imp 29394 89
all 29395
imp 29396 89
imp 20458 29397
imp 29398 89
imp 29380 29399
imp 29400 89
= 3083 3194
imp 4276 3421
imp 29402 29403
imp 29401 29404
all 29405
all 29406
all 29407
all 29408
all 29409
spec 3430 777 6009
spec 29410 606 29411
spec 29379 282 29412
spec 29337 142 29413
spec 29288 127 29414
spec 29238 17 29415
spec 29171 5 29416
mp 29104 29417 6009
mp 29070 29418 6009
mp 29069 29419 6009
mp 3749 29420 6009
mp 2984 29421 6009
subst 29045 28977 127 29422 29041
subst 11155 28977 28974 29044 29423
imp 29074 13505
imp 13397 13513
imp 29426 89
imp 29427 89
imp 2717 29428
imp 29429 89
imp 29430 89
imp 29080 29431
imp 29432 89
imp 29433 89
all 29434
imp 29435 89
imp 29436 89
all 29437
imp 29438 89
imp 29439 89
all 29440
imp 29441 89
imp 29442 89
all 29443
imp 29444 89
imp 29079 29445
imp 29446 89
imp 29425 29447
imp 29448 89
imp 29108 13551
imp 9289 13563
imp 29451 89
imp 29452 89
imp 4714 29453
imp 29454 89
imp 29455 89
imp 29114 29456
imp 29457 89
imp 29458 89
all 29459
imp 29460 89
imp 29461 89
all 29462
imp 29463 89
imp 29464 89
all 29465
imp 29466 89
imp 29467 89
all 29468
imp 29469 89
imp 29113 29470
imp 29471 89
imp 29450 29472
imp 29473 89
* 341 606
= 29475 142
imp 13014 29476
imp 29069 29477
imp 29164 29478
imp 29140 29479
imp 29474 29480
imp 29175 29243
imp 9551 29255
imp 29483 89
imp 29484 89
imp 4276 29485
imp 29486 89
imp 29487 89
imp 29181 29488
imp 29489 89
imp 29490 89
all 29491
imp 29492 89
imp 29493 89
all 29494
imp 29495 89
imp 29496 89
all 29497
imp 29498 89
imp 29499 89
all 29500
imp 29501 89
imp 29180 29502
imp 29503 89
imp 29482 29504
imp 29505 89
= 3230 282
imp 13444 29507
imp 3229 29508
imp 29231 29509
imp 29207 29510
imp 29506 29511
all 29512
imp 29242 29293
imp 10891 29305
imp 29515 89
imp 29516 89
imp 4047 29517
imp 29518 89
imp 29519 89
imp 29249 29520
imp 29521 89
imp 29522 89
all 29523
imp 29524 89
imp 29525 89
all 29526
imp 29527 89
imp 29528 89
all 29529
imp 29530 89
imp 29531 89
all 29532
imp 29533 89
imp 29248 29534
imp 29535 89
imp 29514 29536
imp 29537 89
imp 13106 13456
imp 11256 29539
imp 4572 29540
imp 29281 29541
imp 29538 29542
all 29543
all 29544
= 2366 0
imp 29292 29546
* 59 3194
= 29548 17
imp 29549 89
imp 2781 29550
imp 29551 89
imp 29552 89
imp 10992 29553
imp 29554 89
imp 29555 89
imp 4439 29556
imp 29557 89
imp 29558 89
imp 29299 29559
imp 29560 89
imp 29561 89
all 29562
imp 29563 89
imp 29564 89
all 29565
imp 29566 89
imp 29567 89
all 29568
imp 29569 89
imp 29570 89
all 29571
imp 29572 89
imp 29298 29573
imp 29574 89
imp 29547 29575
imp 29576 89
imp 2781 13509
imp 13397 29578
imp 2717 29579
imp 29080 29580
imp 29577 29581
all 29582
all 29583
all 29584
spec 29379 599 29412
spec 29585 142 29586
spec 29545 127 29587
spec 29513 17 29588
spec 29481 5 29589
mp 29449 29590 6009
mp 29070 29591 6009
mp 29069 29592 6009
mp 3749 29593 6009
mp 2984 29594 6009
subst 28976 127 28974 29424 29595
* 5 28998
= 1 28975
* 13309 599
spec 29036 599 29037
= 28975 16169
refl 28973
law 29602
subst 29601 69 13309 29027 29603
subst 28976 29599 29597 29600 29604
subst 29598 28973 29597 29605 29603
* 599 13309
* 606 1399
= 29608 1
* 5 13043
* 17 20508
= 29611 70
spec 16170 17 16171
refl 29610
law 29614
subst 29612 13043 28998 29613 29615
* 1139 17
* 17 606
* 29618 1
* 17 1020
= 29619 29620
spec 23399 599 23400
spec 29621 17 29622
* 971 17
* 606 17
* 29625 127
= 29626 1244
spec 16170 5 16171
refl 29624
law 29629
subst 29627 971 1139 29628 29630
= 1 29626
* 29625 1
* 606 70
= 29633 29634
* 6028 1
* 777 59
= 29636 29637
all 29638
spec 86 599 6009
spec 29639 5 29640
spec 29635 17 29641
subst 29632 29624 29607 29642 29630
subst 29609 29624 29617 29631 29643
subst 29609 29617 29610 29623 29644
subst 29609 29610 29597 29616 29645
= 28971 1020
* 599 69
refl 29648
law 29649
subst 29647 69 13309 29027 29650
subst 28972 29607 29597 29646 29651
subst 28972 29597 28973 29606 29652
subst 28972 28973 28974 29596 29653
subst 28970 69 208 6009 29654
mp 28957 28969 29655
mp 28954 6009 29656
intro 29657
gen 29658
mp 28926 28953 29659
intro 29660
dne 29661
mp 18395 6009 29662
intro 29663
gen 29664
mp 13746 13747 29665
intro 29666
dne 29667
mp 18394 6009 29668
intro 29669
gen 29670
mp 13016 13017 29671
intro 29672
dne 29673
mp 11154 6009 29674
intro 29675
gen 29676
mp 13016 13017 29677
intro 29678
dne 29679
mp 37 6009 29680
intro 29681
gen 29682
mp 3722 27990 29683
intro 29684
dne 29685
mp 119 6009 29686
intro 29687
spec 28647 1 28648
mp 1910 29689 6009
mp 3822 29690 6009
subst 1782 1 0 29691 6340
subst 2170 0 1 29692 28651
mp 119 6009 29693
intro 29694
mp 27973 29688 29695
intro 29696
dne 29697
intro 29698
intro 29699
gen 29700
gen 29701
gen 29702
gen 29703
mp 3828 28923 29704
intro 29705
mp 3689 6009 6009
intro 29707
intro 29708
mp 3712 6009 29709
intro 29710
dne 29711
mp 3688 29712 6009
intro 29713
intro 29714
gen 29715
gen 29716
gen 29717
mp 3718 29706 29718
intro 29719
imp 3378 332
all 29721
imp 3683 29722
all 29723
imp 3365 332
all 29725
ind 3683
subst 1782 1 51 14729 6340
spec 323 0 6009
subst 332 51 1 29728 29729
intro 29730
gen 29731
mp 29726 29727 29732
subst 1606 5 3393 6009 8580
= 319 386
imp 29735 89
all 29736
imp 29737 89
= 319 655
imp 29739 89
all 29740
imp 29741 89
imp 332 29742
imp 12200 29743
spec 339 183 6009
spec 29744 1 29745
spec 323 17 6009
mp 29738 29746 29747
imp 2781 332
spec 29749 1 6009
mp 3392 29750 6009
mp 332 29748 29751
subst 332 3393 5 29734 29752
intro 29753
mp 3394 29754 14882
intro 29755
mp 3392 29756 14890
intro 29757
mp 3397 29758 6009
mp 328 6009 29759
intro 29760
gen 29761
mp 3399 14762 29762
intro 29763
dne 29764
intro 29765
gen 29766
intro 29767
gen 29768
mp 29724 29733 29769
mp 3684 29720 29770
intro 29771
imp 24132 27649
imp 24162 27661
imp 29774 89
imp 29775 89
imp 24150 29776
imp 29777 89
imp 29778 89
imp 24139 29779
imp 29780 89
imp 29781 89
all 29782
imp 29783 89
imp 29784 89
all 29785
imp 29786 89
imp 29787 89
all 29788
imp 29789 89
imp 29790 89
all 29791
imp 29792 89
imp 24137 29793
imp 29794 89
imp 29773 29795
imp 29796 89
= 1731 0
imp 24218 29798
* 59 1338
= 29800 17
imp 29801 89
imp 2781 29802
imp 29803 89
imp 29804 89
imp 5028 29805
imp 29806 89
imp 29807 89
imp 24248 29808
imp 29809 89
imp 29810 89
imp 24224 29811
imp 29812 89
imp 29813 89
all 29814
imp 29815 89
imp 29816 89
all 29817
imp 29818 89
imp 29819 89
all 29820
imp 29821 89
imp 29822 89
all 29823
imp 29824 89
imp 24223 29825
imp 29826 89
imp 29799 29827
imp 29828 89
imp 28201 27352
* 59 13485
= 29831 17
imp 29832 89
imp 2781 29833
imp 29834 89
imp 29835 89
imp 11792 29836
imp 29837 89
imp 29838 89
imp 4993 29839
imp 29840 89
imp 29841 89
imp 28207 29842
imp 29843 89
imp 29844 89
all 29845
imp 29846 89
imp 29847 89
all 29848
imp 29849 89
imp 29850 89
all 29851
imp 29852 89
imp 29853 89
all 29854
imp 29855 89
imp 28206 29856
imp 29857 89
imp 29830 29858
imp 29859 89
* 650 1
* 2420 29861
* 29862 2922
* 1537 17
= 29863 29864
* 2466 127
s 29866
+ 29867 1
= 29868 5061
imp 29869 89
all 29870
imp 29871 89
+ 5066 29866
= 17 29873
imp 29874 89
all 29875
imp 29876 89
imp 29877 89
imp 29872 29878
imp 29879 89
imp 29880 89
imp 27880 29881
imp 29882 89
imp 29883 89
imp 262 29884
imp 29885 89
imp 29886 89
all 29887
imp 29888 89
imp 29889 89
all 29890
imp 29891 89
* 2650 142
s 29893
+ 29894 1
= 29895 3876
imp 29896 89
all 29897
imp 29898 89
+ 3881 29893
= 17 29900
imp 29901 89
all 29902
imp 29903 89
imp 29904 89
imp 29899 29905
imp 29906 89
imp 29907 89
imp 3873 29908
imp 29909 89
imp 29910 89
imp 262 29911
imp 29912 89
imp 29913 89
all 29914
imp 29915 89
imp 29916 89
all 29917
imp 29918 89
* 3476 282
s 29920
+ 29921 1
= 29922 3548
imp 29923 89
all 29924
imp 29925 89
+ 3553 29920
= 17 29927
imp 29928 89
all 29929
imp 29930 89
imp 29931 89
imp 29926 29932
imp 29933 89
imp 29934 89
imp 3545 29935
imp 29936 89
imp 29937 89
imp 262 29938
imp 29939 89
imp 29940 89
all 29941
imp 29942 89
imp 29943 89
all 29944
imp 29945 89
+ 876 650
= 29947 1537
+ 1537 876
= 29949 2466
* 2727 599
s 29951
+ 29952 1
= 29953 3618
imp 29954 89
all 29955
imp 29956 89
+ 3623 29951
= 17 29958
imp 29959 89
all 29960
imp 29961 89
imp 29962 89
imp 29957 29963
imp 29964 89
imp 29965 89
imp 3615 29966
imp 29967 89
imp 29968 89
imp 262 29969
imp 29970 89
imp 29971 89
all 29972
imp 29973 89
imp 29974 89
all 29975
imp 29976 89
imp 3873 6285
imp 29978 89
imp 29979 89
imp 262 29980
imp 29981 89
imp 29982 89
all 29983
imp 29984 89
imp 29985 89
all 29986
imp 29987 89
* 29864 1
* 29989 1346
= 29990 29866
= 15106 2466
imp 29992 89
all 29993
imp 29994 89
= 1346 0
imp 29995 29996
= 4527 2650
imp 29998 89
all 29999
imp 30000 89
= 15699 3202
* 59 13538
= 30003 17
imp 30004 89
imp 2781 30005
imp 30006 89
imp 30007 89
imp 15724 30008
imp 30009 89
imp 30010 89
imp 15151 30011
imp 30012 89
imp 30013 89
imp 30002 30014
imp 30015 89
imp 30016 89
all 30017
imp 30018 89
imp 30019 89
all 30020
imp 30021 89
imp 30022 89
all 30023
imp 30024 89
imp 30025 89
all 30026
imp 30027 89
imp 30001 30028
imp 30029 89
imp 29997 30030
imp 30031 89
imp 29991 30032
imp 29988 30033
imp 29946 30034
imp 29977 30035
imp 29950 30036
+ 2466 1537
= 30038 2650
* 3202 606
s 30040
+ 30041 1
= 30042 5003
imp 30043 89
all 30044
imp 30045 89
+ 5008 30040
= 17 30047
imp 30048 89
all 30049
imp 30050 89
imp 30051 89
imp 30046 30052
imp 30053 89
imp 30054 89
imp 5000 30055
imp 30056 89
imp 30057 89
imp 262 30058
imp 30059 89
imp 30060 89
all 30061
imp 30062 89
imp 30063 89
all 30064
imp 30065 89
imp 3545 7094
imp 30067 89
imp 30068 89
imp 262 30069
imp 30070 89
imp 30071 89
all 30072
imp 30073 89
imp 30074 89
all 30075
imp 30076 89
= 27656 29893
= 19530 2650
imp 30079 89
all 30080
imp 30081 89
= 13325 0
imp 30082 30083
= 2651 3476
imp 30085 89
all 30086
imp 30087 89
= 15856 3166
+ 2366 810
* 59 30090
= 30091 17
imp 30092 89
imp 2781 30093
imp 30094 89
imp 30095 89
imp 15881 30096
imp 30097 89
imp 30098 89
imp 19574 30099
imp 30100 89
imp 30101 89
imp 30089 30102
imp 30103 89
imp 30104 89
all 30105
imp 30106 89
imp 30107 89
all 30108
imp 30109 89
imp 30110 89
all 30111
imp 30112 89
imp 30113 89
all 30114
imp 30115 89
imp 30088 30116
imp 30117 89
imp 30084 30118
imp 30119 89
imp 30078 30120
imp 30077 30121
imp 24162 30122
imp 30066 30123
imp 30039 30124
all 30125
+ 2650 2466
= 30127 3476
imp 3615 7122
imp 30129 89
imp 30130 89
imp 262 30131
imp 30132 89
imp 30133 89
all 30134
imp 30135 89
imp 30136 89
all 30137
imp 30138 89
= 19680 3476
imp 30140 89
all 30141
imp 30142 89
= 1338 0
imp 30143 30144
= 4669 2727
imp 30146 89
all 30147
imp 30148 89
= 19992 4545
+ 2726 2366
* 59 30151
= 30152 17
imp 30153 89
imp 2781 30154
imp 30155 89
imp 30156 89
imp 20017 30157
imp 30158 89
imp 30159 89
imp 19724 30160
imp 30161 89
imp 30162 89
imp 30150 30163
imp 30164 89
imp 30165 89
all 30166
imp 30167 89
imp 30168 89
all 30169
imp 30170 89
imp 30171 89
all 30172
imp 30173 89
imp 30174 89
all 30175
imp 30176 89
imp 30149 30177
imp 30178 89
imp 30145 30179
imp 30180 89
imp 29801 30181
imp 30139 30182
imp 5028 30183
imp 24248 30184
imp 30128 30185
all 30186
all 30187
= 19197 2727
imp 30189 89
all 30190
imp 30191 89
= 13485 0
imp 30192 30193
= 4230 3202
imp 30195 89
all 30196
imp 30197 89
= 20179 2690
+ 2663 2726
* 59 30200
= 30201 17
imp 30202 89
imp 2781 30203
imp 30204 89
imp 30205 89
imp 20204 30206
imp 30207 89
imp 30208 89
imp 19241 30209
imp 30210 89
imp 30211 89
imp 30199 30212
imp 30213 89
imp 30214 89
all 30215
imp 30216 89
imp 30217 89
all 30218
imp 30219 89
imp 30220 89
all 30221
imp 30222 89
imp 30223 89
all 30224
imp 30225 89
imp 30198 30226
imp 30227 89
imp 30194 30228
imp 30229 89
imp 29832 30230
imp 2781 30231
imp 11792 30232
imp 4993 30233
imp 28207 30234
all 30235
all 30236
all 30237
= 5160 3202
imp 30239 89
all 30240
imp 30241 89
imp 30242 3150
= 4000 3166
imp 30244 89
all 30245
imp 30246 89
= 21362 4687
imp 21387 3235
imp 30249 89
imp 30250 89
imp 5206 30251
imp 30252 89
imp 30253 89
imp 30248 30254
imp 30255 89
imp 30256 89
all 30257
imp 30258 89
imp 30259 89
all 30260
imp 30261 89
imp 30262 89
all 30263
imp 30264 89
imp 30265 89
all 30266
imp 30267 89
imp 30247 30268
imp 30269 89
imp 30243 30270
imp 30271 89
imp 3144 30272
imp 2781 30273
imp 15724 30274
imp 15151 30275
imp 30002 30276
all 30277
all 30278
all 30279
all 30280
= 3083 3166
= 16555 599
imp 30283 89
all 30284
imp 30285 89
imp 30286 3150
= 3152 4545
imp 30288 89
all 30289
imp 30290 89
= 3157 4249
imp 16600 3238
imp 30293 89
imp 30294 89
imp 30292 30295
imp 30296 89
imp 30297 89
all 30298
imp 30299 89
imp 30300 89
all 30301
imp 30302 89
imp 30303 89
all 30304
imp 30305 89
imp 30306 89
all 30307
imp 30308 89
imp 30291 30309
imp 30310 89
imp 30287 30311
imp 30312 89
imp 3144 30313
imp 2781 30314
imp 3142 30315
imp 19574 30316
imp 30282 30317
all 30318
all 30319
all 30320
all 30321
all 30322
spec 3270 1537 6009
spec 30323 876 30324
spec 30281 2922 30325
spec 30238 650 30326
spec 30188 29864 30327
spec 30126 2420 30328
spec 30037 29861 30329
= 29949 1
+ 876 282
s 30332
+ 1537 599
s 30334
= 30335 208
refl 30333
law 30337
subst 30336 30332 606 6009 30338
+ 282 599
+ 51 30340
+ 51 30341
= 1 30335
= 30335 1
+ 30341 51
+ 599 606
+ 51 30346
+ 30347 51
= 30348 1
+ 30340 51
+ 51 30350
+ 30346 51
+ 51 30352
= 30353 319
= 30352 1
+ 282 16112
+ 599 319
+ 51 3152
= 30357 30358
+ 606 8
+ 5 6564
= 30360 30361
all 30362
spec 34 282 6009
spec 30363 51 30364
spec 30359 599 30365
+ 282 16139
+ 599 16144
= 30368 3152
refl 30367
law 30370
subst 30369 16139 16112 16143 30371
+ 30346 1
+ 599 6564
= 30373 30374
+ 606 5
+ 30376 1
= 30377 30360
all 30378
spec 23 282 6009
spec 30379 599 30380
spec 30375 51 30381
subst 30355 30367 30356 30372 30382
subst 30355 30356 30341 30366 30383
refl 30351
law 30385
subst 30354 30350 30341 30384 30386
+ 30347 1
+ 51 30373
= 30388 30389
+ 51 8
= 12567 30391
all 30392
spec 23 51 6009
spec 30393 30340 30394
spec 30390 51 30395
subst 30349 30351 30342 30387 30396
s 30341
= 1 30348
+ 30341 0
s 30400
+ 30347 0
s 30402
= 30403 208
add0 30341
law 30405
refl 30401
law 30407
subst 30404 30400 30341 30406 30408
addS 30341 0
law 30410
subst 30349 30401 30398 30409 30411
refl 30345
law 30413
subst 30399 30345 30398 30412 30414
= 30334 1
+ 16112 282
+ 16114 599
= 30418 1
+ 51 13325
+ 51 1338
= 30421 319
spec 16141 282 16142
refl 30420
law 30424
subst 30422 13325 30340 30423 30425
+ 16114 1
+ 51 6564
= 30427 30428
spec 30393 599 30394
spec 30429 282 30430
subst 30419 30420 30341 30426 30431
+ 1 599
= 30334 30433
refl 30332
law 30435
subst 30434 876 16112 16162 30436
subst 30416 30417 30341 30432 30437
subst 30336 30332 30341 30438 30338
subst 30344 30398 30345 30415 30439
subst 30344 30345 30342 30397 30440
subst 30343 30333 30342 30441 30338
+ 51 282
+ 16112 30443
+ 16114 16112
= 30445 1
+ 599 30443
+ 51 30447
+ 606 16112
+ 51 30449
= 30450 319
= 30449 1
+ 606 319
= 30453 30428
+ 777 8
+ 5 7357
= 30455 30456
all 30457
spec 34 599 6009
spec 30458 51 30459
spec 30454 282 30460
subst 30452 30420 30341 30426 30461
refl 30448
law 30463
subst 30451 30447 30341 30462 30464
spec 30429 30443 30430
subst 30446 30448 30342 30465 30466
+ 16112 650
+ 16114 876
= 30469 30427
= 876 1
= 3152 30433
spec 15 282 6009
spec 30472 51 30473
= 1 16139
= 16139 1
= 16148 208
add0 282
law 30478
refl 14050
law 30480
subst 30477 14049 282 30479 30481
addS 282 0
law 30483
subst 30476 14050 650 30482 30484
refl 7467
law 30486
subst 30475 7467 650 30485 30487
subst 30471 7467 30443 30474 30488
refl 30468
law 30490
subst 30470 650 30443 30489 30491
+ 1 876
= 29949 30493
refl 29947
law 30495
subst 30494 876 16112 16162 30496
subst 30331 30468 30444 30492 30497
subst 30331 30444 30342 30467 30498
subst 30331 30342 30333 30442 30499
subst 30331 30333 1537 30339 30500
mp 29948 30330 30501
* 2727 127
s 30503
+ 30504 1
= 30505 3618
imp 30506 89
all 30507
imp 30508 89
+ 3623 30503
= 17 30510
imp 30511 89
all 30512
imp 30513 89
imp 30514 89
imp 30509 30515
imp 30516 89
imp 30517 89
imp 3615 30518
imp 30519 89
imp 30520 89
imp 262 30521
imp 30522 89
imp 30523 89
all 30524
imp 30525 89
imp 30526 89
all 30527
imp 30528 89
imp 13250 30529
spec 3077 606 6009
spec 30530 17 30531
mp 3749 30532 6009
mp 29946 30502 30533
* 3476 127
s 30535
+ 30536 1
= 30537 3548
imp 30538 89
all 30539
imp 30540 89
+ 3553 30535
= 17 30542
imp 30543 89
all 30544
imp 30545 89
imp 30546 89
imp 30541 30547
imp 30548 89
imp 30549 89
imp 3545 30550
imp 30551 89
imp 30552 89
imp 262 30553
imp 30554 89
imp 30555 89
all 30556
imp 30557 89
imp 30558 89
all 30559
imp 30560 89
imp 13106 30561
spec 3077 599 6009
spec 30562 5 30563
mp 3773 30564 6009
mp 29919 30534 30565
+ 26975 1
= 30567 3876
imp 30568 89
all 30569
imp 30570 89
+ 3881 26974
= 17 30572
imp 30573 89
all 30574
imp 30575 89
imp 30576 89
imp 30571 30577
imp 30578 89
imp 30579 89
imp 3873 30580
imp 30581 89
imp 30582 89
imp 262 30583
imp 30584 89
imp 30585 89
all 30586
imp 30587 89
imp 30588 89
all 30589
imp 30590 89
imp 13444 30591
spec 3077 282 6009
spec 30592 1 30593
mp 13014 30594 6009
mp 29892 30566 30595
* 29864 2420
* 30597 1346
= 30598 1
* 5 29861
* 30600 142
* 876 30601
* 2420 1
* 30603 127
* 650 30604
+ 30602 30605
* 17 2420
* 30607 282
* 1537 30608
* 29864 5
* 30610 142
* 876 30611
+ 30609 30612
= 30613 1
* 876 17
+ 30615 14820
* 1537 127
+ 30617 25439
* 208 127
= 30618 30619
= 1 30334
subst 30621 30332 606 6009 30436
subst 6699 606 30332 30622 10761
= 30618 1
+ 2285 28998
+ 17 30625
+ 17 30626
* 30333 17
* 30335 127
= 1 30629
= 30629 1
* 30342 17
+ 51 30347
* 30633 127
= 30634 1
* 30341 17
+ 11158 30636
* 30347 127
+ 25319 30638
= 30639 1
+ 17 30636
+ 127 30638
= 30642 128
= 30638 1
* 30340 17
+ 11158 30645
* 30346 127
+ 25319 30647
= 30648 1
+ 17 30645
+ 127 30647
= 30651 128
= 30647 1
+ 13032 13043
+ 13182 20508
= 30655 1
+ 2285 13043
+ 8346 20508
+ 8346 1
= 30658 30659
refl 30657
law 30661
subst 30660 13043 28998 29613 30662
+ 1 20508
= 30655 30664
refl 30654
law 30666
subst 30665 13032 2285 28993 30667
subst 30656 30657 30625 30663 30668
* 30346 1
+ 973 1020
= 30670 30671
* 30376 1
+ 1020 59
= 30673 30674
all 30675
spec 80 282 6009
spec 30676 599 30677
spec 30672 17 30678
subst 30653 30654 30625 30669 30679
refl 30650
law 30681
subst 30652 30645 30625 30680 30682
+ 1 30647
= 30648 30684
refl 30646
law 30686
subst 30685 11158 17 11159 30687
subst 30649 30650 30626 30683 30688
* 30347 1
+ 55 30670
= 30690 30691
spec 14473 30340 14474
spec 30692 17 30693
subst 30644 30646 30626 30689 30694
refl 30641
law 30696
subst 30643 30636 30626 30695 30697
+ 1 30638
= 30639 30699
refl 30637
law 30701
subst 30700 11158 17 11159 30702
subst 30640 30641 30627 30698 30703
* 30633 1
+ 55 30690
= 30705 30706
spec 14473 30341 14474
spec 30707 17 30708
subst 30635 30637 30627 30704 30709
= 30629 1244
refl 30628
law 30712
subst 30711 30333 30342 30441 30713
subst 30631 30632 30627 30710 30714
subst 30630 30628 30627 30715 30713
+ 17 28998
+ 17 2285
+ 30717 30718
+ 127 8377
+ 30720 16108
= 30721 1
+ 28998 30718
+ 17 30723
+ 8377 16108
+ 127 30725
= 30726 128
= 30725 1
+ 28998 2285
+ 17 30729
+ 8377 8346
+ 127 30731
= 30732 128
+ 8377 1
+ 1 8377
= 30734 30735
spec 15 28998 6009
spec 30736 2285 30737
refl 30730
law 30739
subst 30733 30729 30625 30738 30740
+ 8377 128
+ 127 30734
= 30742 30743
* 142 777
+ 30745 8
+ 30745 1
+ 5 30747
= 30746 30748
all 30749
spec 34 28998 6009
spec 30750 17 30751
spec 30744 2285 30752
subst 30728 30730 30626 30741 30753
refl 30724
law 30755
subst 30727 30723 30626 30754 30756
+ 30720 1
= 30758 30743
spec 14508 28998 14509
spec 30759 30718 30760
subst 30722 30724 30627 30757 30761
+ 30717 14820
+ 30720 25439
= 30764 30758
= 25439 1
* 30443 17
* 16112 127
= 30768 1
+ 11158 13032
+ 25319 13182
= 30771 1
+ 17 13032
= 16105 128
refl 30773
law 30775
subst 30774 13032 2285 28993 30776
+ 1 13182
= 30771 30778
refl 30770
law 30780
subst 30779 11158 17 11159 30781
subst 30772 30773 30718 30777 30782
* 16112 1
+ 55 973
= 30784 30785
spec 14473 282 14474
spec 30786 17 30787
subst 30769 30770 30718 30783 30788
= 25439 1244
refl 14820
law 30791
subst 30790 650 30443 30489 30792
subst 30766 30767 30718 30789 30793
refl 30763
law 30795
subst 30765 14820 30718 30794 30796
+ 1 25439
= 30618 30798
= 30617 1
* 16112 17
* 16114 127
= 30802 1
+ 11158 13043
+ 25319 20508
= 30805 1
+ 17 13043
+ 127 20508
= 30808 128
refl 30807
law 30810
subst 30809 13043 28998 29613 30811
= 30805 30664
refl 30804
law 30814
subst 30813 11158 17 11159 30815
subst 30806 30807 30717 30812 30816
* 16114 1
+ 55 1020
= 30818 30819
spec 14473 599 14474
spec 30820 17 30821
subst 30803 30804 30717 30817 30822
= 30617 1244
refl 30615
law 30825
subst 30824 876 16112 16162 30826
subst 30800 30801 30717 30823 30827
refl 30616
law 30829
subst 30799 30615 30717 30828 30830
subst 30624 30763 30719 30797 30831
subst 30624 30719 30627 30762 30832
subst 30624 30627 30628 30716 30833
subst 30620 30332 606 30623 30834
* 1537 1
+ 30836 30612
= 30837 30618
= 1 30608
+ 599 650
= 30840 606
imp 28140 3150
imp 4572 28833
imp 30843 89
imp 30844 89
imp 28146 30845
imp 30846 89
imp 30847 89
all 30848
imp 30849 89
imp 30850 89
all 30851
imp 30852 89
imp 30853 89
all 30854
imp 30855 89
imp 30856 89
all 30857
imp 30858 89
imp 28145 30859
imp 30860 89
imp 30842 30861
imp 30862 89
+ 606 876
= 30864 777
* 70 282
= 30866 127
imp 29988 30867
imp 3749 30868
imp 29069 30869
imp 30865 30870
imp 29104 30871
+ 777 1537
= 30873 810
= 4907 142
imp 30077 30875
imp 2754 30876
imp 29164 30877
imp 30874 30878
imp 29138 30879
all 30880
+ 810 2466
= 30882 2366
imp 30139 13338
imp 3229 30884
imp 3193 30885
imp 30883 30886
imp 29205 30887
all 30888
all 30889
imp 2781 3231
imp 11256 30891
imp 4572 30892
imp 28146 30893
imp 29279 30894
all 30895
all 30896
all 30897
imp 29292 3150
imp 4439 13608
imp 30900 89
imp 30901 89
imp 29299 30902
imp 30903 89
imp 30904 89
all 30905
imp 30906 89
imp 30907 89
all 30908
imp 30909 89
imp 30910 89
all 30911
imp 30912 89
imp 30913 89
all 30914
imp 30915 89
imp 29298 30916
imp 30917 89
imp 30899 30918
imp 30919 89
imp 2717 13630
imp 29080 30921
imp 30920 30922
all 30923
all 30924
all 30925
all 30926
imp 18339 3150
imp 9139 3238
imp 30929 89
imp 30930 89
imp 18345 30931
imp 30932 89
imp 30933 89
all 30934
imp 30935 89
imp 30936 89
all 30937
imp 30938 89
imp 30939 89
all 30940
imp 30941 89
imp 30942 89
all 30943
imp 30944 89
imp 18344 30945
imp 30946 89
imp 30928 30947
imp 30948 89
= 3083 2718
imp 4714 3421
imp 30950 30951
imp 30949 30952
all 30953
all 30954
all 30955
all 30956
all 30957
spec 3430 606 6009
spec 30958 599 30959
spec 30927 142 30960
spec 30898 650 30961
spec 30890 17 30962
spec 30881 5 30963
spec 30872 29861 30964
mp 30863 30965 6009
= 30864 1
subst 30621 30332 30341 30438 30436
= 30864 6564
refl 30840
law 30970
subst 30969 650 30443 30489 30971
subst 30967 30447 30341 30462 30972
subst 30967 30341 30332 30968 30973
subst 30967 30332 606 6009 30974
mp 30841 30966 30975
mp 3749 30976 6009
mp 3773 30977 6009
mp 29892 30978 30595
refl 30601
law 30980
subst 30839 30601 17 30979 30981
* 876 1
+ 30617 30983
= 30984 30618
= 1 30611
= 30332 606
imp 28171 2207
imp 11792 13342
imp 30989 89
imp 30990 89
imp 4572 30991
imp 30992 89
imp 30993 89
imp 28173 30994
imp 30995 89
imp 30996 89
all 30997
imp 30998 89
imp 30999 89
all 31000
imp 31001 89
imp 31002 89
all 31003
imp 31004 89
imp 31005 89
all 31006
imp 31007 89
imp 12863 31008
imp 31009 89
imp 30988 31010
imp 31011 89
= 2651 2466
imp 31013 89
all 31014
imp 31015 89
imp 31016 3150
= 15699 2663
imp 15724 3235
imp 31019 89
imp 31020 89
imp 2717 31021
imp 31022 89
imp 31023 89
imp 31018 31024
imp 31025 89
imp 31026 89
all 31027
imp 31028 89
imp 31029 89
all 31030
imp 31031 89
imp 31032 89
all 31033
imp 31034 89
imp 31035 89
all 31036
imp 31037 89
imp 13218 31038
imp 31039 89
imp 31017 31040
imp 31041 89
= 30334 777
* 29989 142
= 31044 127
imp 13444 31045
imp 29946 31046
imp 29069 31047
imp 31043 31048
imp 31042 31049
= 4669 2650
imp 31051 89
all 31052
imp 31053 89
imp 31054 13452
= 15856 2718
imp 15881 13460
imp 31057 89
imp 31058 89
imp 4714 31059
imp 31060 89
imp 31061 89
imp 31056 31062
imp 31063 89
imp 31064 89
all 31065
imp 31066 89
imp 31067 89
all 31068
imp 31069 89
imp 31070 89
all 31071
imp 31072 89
imp 31073 89
all 31074
imp 31075 89
imp 13222 31076
imp 31077 89
imp 31055 31078
imp 31079 89
+ 2466 606
= 31081 810
imp 24162 13499
imp 29164 31083
imp 31082 31084
imp 31080 31085
all 31086
= 4230 3476
imp 31088 89
all 31089
imp 31090 89
imp 31091 13505
= 4669 2726
imp 31093 89
all 31094
imp 31095 89
= 19992 3194
imp 20017 13513
imp 31098 89
imp 31099 89
imp 4276 31100
imp 31101 89
imp 31102 89
imp 31097 31103
imp 31104 89
imp 31105 89
all 31106
imp 31107 89
imp 31108 89
all 31109
imp 31110 89
imp 31111 89
all 31112
imp 31113 89
imp 31114 89
all 31115
imp 31116 89
imp 31096 31117
imp 31118 89
imp 31092 31119
imp 31120 89
+ 2650 777
= 31122 2366
imp 5028 13540
imp 3193 31124
imp 31123 31125
imp 31121 31126
all 31127
all 31128
= 4000 2727
imp 31130 89
all 31131
imp 31132 89
imp 31133 13551
= 4230 2663
imp 31135 89
all 31136
imp 31137 89
= 20179 2689
imp 20204 13563
imp 31140 89
imp 31141 89
imp 4047 31142
imp 31143 89
imp 31144 89
imp 31139 31145
imp 31146 89
imp 31147 89
all 31148
imp 31149 89
imp 31150 89
all 31151
imp 31152 89
imp 31153 89
all 31154
imp 31155 89
imp 31156 89
all 31157
imp 31158 89
imp 31138 31159
imp 31160 89
imp 31134 31161
imp 31162 89
imp 11792 13588
imp 4572 31164
imp 28173 31165
imp 31163 31166
all 31167
all 31168
all 31169
= 4392 3202
imp 31171 89
all 31172
imp 31173 89
imp 31174 3150
= 4000 2718
imp 31176 89
all 31177
imp 31178 89
= 21362 4402
imp 4439 30251
imp 31181 89
imp 31182 89
imp 31180 31183
imp 31184 89
imp 31185 89
all 31186
imp 31187 89
imp 31188 89
all 31189
imp 31190 89
imp 31191 89
all 31192
imp 31193 89
imp 31194 89
all 31195
imp 31196 89
imp 31179 31197
imp 31198 89
imp 31175 31199
imp 31200 89
imp 15724 3420
imp 2717 31202
imp 31018 31203
imp 31201 31204
all 31205
all 31206
all 31207
all 31208
spec 30958 876 30959
spec 31209 127 31210
spec 31170 282 31211
spec 31129 17 31212
spec 31087 2420 31213
spec 31050 1 31214
mp 31012 31215 6009
mp 30987 31216 6009
mp 3749 31217 6009
mp 29919 31218 30565
mp 13014 31219 6009
refl 30604
law 31221
subst 30986 30604 17 31220 31222
subst 30985 17 30604 31223 30830
subst 30838 17 30601 30982 31224
subst 30614 30616 29864 30835 31225
* 5 884
* 1 31227
* 282 599
* 127 31229
* 5 31230
* 1 31231
* 5 8346
* 1 31233
* 1 7664
* 5 23292
* 1 31236
* 142 31229
* 5 31238
* 1 31239
* 5 8276
* 1 31241
+ 31240 31242
+ 31237 31243
+ 31235 31244
+ 31234 31245
+ 31232 31246
+ 31228 31247
+ 13282 31248
= 1 30613
+ 31232 31234
+ 31228 31251
+ 13282 31252
+ 31245 31253
* 17 31229
* 5 31255
* 599 606
* 282 31257
* 17 31258
* 5 31259
* 282 606
* 17 31261
* 5 31262
+ 31260 31263
+ 31256 31264
+ 28980 31265
* 5 1397
* 17 8276
* 5 31268
* 142 31257
* 17 31270
* 5 31271
* 17 16118
* 5 31273
+ 31272 31274
+ 31269 31275
+ 31267 31276
+ 31266 31277
= 31278 1
+ 31234 31244
+ 31232 31280
+ 31228 31281
+ 13282 31282
+ 31235 31283
+ 31274 31265
+ 31272 31285
+ 31269 31286
+ 31267 31287
+ 28980 31288
= 31289 1
+ 31235 31282
+ 13282 31291
+ 28980 31287
+ 31267 31293
+ 31267 1
= 31294 31295
= 31293 1
+ 31235 31281
+ 31228 31298
+ 28980 31286
+ 31269 31300
+ 31269 1
= 31301 31302
= 31300 1
+ 31235 31280
+ 31232 31305
+ 28980 31285
+ 31272 31307
+ 31272 1
= 31308 31309
+ 31274 1
+ 28980 31311
+ 28980 1
+ 31274 31313
= 31312 31314
* 17 8346
+ 31316 8
+ 31316 1
+ 5 31318
= 31317 31319
all 31320
spec 34 31235 6009
spec 31321 31234 31322
spec 31315 31244 31323
refl 31306
law 31325
subst 31310 31305 31246 31324 31326
+ 28980 31309
+ 31272 31313
= 31328 31329
spec 31321 31232 31322
spec 31330 31280 31331
subst 31304 31306 31247 31327 31332
refl 31299
law 31334
subst 31303 31298 31247 31333 31335
+ 28980 31302
+ 31269 31313
= 31337 31338
spec 31321 31228 31322
spec 31339 31281 31340
subst 31297 31299 31248 31336 31341
refl 31292
law 31343
subst 31296 31291 31248 31342 31344
+ 28980 31295
+ 31267 31313
= 31346 31347
spec 31321 13282 31322
spec 31348 31282 31349
subst 31290 31292 31249 31345 31350
+ 31244 31253
+ 31235 31352
+ 31265 31277
+ 28980 31354
= 31355 31313
= 31354 1
+ 31234 31243
+ 31232 31358
+ 31228 31359
+ 13282 31360
+ 31237 31361
+ 31274 31264
+ 31272 31363
+ 31269 31364
+ 31267 31365
+ 31256 31366
= 31367 1
+ 31237 31360
+ 13282 31369
+ 31256 31365
+ 31267 31371
= 31372 31295
= 31371 1
+ 31237 31359
+ 31228 31375
+ 31256 31364
+ 31269 31377
= 31378 31302
= 31377 1
+ 31237 31358
+ 31232 31381
+ 31256 31363
+ 31272 31383
= 31384 31309
+ 31256 31311
+ 31256 1
+ 31274 31387
= 31386 31388
* 127 31257
* 17 31390
+ 31391 8
+ 31391 1
+ 5 31393
= 31392 31394
all 31395
spec 34 31237 6009
spec 31396 31234 31397
spec 31389 31243 31398
refl 31382
law 31400
subst 31385 31381 31280 31399 31401
+ 31256 31309
+ 31272 31387
= 31403 31404
spec 31396 31232 31397
spec 31405 31358 31406
subst 31380 31382 31281 31402 31407
refl 31376
law 31409
subst 31379 31375 31281 31408 31410
+ 31256 31302
+ 31269 31387
= 31412 31413
spec 31396 31228 31397
spec 31414 31359 31415
subst 31374 31376 31282 31411 31416
refl 31370
law 31418
subst 31373 31369 31282 31417 31419
+ 31256 31295
+ 31267 31387
= 31421 31422
spec 31396 13282 31397
spec 31423 31360 31424
subst 31368 31370 31283 31420 31425
+ 31243 31253
+ 31237 31427
+ 31264 31277
+ 31256 31429
= 31430 31387
= 31429 1
+ 31234 31242
+ 31232 31433
+ 31228 31434
+ 13282 31435
+ 31240 31436
+ 31274 31263
+ 31272 31438
+ 31269 31439
+ 31267 31440
+ 31260 31441
= 31442 1
+ 31240 31435
+ 13282 31444
+ 31260 31440
+ 31267 31446
= 31447 31295
= 31446 1
+ 31240 31434
+ 31228 31450
+ 31260 31439
+ 31269 31452
= 31453 31302
= 31452 1
+ 31240 31433
+ 31232 31456
+ 31260 31438
+ 31272 31458
= 31459 31309
+ 31260 31311
+ 31260 1
+ 31274 31462
= 31461 31463
* 606 777
* 599 31465
* 127 31466
* 17 31467
+ 31468 8
+ 31468 1
+ 5 31470
= 31469 31471
all 31472
spec 34 31240 6009
spec 31473 31234 31474
spec 31464 31242 31475
refl 31457
law 31477
subst 31460 31456 31358 31476 31478
+ 31260 31309
+ 31272 31462
= 31480 31481
spec 31473 31232 31474
spec 31482 31433 31483
subst 31455 31457 31359 31479 31484
refl 31451
law 31486
subst 31454 31450 31359 31485 31487
+ 31260 31302
+ 31269 31462
= 31489 31490
spec 31473 31228 31474
spec 31491 31434 31492
subst 31449 31451 31360 31488 31493
refl 31445
law 31495
subst 31448 31444 31360 31494 31496
+ 31260 31295
+ 31267 31462
= 31498 31499
spec 31473 13282 31474
spec 31500 31435 31501
subst 31443 31445 31361 31497 31502
+ 31242 31253
+ 31240 31504
+ 31263 31277
+ 31260 31506
= 31507 31462
= 31506 1
+ 31242 31252
+ 13282 31510
+ 31263 31276
+ 31267 31512
= 31513 31295
= 31512 1
+ 31242 31251
+ 31228 31516
+ 31263 31275
+ 31269 31518
= 31519 31302
= 31518 1
+ 31242 31234
+ 31232 31522
+ 31263 31274
+ 31272 31524
= 31525 31309
+ 31263 1
+ 1 31263
= 31527 31528
spec 15 31242 6009
spec 31529 31234 31530
refl 31523
law 31532
subst 31526 31522 31433 31531 31533
+ 31263 31309
+ 31272 31527
= 31535 31536
* 599 777
* 127 31538
* 17 31539
+ 31540 8
+ 31540 1
+ 5 31542
= 31541 31543
all 31544
spec 34 31242 6009
spec 31545 31232 31546
spec 31537 31234 31547
subst 31521 31523 31434 31534 31548
refl 31517
law 31550
subst 31520 31516 31434 31549 31551
+ 31263 31302
+ 31269 31527
= 31553 31554
spec 31545 31228 31546
spec 31555 31251 31556
subst 31515 31517 31435 31552 31557
refl 31511
law 31559
subst 31514 31510 31435 31558 31560
+ 31263 31295
+ 31267 31527
= 31562 31563
spec 31545 13282 31546
spec 31564 31252 31565
subst 31509 31511 31436 31561 31566
refl 31505
law 31568
subst 31508 31504 31436 31567 31569
+ 31264 1
+ 31260 31527
= 31571 31572
+ 31468 5
+ 31574 1
= 31575 31469
all 31576
spec 23 31240 6009
spec 31577 31242 31578
spec 31573 31253 31579
subst 31432 31505 31437 31570 31580
subst 31432 31437 31361 31503 31581
refl 31428
law 31583
subst 31431 31427 31361 31582 31584
+ 31265 1
+ 31256 31571
= 31586 31587
+ 31391 5
+ 31589 1
= 31590 31392
all 31591
spec 23 31237 6009
spec 31592 31243 31593
spec 31588 31253 31594
subst 31357 31428 31362 31585 31595
subst 31357 31362 31283 31426 31596
refl 31353
law 31598
subst 31356 31352 31283 31597 31599
+ 31266 1
+ 28980 31586
= 31601 31602
+ 31316 5
+ 31604 1
= 31605 31317
all 31606
spec 23 31235 6009
spec 31607 31244 31608
spec 31603 31253 31609
subst 31279 31353 31284 31600 31610
subst 31279 31284 31249 31351 31611
+ 31245 30605
+ 31266 30612
= 31614 31601
= 30612 1
+ 13282 31234
* 30443 31617
+ 31267 31274
* 16112 31619
= 31620 1
+ 31228 31232
+ 31617 31622
+ 31269 31272
+ 31619 31624
= 31625 1
+ 31234 31622
+ 13282 31627
+ 31274 31624
+ 31267 31629
= 31630 31295
= 31629 1
+ 31234 31232
+ 31228 31633
+ 31274 31272
+ 31269 31635
= 31636 31302
+ 1 31274
= 31311 31638
spec 15 31234 6009
spec 31639 31232 31640
refl 31634
law 31642
subst 31637 31633 31251 31641 31643
+ 31274 31302
+ 31269 31311
= 31645 31646
* 282 777
* 127 31648
* 17 31649
+ 31650 8
+ 31650 1
+ 5 31652
= 31651 31653
all 31654
spec 34 31234 6009
spec 31655 31228 31656
spec 31647 31232 31657
subst 31632 31634 31252 31644 31658
refl 31628
law 31660
subst 31631 31627 31252 31659 31661
+ 31619 1
+ 31267 31311
= 31663 31664
* 17 884
+ 31666 5
+ 31667 1
+ 31666 8
= 31668 31669
all 31670
spec 23 13282 6009
spec 31671 31234 31672
spec 31665 31622 31673
subst 31626 31628 31253 31662 31674
* 51 31617
* 282 31617
+ 31676 31677
* 51 31619
* 599 31619
+ 31679 31680
= 31681 1
+ 31617 31677
+ 31619 31680
= 31684 31663
= 31680 1
* 282 13282
* 282 31234
+ 31687 31688
* 599 31267
* 599 31274
+ 31690 31691
= 31692 1
+ 31228 31688
+ 31269 31691
= 31695 31302
= 31691 1
* 282 31233
* 1 31698
* 599 31273
* 5 31700
= 31701 59
= 31700 1
* 282 8346
* 5 31704
* 599 16118
* 17 31706
= 31707 70
= 31706 1
* 884 599
* 8276 1
* 142 973
= 31711 31712
* 924 1
* 282 59
= 31714 31715
all 31716
spec 86 127 6009
spec 31717 282 31718
spec 31713 599 31719
* 1294 599
* 599 142
* 31722 606
= 31723 16169
spec 28991 127 28992
refl 31721
law 31726
subst 31724 1294 884 31725 31727
= 1 31723
* 31722 1
* 599 1103
= 31730 31731
spec 29018 127 29019
spec 31732 599 31733
subst 31729 31721 31704 31734 31727
subst 31709 31721 31710 31728 31735
subst 31709 31710 31230 31720 31736
refl 31705
law 31738
subst 31708 31704 31230 31737 31739
* 283 8346
spec 29001 8346 29002
* 924 8346
* 13043 16118
* 1 16118
= 31744 31745
refl 31743
law 31747
subst 31746 924 283 29007 31748
= 1 31744
spec 29014 8346 29020
subst 31750 31743 31698 31751 31748
subst 31703 31743 31741 31749 31752
subst 31703 31741 31705 31742 31753
subst 31703 31705 31231 31740 31754
refl 31699
law 31756
subst 31702 31698 31231 31755 31757
* 14434 31233
* 1139 1
* 5 973
= 31760 31761
spec 85 282 13298
spec 31762 31233 31763
* 926 31233
* 971 31273
* 1 31273
= 31766 31767
spec 28991 1 28992
refl 31765
law 31770
subst 31768 926 14434 31769 31771
= 1 31766
* 971 1
* 599 59
= 31774 31775
spec 29018 1 29019
spec 31776 31233 31777
subst 31773 31765 31688 31778 31771
subst 31697 31765 31759 31772 31779
subst 31697 31759 31699 31764 31780
subst 31697 31699 31232 31758 31781
refl 31694
law 31783
subst 31696 31688 31232 31782 31784
+ 1 31691
= 31692 31786
= 31690 1
* 282 1573
* 1 31789
* 599 1397
* 5 31791
= 31792 59
= 31791 1
* 5 1294
* 17 31722
= 31796 70
refl 31795
law 31798
subst 31797 1294 884 31725 31799
* 283 127
spec 29001 127 29002
* 924 127
* 13043 142
= 31804 7651
refl 31803
law 31806
subst 31805 924 283 29007 31807
= 1 31804
spec 29014 127 29020
subst 31809 31803 31789 31810 31807
subst 31794 31803 31801 31808 31811
subst 31794 31801 31795 31802 31812
subst 31794 31795 31227 31800 31813
refl 31790
law 31815
subst 31793 31789 31227 31814 31816
* 14434 1573
spec 31762 1573 31763
* 926 1573
* 971 1397
* 1 1397
= 31821 31822
refl 31820
law 31824
subst 31823 926 14434 31769 31825
= 1 31821
spec 31776 1573 31777
subst 31827 31820 31687 31828 31825
subst 31788 31820 31818 31826 31829
subst 31788 31818 31790 31819 31830
subst 31788 31790 31228 31817 31831
refl 31689
law 31833
subst 31787 31687 31228 31832 31834
subst 31693 31694 31622 31785 31835
* 599 31295
+ 31690 973
= 31837 31838
* 606 8
+ 1018 1020
= 31840 31841
all 31842
spec 74 282 6009
spec 31843 13282 31844
spec 31839 31234 31845
subst 31686 31689 31622 31836 31846
refl 31683
law 31848
subst 31685 31677 31622 31847 31849
+ 1 31680
= 31681 31851
= 31679 1
* 51 13282
* 51 31234
+ 31854 31855
* 51 31267
* 51 31274
+ 31857 31858
= 31859 1
+ 13282 31855
+ 31267 31858
= 31862 31295
spec 56 31234 6009
refl 31861
law 31865
subst 31863 31855 31234 31864 31866
+ 1 31858
= 31859 31868
spec 56 13282 6009
refl 31856
law 31871
subst 31869 31854 13282 31870 31872
subst 31860 31861 31617 31867 31873
* 51 31295
+ 31857 55
= 31875 31876
* 51 8
+ 248 55
= 31878 31879
all 31880
spec 74 51 6009
spec 31881 13282 31882
spec 31877 31234 31883
subst 31853 31856 31617 31874 31884
refl 31678
law 31886
subst 31852 31676 31617 31885 31887
subst 31682 31683 31623 31850 31888
spec 30786 31617 30787
subst 31621 31678 31623 31889 31890
subst 31621 31623 31253 31675 31891
* 30443 30604
* 16112 30611
= 31894 30784
= 30611 1
* 1 1139
+ 64 31897
* 31898 127
* 5 29618
+ 13309 31900
* 31901 142
= 31902 1
* 31897 127
+ 13308 31904
* 13309 142
* 31900 142
+ 31906 31907
= 31908 1
+ 13282 31904
+ 31267 31907
= 31911 31295
= 31907 1
* 1139 127
* 1 31914
* 29618 142
* 5 31916
= 31917 59
= 31916 1
* 5 13182
* 17 16102
= 31921 70
refl 31920
law 31923
subst 31922 13182 8346 16172 31924
spec 29621 127 29622
subst 31919 31920 31233 31925 31926
refl 31915
law 31928
subst 31918 31914 31233 31927 31929
* 31900 1
* 5 29619
= 31931 31932
spec 85 1139 13298
spec 31933 127 31934
subst 31913 31915 31234 31930 31935
refl 31910
law 31937
subst 31912 31904 31234 31936 31938
+ 1 31907
= 31908 31940
refl 31905
law 31942
subst 31941 13308 13282 13314 31943
subst 31909 31910 31617 31939 31944
* 31901 1
+ 13310 31931
= 31946 31947
+ 1399 5
* 31949 1
+ 29034 59
= 31950 31951
all 31952
spec 80 64 6009
spec 31953 31897 31954
spec 31948 127 31955
subst 31903 31905 31617 31945 31956
= 30611 7651
= 30610 1
+ 5 1139
* 31960 1
+ 17 29618
* 31962 5
= 31963 1
+ 59 31760
* 29618 5
+ 69 31966
= 31967 1
+ 64 31760
+ 13309 31966
+ 13309 1
= 31970 31971
= 31966 1
* 5 28990
* 17 845
= 31975 1
* 64 599
spec 13312 599 13313
* 69 606
= 31979 16169
refl 4907
law 31981
subst 31980 59 64 13318 31982
= 1 31979
spec 84 599 23401
subst 31984 4907 31974 31985 31982
subst 31976 4907 31977 31983 31986
subst 31976 31977 31897 31978 31987
* 17 1018
= 31989 70
spec 16170 1 16171
refl 31761
law 31992
subst 31990 973 28990 31991 31993
spec 29621 1 29622
subst 31973 31761 31974 31994 31995
subst 31973 31974 31897 31988 31996
refl 31969
law 31998
subst 31972 31760 31897 31997 31999
+ 1 31966
= 31967 32001
refl 31965
law 32003
subst 32002 59 64 13318 32004
subst 31968 31969 31898 32000 32005
* 31962 1
+ 70 29619
= 32007 32008
spec 23606 1139 23607
spec 32009 1 32010
subst 31964 31965 31898 32006 32011
= 30610 64
= 29864 1
* 16112 5
* 16114 17
= 32016 1
+ 248 971
+ 11158 29625
= 32019 1
+ 5 971
+ 17 29625
= 32022 25
refl 32021
law 32024
subst 32023 971 1139 29628 32025
+ 1 29625
= 32019 32027
spec 56 5 6009
refl 32018
law 32030
subst 32028 248 5 32029 32031
subst 32020 32021 31960 32026 32032
spec 30820 5 30821
subst 32017 32018 31960 32033 32034
= 29864 6536
refl 2420
law 32037
subst 32036 876 16112 16162 32038
subst 32014 32015 31960 32035 32039
refl 30603
law 32041
subst 32013 2420 31960 32040 32042
subst 31959 31961 31898 32012 32043
subst 31958 30603 31898 32044 31222
subst 31896 31899 31617 31957 32045
refl 31893
law 32047
subst 31895 30604 31617 32046 32048
* 1 30611
= 30612 32050
refl 30605
law 32052
subst 32051 650 30443 30489 32053
subst 31616 31893 31618 32049 32054
subst 31616 31618 31253 31892 32055
refl 31613
law 32057
subst 31615 30605 31253 32056 32058
+ 1 30612
= 30613 32060
= 30609 1
+ 31235 31237
* 16112 32063
+ 28980 31256
* 16114 32065
= 32066 1
+ 32063 31243
+ 32065 1
+ 28980 31387
= 32069 32070
spec 31607 31237 31608
spec 32071 31243 32072
* 51 32063
* 599 32063
+ 32074 32075
* 51 32065
* 606 32065
+ 32077 32078
= 32079 1
+ 32063 32075
+ 32065 32078
= 32082 32069
= 32078 1
+ 31242 31240
spec 31529 31240 31530
* 599 31235
* 599 31237
+ 32087 32088
* 606 28980
* 606 31256
+ 32090 32091
= 32092 1
+ 31242 32088
+ 31263 32091
= 32095 31527
= 32091 1
* 599 31236
* 1 32098
* 606 31255
* 5 32100
= 32101 59
= 32100 1
* 599 23292
* 5 32104
* 606 31229
* 17 32106
= 32107 70
= 32106 1
* 142 23286
* 282 1453
= 32111 926
spec 16170 282 16171
refl 32110
law 32114
subst 32112 23286 31229 32113 32115
* 8276 282
* 31261 1
* 282 1020
= 32118 32119
all 31776
spec 86 142 6009
spec 32121 599 32122
spec 32120 282 32123
* 31722 282
* 606 282
* 32126 599
= 32127 28990
spec 16170 142 16171
refl 32125
law 32130
subst 32128 31722 8276 32129 32131
= 1 32127
* 32126 1
* 606 926
= 32134 32135
spec 29639 142 29640
spec 32136 282 32137
subst 32133 32125 32104 32138 32131
subst 32109 32125 32117 32132 32139
subst 32109 32117 32110 32124 32140
subst 32109 32110 31238 32116 32141
refl 32105
law 32143
subst 32108 32104 31238 32142 32144
* 1139 23292
spec 29621 23292 29622
* 971 23292
* 29625 31229
* 1 31229
= 32149 32150
refl 32148
law 32152
subst 32151 971 1139 29628 32153
= 1 32149
spec 29635 23292 29641
subst 32155 32148 32098 32156 32153
subst 32103 32148 32146 32154 32157
subst 32103 32146 32105 32147 32158
subst 32103 32105 31239 32145 32159
refl 32099
law 32161
subst 32102 32098 31239 32160 32162
* 28990 31236
* 845 1
* 5 1020
= 32165 32166
spec 85 599 13298
spec 32167 31236 32168
* 973 31236
* 1018 31255
* 1 31255
= 32171 32172
refl 32170
law 32174
subst 32173 973 28990 31991 32175
= 1 32171
spec 29639 1 29640
spec 29017 31236 32178
subst 32177 32170 32088 32179 32175
subst 32097 32170 32164 32176 32180
subst 32097 32164 32099 32169 32181
subst 32097 32099 31240 32163 32182
refl 32094
law 32184
subst 32096 32088 31240 32183 32185
+ 1 32091
= 32092 32187
= 32090 1
* 599 7664
* 1 32190
* 606 2285
* 5 32192
= 32193 59
= 32192 1
* 5 31722
* 17 32126
= 32197 70
refl 32196
law 32199
subst 32198 31722 8276 32129 32200
* 1139 142
spec 29621 142 29622
* 971 142
* 29625 282
= 32205 14434
refl 32204
law 32207
subst 32206 971 1139 29628 32208
= 1 32205
spec 29635 142 29641
subst 32210 32204 32190 32211 32208
subst 32195 32204 32202 32209 32212
subst 32195 32202 32196 32203 32213
subst 32195 32196 31241 32201 32214
refl 32191
law 32216
subst 32194 32190 31241 32215 32217
* 28990 7664
spec 32167 7664 32168
* 973 7664
* 1018 2285
* 1 2285
= 32222 32223
refl 32221
law 32225
subst 32224 973 28990 31991 32226
= 1 32222
spec 29017 7664 32178
subst 32228 32221 32087 32229 32226
subst 32189 32221 32219 32227 32230
subst 32189 32219 32191 32220 32231
subst 32189 32191 31242 32218 32232
refl 32089
law 32234
subst 32188 32087 31242 32233 32235
subst 32093 32094 32085 32186 32236
* 606 31313
+ 32090 1020
= 32238 32239
* 777 8
+ 6028 6030
= 32241 32242
all 32243
spec 74 599 6009
spec 32244 31235 32245
spec 32240 31237 32246
subst 32084 32089 32085 32237 32247
subst 32084 32085 31243 32086 32248
refl 32081
law 32250
subst 32083 32075 31243 32249 32251
+ 1 32078
= 32079 32253
= 32077 1
* 51 31235
* 51 31237
+ 32256 32257
* 51 28980
* 51 31256
+ 32259 32260
= 32261 1
+ 31235 32257
+ 28980 32260
= 32264 31313
spec 56 31237 6009
refl 32263
law 32267
subst 32265 32257 31237 32266 32268
+ 1 32260
= 32261 32270
spec 56 31235 6009
refl 32258
law 32273
subst 32271 32256 31235 32272 32274
subst 32262 32263 32063 32269 32275
* 51 31313
+ 32259 55
= 32277 32278
spec 31881 31235 31882
spec 32279 31237 32280
subst 32255 32258 32063 32276 32281
refl 32076
law 32283
subst 32254 32074 32063 32282 32284
subst 32080 32081 32068 32252 32285
spec 30820 32063 30821
subst 32067 32076 32068 32286 32287
subst 32067 32068 31245 32073 32288
* 16112 30601
* 16114 30608
= 32291 30818
= 30608 1
* 1 283
+ 64 32294
* 32295 142
+ 13309 29597
* 32297 282
= 32298 1
* 64 142
* 32294 142
+ 32300 32301
* 29597 282
+ 29033 32303
= 32304 1
+ 31235 32301
+ 28980 32303
= 32307 31313
= 32303 1
* 283 142
* 1 32310
* 28998 282
* 5 32312
= 32313 59
= 32312 1
* 5 1461
* 17 23286
= 32317 70
spec 28991 142 28992
refl 32316
law 32320
subst 32318 1461 23292 32319 32321
spec 29001 142 29002
subst 32315 32316 31236 32322 32323
refl 32311
law 32325
subst 32314 32310 31236 32324 32326
* 29597 1
* 5 28999
= 32328 32329
spec 85 283 13298
spec 32330 142 32331
subst 32309 32311 31237 32327 32332
refl 32306
law 32334
subst 32308 32301 31237 32333 32335
+ 1 32303
= 32304 32337
spec 13312 142 13313
refl 32302
law 32340
subst 32338 32300 31235 32339 32341
subst 32305 32306 32063 32336 32342
* 32297 1
+ 13310 32328
= 32344 32345
spec 31953 32294 31954
spec 32346 142 32347
subst 32299 32302 32063 32343 32348
= 30608 14434
= 30607 1
+ 1 14434
* 5 32352
* 17 31960
= 32354 1
* 5 14434
+ 59 32356
* 17 1139
+ 69 32358
= 32359 1
+ 64 32356
+ 13309 32358
= 32362 31971
= 32358 1
* 64 282
spec 13312 282 13313
= 28973 28990
refl 2782
law 32368
subst 32367 59 64 13318 32369
= 1 28973
spec 84 282 23401
subst 32371 2782 32356 32372 32369
subst 32364 2782 32365 32370 32373
subst 32364 32365 32294 32366 32374
refl 32361
law 32376
subst 32363 32356 32294 32375 32377
+ 1 32358
= 32359 32379
refl 32357
law 32381
subst 32380 59 64 13318 32382
subst 32360 32361 32295 32378 32383
* 127 8
+ 163 341
= 32385 32386
all 32387
spec 74 5 6009
spec 32388 1 32389
spec 72 14434 32390
subst 32355 32357 32295 32384 32391
= 30607 70
= 2420 1
* 30443 1
= 32015 1
+ 55 926
= 32018 1
+ 1 926
= 32021 8
refl 32399
law 32401
subst 32400 926 14434 31769 32402
+ 1 971
= 32018 32404
refl 32397
law 32406
subst 32405 55 1 8034 32407
subst 32398 32399 32352 32403 32408
spec 30786 1 30787
subst 32396 32397 32352 32409 32410
= 2420 64
refl 29861
law 32413
subst 32412 650 30443 30489 32414
subst 32394 32395 32352 32411 32415
refl 30600
law 32417
subst 32393 29861 32352 32416 32418
subst 32351 32353 32295 32392 32419
subst 32350 30600 32295 32420 30981
subst 32293 32296 32063 32349 32421
refl 32290
law 32423
subst 32292 30601 32063 32422 32424
* 1 30608
= 30609 32426
refl 30602
law 32428
subst 32427 876 16112 16162 32429
subst 32062 32290 32064 32425 32430
subst 32062 32064 31245 32289 32431
refl 30606
law 32433
subst 32061 30602 31245 32432 32434
subst 30614 31613 31254 32059 32435
subst 30614 31254 31249 31612 32436
subst 31250 30606 31249 32437 32434
* 5 31229
* 1 32439
+ 32440 31897
+ 32294 32441
+ 64 32442
* 32443 21157
* 17 31257
* 5 32445
+ 32446 31900
+ 29597 32447
+ 13309 32448
+ 142 282
* 32449 32450
= 32451 1
+ 13282 31235
+ 32453 31282
+ 31267 28980
+ 32455 31287
= 32456 1
+ 32455 1
= 32458 31347
spec 31671 31235 31672
spec 32459 31282 32460
subst 32457 31292 31249 31345 32461
* 64 21157
* 32442 21157
+ 32463 32464
* 13309 32450
* 32448 32450
+ 32466 32467
= 32468 1
+ 32453 32464
+ 32455 32467
= 32471 32458
= 32467 1
+ 31228 31237
+ 32474 31359
+ 31269 31256
+ 32476 31364
= 32477 1
+ 32476 1
= 32479 31413
* 127 31261
* 17 32481
+ 32482 5
+ 32483 1
+ 32482 8
= 32484 32485
all 32486
spec 23 31228 6009
spec 32487 31237 32488
spec 32480 31359 32489
subst 32478 31376 31282 31411 32490
* 32294 21157
* 32441 21157
+ 32492 32493
* 29597 32450
* 32447 32450
+ 32495 32496
= 32497 1
+ 32474 32493
+ 32476 32496
= 32500 32479
= 32496 1
+ 31232 31240
+ 32503 31433
+ 31272 31260
+ 32505 31438
= 32506 1
+ 32505 1
= 32508 31481
* 282 31465
* 127 32510
* 17 32511
+ 32512 5
+ 32513 1
+ 32512 8
= 32514 32515
all 32516
spec 23 31232 6009
spec 32517 31240 32518
spec 32509 31433 32519
subst 32507 31457 31359 31479 32520
* 32440 21157
* 31897 21157
+ 32522 32523
* 32446 32450
* 31900 32450
+ 32525 32526
= 32527 1
+ 32503 32523
+ 32505 32526
= 32530 32508
= 32526 1
* 31897 142
+ 31904 32533
* 31900 282
+ 31907 32535
= 32536 1
+ 31234 32533
+ 31274 32535
= 32539 31311
= 32535 1
* 1 32202
* 29618 282
* 5 32543
= 32544 59
= 32543 1
subst 32546 32196 31241 32201 32203
refl 32542
law 32548
subst 32545 32202 31241 32547 32549
spec 31933 142 31934
subst 32541 32542 31242 32550 32551
refl 32538
law 32553
subst 32540 32533 31242 32552 32554
+ 1 32535
= 32536 32556
refl 32534
law 32558
subst 32557 31904 31234 31936 32559
subst 32537 32538 31433 32555 32560
* 31900 143
+ 31907 31931
= 32562 32563
* 127 777
* 17 32565
* 32566 8
* 32566 5
* 32566 1
+ 32568 32569
= 32567 32570
all 32571
spec 74 31897 6009
spec 32572 127 32573
spec 32564 142 32574
subst 32532 32534 31433 32561 32575
refl 32529
law 32577
subst 32531 32523 31433 32576 32578
+ 1 32526
= 32527 32580
= 32525 1
* 32440 127
* 32440 142
+ 32583 32584
* 32446 142
* 32446 282
+ 32586 32587
= 32588 1
+ 31232 32584
+ 31272 32587
= 32591 31309
= 32587 1
* 32439 142
* 1 32594
* 32445 282
* 5 32596
= 32597 59
= 32596 1
* 31229 142
* 5 32600
* 31257 282
* 17 32602
= 32603 70
= 32602 1
* 282 8276
* 599 31261
= 32607 1
* 23292 599
* 31229 1
* 282 973
= 32610 32611
spec 32121 282 32122
spec 32612 599 32613
* 1461 599
* 23286 606
= 32616 16169
refl 32615
law 32618
subst 32617 1461 23292 32319 32619
= 1 32616
* 23286 1
* 599 926
= 32622 32623
spec 29018 142 29019
spec 32624 599 32625
subst 32621 32615 32606 32626 32619
subst 32608 32615 32609 32620 32627
subst 32608 32609 31238 32614 32628
* 282 31722
* 599 32126
= 32631 973
refl 32630
law 32633
subst 32632 31722 8276 32129 32634
* 31257 1
* 599 1020
= 32636 32637
spec 29018 599 29019
spec 32638 142 32639
subst 32605 32630 32606 32635 32640
subst 32605 32606 31238 32629 32641
refl 32601
law 32643
subst 32604 32600 31238 32642 32644
* 32445 1
* 17 32636
= 32646 32647
spec 23399 31229 23400
spec 32648 142 32649
subst 32599 32601 31239 32645 32650
refl 32595
law 32652
subst 32598 32594 31239 32651 32653
* 32446 1
* 5 32646
= 32655 32656
spec 85 32439 13298
spec 32657 142 32658
subst 32593 32595 31240 32654 32659
refl 32590
law 32661
subst 32592 32584 31240 32660 32662
+ 1 32587
= 32588 32664
= 32586 1
* 32439 127
* 1 32667
* 32445 142
* 5 32669
= 32670 59
= 32669 1
* 31229 127
* 5 32673
* 31257 142
* 17 32675
= 32676 70
= 32675 1
* 282 13182
* 599 16102
= 32680 973
refl 32679
law 32682
subst 32681 13182 8346 16172 32683
spec 32638 127 32639
subst 32678 32679 31704 32684 32685
subst 32678 31704 31230 31737 32686
refl 32674
law 32688
subst 32677 32673 31230 32687 32689
spec 32648 127 32649
subst 32672 32674 31231 32690 32691
refl 32668
law 32693
subst 32671 32667 31231 32692 32694
spec 32657 127 32658
subst 32666 32668 31232 32695 32696
refl 32585
law 32698
subst 32665 32583 31232 32697 32699
subst 32589 32590 32503 32663 32700
* 32446 143
+ 32586 32655
= 32702 32703
* 127 31465
* 17 32705
* 32706 8
* 32706 5
* 32706 1
+ 32708 32709
= 32707 32710
all 32711
spec 74 32440 6009
spec 32712 127 32713
spec 32704 142 32714
subst 32582 32585 32503 32701 32715
refl 32524
law 32717
subst 32581 32522 32503 32716 32718
subst 32528 32529 32504 32579 32719
* 32447 1
+ 32655 31931
= 32721 32722
+ 32706 5
* 32724 1
+ 32709 59
= 32725 32726
all 32727
spec 80 32440 6009
spec 32728 31897 32729
spec 32723 21157 32730
subst 32502 32524 32504 32720 32731
subst 32502 32504 31359 32521 32732
refl 32499
law 32734
subst 32501 32493 31359 32733 32735
+ 1 32496
= 32497 32737
= 32495 1
* 32294 127
+ 32740 32301
* 29597 142
+ 32742 32303
= 32743 1
+ 31228 32301
+ 31269 32303
= 32746 31302
refl 32745
law 32748
subst 32747 32301 31237 32333 32749
= 32743 32337
= 32742 1
* 1 31801
* 28998 142
* 5 32754
= 32755 59
= 32754 1
subst 32757 31795 31227 31800 31802
refl 32753
law 32759
subst 32756 31801 31227 32758 32760
spec 32330 127 32331
subst 32752 32753 31228 32761 32762
refl 32741
law 32764
subst 32751 32740 31228 32763 32765
subst 32744 32745 32474 32750 32766
* 29597 143
+ 32742 32328
= 32768 32769
* 17 8377
* 32771 8
* 32771 5
* 32771 1
+ 32773 32774
= 32772 32775
all 32776
spec 74 32294 6009
spec 32777 127 32778
spec 32770 142 32779
subst 32739 32741 32474 32767 32780
refl 32494
law 32782
subst 32738 32492 32474 32781 32783
subst 32498 32499 32475 32736 32784
* 32448 1
+ 32328 32721
= 32786 32787
+ 32771 5
* 32789 1
+ 32774 59
= 32790 32791
all 32792
spec 80 32294 6009
spec 32793 32441 32794
spec 32788 21157 32795
subst 32473 32494 32475 32785 32796
subst 32473 32475 31282 32491 32797
refl 32470
law 32799
subst 32472 32464 31282 32798 32800
+ 1 32467
= 32468 32802
= 32466 1
+ 13308 32300
+ 31906 29033
= 32806 1
+ 13282 32300
+ 31267 29033
= 32809 31295
refl 32808
law 32811
subst 32810 32300 31235 32339 32812
+ 1 29033
= 32806 32814
refl 32805
law 32816
subst 32815 13308 13282 13314 32817
subst 32807 32808 32453 32813 32818
* 13309 143
+ 31906 13310
= 32820 32821
* 1399 8
* 1399 5
+ 32824 29034
= 32823 32825
all 32826
spec 74 64 6009
spec 32827 127 32828
spec 32822 142 32829
subst 32804 32805 32453 32819 32830
refl 32465
law 32832
subst 32803 32463 32453 32831 32833
subst 32469 32470 32454 32801 32834
* 32449 1
+ 13310 32786
= 32836 32837
spec 31953 32442 31954
spec 32838 21157 32839
subst 32452 32465 32454 32835 32840
subst 32452 32454 31249 32462 32841
* 32443 2922
* 32449 1346
= 32844 32836
spec 14497 127 14498
refl 32843
law 32847
subst 32845 2922 21157 32846 32848
* 1 1346
= 30598 32850
= 30597 1
* 31960 32352
* 31962 31960
= 32854 1
+ 32295 32441
+ 32297 1
+ 29597 1
+ 13309 32858
= 32857 32859
+ 31949 1
+ 1399 8
= 32861 32862
all 32863
spec 23 64 6009
spec 32864 32294 32865
spec 32860 32441 32866
* 1139 32352
+ 32353 32868
* 29618 31960
+ 32354 32870
= 32871 1
+ 32295 32868
+ 32297 32870
= 32874 32857
= 32870 1
+ 31897 32440
+ 31900 1
+ 1 31900
= 32878 32879
spec 15 31897 6009
spec 32880 32440 32881
* 1139 14434
+ 31760 32883
* 29618 1139
+ 31966 32885
= 32886 1
+ 31897 32883
+ 31900 32885
= 32889 32878
= 32885 1
* 5 32150
* 5 31257
* 17 32893
= 32894 1
* 64 31229
spec 13312 31229 13313
* 59 31229
* 69 31257
* 1 31257
= 32899 32900
refl 32898
law 32902
subst 32901 59 64 13318 32903
= 1 32899
spec 84 31229 23401
subst 32905 32898 32892 32906 32903
subst 32895 32898 32896 32904 32907
subst 32895 32896 32440 32897 32908
* 599 14434
* 5 32910
* 606 1139
* 17 32912
= 32913 70
= 32912 1
* 1 23286
* 5 1453
= 32917 59
refl 32916
law 32919
subst 32918 23286 31229 32113 32920
* 28990 282
spec 32167 282 32168
* 973 282
* 1018 599
= 32925 28990
refl 32924
law 32927
subst 32926 973 28990 31991 32928
= 1 32925
spec 29017 282 32178
subst 32930 32924 32910 32931 32928
subst 32915 32924 32922 32929 32932
subst 32915 32922 32916 32923 32933
subst 32915 32916 32150 32921 32934
refl 32911
law 32936
subst 32914 32910 32150 32935 32937
spec 29621 14434 29622
subst 32891 32911 32892 32938 32939
subst 32891 32892 32440 32909 32940
refl 32888
law 32942
subst 32890 32883 32440 32941 32943
+ 1 32885
= 32886 32945
refl 32884
law 32947
subst 32946 31760 31897 31997 32948
subst 32887 32888 32877 32944 32949
* 29618 8
+ 31966 29619
= 32951 32952
* 32565 8
* 32565 5
* 32565 1
+ 32955 32956
= 32954 32957
all 32958
spec 74 1139 6009
spec 32959 1 32960
spec 32953 14434 32961
subst 32876 32884 32877 32950 32962
subst 32876 32877 32441 32882 32963
refl 32873
law 32965
subst 32875 32868 32441 32964 32966
+ 1 32870
= 32871 32968
refl 32869
law 32970
subst 32969 32353 32295 32392 32971
subst 32872 32873 32856 32967 32972
spec 32009 32352 32010
subst 32855 32869 32856 32973 32974
subst 32855 32856 32443 32867 32975
* 31960 29861
* 31962 2420
= 32978 32007
refl 32977
law 32980
subst 32979 29861 32352 32416 32981
* 1 2420
= 30597 32983
refl 29862
law 32985
subst 32984 2420 31960 32040 32986
subst 32852 32977 32853 32982 32987
subst 32852 32853 32443 32976 32988
refl 29863
law 32990
subst 32851 29862 32443 32989 32991
subst 30599 32843 32444 32849 32992
subst 30599 32444 31249 32842 32993
subst 30599 31249 30606 32438 32994
subst 30599 30606 29864 31226 32995
mp 29865 30596 32996
mp 29860 6009 32997
intro 32998
gen 32999
mp 13016 13017 33000
intro 33001
dne 33002
mp 29829 6009 33003
intro 33004
gen 33005
mp 13016 13017 33006
intro 33007
dne 33008
mp 29797 6009 33009
intro 33010
gen 33011
mp 13016 13017 33012
intro 33013
dne 33014
intro 33015
intro 33016
intro 33017
gen 33018
gen 33019
gen 33020
gen 33021
gen 33022
mp 3681 29772 33023
intro 33024
mp 3256 6009 6009
intro 33026
intro 33027
mp 3258 6009 33028
intro 33029
dne 33030
spec 3154 127 6009
mp 3084 33032 6009
intro 33033
mp 3156 33031 33034
= 28977 127
= 28978 142
* 2154 606
= 33038 282
* 1461 777
= 33040 599
* 23286 810
= 33042 1
= 2651 3168
imp 33044 89
all 33045
imp 33046 89
+ 3173 810
= 17 33048
imp 33049 89
all 33050
imp 33051 89
imp 33052 89
imp 33047 33053
imp 33054 89
imp 33055 89
imp 3165 33056
imp 33057 89
imp 33058 89
imp 262 33059
imp 33060 89
imp 33061 89
all 33062
imp 33063 89
imp 33064 89
all 33065
imp 33066 89
= 4669 4547
imp 33068 89
all 33069
imp 33070 89
+ 4552 2366
= 17 33072
imp 33073 89
all 33074
imp 33075 89
imp 33076 89
imp 33071 33077
imp 33078 89
imp 33079 89
imp 4544 33080
imp 33081 89
imp 33082 89
imp 262 33083
imp 33084 89
imp 33085 89
all 33086
imp 33087 89
imp 33088 89
all 33089
imp 33090 89
imp 4544 11032
imp 33092 89
imp 33093 89
imp 262 33094
imp 33095 89
imp 33096 89
all 33097
imp 33098 89
imp 33099 89
all 33100
imp 33101 89
imp 33102 7658
imp 33091 33103
imp 2688 18634
imp 33105 89
imp 33106 89
imp 262 33107
imp 33108 89
imp 33109 89
all 33110
imp 33111 89
imp 33112 89
all 33113
imp 33114 89
imp 33115 119
imp 9289 33116
all 33117
spec 3418 2366 6009
spec 33118 599 33119
spec 33104 17 33120
mp 33067 33121 6009
mp 3193 33122 6009
subst 6641 599 17 33123 21139
* 14434 810
= 33125 127
= 4527 3204
imp 33127 89
all 33128
imp 33129 89
+ 3209 777
= 17 33131
imp 33132 89
all 33133
imp 33134 89
imp 33135 89
imp 33130 33136
imp 33137 89
imp 33138 89
imp 3201 33139
imp 33140 89
imp 33141 89
imp 262 33142
imp 33143 89
imp 33144 89
all 33145
imp 33146 89
imp 33147 89
all 33148
imp 33149 89
imp 3165 10931
imp 33151 89
imp 33152 89
imp 262 33153
imp 33154 89
imp 33155 89
all 33156
imp 33157 89
imp 33158 89
all 33159
imp 33160 89
imp 33161 18396
imp 33067 33162
imp 33102 119
imp 13397 33164
all 33165
spec 3418 810 6009
spec 33166 282 33167
spec 33163 5 33168
mp 33150 33169 6009
mp 3229 33170 6009
refl 282
law 33172
subst 6469 282 5 33171 33173
* 70 810
= 33175 127
imp 18422 89
imp 3475 33177
imp 33178 89
imp 33179 89
imp 262 33180
imp 33181 89
imp 33182 89
all 33183
imp 33184 89
imp 33185 89
all 33186
imp 33187 89
= 4527 2729
imp 33189 89
all 33190
imp 33191 89
+ 2734 777
= 17 33193
imp 33194 89
all 33195
imp 33196 89
imp 33197 89
imp 33192 33198
imp 33199 89
imp 33200 89
imp 2725 33201
imp 33202 89
imp 33203 89
imp 262 33204
imp 33205 89
imp 33206 89
all 33207
imp 33208 89
imp 33209 89
all 33210
imp 33211 89
imp 13250 10155
imp 33212 33213
imp 3201 9591
imp 33215 89
imp 33216 89
imp 262 33217
imp 33218 89
imp 33219 89
all 33220
imp 33221 89
imp 33222 89
all 33223
imp 33224 89
imp 33225 119
imp 3229 33226
all 33227
spec 3418 606 6009
spec 33228 142 33229
spec 33214 1 33230
mp 33188 33231 6009
= 3157 14147
+ 1 777
= 10358 33234
= 142 777
imp 33235 33236
= 14496 13
= 282 5
imp 33238 33239
all 33240
spec 46 127 6009
spec 33241 606 33242
spec 33237 810 33243
= 13927 1
= 1 14264
refl 14147
law 33247
subst 33246 14147 2366 6009 33248
subst 33245 2366 14147 33249 6009
mp 33233 33244 33250
subst 14140 127 606 33251 6009
mp 13106 33232 33252
subst 2459 142 1 33253 10344
subst 33176 1 142 33254 6009
subst 33126 5 282 33174 33255
subst 33043 17 599 33124 33256
intro 33257
mp 3231 6009 6009
intro 33259
intro 33260
mp 3233 6009 33261
intro 33262
dne 33263
mp 3231 33258 33264
intro 33265
mp 2781 6009 6009
intro 33267
intro 33268
mp 3233 6009 33269
intro 33270
dne 33271
mp 2781 33266 33272
intro 33273
mp 3234 6009 6009
intro 33275
intro 33276
mp 3236 6009 33277
intro 33278
dne 33279
mp 3234 33274 33280
intro 33281
mp 3229 6009 6009
intro 33283
intro 33284
mp 3236 6009 33285
intro 33286
dne 33287
mp 3229 33282 33288
intro 33289
mp 3237 6009 6009
intro 33291
intro 33292
mp 3239 6009 33293
intro 33294
dne 33295
mp 3237 33290 33296
intro 33297
mp 3193 6009 6009
intro 33299
intro 33300
mp 3239 6009 33301
intro 33302
dne 33303
mp 3193 33298 33304
intro 33305
mp 3240 6009 6009
intro 33307
intro 33308
mp 3242 6009 33309
intro 33310
dne 33311
mp 3240 33306 33312
intro 33313
mp 3158 6009 6009
intro 33315
intro 33316
mp 3242 6009 33317
intro 33318
dne 33319
mp 3158 33314 33320
intro 33321
mp 3243 33322 6009
mp 33041 6009 33323
intro 33324
gen 33325
mp 3245 6009 33326
intro 33327
dne 33328
mp 33039 6009 33329
intro 33330
gen 33331
mp 3248 6009 33332
intro 33333
dne 33334
mp 33037 6009 33335
intro 33336
gen 33337
mp 3251 6009 33338
intro 33339
dne 33340
mp 33036 6009 33341
intro 33342
gen 33343
mp 3254 33035 33344
intro 33345
dne 33346
intro 33347
intro 33348
intro 33349
intro 33350
intro 33351
gen 33352
gen 33353
gen 33354
gen 33355
gen 33356
gen 33357
gen 33358
mp 3431 33025 33359
intro 33360
imp 14740 15511
imp 33362 89
imp 33363 89
imp 262 33364
imp 33365 89
imp 33366 89
all 33367
imp 33368 89
imp 33369 89
all 33370
imp 33371 89
imp 14751 119
imp 33372 33373
all 33374
all 33375
imp 3418 33376
all 33377
imp 3365 119
imp 3323 33379
all 33380
all 33381
ind 3418
spec 3366 5 6009
mp 3323 33384 6009
subst 2170 51 1 29728 33385
intro 33386
intro 33387
gen 33388
gen 33389
mp 33382 33383 33390
= 17 391
imp 33392 89
imp 2781 33393
imp 33394 89
imp 33395 89
all 33396
imp 2470 2685
all 33398
all 33399
imp 17800 89
imp 33400 33401
imp 33402 89
imp 33403 89
imp 262 33404
imp 33405 89
imp 33406 89
all 33407
imp 33408 89
imp 33409 89
all 33410
imp 33411 89
= 5 658
imp 33413 89
imp 13767 33414
imp 33415 89
imp 33416 89
all 33417
imp 33418 89
imp 33412 33419
spec 3402 17 6009
spec 33420 5 33421
mp 33372 33422 6009
= 17 658
imp 33424 89
imp 13767 33425
imp 33426 89
imp 33427 89
all 33428
imp 5272 89
imp 33400 33430
imp 33431 89
imp 33432 89
imp 262 33433
imp 33434 89
imp 33435 89
all 33436
imp 33437 89
imp 33438 89
all 33439
imp 33440 89
imp 5960 2685
all 33442
all 33443
imp 33444 5980
imp 33445 89
imp 33446 89
imp 262 33447
imp 33448 89
imp 33449 89
all 33450
imp 33451 89
imp 33452 89
all 33453
imp 33454 89
= 5 29861
imp 33456 89
imp 13014 33457
imp 33458 89
imp 33459 89
all 33460
imp 33461 89
imp 33455 33462
spec 3402 127 6009
spec 33463 5 33464
mp 33441 33465 6009
= 14820 1
mp 33424 6009 6009
intro 33468
intro 33469
mp 33426 6009 33470
intro 33471
dne 33472
subst 1626 17 658 33473 7143
= 14820 29861
imp 13014 2170
imp 2957 33476
imp 13444 119
imp 3773 33478
all 33479
spec 33480 5 6009
spec 33477 1 33481
= 127 655
imp 33483 89
imp 2984 33484
mp 2984 6009 6009
intro 33486
intro 33487
mp 33485 6009 33488
intro 33489
dne 33490
mp 2984 33482 33491
mp 13767 6009 6009
intro 33493
intro 33494
mp 33426 6009 33495
intro 33496
dne 33497
mp 13767 33492 33498
refl 655
law 33500
subst 33475 5 1 33499 33501
subst 33467 658 17 33474 33502
mp 33483 6009 6009
intro 33504
intro 33505
mp 33485 6009 33506
intro 33507
dne 33508
subst 11155 655 17 33503 33509
mp 11154 6009 33510
intro 33511
gen 33512
mp 33429 33466 33513
intro 33514
dne 33515
mp 37 6009 33516
intro 33517
gen 33518
mp 33397 33423 33519
intro 33520
dne 33521
intro 33522
intro 33523
gen 33524
gen 33525
intro 33526
gen 33527
mp 33378 33391 33528
mp 3419 33361 33529
intro 33530
imp 33397 89
= 127 658
imp 33533 89
imp 13767 33534
imp 33535 89
imp 33536 89
all 33537
imp 33538 89
s 14820
= 7 33540
imp 33541 89
all 33542
imp 33543 89
* 1 33540
+ 33545 5
= 127 33546
imp 33547 89
all 33548
imp 33549 89
imp 33550 89
imp 33544 33551
imp 33552 89
imp 33553 89
all 33554
= 282 274
imp 33556 89
all 33557
imp 33558 89
imp 33559 89
imp 272 33560
imp 33561 89
imp 33562 89
all 33563
imp 33564 89
all 33565
spec 423 5 6009
spec 33566 1 33567
spec 421 127 33568
= 142 29861
imp 33570 89
imp 13014 33571
imp 33572 89
imp 33573 89
all 33574
imp 33575 89
spec 33574 1 6009
= 142 255
imp 33578 89
all 33579
imp 33580 89
imp 33581 89
imp 253 33582
imp 33583 89
= 599 274
imp 33585 89
all 33586
imp 33587 89
imp 33588 89
imp 272 33589
imp 33590 89
= 599 2677
imp 33592 89
all 33593
imp 33594 89
imp 33595 89
imp 2676 33596
imp 33597 89
imp 33591 33598
imp 2416 33599
all 33600
all 33601
= 184 2421
imp 33603 89
all 33604
imp 33605 89
+ 2426 17
= 142 33607
imp 33608 89
all 33609
imp 33610 89
imp 33611 89
imp 33606 33612
imp 33613 89
imp 33614 89
imp 33602 33615
imp 33616 89
imp 33617 89
imp 33584 33618
imp 33619 89
imp 33620 89
all 33621
imp 33622 89
spec 13765 17 6009
= 247 25291
imp 33625 89
all 33626
imp 33627 89
+ 25296 51
= 127 33629
imp 33630 89
all 33631
imp 33632 89
imp 33633 89
imp 33628 33634
imp 33635 89
* 286 142
s 33637
= 2672 33638
imp 33639 89
all 33640
imp 33641 89
* 1 33638
+ 33643 2670
= 282 33644
imp 33645 89
all 33646
imp 33647 89
imp 33648 89
imp 33642 33649
imp 33650 89
imp 834 33651
imp 1213 33652
all 33653
all 33654
imp 33655 33554
imp 33656 89
imp 33657 89
imp 33636 33658
imp 33659 89
spec 33621 5 6009
mp 33636 6009 6009
= 7 471
imp 33663 89
all 33664
imp 33665 89
+ 26937 5
= 599 33667
imp 33668 89
all 33669
imp 33670 89
imp 33671 89
imp 33666 33672
imp 33673 89
+ 8280 1
= 33675 26947
imp 33676 89
all 33677
imp 33678 89
+ 26952 8279
= 599 33680
imp 33681 89
all 33682
imp 33683 89
imp 33684 89
imp 33679 33685
imp 33686 89
imp 33674 33687
imp 24597 33688
* 286 599
s 33690
= 2672 33691
imp 33692 89
all 33693
imp 33694 89
* 1 33691
+ 33696 2670
= 606 33697
imp 33698 89
all 33699
imp 33700 89
imp 33701 89
imp 33695 33702
imp 33703 89
imp 615 33704
imp 5960 33705
all 33706
spec 33707 5 6009
spec 33689 1 33708
imp 25700 12590
imp 12867 33710
imp 123 26854
imp 5328 33712
all 33713
spec 140 6 6009
spec 33714 599 33715
spec 33711 876 33716
mp 1213 33717 6009
mp 25696 33718 25706
mp 1541 33709 33719
mp 834 33720 6009
intro 33721
intro 33722
gen 33723
gen 33724
mp 33655 6009 33725
mp 33553 33726 6009
intro 33727
mp 33657 33662 33728
intro 33729
mp 33660 33661 33730
intro 33731
mp 33623 33624 33732
intro 33733
mp 13767 6009 33734
+ 1218 1
* 1545 17
s 33737
= 33736 33738
imp 33739 89
all 33740
imp 33741 89
* 1 33738
+ 33743 1217
= 127 33744
imp 33745 89
all 33746
imp 33747 89
imp 33748 89
imp 33742 33749
imp 33750 89
= 649 33738
imp 33752 89
all 33753
imp 33754 89
+ 33743 142
= 127 33756
imp 33757 89
all 33758
imp 33759 89
imp 33760 89
imp 33755 33761
imp 33762 89
= 7 25455
imp 33764 89
all 33765
imp 33766 89
+ 25460 5
= 142 33768
imp 33769 89
all 33770
imp 33771 89
imp 33772 89
imp 33767 33773
imp 33774 89
imp 33775 11155
imp 25732 33776
= 184 25734
imp 33778 89
all 33779
imp 33780 89
+ 25739 17
= 282 33782
imp 33783 89
all 33784
imp 33785 89
imp 33786 89
imp 33781 33787
imp 33788 89
imp 25759 119
imp 33789 33790
all 33791
imp 33674 119
imp 26945 33793
all 33794
all 33795
= 606 549
imp 33797 89
all 33798
imp 33799 89
imp 33800 89
imp 547 33801
imp 33802 89
= 606 704
imp 33804 89
all 33805
imp 33806 89
imp 33807 89
imp 703 33808
imp 33809 89
imp 33810 119
imp 33803 33811
all 33812
all 33813
all 33814
spec 717 17 6009
spec 33815 5 33816
spec 33796 648 33817
spec 33792 127 33818
spec 33777 658 33819
mp 33763 33820 6009
= 2474 650
imp 33822 89
all 33823
imp 33824 89
= 7 25440
imp 33826 89
all 33827
imp 33828 89
+ 25445 5
= 142 33830
imp 33831 89
all 33832
imp 33833 89
imp 33834 89
imp 33829 33835
imp 33836 89
+ 2421 1
= 33838 25455
imp 33839 89
all 33840
imp 33841 89
+ 25460 2420
= 142 33843
imp 33844 89
all 33845
imp 33846 89
imp 33847 89
imp 33842 33848
imp 33849 89
imp 33837 33850
imp 16184 33851
imp 1541 33652
all 33853
spec 33854 142 6009
spec 33852 1 33855
spec 107 648 6009
mp 33825 33856 33857
mp 33553 33858 6009
mp 33751 33821 33859
mp 33533 33735 33860
intro 33861
mp 33536 33577 33862
intro 33863
mp 33576 6009 33864
intro 33865
gen 33866
mp 33555 33569 33867
intro 33868
dne 33869
intro 33870
mp 3368 6009 25890
intro 33872
dne 33873
mp 1197 33871 33874
intro 33875
mp 3048 6009 6009
intro 33877
intro 33878
mp 3368 6009 33879
intro 33880
dne 33881
mp 3048 33876 33882
intro 33883
mp 3369 6009 6009
intro 33885
intro 33886
mp 3371 6009 33887
intro 33888
dne 33889
mp 3369 33884 33890
intro 33891
mp 262 6009 6009
intro 33893
intro 33894
mp 3371 6009 33895
intro 33896
dne 33897
mp 262 33892 33898
intro 33899
mp 3372 33900 6009
mp 33539 6009 33901
intro 33902
gen 33903
mp 3374 6009 33904
intro 33905
dne 33906
mp 33532 6009 33907
intro 33908
gen 33909
mp 3377 6009 33910
intro 33911
dne 33912
intro 33913
gen 33914
gen 33915
mp 3403 33531 33916
intro 33917
spec 25318 51 25371
mp 1169 33919 6009
mp 262 33920 6009
intro 33921
mp 3355 6009 25386
intro 33923
dne 33924
mp 1169 33922 33925
intro 33926
mp 3020 6009 6009
intro 33928
intro 33929
mp 3355 6009 33930
intro 33931
dne 33932
mp 3020 33927 33933
intro 33934
mp 3356 6009 6009
intro 33936
intro 33937
mp 3358 6009 33938
intro 33939
dne 33940
mp 3356 33935 33941
intro 33942
mp 3358 6009 33895
intro 33944
dne 33945
mp 262 33943 33946
intro 33947
mp 3359 33948 6009
mp 7753 6009 33949
intro 33950
gen 33951
mp 3361 6009 33952
intro 33953
dne 33954
mp 1895 6009 33955
intro 33956
gen 33957
mp 3364 6009 33958
intro 33959
dne 33960
intro 33961
gen 33962
mp 3367 33918 33963
intro 33964
imp 266 3272
= 3274 282
imp 2957 3332
imp 33968 89
imp 33969 89
imp 33967 33970
imp 33971 89
imp 33972 89
all 33973
imp 33974 89
imp 33975 89
all 33976
imp 33977 89
imp 33978 89
all 33979
imp 33980 89
imp 33981 89
all 33982
imp 33983 89
imp 12662 33984
imp 33985 89
imp 33966 33986
imp 33987 89
* 55 51
= 33989 1
= 24968 5
+ 0 17
= 33992 17
= 33989 5
= 752 0
imp 33995 89
all 33996
imp 33997 89
imp 33998 3272
= 2 127
imp 34000 89
all 34001
imp 34002 89
= 3274 599
imp 3118 3332
imp 34005 89
imp 34006 89
imp 34004 34007
imp 34008 89
imp 34009 89
all 34010
imp 34011 89
imp 34012 89
all 34013
imp 34014 89
imp 34015 89
all 34016
imp 34017 89
imp 34018 89
all 34019
imp 34020 89
imp 34003 34021
imp 34022 89
imp 33999 34023
imp 34024 89
imp 33994 34025
imp 3392 34026
imp 3031 34027
imp 3414 34028
imp 33993 34029
= 3274 127
= 649 0
imp 34032 89
all 34033
imp 34034 89
imp 34035 3272
= 2 142
imp 34037 89
all 34038
imp 34039 89
= 3274 606
imp 3749 3332
imp 34042 89
imp 34043 89
imp 34041 34044
imp 34045 89
imp 34046 89
all 34047
imp 34048 89
imp 34049 89
all 34050
imp 34051 89
imp 34052 89
all 34053
imp 34054 89
imp 34055 89
all 34056
imp 34057 89
imp 34040 34058
imp 34059 89
imp 34036 34060
imp 34061 89
imp 3325 34062
imp 2781 34063
imp 3323 34064
imp 14107 34065
imp 34031 34066
all 34067
+ 0 142
= 34069 142
imp 3325 25119
imp 13767 34071
imp 3323 34072
imp 3299 34073
imp 34070 34074
all 34075
all 34076
imp 25123 3272
imp 5362 3332
imp 34079 89
imp 34080 89
imp 25129 34081
imp 34082 89
imp 34083 89
all 34084
imp 34085 89
imp 34086 89
all 34087
imp 34088 89
imp 34089 89
all 34090
imp 34091 89
imp 34092 89
all 34093
imp 34094 89
imp 25128 34095
imp 34096 89
imp 34078 34097
imp 34098 89
imp 3325 34099
imp 2781 34100
imp 3323 34101
imp 2957 34102
imp 33967 34103
all 34104
all 34105
all 34106
imp 24655 3150
imp 3323 3235
imp 34109 89
imp 34110 89
imp 3193 34111
imp 34112 89
imp 34113 89
imp 24661 34114
imp 34115 89
imp 34116 89
all 34117
imp 34118 89
imp 34119 89
all 34120
imp 34121 89
imp 34122 89
all 34123
imp 34124 89
imp 34125 89
all 34126
imp 34127 89
imp 24660 34128
imp 34129 89
imp 34108 34130
imp 34131 89
imp 3144 34132
imp 2781 34133
imp 3323 34134
imp 3118 34135
imp 34004 34136
all 34137
all 34138
all 34139
all 34140
spec 28895 0 28896
spec 34141 51 34142
spec 34107 5 34143
spec 34077 1 34144
spec 34068 51 34145
spec 34030 1 34146
spec 3 5 6009
mp 33991 34147 34148
mp 3045 34149 6009
mp 3031 34150 6009
mp 3045 34151 6009
* 248 51
= 34153 1
= 34153 52
refl 33989
law 34156
subst 34155 55 1 8034 34157
subst 34154 52 1 14565 34158
mp 33990 34152 34159
mp 33988 6009 34160
intro 34161
gen 34162
mp 3080 28721 34163
intro 34164
dne 34165
gen 34166
mp 3354 33965 34167
intro 34168
= 6564 5
imp 34170 89
all 34171
imp 34172 89
imp 34173 13078
imp 28140 34174
spec 13091 282 13092
spec 34175 599 34176
mp 3149 34177 6009
mp 3156 34178 33034
mp 11238 13062 34179
intro 34180
dne 34181
intro 34182
mp 3151 6009 34183
= 1286 810
imp 13444 13339
imp 34186 89
imp 34187 89
imp 2754 34188
imp 34189 89
imp 34190 89
imp 5362 34191
imp 34192 89
imp 34193 89
imp 34185 34194
imp 34195 89
imp 34196 89
all 34197
imp 34198 89
imp 34199 89
all 34200
imp 34201 89
imp 34202 89
all 34203
imp 34204 89
spec 3253 127 6009
= 14155 777
= 3145 2729
imp 34208 89
all 34209
imp 34210 89
+ 2734 606
= 17 34212
imp 34213 89
all 34214
imp 34215 89
imp 34216 89
imp 34211 34217
imp 34218 89
imp 34219 89
imp 2725 34220
imp 34221 89
imp 34222 89
imp 262 34223
imp 34224 89
imp 34225 89
all 34226
imp 34227 89
imp 34228 89
all 34229
imp 34230 89
imp 30875 89
imp 13014 34232
imp 34233 89
imp 34234 89
imp 3503 34235
imp 34236 89
imp 34237 89
imp 34231 34238
imp 34239 89
imp 34240 89
imp 34207 34241
imp 34242 89
imp 34243 89
all 34244
imp 34245 89
imp 34246 89
all 34247
imp 34248 89
spec 34203 17 6009
= 1297 606
= 4952 3478
imp 34252 89
all 34253
imp 34254 89
+ 3483 599
= 17 34256
imp 34257 89
all 34258
imp 34259 89
imp 34260 89
imp 34255 34261
imp 34262 89
imp 34263 89
imp 3475 34264
imp 34265 89
imp 34266 89
imp 262 34267
imp 34268 89
imp 34269 89
all 34270
imp 34271 89
imp 34272 89
all 34273
imp 34274 89
imp 30867 89
imp 13767 34276
imp 34277 89
imp 34278 89
imp 3118 34279
imp 34280 89
imp 34281 89
imp 34275 34282
imp 34283 89
imp 34284 89
imp 34251 34285
imp 34286 89
imp 34287 89
all 34288
imp 34289 89
spec 34247 5 6009
spec 34288 1 6009
mp 3084 6009 6009
mp 3118 6009 6009
mp 3142 6009 6009
mp 3144 33267 6009
intro 34296
mp 3576 34295 34297
intro 34298
mp 3691 34294 34299
intro 34300
mp 3694 34293 34301
intro 34302
mp 3697 34292 34303
intro 34304
mp 34290 34291 34305
intro 34306
mp 34249 34250 34307
intro 34308
mp 34205 34206 34309
intro 34310
intro 34311
mp 3256 34184 34312
intro 34313
intro 34314
intro 34315
intro 34316
intro 34317
intro 34318
gen 34319
gen 34320
gen 34321
gen 34322
gen 34323
gen 34324
gen 34325
mp 3271 34169 34326
intro 34327
imp 3378 89
all 34329
imp 34330 89
imp 3081 34331
all 34332
imp 3365 89
all 34334
imp 34335 89
ind 3081
spec 34334 51 6009
mp 3031 34338 6009
intro 34339
mp 34336 34337 34340
imp 14751 89
all 34342
imp 34343 89
spec 34342 58 6009
* 650 127
s 34346
+ 34347 1
= 34348 1547
imp 34349 89
all 34350
imp 34351 89
+ 1552 34346
= 17 34353
imp 34354 89
all 34355
imp 34356 89
imp 34357 89
imp 34352 34358
imp 34359 89
imp 34360 89
imp 14740 34361
imp 34362 89
imp 34363 89
imp 262 34364
imp 34365 89
imp 34366 89
all 34367
imp 34368 89
imp 34369 89
all 34370
imp 34371 89
imp 3392 34372
spec 3077 5 6009
spec 34373 1 34374
mp 3045 34375 6009
mp 3075 34345 34376
intro 34377
mp 34344 6009 34378
intro 34379
gen 34380
mp 3080 6009 34381
intro 34382
dne 34383
intro 34384
gen 34385
mp 34333 34341 34386
mp 3082 34328 34387
intro 34388
* 650 142
s 34390
+ 34391 1
= 34392 1547
imp 34393 89
all 34394
imp 34395 89
+ 1552 34390
= 17 34397
imp 34398 89
all 34399
imp 34400 89
imp 34401 89
imp 34396 34402
imp 34403 89
imp 34404 89
imp 14740 34405
imp 34406 89
imp 34407 89
imp 262 34408
imp 34409 89
imp 34410 89
all 34411
imp 34412 89
imp 34413 89
all 34414
imp 34415 89
* 876 282
s 34417
+ 34418 1
= 34419 2477
imp 34420 89
all 34421
imp 34422 89
+ 2482 34417
= 17 34424
imp 34425 89
all 34426
imp 34427 89
imp 34428 89
imp 34423 34429
imp 34430 89
imp 34431 89
imp 33400 34432
imp 34433 89
imp 34434 89
imp 262 34435
imp 34436 89
imp 34437 89
all 34438
imp 34439 89
imp 34440 89
all 34441
imp 34442 89
imp 2470 26355
all 34444
all 34445
imp 34446 89
imp 34431 34447
imp 34448 89
imp 34449 89
all 34450
imp 34451 89
imp 34452 89
all 34453
imp 5960 26367
all 34455
all 34456
imp 34457 89
imp 5979 34458
imp 34459 89
imp 34460 89
all 34461
imp 34462 89
imp 34463 89
all 34464
imp 34465 89
* 386 17
spec 800 386 26403
spec 34466 34467 34468
* 1537 599
s 34470
+ 34471 1
= 34472 5966
imp 34473 89
all 34474
imp 34475 89
+ 5971 34470
= 17 34477
imp 34478 89
all 34479
imp 34480 89
imp 34481 89
imp 34476 34482
imp 34483 89
imp 34484 89
imp 33444 34485
imp 34486 89
imp 34487 89
imp 262 34488
imp 34489 89
imp 34490 89
all 34491
imp 34492 89
imp 34493 89
all 34494
imp 34495 89
* 2466 606
s 34497
+ 34498 1
= 34499 5061
imp 34500 89
all 34501
imp 34502 89
+ 5066 34497
= 17 34504
imp 34505 89
all 34506
imp 34507 89
imp 34508 89
imp 34503 34509
imp 34510 89
imp 34511 89
imp 27880 34512
imp 34513 89
imp 34514 89
imp 262 34515
imp 34516 89
imp 34517 89
all 34518
imp 34519 89
imp 34520 89
all 34521
imp 34522 89
= 127 255
imp 34524 89
all 34525
imp 34526 89
imp 34527 89
imp 253 34528
imp 34529 89
= 282 2677
imp 34531 89
all 34532
imp 34533 89
imp 34534 89
imp 2676 34535
imp 34536 89
imp 33562 34537
imp 5960 34538
all 34539
all 34540
= 127 34477
imp 34542 89
all 34543
imp 34544 89
imp 34545 89
imp 34476 34546
imp 34547 89
imp 34548 89
imp 34541 34549
imp 34550 89
imp 34551 89
imp 34530 34552
imp 34553 89
imp 34554 89
all 34555
imp 34556 89
spec 34521 5 6009
spec 34555 1 6009
= 247 25320
imp 34560 89
all 34561
imp 34562 89
+ 25325 51
= 142 34564
imp 34565 89
all 34566
imp 34567 89
imp 34568 89
imp 34563 34569
imp 34570 89
= 319 876
imp 34572 89
all 34573
imp 34574 89
imp 26508 26528
spec 34445 0 6009
spec 34576 51 34577
spec 323 282 6009
mp 34575 34578 34579
mp 34571 34580 6009
mp 262 6009 34581
= 5 606
imp 34583 89
* 286 282
s 34585
= 2672 34586
imp 34587 89
all 34588
imp 34589 89
* 1 34586
+ 34591 2670
= 599 34592
imp 34593 89
all 34594
imp 34595 89
imp 34596 89
imp 34590 34597
imp 34598 89
= 27867 2466
imp 34600 89
all 34601
imp 34602 89
= 1877 2650
imp 34604 89
all 34605
imp 34606 89
= 7 25612
imp 34608 89
all 34609
imp 34610 89
+ 25617 5
= 606 34612
imp 34613 89
all 34614
imp 34615 89
imp 34616 89
imp 34611 34617
imp 34618 89
= 7 2878
imp 34620 89
all 34621
imp 34622 89
+ 2883 5
= 282 34624
imp 34625 89
all 34626
imp 34627 89
imp 34628 89
imp 34623 34629
imp 34630 89
imp 34619 34631
imp 34607 34632
imp 786 26354
imp 5056 34634
all 34635
spec 34636 6 6009
spec 34633 58 34637
= 1877 6
imp 34639 89
all 34640
imp 34641 89
imp 12590 34642
spec 190 6 6009
spec 34643 606 34644
mp 2416 34645 6009
mp 34603 34638 34646
= 33675 25612
imp 34648 89
all 34649
imp 34650 89
+ 25617 8279
= 606 34652
imp 34653 89
all 34654
imp 34655 89
imp 34656 89
imp 34651 34657
imp 34658 89
imp 25803 34659
imp 12911 34660
* 286 606
s 34662
= 2672 34663
imp 34664 89
all 34665
imp 34666 89
* 1 34663
+ 34668 2670
= 777 34669
imp 34670 89
all 34671
imp 34672 89
imp 34673 89
imp 34667 34674
imp 34675 89
imp 786 34676
imp 2927 34677
all 34678
spec 34679 5 6009
spec 34661 1 34680
mp 2416 34681 6009
all 34636
imp 3870 820
all 34684
all 34685
= 752 2650
imp 34687 89
all 34688
imp 34689 89
imp 711 25803
imp 34690 34691
imp 34686 34692
* 183 810
s 34694
= 7 34695
imp 34696 89
all 34697
imp 34698 89
* 1 34695
+ 34700 5
= 2366 34701
imp 34702 89
all 34703
imp 34704 89
imp 34705 89
imp 34699 34706
imp 34707 89
imp 34708 786
imp 3542 34709
all 34710
all 34711
imp 26354 786
imp 5056 34713
imp 34712 34714
all 34715
* 183 2366
s 34717
= 7 34718
imp 34719 89
all 34720
imp 34721 89
* 1 34718
+ 34723 5
= 2726 34724
imp 34725 89
all 34726
imp 34727 89
imp 34728 89
imp 34722 34729
imp 34730 89
imp 34731 819
imp 598 34732
all 34733
all 34734
imp 615 819
imp 827 34736
imp 34735 34737
all 34738
all 34739
* 183 2726
s 34741
= 7 34742
imp 34743 89
all 34744
imp 34745 89
* 1 34742
+ 34747 5
= 2663 34748
imp 34749 89
all 34750
imp 34751 89
imp 34752 89
imp 34746 34753
imp 34754 89
= 2366 608
imp 34756 89
all 34757
imp 34758 89
imp 34759 89
imp 605 34760
imp 34761 89
imp 34755 34762
imp 598 34763
all 34764
all 34765
= 777 730
imp 34767 89
all 34768
imp 34769 89
imp 34770 89
imp 728 34771
imp 34772 89
imp 34773 34708
imp 827 34774
imp 34766 34775
all 34776
all 34777
all 34778
* 183 2663
s 34780
= 7 34781
imp 34782 89
all 34783
imp 34784 89
* 1 34781
+ 34786 5
= 2718 34787
imp 34788 89
all 34789
imp 34790 89
imp 34791 89
imp 34785 34792
imp 34793 89
imp 34794 615
imp 598 34795
all 34796
all 34797
imp 834 34731
imp 827 34799
imp 34798 34800
all 34801
all 34802
all 34803
all 34804
= 3194 812
imp 34806 89
all 34807
imp 34808 89
imp 34809 89
imp 809 34810
imp 34811 89
imp 34812 615
imp 598 34813
all 34814
all 34815
= 2663 608
imp 34817 89
all 34818
imp 34819 89
imp 34820 89
imp 605 34821
imp 34822 89
imp 834 34823
imp 827 34824
imp 34816 34825
all 34826
all 34827
all 34828
all 34829
all 34830
spec 843 282 6009
spec 34831 142 34832
spec 34805 127 34833
spec 34779 17 34834
spec 34740 1537 34835
spec 34716 5 34836
spec 34693 1 34837
mp 34683 34838 6009
mp 2470 34839 6009
mp 281 34840 6009
mp 26354 34682 34841
mp 34599 34647 34842
intro 34843
imp 2171 12590
imp 136 34845
spec 225 5 6009
spec 34846 606 34847
= 752 6
imp 34849 89
all 34850
imp 34851 89
imp 34852 136
spec 355 5 6009
spec 34853 606 34854
mp 2470 34855 6009
mp 12446 34848 34856
mp 34584 34857 6009
mp 2416 34844 34858
mp 2684 6009 34859
intro 34860
* 6 17
s 34862
+ 34863 1
* 11549 142
s 34865
= 34864 34866
imp 34867 89
all 34868
imp 34869 89
* 1 34866
+ 34871 34862
= 282 34872
imp 34873 89
all 34874
imp 34875 89
imp 34876 89
imp 34870 34877
imp 34878 89
subst 1606 5 606 6009 8580
+ 3093 1
* 3874 142
s 34882
= 34881 34883
imp 34884 89
all 34885
imp 34886 89
* 1 34883
+ 34888 3092
= 282 34889
imp 34890 89
all 34891
imp 34892 89
imp 34893 89
imp 34887 34894
imp 34895 89
= 7 29867
imp 34897 89
all 34898
imp 34899 89
* 1 29867
+ 34901 5
= 142 34902
imp 34903 89
all 34904
imp 34905 89
imp 34906 89
imp 34900 34907
imp 34908 89
= 3145 29867
imp 34910 89
all 34911
imp 34912 89
+ 34901 606
= 142 34914
imp 34915 89
all 34916
imp 34917 89
imp 34918 89
imp 34913 34919
imp 34920 89
= 4527 29894
imp 34922 89
all 34923
imp 34924 89
* 1 29894
+ 34926 777
= 282 34927
imp 34928 89
all 34929
imp 34930 89
imp 34931 89
imp 34925 34932
imp 34933 89
= 7 29894
imp 34935 89
all 34936
imp 34937 89
+ 34926 5
= 282 34939
imp 34940 89
all 34941
imp 34942 89
imp 34943 89
imp 34938 34944
imp 34945 89
imp 34946 7658
imp 34934 34947
= 184 29921
imp 34949 89
all 34950
imp 34951 89
* 1 29921
+ 34953 17
= 599 34954
imp 34955 89
all 34956
imp 34957 89
imp 34958 89
imp 34952 34959
imp 34960 89
= 7 29921
imp 34962 89
all 34963
imp 34964 89
+ 34953 5
= 599 34966
imp 34967 89
all 34968
imp 34969 89
imp 34970 89
imp 34965 34971
imp 34972 89
imp 34973 119
imp 34961 34974
all 34975
spec 25807 606 25821
spec 34976 599 34977
spec 34948 1 34978
* 2466 282
s 34980
= 3145 34981
imp 34982 89
all 34983
imp 34984 89
* 1 34981
+ 34986 606
= 599 34987
imp 34988 89
all 34989
imp 34990 89
imp 34991 89
imp 34985 34992
imp 34993 89
* 2650 599
s 34995
= 7 34996
imp 34997 89
all 34998
imp 34999 89
* 1 34996
+ 35001 5
= 606 35002
imp 35003 89
all 35004
imp 35005 89
imp 35006 89
imp 35000 35007
imp 35008 89
imp 35009 34946
imp 15854 35010
spec 34636 606 6009
spec 35011 599 35012
mp 15697 35013 27165
mp 34994 35014 6009
mp 34921 34979 35015
= 184 512
imp 35017 89
all 35018
imp 35019 89
* 1 512
+ 35021 17
= 282 35022
imp 35023 89
all 35024
imp 35025 89
imp 35026 89
imp 35020 35027
imp 35028 89
subst 35029 5 606 6009 6009
mp 34909 35016 35030
subst 34896 599 1 35031 6009
subst 34879 606 5 34880 35032
mp 2684 6009 35033
intro 35034
mp 34584 34861 35035
intro 35036
dne 35037
intro 35038
intro 35039
gen 35040
gen 35041
mp 33400 6009 35042
mp 34431 35043 6009
intro 35044
mp 34434 34582 35045
intro 35046
mp 34437 34559 35047
intro 35048
mp 34557 34558 35049
intro 35050
intro 35051
mp 34446 6009 6009
intro 35053
intro 35054
mp 34448 6009 35055
intro 35056
dne 35057
mp 34446 35052 35058
intro 35059
mp 34431 6009 6009
intro 35061
intro 35062
mp 34448 6009 35063
intro 35064
dne 35065
mp 34431 35060 35066
intro 35067
mp 34449 35068 6009
mp 34523 6009 35069
intro 35070
gen 35071
mp 34451 6009 35072
intro 35073
dne 35074
mp 34496 6009 35075
intro 35076
gen 35077
mp 34454 34469 35078
intro 35079
dne 35080
intro 35081
mp 766 6009 6009
intro 35083
intro 35084
mp 3035 6009 35085
intro 35086
dne 35087
mp 766 35082 35088
intro 35089
mp 3034 6009 6009
intro 35091
intro 35092
mp 3035 6009 35093
intro 35094
dne 35095
mp 3034 35090 35096
intro 35097
mp 3036 6009 6009
intro 35099
intro 35100
mp 3038 6009 35101
intro 35102
dne 35103
mp 3036 35098 35104
intro 35105
mp 3038 6009 33895
intro 35107
dne 35108
mp 262 35106 35109
intro 35110
mp 3039 35111 6009
mp 34443 6009 35112
intro 35113
gen 35114
mp 3041 6009 35115
intro 35116
dne 35117
mp 34416 6009 35118
intro 35119
gen 35120
mp 3044 6009 35121
intro 35122
dne 35123
intro 35124
gen 35125
gen 35126
mp 3078 34389 35127
intro 35128
= 51 255
imp 35130 89
all 35131
imp 35132 89
imp 35133 89
imp 253 35134
imp 35135 89
= 51 274
imp 35137 89
all 35138
imp 35139 89
imp 35140 89
imp 272 35141
imp 35142 89
= 51 2677
imp 35144 89
all 35145
imp 35146 89
imp 35147 89
imp 2676 35148
imp 35149 89
imp 35143 35150
imp 266 35151
all 35152
all 35153
imp 35136 89
imp 35154 35155
imp 35156 89
imp 35157 89
imp 35136 35158
imp 35159 89
imp 35160 89
all 35161
imp 35162 89
spec 3029 51 6009
s 1832
= 247 35165
imp 35166 89
all 35167
imp 35168 89
* 1 35165
+ 35170 51
= 51 35171
imp 35172 89
all 35173
imp 35174 89
imp 35175 89
imp 35169 35176
imp 35177 89
* 183 51
s 35179
= 7 35180
imp 35181 89
all 35182
imp 35183 89
* 1 35180
+ 35185 5
= 51 35186
imp 35187 89
all 35188
imp 35189 89
imp 35190 89
imp 35184 35191
imp 35192 89
* 286 51
s 35194
= 2672 35195
imp 35196 89
all 35197
imp 35198 89
* 1 35195
+ 35200 2670
= 51 35201
imp 35202 89
all 35203
imp 35204 89
imp 35205 89
imp 35199 35206
imp 35207 89
imp 35193 35208
imp 266 35209
all 35210
all 35211
imp 35178 89
imp 35212 35213
imp 35214 89
imp 35215 89
imp 35178 35216
imp 35217 89
spec 35161 51 6009
+ 246 0
= 35220 35165
spec 35167 0 6009
= 35220 1
= 1 35165
= 35165 1
= 35165 208
refl 35165
law 35227
subst 35226 1832 51 25077 35228
subst 35225 246 6343 6392 35229
subst 35224 35165 6343 35230 35228
+ 6343 0
add0 6343
law 35233
= 35220 8848
refl 35220
law 35236
subst 35235 246 6343 6392 35237
subst 35223 35232 6343 35234 35238
subst 35223 6343 35165 35231 35239
mp 35221 35222 35240
intro 35241
mp 35169 6009 35242
* 0 35165
+ 35244 51
= 51 35245
spec 35173 0 6009
= 1 35245
= 35245 1
= 35245 8841
= 35244 1
* 0 6343
spec 49 6343 6009
= 35244 48
refl 35244
law 35255
subst 35254 35165 6343 35230 35256
subst 35251 35252 0 35253 35257
refl 35245
law 35259
subst 35250 35244 0 35258 35260
subst 35249 24970 51 24971 35261
subst 35248 35245 51 35262 35260
mp 35246 35247 35263
intro 35264
mp 35175 35243 35265
intro 35266
mp 35178 6009 35267
spec 196 5 6009
imp 112 12590
imp 33998 35270
spec 33714 0 33715
spec 35271 5 35272
mp 266 35273 6009
mp 12662 35274 12667
mp 5687 35269 35275
intro 35276
dne 35277
intro 35278
intro 35279
gen 35280
gen 35281
mp 35212 6009 35282
mp 35178 35283 35267
intro 35284
mp 35215 35268 35285
intro 35286
mp 35218 35219 35287
intro 35288
mp 35163 35164 35289
intro 35290
mp 3031 35129 35291
intro 35292
intro 12670
mp 2921 6009 35294
spec 33714 1 33715
spec 12592 5 35296
mp 201 35297 6009
mp 219 35298 6009
mp 5687 35269 35299
intro 35300
dne 35301
intro 35302
mp 3011 35295 35303
intro 35304
intro 35305
gen 35306
gen 35307
mp 3017 35293 35308
intro 35309
= 0 2638
imp 35311 89
all 35312
imp 35313 89
imp 35314 89
imp 2637 35315
imp 35316 89
= 0 549
imp 35318 89
all 35319
imp 35320 89
imp 35321 89
imp 547 35322
imp 35323 89
= 4527 282
imp 35325 89
all 35326
imp 35327 89
imp 35328 1803
= 2657 777
imp 35330 89
all 35331
imp 35332 89
= 2662 2726
imp 4572 2790
imp 35335 89
imp 35336 89
imp 35334 35337
imp 35338 89
imp 35339 89
all 35340
imp 35341 89
imp 35342 89
all 35343
imp 35344 89
imp 35345 89
all 35346
imp 35347 89
imp 35348 89
all 35349
imp 35350 89
imp 35333 35351
imp 35352 89
imp 35329 35353
imp 35354 89
imp 2815 4612
all 35356
all 35357
imp 35358 2850
imp 35359 89
imp 35360 89
imp 262 35361
imp 35362 89
imp 35363 89
all 35364
imp 35365 89
imp 35366 89
all 35367
imp 35368 89
imp 35369 2863
imp 35370 89
imp 35371 89
imp 35355 35372
imp 35373 89
imp 35374 89
all 35375
imp 35376 89
imp 35377 89
all 35378
imp 35379 89
= 0 2884
imp 35381 89
all 35382
imp 35383 89
imp 35384 89
imp 2882 35385
imp 35386 89
imp 35387 89
imp 35380 35388
imp 35389 89
imp 35390 89
imp 35324 35391
imp 35392 89
imp 35393 89
all 35394
imp 35395 89
imp 35396 89
all 35397
imp 35398 89
imp 2649 35399
all 35400
imp 35401 89
imp 35317 35402
imp 35403 89
imp 35404 89
imp 35317 35405
imp 35406 89
imp 35407 89
all 35408
imp 35409 89
spec 2915 0 6009
* 51 0
s 35412
= 319 35413
imp 35414 89
all 35415
imp 35416 89
* 1 35413
+ 35418 0
= 0 35419
imp 35420 89
all 35421
imp 35422 89
imp 35423 89
imp 35417 35424
imp 35425 89
* 386 0
s 35427
= 184 35428
imp 35429 89
all 35430
imp 35431 89
* 1 35428
+ 35433 17
= 0 35434
imp 35435 89
all 35436
imp 35437 89
imp 35438 89
imp 35432 35439
imp 35440 89
* 1876 0
s 35442
= 2876 35443
imp 35444 89
all 35445
imp 35446 89
* 1 35443
+ 35448 18
= 0 35449
imp 35450 89
all 35451
imp 35452 89
imp 35453 89
imp 35447 35454
imp 35455 89
imp 35456 89
imp 4190 35457
imp 35458 89
imp 35459 89
imp 35441 35460
imp 35461 89
imp 35462 89
all 35463
imp 35464 89
imp 35465 89
all 35466
imp 35467 89
imp 2649 35468
all 35469
imp 35470 89
imp 35426 35471
imp 35472 89
imp 35473 89
imp 35426 35474
imp 35475 89
spec 35408 0 6009
spec 323 35412 6009
mp 35417 6009 35478
* 0 35413
+ 35480 0
= 0 35481
spec 35421 0 6009
= 1 35481
= 35481 1
+ 0 0
= 35481 8848
= 35480 1
* 0 51
spec 49 51 6009
= 35480 48
= 35413 208
mul0 51
law 35493
refl 35413
law 35495
subst 35492 35412 0 35494 35496
refl 35480
law 35498
subst 35491 35413 51 35497 35499
subst 35488 35489 0 35490 35500
refl 35481
law 35502
subst 35487 35480 0 35501 35503
subst 35485 35486 0 28664 35504
subst 35484 35481 0 35505 35503
mp 35482 35483 35506
intro 35507
mp 35423 35479 35508
intro 35509
mp 35426 6009 35510
spec 196 1 6009
imp 112 201
imp 266 35513
spec 12593 0 12594
spec 35514 1 35515
mp 2649 35516 6009
mp 112 35517 27379
mp 195 35512 35518
intro 35519
dne 35520
intro 35521
gen 35522
mp 35470 35511 35523
intro 35524
mp 35473 35511 35525
intro 35526
mp 35476 35477 35527
intro 35528
mp 35410 35411 35529
intro 35530
gen 35531
gen 35532
mp 2919 35310 35533
intro 35534
imp 1213 2616
all 35536
all 35537
imp 35538 1232
imp 35539 89
imp 35540 89
imp 262 35541
imp 35542 89
imp 35543 89
all 35544
imp 35545 89
imp 35546 89
all 35547
imp 35548 89
* 1 0
= 5 35550
imp 35551 89
imp 35549 35552
imp 35553 89
imp 35554 89
all 35555
imp 1541 2616
all 35557
all 35558
imp 35559 1561
imp 35560 89
imp 35561 89
imp 262 35562
imp 35563 89
imp 35564 89
all 35565
imp 35566 89
imp 35567 89
all 35568
imp 35569 89
imp 2416 2616
all 35571
all 35572
imp 35573 2770
imp 35574 89
imp 35575 89
imp 262 35576
imp 35577 89
imp 35578 89
all 35579
imp 35580 89
imp 35581 89
all 35582
imp 35583 89
imp 35584 35552
imp 35585 89
imp 35586 89
all 35587
imp 35588 89
imp 35570 35589
imp 35556 89
imp 2630 35591
all 35592
spec 1254 0 6009
spec 35593 5 35594
spec 35590 1 35595
mp 2630 35596 6009
mul0 1
law 35598
subst 2170 35550 0 35599 6009
intro 35600
mp 35551 6009 6009
intro 35602
intro 35603
mp 35553 6009 35604
intro 35605
dne 35606
mp 35551 35601 35607
intro 35608
mp 35549 6009 6009
intro 35610
intro 35611
mp 35553 6009 35612
intro 35613
dne 35614
mp 35549 35609 35615
intro 35616
mp 35554 35617 6009
mp 1803 6009 35618
intro 35619
gen 35620
mp 35556 35597 35621
intro 35622
dne 35623
intro 35624
gen 35625
gen 35626
mp 2633 35535 35627
intro 35628
imp 14585 5600
all 35630
+ 8346 1018
+ 884 1020
= 35632 35633
imp 35634 89
all 35635
imp 35636 89
imp 35637 89
all 35638
imp 35639 89
imp 12396 1506
all 35641
+ 599 69
+ 282 70
= 35643 35644
imp 35645 89
all 35646
imp 35647 89
imp 35648 89
all 35649
imp 35650 89
imp 35642 35651
imp 35640 35652
all 35653
+ 8377 6028
+ 2562 6030
= 35655 35656
imp 35657 89
all 35658
imp 35659 89
imp 35660 89
all 35661
imp 35662 89
= 6030 163
imp 35664 89
all 35665
imp 35666 89
imp 35667 1506
all 35668
+ 606 69
= 35670 2578
imp 35671 89
all 35672
imp 35673 89
imp 35674 89
all 35675
imp 35676 89
imp 35669 35677
imp 35663 35678
all 35679
all 35680
+ 884 6108
+ 2562 6110
= 35682 35683
imp 35684 89
all 35685
imp 35686 89
imp 35687 89
all 35688
imp 35689 89
= 6110 163
imp 35691 89
all 35692
imp 35693 89
imp 35694 1506
all 35695
imp 35696 2585
imp 35690 35697
all 35698
all 35699
all 35700
spec 2591 127 6009
spec 35701 17 35702
spec 35681 5 35703
spec 35654 1 35704
spec 2587 127 35705
mp 1407 35706 6009
= 926 13309
imp 35708 89
all 35709
imp 35710 89
imp 35711 5600
imp 5600 35711
imp 35713 89
imp 35712 35714
imp 2275 2327
all 35716
imp 2297 371
imp 371 2297
imp 35719 89
imp 35718 35720
imp 35721 89
imp 2345 35722
spec 2341 1 6009
spec 2340 5 35724
spec 35723 142 35725
mp 35717 35726 6009
mp 35712 6009 6009
intro 35728
intro 35729
mp 35715 35727 35730
intro 35731
dne 35732
subst 7806 59 64 13318 6009
mp 35711 35733 35734
intro 35735
gen 35736
mp 35631 35707 35737
intro 35738
intro 35739
gen 35740
gen 35741
gen 35742
gen 35743
mp 2600 35629 35744
intro 35745
imp 147 89
+ 142 69
= 35748 35644
imp 35749 89
all 35750
imp 35751 89
imp 35752 89
all 35753
imp 35754 89
+ 282 163
= 35756 1387
imp 35757 89
all 35758
imp 35759 89
imp 35760 89
all 35761
imp 35762 89
+ 282 341
= 1386 35764
imp 35765 89
all 35766
imp 35767 89
imp 35768 89
all 35769
imp 35770 89
imp 35763 35771
spec 1123 1 6009
spec 1122 17 35773
spec 35772 127 35774
imp 12959 89
imp 35776 27986
spec 221 127 6009
spec 35777 17 35778
mp 35747 35779 6009
+ 599 341
= 35756 35781
imp 35782 89
all 35783
imp 35784 89
imp 35785 89
all 35786
imp 35787 89
imp 35788 1506
imp 1506 35788
imp 35790 89
imp 35789 35791
+ 599 1101
+ 606 1103
= 35793 35794
imp 35795 89
all 35796
imp 35797 89
imp 35798 89
all 35799
imp 35800 89
imp 35801 1708
imp 1708 35801
imp 35803 89
imp 35802 35804
imp 35805 89
imp 3439 35806
+ 606 924
= 35808 1071
imp 35809 89
all 35810
imp 35811 89
imp 35812 89
all 35813
imp 35814 89
imp 35815 2358
imp 2358 35815
imp 35817 89
imp 35816 35818
imp 35819 89
imp 12956 35820
all 35821
+ 127 973
= 8624 35823
imp 35824 89
all 35825
imp 35826 89
imp 35827 89
all 35828
imp 35829 89
imp 35830 5600
imp 5600 35830
imp 35832 89
imp 35831 35833
imp 35834 89
imp 120 35835
all 35836
all 35837
spec 2559 5 6009
spec 35838 127 35839
spec 35822 142 35840
spec 35807 1 35841
mp 3720 35842 6009
mp 35790 6009 6009
intro 35844
intro 35845
mp 35792 35843 35846
intro 35847
dne 35848
= 1020 1101
imp 35850 89
all 35851
imp 35852 89
imp 35853 1708
spec 35854 1 6009
+ 23292 1018
+ 8276 1020
= 35856 35857
imp 35858 89
all 35859
imp 35860 89
imp 35861 89
all 35862
imp 35863 89
imp 35864 2574
imp 2574 35864
imp 35866 89
imp 35865 35867
+ 1399 70
= 35869 1397
= 23326 884
+ 31229 6028
+ 31261 6030
= 35872 35873
imp 35874 89
all 35875
imp 35876 89
imp 35877 89
all 35878
imp 35879 89
imp 35880 12185
imp 12185 35880
imp 35882 89
imp 35881 35883
imp 35884 89
imp 35871 35885
= 23596 5
+ 31257 6108
= 35888 14970
imp 35889 89
all 35890
imp 35891 89
imp 35892 89
all 35893
imp 35894 89
imp 35895 12258
imp 12258 35895
imp 35897 89
imp 35896 35898
imp 35899 89
imp 35887 35900
all 35901
+ 142 6144
+ 127 6146
= 35903 35904
imp 35905 89
all 35906
imp 35907 89
imp 35908 89
all 35909
imp 35910 89
imp 35911 12306
imp 12306 35911
imp 35913 89
imp 35912 35914
imp 35915 89
imp 120 35916
all 35917
all 35918
spec 2559 282 6009
spec 35919 1399 35920
spec 35902 1397 35921
spec 35886 70 35922
+ 2562 163
= 35924 1
* 17 128
* 127 12643
= 35927 341
refl 35926
law 35929
subst 35928 128 142 6009 35930
+ 6536 1399
= 1 35927
= 35927 1
* 17 8879
+ 5 142
* 127 35936
= 35937 1
+ 70 1399
+ 163 2562
= 35940 23327
refl 35939
law 35942
subst 35941 70 6536 8184 35943
spec 6371 1 6372
spec 32387 127 35945
subst 35938 35939 35932 35944 35946
spec 10359 1 10360
subst 35928 128 8879 35948 35930
subst 35934 35935 35932 35947 35949
subst 35933 35926 35932 35950 35930
+ 1399 6536
spec 23328 6536 23329
= 35924 23326
refl 35869
law 35955
subst 35954 70 6536 8184 35956
subst 35925 35952 35932 35953 35957
subst 35925 35932 35926 35951 35958
subst 35925 35926 1397 35931 35959
mp 35870 35923 35960
mp 35865 6009 6009
intro 35962
intro 35963
mp 35868 35961 35964
intro 35965
dne 35966
+ 8276 1018
+ 23292 1020
= 35968 35969
imp 35970 89
all 35971
imp 35972 89
imp 35973 89
all 35974
imp 35975 89
+ 31261 6028
= 35977 8678
imp 35978 89
all 35979
imp 35980 89
imp 35981 89
all 35982
imp 35983 89
= 6029 35873
imp 35985 89
all 35986
imp 35987 89
imp 35988 89
all 35989
imp 35990 89
imp 35984 35991
= 6109 14970
imp 35993 89
all 35994
imp 35995 89
imp 35996 89
all 35997
imp 35998 89
imp 9005 35999
all 36000
spec 1123 282 6009
spec 36001 1397 36002
spec 35992 1399 36003
mp 35976 36004 6009
mp 35864 35967 36005
mp 2574 35855 36006
mp 1506 35849 36007
mp 35788 6009 36008
intro 36009
gen 36010
mp 3722 35780 36011
intro 36012
dne 36013
mp 35755 35775 36014
mp 2585 6009 36015
intro 36016
+ 599 163
= 36018 35764
imp 36019 89
all 36020
imp 36021 89
imp 36022 89
all 36023
imp 36024 89
imp 36025 1506
imp 1506 36025
imp 36027 89
imp 36026 36028
+ 606 1101
+ 599 1103
= 36030 36031
imp 36032 89
all 36033
imp 36034 89
imp 36035 89
all 36036
imp 36037 89
imp 36038 1708
imp 1708 36038
imp 36040 89
imp 36039 36041
imp 36042 89
imp 12782 36043
+ 777 924
= 36045 1071
imp 36046 89
all 36047
imp 36048 89
imp 36049 89
all 36050
imp 36051 89
imp 36052 2358
imp 2358 36052
imp 36054 89
imp 36053 36055
imp 36056 89
imp 12962 36057
all 36058
spec 35838 142 35839
spec 36059 127 36060
spec 36044 1 36061
mp 144 36062 6009
mp 36027 6009 6009
intro 36064
intro 36065
mp 36029 36063 36066
intro 36067
dne 36068
imp 35976 2574
imp 2574 35976
imp 36071 89
imp 36070 36072
+ 1397 70
= 36074 1399
+ 884 1
= 36076 2562
+ 31229 6030
= 35977 36078
imp 36079 89
all 36080
imp 36081 89
imp 36082 89
all 36083
imp 36084 89
imp 36085 12185
imp 12185 36085
imp 36087 89
imp 36086 36088
imp 36089 89
imp 36077 36090
+ 8276 1
= 36092 5
+ 31538 6108
= 36094 14970
imp 36095 89
all 36096
imp 36097 89
imp 36098 89
all 36099
imp 36100 89
imp 36101 12258
imp 12258 36101
imp 36103 89
imp 36102 36104
imp 36105 89
imp 36093 36106
all 36107
spec 35919 1397 35920
spec 36108 1399 36109
spec 36091 70 36110
+ 884 163
= 36112 1
* 17 143
* 127 562
= 36115 341
refl 36114
law 36117
subst 36116 143 127 6009 36118
+ 6536 1397
= 1 36115
= 36115 1
* 17 10358
+ 5 282
* 127 36124
= 36125 1
+ 70 1397
+ 163 884
+ 1 884
= 36128 36129
refl 36127
law 36131
subst 36130 70 6536 8184 36132
spec 32387 142 35945
subst 36126 36127 36120 36133 36134
spec 14497 1 14498
subst 36116 143 10358 36136 36118
subst 36122 36123 36120 36135 36137
subst 36121 36114 36120 36138 36118
+ 1397 6536
= 36076 36129
spec 15 1397 6009
spec 36141 6536 36142
= 36112 36076
refl 36074
law 36145
subst 36144 70 6536 8184 36146
subst 36113 36140 36120 36143 36147
subst 36113 36120 36114 36139 36148
subst 36113 36114 1399 36119 36149
mp 36075 36111 36150
mp 36070 6009 6009
intro 36152
intro 36153
mp 36073 36151 36154
intro 36155
dne 36156
mp 35976 36157 6009
mp 2574 35855 36158
mp 1506 36069 36159
mp 36025 6009 36160
intro 36161
gen 36162
mp 146 6009 36163
intro 36164
dne 36165
mp 2585 6009 36166
intro 36167
mp 35747 36017 36168
intro 36169
dne 36170
intro 36171
intro 36172
gen 36173
gen 36174
gen 36175
gen 36176
gen 36177
mp 2592 35746 36178
intro 36179
+ 148 926
= 1070 36181
imp 36182 89
all 36183
imp 36184 89
imp 36185 89
all 36186
imp 36187 89
imp 36188 2358
imp 2358 36188
imp 36190 89
imp 36189 36191
= 1413 8935
imp 36193 89
all 36194
imp 36195 89
imp 36196 89
all 36197
imp 36198 89
imp 36199 5600
imp 5600 36199
imp 36201 89
imp 36200 36202
imp 36203 89
+ 1731 1020
= 8658 36205
imp 36206 89
all 36207
imp 36208 89
imp 36209 89
all 36210
imp 36211 89
imp 36212 7806
imp 7806 36212
imp 36214 89
imp 36213 36215
imp 36216 89
all 36217
spec 2549 127 6009
spec 36218 17 36219
spec 36204 1 36220
mp 36189 6009 6009
intro 36222
intro 36223
mp 36192 36221 36224
intro 36225
dne 36226
= 1413 1423
imp 36228 89
all 36229
imp 36230 89
imp 36231 89
all 36232
imp 36233 89
= 1 150
refl 25
law 36236
subst 36235 25 5 6009 36237
subst 36234 5 25 36238 6009
mp 36188 36227 36239
intro 36240
mp 2551 6009 36241
mp 36190 6009 6009
intro 36243
intro 36244
mp 36192 36221 36245
intro 36246
dne 36247
mp 2358 36248 6009
subst 36234 25 5 6009 36249
intro 36250
mp 2552 36242 36251
intro 36252
intro 36253
gen 36254
gen 36255
gen 36256
gen 36257
mp 2560 36180 36258
intro 36259
= 1112 8498
imp 36261 89
all 36262
imp 36263 89
imp 36264 89
all 36265
imp 36266 89
imp 8513 2358
spec 1728 17 6009
spec 36268 1 36269
+ 1731 1101
+ 8884 1103
= 36271 36272
imp 36273 89
all 36274
imp 36275 89
imp 36276 89
all 36277
imp 36278 89
+ 2516 924
+ 8330 926
= 36280 36281
imp 36282 89
all 36283
imp 36284 89
imp 36285 89
all 36286
imp 36287 89
= 1079 8506
imp 36289 89
all 36290
imp 36291 89
imp 36292 89
all 36293
imp 36294 89
imp 36288 36295
+ 2514 971
+ 2516 973
= 36297 36298
imp 36299 89
all 36300
imp 36301 89
imp 36302 89
all 36303
imp 36304 89
imp 36305 35830
all 36306
imp 15058 8120
all 36308
all 36309
spec 2528 17 6009
spec 36310 1 36311
spec 36307 0 36312
spec 36296 5 36313
+ 2922 924
= 36315 1080
imp 36316 89
all 36317
imp 36318 89
imp 36319 89
all 36320
imp 36321 89
= 1 8330
refl 8328
law 36324
subst 36323 8328 5 8334 36325
imp 1094 8918
= 972 35823
imp 36328 89
all 36329
imp 36330 89
imp 36331 89
all 36332
imp 36333 89
imp 1430 36334
all 36335
spec 1123 17 6009
spec 36336 5 36337
spec 36327 8 36338
mp 2542 36339 6009
subst 8918 8 8 16448 36340
subst 36322 5 8328 36326 36341
mp 36279 36314 36342
mp 36267 36270 36343
intro 36344
mp 2543 6009 36345
= 36271 1113
imp 36347 89
all 36348
imp 36349 89
imp 36350 89
all 36351
imp 36352 89
+ 2922 926
= 925 36354
imp 36355 89
all 36356
imp 36357 89
imp 36358 89
all 36359
imp 36360 89
imp 36322 36361
spec 36336 8 36337
spec 36362 5 36363
+ 10364 926
= 925 36365
imp 36366 89
all 36367
imp 36368 89
imp 36369 89
all 36370
imp 36371 89
imp 36295 36288
imp 35830 36305
all 36374
all 15059
all 36376
spec 2533 17 6009
spec 36377 1 36378
spec 36375 0 36379
spec 36373 5 36380
imp 2358 8513
spec 1746 17 6009
spec 36382 1 36383
mp 1708 36384 6009
mp 36267 36381 36385
subst 36372 8 8 16448 36386
subst 36322 8328 5 8334 36387
mp 36353 36364 36388
intro 36389
mp 2544 36346 36390
intro 36391
gen 36392
gen 36393
gen 36394
mp 2550 36260 36395
intro 36396
+ 14414 971
+ 21157 973
= 36398 36399
imp 36400 89
all 36401
imp 36402 89
imp 36403 89
all 36404
imp 36405 89
+ 142 599
+ 36407 1018
+ 32450 1020
= 36408 36409
imp 36410 89
all 36411
imp 36412 89
imp 36413 89
all 36414
imp 36415 89
+ 14414 13043
= 36417 36399
imp 36418 89
all 36419
imp 36420 89
spec 36414 5 6009
spec 36419 1 6009
= 36417 1
+ 17 1070
+ 282 13043
+ 127 36426
= 36427 1
+ 17 1071
+ 127 8624
= 36430 1
+ 14434 2516
+ 21157 971
= 1 36433
= 36433 1
+ 2516 14434
+ 21157 1139
= 36437 1
+ 14434 127
+ 17 36439
+ 1139 1
+ 127 36441
+ 1139 128
= 36442 36443
spec 14490 14434 14491
spec 36444 127 36445
+ 127 14434
+ 17 36447
+ 142 1139
+ 127 36449
= 36450 128
spec 10359 14434 10360
refl 36448
law 36453
subst 36451 36447 36439 36452 36454
spec 21216 14434 21217
subst 36438 36448 36440 36455 36456
subst 36438 36440 36432 36446 36457
= 36433 21214
refl 2517
law 36460
subst 36459 926 14434 31769 36461
subst 36435 36436 36432 36458 36462
subst 36434 2517 36432 36463 36461
= 36430 128
= 8624 1
= 8624 143
refl 1071
law 36468
subst 36467 926 14434 31769 36469
subst 36466 36447 36439 36452 36470
refl 36429
law 36472
subst 36465 1071 36439 36471 36473
subst 36431 36440 36432 36446 36474
subst 36431 36432 2517 36464 36475
= 36427 128
refl 36425
law 36478
subst 36477 1070 1071 6009 36479
subst 36428 36429 2517 36476 36480
+ 283 2514
= 1 36427
+ 283 142
+ 17 36484
+ 28998 1
+ 127 36486
+ 28998 128
= 36487 36488
spec 14490 283 14491
spec 36489 142 36490
= 36426 1
+ 142 283
spec 14497 283 14498
= 36426 2657
refl 1070
law 36496
subst 36495 924 283 29007 36497
subst 36492 36493 36484 36494 36498
subst 36477 1070 36484 36499 36479
subst 36428 36485 36482 36491 36500
subst 36483 36425 36482 36501 36479
+ 2514 283
+ 14414 28998
= 36504 1
+ 17 36493
+ 282 28998
+ 127 36507
= 36508 128
refl 36506
law 36510
subst 36509 36493 36484 36494 36511
spec 14505 283 14510
subst 36505 36506 36485 36512 36513
subst 36505 36485 36482 36491 36514
= 36417 14503
refl 2515
law 36517
subst 36516 924 283 29007 36518
subst 36424 36503 36482 36515 36519
subst 36424 36482 36425 36502 36520
subst 36424 36425 2517 36481 36521
mp 2518 36423 36522
intro 36523
mp 36421 36422 36524
intro 36525
mp 36416 6009 36526
intro 36527
gen 36528
mp 1074 6009 36529
intro 36530
dne 36531
mp 36406 6009 36532
intro 36533
gen 36534
mp 1077 6009 36535
intro 36536
dne 36537
intro 36538
gen 36539
gen 36540
gen 36541
gen 36542
mp 2534 36397 36543
intro 36544
= 36426 1414
imp 36546 89
all 36547
imp 36548 89
spec 14999 5 6009
spec 36547 1 6009
= 36425 36429
+ 1 36426
+ 1 8624
= 36553 36554
= 36426 8624
imp 36555 36556
+ 599 20508
+ 1 36558
= 36559 13
= 36558 5
imp 36560 36561
all 36562
spec 46 1070 6009
spec 36563 1071 36564
spec 36557 17 36565
= 1 36430
subst 36567 36429 36432 36475 36473
subst 36435 36432 36429 36568 36463
subst 36424 2517 36429 36569 6009
= 1 36417
subst 36571 2515 36482 36520 36518
subst 36428 36482 2515 36572 36501
subst 36428 2515 36429 36570 36573
mp 36552 36566 36574
mp 1072 36551 36575
intro 36576
mp 36549 36550 36577
intro 36578
mp 15001 6009 36579
intro 36580
gen 36581
mp 2520 6009 36582
intro 36583
dne 36584
mp 1421 6009 36585
intro 36586
gen 36587
mp 2523 6009 36588
intro 36589
dne 36590
intro 36591
gen 36592
gen 36593
gen 36594
gen 36595
mp 2529 36545 36596
intro 36597
imp 6069 2170
all 36599
imp 36600 89
imp 28672 36601
imp 36602 89
imp 36603 89
all 36604
imp 5960 2382
all 36606
all 36607
imp 36608 5980
imp 36609 89
imp 36610 89
imp 262 36611
imp 36612 89
imp 36613 89
all 36614
imp 36615 89
imp 36616 89
all 36617
imp 36618 89
imp 6088 2397
all 36620
imp 36621 89
imp 27654 36622
imp 36623 89
imp 36624 89
all 36625
imp 36626 89
imp 1506 36627
imp 36619 36628
= 8 1537
imp 36630 89
all 36631
imp 36632 89
imp 6027 2397
all 36634
imp 36635 89
imp 36633 36636
imp 36637 89
imp 36638 89
all 36639
imp 36640 89
imp 1506 36641
imp 5086 36642
all 36643
imp 6107 2397
all 36645
imp 36646 89
imp 451 36647
imp 36648 89
imp 36649 89
all 36650
imp 36651 89
imp 1506 36652
imp 7942 36653
all 36654
all 36655
spec 2411 142 6009
mp 2465 36657 6009
spec 36656 386 36658
spec 36644 1 36659
spec 36629 17 36660
mp 2502 36661 6009
mp 503 36662 6009
imp 10356 89
imp 6069 89
all 36665
imp 6088 89
all 36667
imp 36668 89
spec 922 282 6009
spec 36669 1 36670
imp 7942 2397
spec 36672 1 6009
mp 6069 36673 6009
subst 1626 17 1 36674 7143
imp 4615 6240
imp 36676 89
imp 36677 89
imp 262 36678
imp 36679 89
imp 36680 89
all 36681
imp 36682 89
imp 36683 89
all 36684
imp 36685 89
= 128 606
imp 36687 89
all 36688
imp 36689 89
imp 17765 1506
imp 11219 36691
imp 36690 36692
= 143 777
imp 36694 89
all 36695
imp 36696 89
imp 17873 1506
imp 7958 36698
imp 36697 36699
all 36700
imp 4316 2973
imp 36702 89
imp 36703 89
imp 262 36704
imp 36705 89
imp 36706 89
all 36707
imp 36708 89
imp 36709 89
all 36710
imp 36711 89
imp 7318 1506
imp 36712 36713
imp 12771 36714
all 36715
all 36716
imp 16193 2435
imp 36718 89
imp 36719 89
imp 262 36720
imp 36721 89
imp 36722 89
all 36723
imp 36724 89
imp 36725 89
all 36726
imp 36727 89
imp 6725 1506
imp 36728 36729
imp 147 36730
all 36731
all 36732
all 36733
spec 2453 599 6009
spec 36734 5 36735
spec 36717 282 36736
spec 36701 1 36737
spec 36693 127 36738
spec 34853 282 34854
= 5 650
imp 36741 89
= 25 876
imp 36743 89
all 36744
imp 36745 89
spec 34846 650 34847
mp 36746 36747 6009
mp 36742 36748 6009
mp 880 36740 36749
mp 25988 36739 36750
mp 6069 36751 6009
mp 36686 36752 6009
subst 455 1 17 36675 36753
mp 2271 6009 36754
intro 36755
gen 36756
mp 36666 36671 36757
intro 36758
dne 36759
mp 6818 6009 36760
intro 36761
= 5 127
imp 598 2382
all 36764
all 36765
imp 10778 89
imp 36766 36767
imp 36768 89
imp 36769 89
imp 262 36770
imp 36771 89
imp 36772 89
all 36773
imp 36774 89
imp 36775 89
all 36776
imp 36777 89
spec 36599 127 6009
imp 598 4612
all 36780
all 36781
= 3145 8280
imp 36783 89
all 36784
imp 36785 89
+ 8285 606
= 17 36787
imp 36788 89
all 36789
imp 36790 89
imp 36791 89
imp 36786 36792
imp 36793 89
imp 36794 89
imp 36782 36795
imp 36796 89
imp 36797 89
imp 262 36798
imp 36799 89
imp 36800 89
all 36801
imp 36802 89
imp 36803 89
all 36804
imp 36805 89
subst 1782 1 648 6009 6340
subst 36806 648 1 36807 6009
mp 36778 36779 36808
mp 36763 6009 36809
intro 36810
dne 36811
mp 6818 6009 36812
intro 36813
mp 36664 36762 36814
intro 36815
dne 36816
intro 36817
mp 36600 6009 6009
intro 36819
intro 36820
mp 36602 6009 36821
intro 36822
dne 36823
mp 36600 36818 36824
intro 36825
mp 28672 6009 6009
intro 36827
intro 36828
mp 36602 6009 36829
intro 36830
dne 36831
mp 28672 36826 36832
intro 36833
mp 36603 36834 6009
mp 6818 6009 36835
intro 36836
gen 36837
mp 36605 36663 36838
intro 36839
dne 36840
intro 36841
intro 36842
intro 36843
intro 36844
intro 36845
gen 36846
gen 36847
gen 36848
gen 36849
gen 36850
mp 2513 36598 36851
intro 36852
imp 35358 3288
imp 36854 89
imp 36855 89
imp 262 36856
imp 36857 89
imp 36858 89
all 36859
imp 36860 89
imp 36861 89
all 36862
imp 36863 89
s 13182
+ 36865 1
= 36866 2836
imp 36867 89
all 36868
imp 36869 89
+ 2841 13182
= 17 36871
imp 36872 89
all 36873
imp 36874 89
imp 36875 89
imp 36870 36876
imp 36877 89
imp 36878 89
imp 35358 36879
imp 36880 89
imp 36881 89
imp 262 36882
imp 36883 89
imp 36884 89
all 36885
imp 36886 89
imp 36887 89
all 36888
imp 36889 89
s 16102
+ 36891 1
= 36892 2932
imp 36893 89
all 36894
imp 36895 89
+ 2937 16102
= 17 36897
imp 36898 89
all 36899
imp 36900 89
imp 36901 89
imp 36896 36902
imp 36903 89
imp 36904 89
imp 24858 36905
imp 36906 89
imp 36907 89
imp 262 36908
imp 36909 89
imp 36910 89
all 36911
imp 36912 89
imp 36913 89
all 36914
imp 36915 89
imp 24869 14662
imp 36916 36917
imp 3088 4751
all 36919
all 36920
imp 36921 3762
imp 36922 89
imp 36923 89
imp 262 36924
imp 36925 89
imp 36926 89
all 36927
imp 36928 89
imp 36929 89
all 36930
imp 36931 89
imp 36921 6669
imp 36933 89
imp 36934 89
imp 262 36935
imp 36936 89
imp 36937 89
all 36938
imp 36939 89
imp 36940 89
all 36941
imp 36942 89
imp 36943 119
imp 36932 36944
all 36945
imp 7307 1268
imp 36947 89
imp 36948 89
imp 262 36949
imp 36950 89
imp 36951 89
all 36952
imp 36953 89
imp 36954 89
all 36955
imp 36956 89
imp 7318 119
imp 36957 36958
all 36959
all 36960
spec 1284 599 6009
spec 36961 142 36962
spec 36946 341 36963
spec 36918 17 36964
imp 598 2831
all 36966
all 36967
= 36892 8280
imp 36969 89
all 36970
imp 36971 89
+ 8285 16102
= 17 36973
imp 36974 89
all 36975
imp 36976 89
imp 36977 89
imp 36972 36978
imp 36979 89
imp 36980 89
imp 36968 36981
imp 36982 89
imp 36983 89
imp 262 36984
imp 36985 89
imp 36986 89
all 36987
imp 36988 89
imp 36989 89
all 36990
imp 36991 89
+ 2726 606
= 184 36993
imp 36994 89
all 36995
imp 36996 89
imp 36997 2831
all 36998
all 36999
s 20508
+ 37001 1
s 13806
* 37003 5
s 37004
= 37002 37005
imp 37006 89
all 37007
imp 37008 89
* 1 37005
+ 37010 20508
= 17 37011
imp 37012 89
all 37013
imp 37014 89
imp 37015 89
imp 37009 37016
imp 37017 89
imp 37018 89
imp 37000 37019
imp 37020 89
imp 37021 89
imp 262 37022
imp 37023 89
imp 37024 89
all 37025
imp 37026 89
imp 37027 89
all 37028
imp 37029 89
imp 7942 37030
imp 13923 4751
all 37032
all 37033
* 777 127
s 37035
+ 37036 1
= 37037 13930
imp 37038 89
all 37039
imp 37040 89
+ 13935 37035
= 17 37042
imp 37043 89
all 37044
imp 37045 89
imp 37046 89
imp 37041 37047
imp 37048 89
imp 37049 89
imp 37034 37050
imp 37051 89
imp 37052 89
imp 262 37053
imp 37054 89
imp 37055 89
all 37056
imp 37057 89
imp 37058 89
all 37059
imp 37060 89
imp 6027 37061
all 37062
+ 2718 599
= 184 37064
imp 37065 89
all 37066
imp 37067 89
imp 37068 4313
all 37069
all 37070
+ 2726 142
s 37072
* 37073 5
s 37074
= 1296 37075
imp 37076 89
all 37077
imp 37078 89
* 1 37075
+ 37080 1294
= 17 37081
imp 37082 89
all 37083
imp 37084 89
imp 37085 89
imp 37079 37086
imp 37087 89
imp 37088 89
imp 37071 37089
imp 37090 89
imp 37091 89
imp 262 37092
imp 37093 89
imp 37094 89
all 37095
imp 37096 89
imp 37097 89
all 37098
imp 37099 89
imp 6107 37100
all 37101
all 37102
imp 17765 37103
imp 1290 4084
all 37105
all 37106
imp 37107 1314
imp 37108 89
imp 37109 89
imp 262 37110
imp 37111 89
imp 37112 89
all 37113
imp 37114 89
imp 37115 89
all 37116
imp 37117 89
imp 6750 37118
all 37119
all 37120
imp 6027 37121
all 37122
spec 1331 599 6009
spec 37123 282 37124
spec 37104 127 37125
mp 36686 37126 6009
spec 37063 5 37127
spec 37031 1 37128
mp 6069 37129 6009
subst 36992 562 142 6009 37130
mp 36890 36965 37131
mp 36864 37132 6009
= 341 341
= 1103 1101
imp 37135 89
spec 37136 1 6009
mp 37134 37137 7686
intro 37138
subst 5600 341 17 37133 37139
mp 2088 6009 37140
intro 37141
gen 37142
mp 36666 36671 37143
intro 37144
dne 37145
mp 345 6009 37146
intro 37147
gen 37148
mp 146 6009 37149
intro 37150
dne 37151
intro 37152
intro 37153
intro 37154
gen 37155
gen 37156
gen 37157
gen 37158
gen 37159
mp 2454 36853 37160
intro 37161
= 8 648
imp 37163 89
all 37164
imp 37165 89
imp 37166 2400
imp 37167 89
imp 37168 89
all 37169
imp 37170 89
imp 1506 37171
imp 1572 37172
all 37173
all 37174
imp 2409 37175
all 37176
imp 266 860
all 37178
all 37179
imp 37180 1170
imp 37181 89
imp 37182 89
imp 262 37183
imp 37184 89
imp 37185 89
all 37186
imp 37187 89
imp 37188 89
all 37189
imp 37190 89
imp 1017 2397
all 37192
imp 37193 89
imp 1698 37194
imp 37195 89
imp 37196 89
all 37197
imp 37198 89
imp 1506 37199
imp 37191 37200
all 37201
all 37202
ind 2409
imp 28653 89
all 37205
imp 37206 89
imp 4853 2170
all 37208
imp 37209 89
imp 37207 37210
imp 37211 89
spec 37197 0 6009
spec 112 0 6009
mp 37207 6009 37214
subst 1782 1 51 25095 6340
subst 2397 51 1 37216 6009
intro 37217
gen 37218
mp 37209 37215 37219
intro 37220
mp 37212 37213 37221
intro 37222
intro 37223
spec 1599 5 6009
imp 4853 1182
spec 1184 17 6009
spec 37226 1 37227
mp 37191 37228 6009
subst 1708 1 51 37229 6009
mp 14725 37225 37230
mp 1895 37224 37231
intro 37232
intro 37233
gen 37234
gen 37235
mp 37203 37204 37236
imp 1788 1973
imp 37238 89
imp 37239 89
all 37240
spec 2002 5 6009
mp 1896 37242 6009
imp 6069 11155
all 37244
imp 37245 89
imp 28672 37246
imp 37247 89
imp 37248 89
all 37249
imp 37250 89
= 926 127
imp 37252 89
all 37253
imp 455 5662
imp 5662 455
imp 37256 89
imp 37255 37257
spec 2011 1 6009
spec 2010 142 37259
mp 1788 37260 6009
mp 2465 37261 6009
mp 37255 6009 6009
intro 37263
intro 37264
mp 37258 37262 37265
intro 37266
dne 37267
imp 2473 33430
imp 37269 89
imp 37270 89
imp 262 37271
imp 37272 89
imp 37273 89
all 37274
imp 37275 89
imp 37276 89
all 37277
imp 37278 89
= 70 599
imp 37280 89
all 37281
imp 37282 89
imp 1506 37283
imp 36619 37284
= 341 606
imp 37286 89
all 37287
imp 37288 89
imp 1708 37289
imp 6069 37290
all 37291
spec 2364 1 6009
spec 2363 142 37293
mp 1788 37294 6009
spec 37292 386 37295
spec 37285 5 37296
mp 37279 37297 6009
= 70 142
imp 37299 89
all 37300
imp 37301 89
imp 2358 1506
imp 37302 37303
spec 1824 1 6009
spec 1823 17 37305
spec 37304 5 37306
mp 503 37307 6009
mp 345 37308 6009
mp 371 37298 37309
mp 455 37268 37310
subst 584 1 142 37311 6009
imp 6088 10155
all 37313
imp 37314 89
imp 27654 37315
imp 37316 89
imp 37317 89
all 37318
imp 37319 89
= 127 28990
imp 37321 89
imp 4639 37322
imp 37323 89
imp 37324 89
all 37325
imp 17993 89
imp 36608 37327
imp 37328 89
imp 37329 89
imp 262 37330
imp 37331 89
imp 37332 89
all 37333
imp 37334 89
imp 37335 89
all 37336
imp 37337 89
= 5 16169
imp 37339 89
imp 17765 37340
imp 37341 89
imp 37342 89
all 37343
imp 37344 89
imp 5086 37345
imp 880 2831
all 37347
all 37348
imp 37349 1198
imp 37350 89
imp 37351 89
imp 262 37352
imp 37353 89
imp 37354 89
all 37355
imp 37356 89
imp 37357 89
all 37358
imp 37359 89
* 1 777
= 5 37361
imp 37362 89
imp 7972 37363
imp 37364 89
imp 37365 89
all 37366
imp 37367 89
imp 37360 37368
all 37369
spec 1254 282 6009
spec 37370 142 37371
spec 37346 17 37372
mp 37338 37373 6009
imp 6027 18396
all 37375
imp 37376 89
imp 36633 37377
imp 37378 89
imp 37379 89
all 37380
imp 37381 89
= 8 606
imp 37383 89
all 37384
imp 37385 89
imp 37386 36636
imp 37387 89
imp 37388 89
all 37389
imp 6107 11155
all 37391
imp 37392 89
imp 26922 37393
imp 37394 89
imp 37395 89
all 37396
imp 37397 89
imp 1708 37398
imp 17765 37399
= 8 810
imp 37401 89
all 37402
imp 37403 89
imp 6750 2397
all 37405
imp 37406 89
imp 37404 37407
imp 37408 89
imp 37409 89
all 37410
imp 37411 89
imp 1506 37412
imp 17873 37413
all 37414
spec 37415 5 6009
spec 37400 1 37416
mp 4639 37417 6009
spec 343 1 6009
= 777 208
imp 37420 89
all 37421
imp 13551 89
spec 213 606 6009
= 0 606
spec 12480 606 12481
mp 7353 37426 13705
subst 6699 606 0 6009 10761
mp 37425 37427 37428
intro 37429
mp 37423 37424 37430
= 163 17
* 163 208
= 37433 235
* 161 208
* 127 208
= 37435 37436
= 161 127
imp 37437 37438
* 1294 208
= 37440 236
= 1294 5
imp 37441 37442
all 37443
spec 244 163 6009
spec 37444 17 37445
spec 37439 1 37446
* 161 1
= 37448 341
* 161 810
= 37450 1
* 37035 5
* 17 777
* 810 142
* 37454 17
= 37455 1
= 29625 1
subst 37457 282 37453 6009 6009
= 37455 6536
refl 37452
law 37460
subst 37459 37035 599 6009 37461
subst 37456 971 37453 37458 37462
* 5 32565
= 1 37455
* 142 810
* 37466 17
= 37467 1
* 127 941
* 17 810
* 142 37470
= 37471 1
* 1573 777
* 1397 1
* 17 1103
= 37474 37475
spec 23399 127 23400
spec 37476 777 37477
* 163 777
* 1 810
= 37450 37480
refl 37479
law 37482
subst 37481 163 1573 13291 37483
= 1 37450
* 142 70
= 37448 37486
spec 31717 5 31718
spec 37487 777 37488
subst 37485 37479 37469 37489 37483
subst 37472 37479 37473 37484 37490
subst 37472 37473 37464 37478 37491
* 127 6028
* 810 17
* 142 37494
= 37495 1103
= 6110 37480
spec 66 777 6009
spec 37497 5 37498
refl 37493
law 37500
subst 37496 6028 941 37499 37501
* 37466 1
* 142 6110
= 37503 37504
spec 31717 777 31718
spec 37505 5 37506
subst 37468 37493 37469 37502 37507
subst 37468 37469 37464 37492 37508
spec 37497 127 37498
subst 37459 37035 32565 37510 37461
subst 37456 32955 37464 37509 37511
subst 37465 37452 37464 37512 37461
subst 37451 37473 37464 37478 37484
subst 37451 37464 37452 37513 37514
subst 37451 37452 37453 37463 37515
subst 37449 777 208 6009 37516
mp 37434 37447 37517
mp 37432 6009 37518
intro 37519
gen 37520
mp 37422 37431 37521
intro 37522
dne 37523
mp 1503 37419 37524
intro 37525
mp 345 6009 37526
intro 37527
gen 37528
mp 8154 6009 37529
intro 37530
dne 37531
mp 1506 37418 37532
= 8 2466
imp 37534 89
all 37535
imp 37536 89
imp 6107 7658
all 37538
imp 37539 89
imp 37537 37540
imp 37541 89
imp 37542 89
all 37543
imp 37544 89
imp 880 4751
all 37546
all 37547
imp 37548 1198
imp 37549 89
imp 37550 89
imp 262 37551
imp 37552 89
imp 37553 89
all 37554
imp 37555 89
imp 37556 89
all 37557
imp 37558 89
imp 37559 18396
all 37560
imp 37561 89
imp 5158 37562
imp 37563 89
spec 37543 208 6009
spec 190 1 6009
spec 189 599 37566
mp 37386 37567 6009
mp 5158 6009 37568
imp 7318 89
all 37570
imp 6750 89
all 37572
imp 37573 89
spec 922 777 6009
spec 37574 5 37575
= 606 5
= 777 1
* 2366 282
= 37579 1
= 6144 1
imp 1541 4313
all 37582
all 37583
imp 37584 15511
imp 37585 89
imp 37586 89
imp 262 37587
imp 37588 89
imp 37589 89
all 37590
imp 37591 89
imp 37592 89
all 37593
imp 37594 89
s 21284
+ 37596 1
= 37597 1547
imp 37598 89
all 37599
imp 37600 89
+ 1552 21284
= 17 37602
imp 37603 89
all 37604
imp 37605 89
imp 37606 89
imp 37601 37607
imp 37608 89
imp 37609 89
imp 37584 37610
imp 37611 89
imp 37612 89
imp 262 37613
imp 37614 89
imp 37615 89
all 37616
imp 37617 89
imp 37618 89
all 37619
imp 37620 89
imp 2470 4084
all 37622
all 37623
* 142 2718
s 37625
+ 37626 1
= 37627 2477
imp 37628 89
all 37629
imp 37630 89
+ 2482 37625
= 17 37632
imp 37633 89
all 37634
imp 37635 89
imp 37636 89
imp 37631 37637
imp 37638 89
imp 37639 89
imp 37624 37640
imp 37641 89
imp 37642 89
imp 262 37643
imp 37644 89
imp 37645 89
all 37646
imp 37647 89
imp 37648 89
all 37649
imp 37650 89
imp 37624 33401
imp 37652 89
imp 37653 89
imp 262 37654
imp 37655 89
imp 37656 89
all 37657
imp 37658 89
imp 37659 89
all 37660
imp 37661 89
= 2367 1
imp 37662 37663
imp 37651 37664
imp 5960 4476
all 37666
all 37667
imp 11733 89
imp 37668 37669
imp 37670 89
imp 37671 89
imp 262 37672
imp 37673 89
imp 37674 89
all 37675
imp 37676 89
imp 37677 89
all 37678
imp 37679 89
imp 37668 5980
imp 37681 89
imp 37682 89
imp 262 37683
imp 37684 89
imp 37685 89
all 37686
imp 37687 89
imp 37688 89
all 37689
imp 37690 89
imp 37691 119
imp 37680 37692
all 37693
imp 1213 7600
all 37695
all 37696
imp 37697 1268
imp 37698 89
imp 37699 89
imp 262 37700
imp 37701 89
imp 37702 89
all 37703
imp 37704 89
imp 37705 89
all 37706
imp 37707 89
imp 37697 1232
imp 37709 89
imp 37710 89
imp 262 37711
imp 37712 89
imp 37713 89
all 37714
imp 37715 89
imp 37716 89
all 37717
imp 37718 89
imp 37719 119
imp 37708 37720
all 37721
all 37722
spec 1284 810 6009
spec 37723 183 37724
spec 37694 37480 37725
spec 37665 5 37726
* 127 2718
s 37728
+ 37729 1
= 37730 2477
imp 37731 89
all 37732
imp 37733 89
+ 2482 37728
= 17 37735
imp 37736 89
all 37737
imp 37738 89
imp 37739 89
imp 37734 37740
imp 37741 89
imp 37742 89
imp 37624 37743
imp 37744 89
imp 37745 89
imp 262 37746
imp 37747 89
imp 37748 89
all 37749
imp 37750 89
imp 37751 89
all 37752
imp 37753 89
imp 16204 37754
imp 880 4476
all 37756
all 37757
* 127 3194
s 37759
+ 37760 1
= 37761 889
imp 37762 89
all 37763
imp 37764 89
+ 894 37759
= 17 37766
imp 37767 89
all 37768
imp 37769 89
imp 37770 89
imp 37765 37771
imp 37772 89
imp 37773 89
imp 37758 37774
imp 37775 89
imp 37776 89
imp 262 37777
imp 37778 89
imp 37779 89
all 37780
imp 37781 89
imp 37782 89
all 37783
imp 37784 89
imp 7573 37785
all 37786
spec 917 810 6009
spec 37787 17 37788
spec 37755 1 37789
mp 7318 37790 6009
mp 37621 37727 37791
mp 37595 37792 6009
= 6146 21151
spec 66 810 6009
spec 37794 1 37795
subst 37581 37480 5 37793 37796
= 37579 6146
imp 16204 10155
spec 37799 1 6009
mp 7318 37800 6009
refl 37454
law 37802
subst 37798 142 1 37801 37803
subst 37580 6110 5 37797 37804
= 1 37579
subst 37806 37454 606 6009 37803
subst 37578 37454 5 37805 37807
mp 37577 6009 37808
intro 37809
gen 37810
mp 37571 37576 37811
intro 37812
dne 37813
intro 37814
gen 37815
mp 37561 37569 37816
intro 37817
mp 37564 37565 37818
intro 37819
intro 37820
mp 36635 6009 6009
intro 37822
intro 37823
mp 37387 6009 37824
intro 37825
dne 37826
mp 36635 37821 37827
intro 37828
mp 37386 6009 6009
intro 37830
intro 37831
mp 37387 6009 37832
intro 37833
dne 37834
mp 37386 37829 37835
intro 37836
mp 37388 37837 6009
mp 37545 6009 37838
intro 37839
gen 37840
mp 37390 37533 37841
intro 37842
dne 37843
intro 37844
mp 37321 6009 6009
intro 37846
intro 37847
mp 37323 6009 37848
intro 37849
dne 37850
mp 37321 37845 37851
intro 37852
mp 4639 6009 6009
intro 37854
intro 37855
mp 37323 6009 37856
intro 37857
dne 37858
mp 4639 37853 37859
intro 37860
mp 37324 37861 6009
mp 37382 6009 37862
intro 37863
gen 37864
mp 37326 37374 37865
intro 37866
dne 37867
mp 37320 6009 37868
intro 37869
gen 37870
mp 37254 37312 37871
intro 37872
dne 37873
intro 37874
mp 503 6009 6009
intro 37876
intro 37877
mp 37238 6009 37878
intro 37879
dne 37880
mp 503 37875 37881
intro 37882
mp 1788 6009 6009
intro 37884
intro 37885
mp 37238 6009 37886
intro 37887
dne 37888
mp 1788 37883 37889
intro 37890
mp 37239 37891 6009
mp 37251 6009 37892
intro 37893
gen 37894
mp 37241 37243 37895
intro 37896
dne 37897
mp 37171 6009 37898
intro 37899
= 2 386
imp 37901 89
all 37902
imp 37903 89
imp 25091 2170
all 37905
imp 37906 89
imp 37904 37907
imp 37908 89
spec 37169 0 6009
spec 112 183 6009
mp 37904 6009 37911
imp 24696 1182
spec 1184 142 6009
spec 37913 1 37914
mp 25091 37915 6009
subst 1782 1 51 37916 6340
subst 2397 51 1 37917 6009
intro 37918
gen 37919
mp 37906 37912 37920
intro 37921
mp 37909 37910 37922
intro 37923
mp 37171 6009 37924
intro 37925
mp 1896 37900 37926
intro 37927
dne 37928
intro 37929
intro 37930
gen 37931
gen 37932
intro 37933
gen 37934
mp 37177 37237 37935
intro 37936
gen 37937
mp 2412 37162 37938
intro 37939
imp 1209 2359
all 37941
imp 2361 37942
all 37943
imp 1708 345
imp 1181 37945
all 37946
ind 2361
spec 2014 17 6009
mp 1632 37949 6009
imp 37191 1182
spec 1184 5 6009
spec 37951 1 37952
mp 1181 37953 6009
subst 2358 1 51 37954 6009
mp 7773 37950 37955
intro 37956
dne 37957
intro 37958
intro 37959
gen 37960
mp 37947 37948 37961
= 5 7651
imp 37963 89
imp 5394 37964
imp 37965 89
imp 37966 89
all 37967
imp 37968 89
imp 1572 37969
imp 8376 1198
imp 37971 89
imp 37972 89
imp 262 37973
imp 37974 89
imp 37975 89
all 37976
imp 37977 89
imp 37978 89
all 37979
imp 37980 89
= 5 14434
imp 37982 89
imp 7880 37983
imp 37984 89
imp 37985 89
all 37986
imp 37987 89
imp 37981 37988
all 37989
spec 1254 17 6009
spec 37990 5 37991
spec 37970 1 37992
mp 1209 37993 6009
imp 5600 89
= 926 7664
imp 37996 89
all 37997
imp 37998 89
imp 37999 8155
imp 8155 37999
imp 38001 89
imp 38000 38002
imp 2289 455
imp 455 2289
imp 38005 89
imp 38004 38006
imp 38007 89
imp 2329 38008
spec 2353 1 6009
spec 2352 127 38010
spec 38009 142 38011
mp 6472 6009 6009
intro 38013
intro 38014
mp 6474 6009 38015
intro 38016
dne 38017
spec 6471 1 38018
mp 2275 38019 6009
mp 1605 38020 6009
subst 503 1 282 38021 6009
mp 12388 6009 38022
intro 38023
dne 38024
intro 38025
intro 38026
gen 38027
mp 8082 38012 38028
mp 38000 6009 6009
intro 38030
intro 38031
mp 38003 38029 38032
intro 38033
dne 38034
subst 7806 5 1244 6009 6009
mp 37999 38035 38036
mp 8155 6009 38037
intro 38038
= 973 282
imp 38040 89
all 38041
imp 38042 89
imp 7806 38043
imp 5394 38044
spec 38045 1 6009
mp 1243 38046 6009
mp 5600 38047 6009
mp 8155 6009 38048
intro 38049
mp 37995 38039 38050
intro 38051
dne 38052
intro 38053
mp 1245 6009 6009
intro 38055
intro 38056
mp 1247 6009 38057
intro 38058
dne 38059
mp 1245 38054 38060
intro 38061
mp 1243 6009 6009
intro 38063
intro 38064
mp 1247 6009 38065
intro 38066
dne 38067
mp 1243 38062 38068
intro 38069
mp 1248 38070 6009
mp 8155 6009 38071
intro 38072
gen 38073
mp 1250 37994 38074
intro 38075
dne 38076
intro 38077
intro 38078
gen 38079
intro 38080
gen 38081
mp 37944 37962 38082
intro 38083
gen 38084
gen 38085
mp 2365 37940 38086
intro 38087
imp 455 1182
imp 371 38089
all 38090
= 59 2562
imp 38092 89
all 38093
imp 38094 89
imp 38095 503
imp 503 38095
imp 38097 89
imp 38096 38098
imp 38099 89
imp 38091 38100
= 59 161
imp 38102 89
all 38103
imp 38104 89
imp 38105 584
imp 584 38105
imp 38107 89
imp 38106 38108
imp 38109 89
imp 2329 38110
all 38111
spec 2341 5 6009
spec 38112 17 38113
spec 38101 1 38114
mp 2345 38115 6009
mp 35718 6009 6009
intro 38117
intro 38118
mp 35721 38116 38119
intro 38120
dne 38121
subst 1506 69 13309 29027 6009
mp 2297 38122 38123
intro 38124
mp 2346 6009 38125
= 1 436
refl 69
law 38128
subst 38127 69 13309 29027 38129
= 70 163
imp 38131 89
all 38132
imp 38133 89
imp 6818 38134
spec 352 1 6009
spec 351 5 38136
spec 38135 17 38137
mp 371 38138 6009
subst 1506 13309 69 38130 38139
intro 38140
mp 2347 38126 38141
intro 38142
intro 38143
gen 38144
gen 38145
gen 38146
mp 2354 38088 38147
intro 38148
= 59 163
imp 38150 89
all 38151
imp 38152 89
imp 503 1598
imp 371 38154
all 38155
imp 38156 89
imp 2314 38157
imp 38158 89
imp 38159 89
imp 97 38160
imp 38161 89
= 55 127
imp 38163 89
all 38164
imp 38165 89
imp 584 1598
imp 503 38167
all 38168
imp 38169 89
imp 38166 38170
imp 38171 89
imp 38172 89
imp 2314 38173
imp 38174 89
= 59 2154
imp 38176 89
all 38177
imp 38178 89
= 59 7149
imp 38180 89
all 38181
imp 38182 89
imp 38179 38183
imp 38105 38184
imp 38175 38185
= 55 142
imp 38187 89
all 38188
imp 38189 89
imp 455 1598
imp 584 38191
all 38192
imp 38193 89
imp 38190 38194
imp 38195 89
imp 38196 89
imp 38166 38197
imp 38198 89
= 59 6347
imp 38200 89
all 38201
imp 38202 89
imp 2293 38203
imp 2297 38204
imp 38199 38205
all 38206
imp 2275 584
imp 455 38208
all 38209
imp 38210 89
imp 2267 38211
imp 38212 89
imp 38213 89
imp 2271 38214
imp 38215 89
imp 2289 2297
imp 2293 38217
imp 38216 38218
all 38219
all 38220
spec 2304 1 6009
spec 2303 5 38222
spec 38221 51 38223
spec 38207 17 38224
spec 38186 1 38225
spec 2325 1 6009
spec 2324 5 38227
mp 2329 38228 6009
mp 38162 38226 38229
= 6536 70
spec 38151 17 6009
mp 38231 38232 8187
intro 38233
mp 38153 38230 38234
mp 2333 38235 6009
subst 1506 6347 17 6355 38236
intro 38237
mp 2334 6009 38238
= 70 1101
imp 38240 89
all 38241
imp 38242 89
imp 37302 38243
spec 351 17 38136
spec 38244 5 38245
mp 503 38246 6009
intro 38247
mp 2335 38239 38248
intro 38249
intro 38250
gen 38251
gen 38252
gen 38253
mp 2342 38149 38254
intro 38255
spec 97 5 6009
mp 2314 6009 38257
spec 97 1 6009
mp 97 6009 38259
spec 2306 1 6009
spec 2005 51 38261
imp 584 2327
spec 38263 1 6009
mp 503 38264 6009
mp 371 38265 6009
mp 1182 38262 38266
intro 38267
intro 38268
gen 38269
mp 2317 38260 38270
intro 38271
mp 2320 38258 38272
intro 38273
intro 38274
gen 38275
gen 38276
mp 2326 38256 38277
intro 38278
spec 92 5 6009
subst 1708 5 1 6009 38280
intro 38281
gen 38282
gen 38283
mp 2307 38279 38284
intro 38285
= 59 8346
imp 38287 89
all 38288
imp 38289 89
= 59 884
imp 38291 89
all 38292
imp 38293 89
= 59 16118
imp 38295 89
all 38296
imp 38297 89
= 59 8276
imp 38299 89
all 38300
imp 38301 89
imp 38302 371
imp 38298 38303
all 38304
imp 38305 89
imp 38294 38306
imp 38307 89
imp 38308 89
imp 38290 38309
imp 38310 89
imp 38311 89
all 38312
= 59 31648
imp 38314 89
all 38315
imp 38316 89
imp 38317 2063
all 38318
imp 38319 89
imp 371 38320
imp 38321 89
imp 38322 89
imp 38298 38323
imp 38324 89
imp 38325 89
all 38326
imp 38327 89
spec 2247 7664 6009
spec 38328 1573 38329
= 70 2562
imp 38331 89
all 38332
imp 38333 89
= 341 884
imp 38335 89
all 38336
imp 38337 89
= 341 8346
imp 38339 89
all 38340
imp 38341 89
mp 38308 6009 6009
intro 38343
intro 38344
mp 38310 6009 38345
intro 38346
dne 38347
mp 38305 6009 6009
intro 38349
intro 38350
mp 38307 38348 38351
intro 38352
dne 38353
spec 38304 17 38354
= 2285 2285
spec 38340 282 6009
refl 2285
law 38358
mp 38356 38357 38359
intro 38360
mp 38342 38355 38361
= 1397 1397
spec 38336 142 6009
refl 1397
law 38365
mp 38363 38364 38366
intro 38367
mp 38338 38362 38368
= 341 23292
imp 38370 89
all 38371
imp 38372 89
= 70 23292
imp 38374 89
all 38375
imp 38376 89
imp 1708 2358
imp 2088 38378
spec 7811 5 7812
spec 38379 2562 38380
= 341 8276
imp 38382 89
all 38383
imp 38384 89
= 341 16118
imp 38386 89
all 38387
imp 38388 89
= 59 31261
imp 38390 89
all 38391
imp 38392 89
imp 38393 503
imp 38317 38394
= 70 8276
imp 38396 89
all 38397
imp 38398 89
all 38395
imp 38400 89
imp 38399 38401
= 70 16118
imp 38403 89
all 38404
imp 38405 89
imp 38402 89
imp 38407 89
imp 38406 38408
mp 38407 6009 6009
intro 38410
intro 38411
mp 38409 6009 38412
intro 38413
dne 38414
mp 38400 6009 6009
intro 38416
intro 38417
mp 38402 38415 38418
intro 38419
dne 38420
spec 38395 17 38421
mp 38389 38422 6009
mp 38385 38423 6009
mp 345 38381 38424
= 59 31229
imp 38426 89
all 38427
imp 38428 89
* 13032 1
= 38430 924
imp 38431 89
all 38432
imp 38433 89
imp 1506 38434
= 29012 971
imp 38436 89
all 38437
imp 38438 89
imp 1506 38439
all 38440
spec 2256 127 6009
spec 38441 1 38442
spec 38435 142 38443
imp 6468 2275
imp 6640 38445
= 926 599
imp 38447 89
all 38448
imp 38449 89
all 38446
imp 38451 89
imp 38450 38452
= 926 606
imp 38454 89
all 38455
imp 38456 89
imp 38453 89
imp 38458 89
imp 38457 38459
mp 38458 6009 6009
intro 38461
intro 38462
mp 38460 6009 38463
intro 38464
dne 38465
mp 38451 6009 6009
intro 38467
intro 38468
mp 38453 38466 38469
intro 38470
dne 38471
spec 38446 1 38472
* 1101 1
= 38474 16118
imp 38475 89
all 38476
imp 38477 89
imp 3150 89
imp 38434 1506
imp 38479 38480
imp 13452 89
imp 38439 1506
imp 38482 38483
all 38484
spec 2262 127 6009
spec 38485 1 38486
spec 38481 599 38487
mp 12437 38488 6009
mp 38406 6009 6009
intro 38490
intro 38491
mp 38409 6009 38492
intro 38493
dne 38494
subst 38317 5 341 7687 38495
mp 38478 38489 38496
mp 6468 38473 38497
= 38474 8276
imp 38499 89
all 38500
imp 38501 89
spec 38481 282 38487
mp 12437 38503 6009
mp 38399 6009 6009
intro 38505
intro 38506
mp 38402 38415 38507
intro 38508
dne 38509
subst 38393 5 341 7687 38510
mp 38502 38504 38511
mp 2275 38498 38512
mp 455 38444 38513
subst 38429 341 5 6009 38514
mp 38377 38425 38515
mp 38373 6009 38516
intro 38517
gen 38518
mp 1707 38369 38519
intro 38520
dne 38521
mp 38334 6009 38522
intro 38523
gen 38524
mp 38313 38330 38525
intro 38526
dne 38527
mp 2297 6009 38528
intro 38529
= 1 1399
= 1244 0
subst 1606 5 0 6009 8580
spec 49 17 6009
subst 38532 0 5 38533 38534
subst 38531 13309 0 38535 18685
spec 102 1 6009
subst 1506 0 13309 38536 38537
mp 2297 6009 38538
intro 38539
mp 1804 38530 38540
intro 38541
dne 38542
intro 38543
intro 38544
intro 38545
gen 38546
gen 38547
gen 38548
gen 38549
gen 38550
mp 2305 38286 38551
intro 38552
= 142 208
imp 38554 89
all 38555
spec 213 127 6009
mp 12437 38557 6009
* 161 282
= 38559 1
* 2154 5
* 1461 17
= 38562 1
spec 14435 17 14436
subst 38563 161 1397 38564 6009
* 5 2562
= 1 38562
* 2562 5
* 23292 17
= 38569 1
* 127 7664
* 142 2285
= 38572 1
* 1573 142
spec 37476 142 37477
* 163 142
= 38559 14434
refl 38576
law 38578
subst 38577 163 1573 13291 38579
= 1 38559
spec 37487 142 37488
subst 38581 38576 38571 38582 38579
subst 38573 38576 38574 38580 38583
subst 38573 38574 38566 38575 38584
* 127 1101
* 142 13032
= 38587 1103
spec 14435 5 14436
refl 38586
law 38590
subst 38588 1101 7664 38589 38591
* 23292 1
* 142 926
= 38593 38594
spec 31717 142 31718
spec 38595 5 38596
subst 38570 38586 38571 38592 38597
subst 38570 38571 38566 38585 38598
= 38562 6536
spec 14435 127 14436
refl 38561
law 38602
subst 38600 2154 2562 38601 38603
subst 38563 38568 38566 38599 38604
subst 38567 38561 38566 38605 38603
subst 38560 38574 38566 38575 38580
subst 38560 38566 38561 38606 38607
subst 38560 38561 1397 38565 38608
subst 37449 142 208 6009 38609
mp 37434 37447 38610
mp 37432 6009 38611
intro 38612
gen 38613
mp 38556 38558 38614
intro 38615
dne 38616
mp 1503 37419 38617
intro 38618
mp 345 6009 38619
intro 38620
gen 38621
mp 2252 6009 38622
intro 38623
dne 38624
intro 38625
intro 38626
gen 38627
gen 38628
gen 38629
mp 2263 38553 38630
intro 38631
* 2154 1
= 38633 161
imp 38634 89
all 38635
imp 38636 89
spec 38635 1 6009
= 38561 1
* 127 70
* 142 163
= 38641 1103
refl 38640
law 38643
subst 38642 70 5 6009 38644
* 1 1399
= 1 38641
= 38641 1
* 127 6536
* 142 1573
= 38650 1
* 1 436
* 5 2154
= 38653 59
refl 38652
law 38655
subst 38654 436 1399 23379 38656
* 1244 17
spec 13297 17 13299
* 341 17
* 1101 127
= 38661 1244
refl 38660
law 38663
subst 38662 341 1244 7678 38664
= 1 38661
* 142 59
= 38474 38667
spec 31717 1 31718
spec 38668 17 38669
subst 38666 38660 38649 38670 38664
subst 38651 38660 38658 38665 38671
subst 38651 38658 38652 38659 38672
subst 38651 38652 38646 38657 38673
subst 38642 70 6536 8184 38644
subst 38648 38649 38646 38674 38675
subst 38647 38640 38646 38676 38644
= 38568 1
* 17 1244
= 38571 1
* 6536 127
* 1573 1
* 5 341
= 38682 38683
spec 85 17 13298
spec 38684 127 38685
* 70 127
= 38576 7651
refl 38687
law 38689
subst 38688 70 6536 8184 38690
= 1 38576
all 38668
spec 86 17 6009
spec 38693 1 38694
spec 23398 127 38695
subst 38692 38687 38679 38696 38690
subst 38680 38687 38681 38691 38697
subst 38680 38681 38646 38686 38698
= 38586 341
refl 29035
law 38701
subst 38700 341 1244 7678 38702
* 2562 1
* 127 1103
= 38704 38705
spec 38693 127 38694
spec 38706 1 38707
subst 38678 29035 38679 38703 38708
subst 38678 38679 38646 38699 38709
= 38561 64
refl 2249
law 38712
subst 38711 436 1399 23379 38713
subst 38639 29034 38646 38710 38714
subst 38639 38646 38640 38677 38715
subst 38639 38640 163 38645 38716
mp 2250 38638 38717
intro 38718
mp 38637 6009 38719
intro 38720
gen 38721
mp 1505 6009 38722
intro 38723
dne 38724
intro 38725
gen 38726
gen 38727
gen 38728
mp 2257 38632 38729
intro 38730
imp 455 2063
all 38732
imp 38733 89
imp 371 38734
imp 38735 89
imp 38736 89
imp 584 38737
imp 38738 89
imp 38739 89
all 38740
imp 38741 89
imp 11377 38742
imp 12734 2242
all 38744
spec 2245 5 6009
spec 38745 5 38746
spec 38743 1 38747
mp 5692 38748 12715
gen 38749
gen 38750
mp 2248 38731 38751
intro 38752
imp 27283 2242
all 38754
all 38755
imp 2245 38756
all 38757
imp 14717 2242
all 38759
all 38760
ind 2245
imp 503 2016
all 38763
imp 38764 89
imp 92 38765
imp 38766 89
imp 38767 89
imp 371 38768
imp 38769 89
spec 2240 1 6009
= 70 17
imp 38772 89
all 38773
imp 38774 89
imp 503 503
imp 371 38776
all 38777
imp 38778 89
imp 38775 38779
imp 38780 89
imp 38781 89
imp 1506 38782
imp 38783 89
spec 1699 5 6009
mp 14717 38785 6009
subst 1606 5 0 38786 8580
spec 2024 1 6009
subst 38784 0 5 38787 38788
mp 38770 38771 38789
intro 38790
intro 38791
gen 38792
gen 38793
mp 38761 38762 38794
imp 2026 1782
= 2028 17
imp 38797 89
all 38798
imp 38799 89
imp 38800 89
imp 510 38801
imp 38802 89
imp 580 38803
imp 38804 89
imp 38796 38805
imp 38806 89
imp 38807 89
all 38808
spec 2061 1 6009
spec 2060 5 38810
imp 2233 89
all 38812
imp 38813 89
imp 2111 89
all 38815
imp 27494 2242
imp 25988 2242
all 38818
spec 38819 1 6009
spec 38817 17 38820
spec 354 127 26925
imp 722 201
imp 2213 38823
spec 12593 17 12594
spec 38824 386 38825
mp 38804 6009 6009
intro 38827
intro 38828
mp 38806 6009 38829
intro 38830
dne 38831
= 0 17
imp 38833 89
spec 12664 17 12665
spec 112 17 6009
mp 34003 38835 38836
subst 206 0 17 6009 12670
mp 2026 6009 38838
intro 38839
mp 38834 38837 38840
mp 580 38832 38841
mp 510 6009 6009
intro 38843
intro 38844
mp 38802 38842 38845
intro 38846
dne 38847
mp 510 38826 38848
mp 27435 38849 6009
mp 10534 38822 38850
mp 451 38821 38851
imp 2275 2095
all 38853
imp 38854 89
imp 584 38855
imp 38856 89
imp 38857 89
imp 455 38858
imp 38859 89
imp 38860 89
all 38861
imp 38862 89
spec 38861 1 6009
imp 3150 27975
+ 926 127
= 38866 142
imp 38867 89
all 38868
imp 38869 89
imp 38870 89
imp 2153 38871
imp 38872 89
imp 13756 38873
imp 38874 89
imp 38865 38875
imp 38876 89
imp 2275 371
imp 584 38878
all 38879
imp 38880 89
imp 455 38881
imp 38882 89
imp 38883 89
imp 503 38884
imp 38885 89
imp 38886 38860
imp 38877 38887
= 5 142
imp 13452 38889
+ 973 17
= 38891 282
imp 38892 89
all 38893
imp 38894 89
imp 38895 89
imp 770 38896
imp 38897 89
imp 6545 38898
imp 38899 89
imp 38890 38900
imp 38901 89
imp 6468 371
imp 503 38903
all 38904
imp 38905 89
imp 2275 38906
imp 38907 89
imp 38908 89
imp 371 38909
imp 38910 89
imp 6468 38878
all 38912
imp 38913 89
imp 455 38914
imp 38915 89
imp 38916 89
imp 2275 38917
imp 38918 89
imp 38911 38919
imp 38902 38920
all 38921
imp 13505 2208
+ 1020 17
= 38924 127
imp 38925 89
all 38926
imp 38927 89
imp 38928 89
imp 1213 38929
imp 38930 89
imp 7329 38931
imp 38932 89
imp 38923 38933
imp 38934 89
imp 6640 371
imp 503 38936
all 38937
imp 38938 89
imp 6468 38939
imp 38940 89
imp 38941 89
imp 371 38942
imp 38943 89
imp 6640 2072
all 38945
imp 38946 89
imp 503 38947
imp 38948 89
imp 38949 89
imp 6468 38950
imp 38951 89
imp 38944 38952
imp 38935 38953
all 38954
all 38955
spec 2238 127 6009
spec 38956 17 38957
spec 38922 5 38958
spec 38888 1 38959
mp 2225 38960 6009
mp 2111 38961 6009
mp 2233 38864 38962
intro 38963
mp 38863 6009 38964
intro 38965
gen 38966
mp 38816 38852 38967
intro 38968
dne 38969
mp 38814 6009 38970
intro 38971
gen 38972
mp 38809 38811 38973
intro 38974
dne 38975
mp 2242 6009 38976
intro 38977
subst 38784 0 5 38533 38788
mp 38770 38771 38979
intro 38980
mp 2242 6009 38981
intro 38982
mp 1804 38978 38983
intro 38984
dne 38985
intro 38986
gen 38987
gen 38988
intro 38989
gen 38990
mp 38758 38795 38991
mp 2246 38753 38992
intro 38993
imp 455 38878
all 38995
imp 38996 89
imp 455 38997
imp 38998 89
imp 38999 89
imp 584 39000
imp 39001 89
imp 39002 38860
imp 2275 2063
all 39004
imp 39005 89
imp 371 39006
imp 39007 89
imp 39008 89
imp 455 39009
imp 39010 89
imp 503 38878
all 39012
imp 39013 89
imp 455 39014
imp 39015 89
imp 39016 89
imp 371 39017
imp 39018 89
imp 39011 39019
all 39020
spec 2083 17 6009
spec 39021 127 39022
spec 39003 1 39023
= 1079 8911
imp 39025 89
all 39026
imp 39027 89
imp 39028 89
all 39029
imp 39030 89
= 8624 8237
imp 39032 89
all 39033
imp 39034 89
imp 39035 89
all 39036
imp 39037 89
imp 38886 39002
imp 39038 39039
imp 455 38903
all 39041
imp 39042 89
imp 2275 39043
imp 39044 89
imp 39045 89
imp 584 39046
imp 39047 89
imp 39048 38911
imp 8657 39049
all 39050
imp 584 38936
all 39052
imp 39053 89
imp 6468 39054
imp 39055 89
imp 39056 89
imp 503 39057
imp 39058 89
imp 39059 38944
imp 8143 39060
all 39061
all 39062
spec 2116 127 6009
spec 39063 5 39064
spec 39051 17 39065
spec 39040 1 39066
imp 3150 1626
+ 926 5
= 39069 142
imp 39070 89
all 39071
imp 39072 89
imp 39073 89
imp 2163 39074
imp 39075 89
imp 13756 39076
imp 39077 89
imp 39068 39078
imp 39079 89
imp 39080 8244
imp 1803 5662
= 2046 282
imp 39083 89
all 39084
imp 39085 89
imp 39086 89
imp 466 39087
imp 39088 89
imp 328 39089
imp 39090 89
imp 39082 39091
imp 39092 89
= 1386 35781
imp 39094 89
all 39095
imp 39096 89
imp 39097 89
all 39098
imp 39099 89
imp 39093 39100
all 39101
spec 2205 17 6009
spec 39102 127 39103
spec 39081 5 39104
mp 2225 39105 6009
mp 39031 39067 39106
mp 2111 39107 6009
mp 2103 39024 39108
intro 39109
intro 39110
gen 39111
gen 39112
gen 39113
gen 39114
mp 2239 38994 39115
intro 39116
imp 2026 206
+ 163 1
= 39119 142
imp 39120 89
imp 2122 39121
imp 39122 89
imp 39123 89
all 39124
imp 39125 89
imp 580 39126
imp 39127 89
imp 39118 39128
imp 39129 89
imp 39130 89
all 39131
= 1056 282
imp 39133 89
imp 510 39134
imp 39135 89
imp 39136 89
all 39137
imp 39138 89
imp 328 39139
imp 39140 89
imp 2140 39141
imp 39142 89
imp 39143 89
all 39144
imp 39145 89
spec 2148 17 6009
spec 39146 5 39147
+ 282 1103
= 1102 39149
imp 39150 89
all 39151
imp 39152 89
imp 39153 89
all 39154
imp 39155 89
spec 39154 1 6009
+ 5 70
* 17 0
+ 127 39159
= 39158 39160
spec 2197 0 6009
= 1386 1
+ 163 17
= 39164 1
+ 142 19319
= 1 39166
= 39166 1
= 39166 143
mul0 17
law 39170
refl 39160
law 39172
subst 39169 39159 0 39171 39173
subst 39168 8884 127 10368 39174
subst 39167 39160 127 39175 39173
imp 2026 36763
+ 341 17
= 39178 142
imp 39179 89
all 39180
imp 39181 89
imp 39182 89
imp 827 39183
imp 39184 89
imp 580 39185
imp 39186 89
imp 39177 39187
imp 39188 89
imp 2207 1803
= 162 282
imp 39191 89
imp 2163 39192
imp 39193 89
imp 39194 89
all 39195
imp 39196 89
imp 447 39197
imp 39198 89
imp 39190 39199
imp 39200 89
imp 2207 5662
+ 1103 5
= 39203 282
imp 39204 89
all 39205
imp 39206 89
imp 39207 89
imp 2122 39208
imp 39209 89
imp 447 39210
imp 39211 89
imp 39202 39212
imp 39213 89
imp 39214 39120
imp 39201 39215
imp 3150 1803
+ 13032 1
= 39218 599
imp 39219 89
imp 3999 39220
imp 39221 89
imp 39222 89
all 39223
imp 39224 89
imp 13756 39225
imp 39226 89
imp 39217 39227
imp 39228 89
imp 3150 2459
= 39069 599
imp 39231 89
all 39232
imp 39233 89
imp 39234 89
imp 2163 39235
imp 39236 89
imp 13756 39237
imp 39238 89
imp 39230 39239
imp 39240 89
imp 39241 2165
imp 39229 39242
all 39243
= 2123 606
imp 39245 89
imp 2122 39246
imp 39247 89
imp 39248 89
all 39249
imp 39250 89
imp 580 39251
imp 39252 89
imp 2118 39253
imp 39254 89
imp 2026 6469
= 2028 606
imp 39257 89
all 39258
imp 39259 89
imp 39260 89
imp 510 39261
imp 39262 89
imp 580 39263
imp 39264 89
imp 39256 39265
imp 39266 89
= 1056 599
imp 39267 39268
imp 39255 39269
all 39270
all 39271
spec 2193 127 6009
spec 39272 17 39273
spec 39244 1 39274
spec 39216 5 39275
mp 39130 39276 6009
mp 39189 39277 6009
subst 39165 127 39160 39176 39278
+ 6536 5
= 1 39164
= 39164 42
refl 2046
law 39283
subst 39282 70 6536 8184 39284
subst 39281 2046 39280 39285 39284
+ 5 6536
spec 8323 6536 8324
= 1386 25
refl 39158
law 39290
subst 39289 70 6536 8184 39291
subst 39163 39287 39280 39288 39292
subst 39163 39280 2046 39286 39293
subst 39163 2046 39160 39279 39294
mp 39161 39162 39295
intro 39296
mp 2199 39157 39297
intro 39298
mp 39156 6009 39299
intro 39300
gen 39301
mp 39132 39148 39302
intro 39303
dne 39304
intro 39305
gen 39306
gen 39307
gen 39308
mp 2206 39117 39309
intro 39310
imp 2207 2026
+ 2154 1
= 39313 282
imp 39314 89
imp 2163 39315
imp 39316 89
imp 39317 89
all 39318
imp 39319 89
imp 447 39320
imp 39321 89
imp 39312 39322
imp 39323 89
imp 39214 2127
imp 39324 39325
imp 447 39326
imp 39241 2168
imp 39229 39328
imp 13756 39329
all 39330
imp 39268 89
imp 510 39332
imp 39333 89
imp 39267 39334
imp 39255 39335
imp 580 39336
all 39337
all 39338
spec 2187 127 6009
spec 39339 17 39340
spec 39331 5 39341
spec 39327 1 39342
mp 580 39343 38841
mp 2134 39344 6009
mp 2039 39345 6009
mp 1057 6009 6009
intro 39347
intro 39348
mp 1059 39346 39349
intro 39350
dne 39351
mp 1057 6009 39352
intro 39353
= 532 1
mp 2027 6009 6009
intro 39356
intro 39357
mp 2038 6009 39358
intro 39359
dne 39360
mp 2026 39361 6009
spec 3 1 6009
= 532 13
= 436 1
* 0 5
spec 49 5 6009
= 436 6536
subst 39368 17 0 6009 38129
subst 39365 39366 0 39367 39369
refl 1056
law 39371
subst 39364 69 0 39370 39372
subst 39355 2 1 39363 39373
subst 39355 1 127 39362 39374
mp 1057 6009 39375
intro 39376
mp 2258 39354 39377
intro 39378
dne 39379
intro 39380
intro 39381
gen 39382
gen 39383
gen 39384
gen 39385
mp 2194 39311 39386
intro 39387
mp 2131 6009 6009
intro 39389
intro 39390
mp 2133 6009 39391
intro 39392
dne 39393
mp 580 39394 6009
= 532 142
imp 39396 89
imp 2213 39397
imp 39398 89
= 2214 282
imp 39400 89
all 39401
imp 39402 89
imp 39403 89
imp 2213 39404
imp 39405 89
imp 2153 39401
imp 39407 89
+ 1461 1
= 39409 599
imp 39410 89
imp 3999 39411
imp 39412 89
imp 2397 6814
+ 2154 5
= 39415 282
imp 39416 89
imp 598 39417
imp 39418 89
= 752 599
imp 39420 89
all 39421
imp 39422 89
+ 1461 17
= 39424 599
imp 39425 89
imp 39423 39426
imp 39427 89
+ 924 1
= 39429 599
imp 39430 89
imp 3999 39431
imp 39432 89
= 142 5
imp 39434 2171
imp 39435 89
imp 39433 39436
imp 39428 39437
= 649 606
imp 39439 89
all 39440
imp 39441 89
+ 23286 127
= 39443 606
imp 39444 89
imp 39442 39445
imp 39446 89
+ 971 1
= 39448 606
imp 39449 89
imp 4391 39450
imp 39451 89
imp 33239 27977
imp 39453 89
imp 39452 39454
imp 39447 39455
all 39456
+ 1453 17
= 39458 777
imp 39459 89
imp 12867 39460
imp 39461 89
+ 1018 1
= 39463 777
imp 39464 89
imp 10567 39465
imp 39466 89
= 599 5
imp 39468 2171
imp 39469 89
imp 39467 39470
imp 39462 39471
all 39472
all 39473
+ 37035 17
= 39475 810
imp 39476 89
imp 12911 39477
imp 39478 89
+ 6028 1
= 39480 810
imp 39481 89
imp 10571 39482
imp 39483 89
imp 39484 2173
imp 39479 39485
all 39486
all 39487
all 39488
= 2155 2366
imp 39490 89
imp 2153 39491
imp 39492 89
= 2164 2366
imp 39494 89
imp 2163 39495
imp 39496 89
imp 39497 2173
imp 39493 39498
all 39499
all 39500
all 39501
all 39502
spec 2180 282 6009
spec 39503 142 39504
spec 39489 127 39505
spec 39474 5 39506
spec 39457 1 39507
spec 39438 17 39508
mp 39419 39509 6009
mp 39408 39510 6009
mp 2208 6009 6009
intro 39512
intro 39513
mp 39414 39511 39514
intro 39515
dne 39516
subst 39413 5 17 39517 6009
intro 39518
mp 2153 6009 6009
mp 39400 39520 6009
intro 39521
mp 39408 39519 39522
mp 2159 6009 39523
intro 39524
gen 39525
mp 39402 6009 39526
intro 39527
dne 39528
intro 39529
mp 39403 6009 6009
intro 39531
intro 39532
mp 39405 6009 39533
intro 39534
dne 39535
mp 39403 39530 39536
intro 39537
mp 2213 6009 6009
intro 39539
intro 39540
mp 39405 6009 39541
intro 39542
dne 39543
mp 2213 39538 39544
intro 39545
imp 2207 38889
imp 447 39406
imp 39548 89
imp 39547 39549
mp 39548 6009 6009
intro 39551
intro 39552
mp 39550 6009 39553
intro 39554
dne 39555
mp 447 39556 6009
mp 39406 39546 39557
intro 39558
mp 2124 6009 6009
intro 39560
intro 39561
mp 2126 6009 39562
intro 39563
dne 39564
mp 2124 39559 39565
intro 39566
mp 2122 6009 6009
intro 39568
intro 39569
mp 2126 6009 39570
intro 39571
dne 39572
mp 2122 39567 39573
intro 39574
mp 2127 39575 6009
mp 39399 6009 39576
intro 39577
gen 39578
mp 2129 39395 39579
intro 39580
dne 39581
intro 39582
intro 39583
intro 39584
gen 39585
gen 39586
gen 39587
gen 39588
mp 2188 39388 39589
intro 39590
= 282 208
imp 39592 89
all 39593
spec 425 142 6009
imp 26854 332
imp 12200 39596
spec 7703 183 7704
spec 39597 142 39598
imp 112 323
spec 190 0 6009
spec 39600 17 39601
mp 34003 39602 38836
mp 29738 39599 39603
intro 39520
intro 39605
mp 2158 6009 39606
intro 39607
dne 39608
mp 2153 39604 39609
mp 13756 39595 39610
imp 2169 89
imp 18495 39612
imp 39613 89
= 649 6
imp 39615 89
all 39616
imp 39617 89
* 208 142
+ 39619 127
= 39620 599
imp 39621 89
imp 39618 39622
imp 39623 89
* 208 17
+ 39625 5
= 39626 599
imp 39627 89
imp 188 39628
imp 39629 89
imp 6562 89
all 39631
imp 39632 89
imp 39633 10155
imp 12965 39634
spec 229 142 6009
spec 39635 17 39636
= 752 183
imp 39638 89
all 39639
imp 39640 89
* 6 127
+ 39642 17
= 39643 606
+ 58 142
= 39645 606
imp 39646 451
imp 39644 39647
imp 39641 39648
+ 2670 127
= 39650 777
+ 3393 282
= 39652 777
imp 39653 219
imp 39651 39654
imp 3859 39655
all 39656
+ 8279 142
= 39658 810
= 674 810
imp 39660 219
imp 39659 39661
imp 3531 39662
all 39663
all 39664
= 656 2366
= 659 2366
imp 39667 219
imp 39666 39668
imp 654 39669
all 39670
all 39671
all 39672
= 656 2726
= 659 2726
imp 39675 219
imp 39674 39676
imp 654 39677
all 39678
all 39679
all 39680
all 39681
spec 668 599 6009
spec 39682 1 39683
spec 39673 5 39684
spec 39665 127 39685
spec 39657 17 39686
spec 39649 142 39687
mp 188 39688 6009
mp 39627 39689 6009
mp 39621 39690 6009
mp 12771 39637 39691
= 2474 183
imp 39693 89
all 39694
imp 39695 89
* 6 282
+ 39697 142
= 39698 606
+ 58 17
= 39700 606
imp 39701 39633
imp 39699 39702
imp 39696 39703
= 4952 386
imp 39705 89
all 39706
imp 39707 89
+ 2670 282
= 39709 777
+ 3393 127
= 39711 777
imp 39712 219
imp 39710 39713
imp 39708 39714
all 39715
= 3145 648
imp 39717 89
all 39718
imp 39719 89
+ 8279 599
= 39721 810
imp 39722 39661
imp 39720 39723
all 39724
all 39725
spec 39673 127 39684
spec 39726 5 39727
spec 39716 142 39728
spec 39704 17 39729
mp 39618 39730 6009
mp 39621 39731 6009
mp 39627 39732 6009
mp 11488 39692 39733
mp 18495 6009 39734
+ 39619 5
= 39620 39736
= 10358 42
imp 39738 18495
spec 33241 5 33242
spec 39739 39619 39740
= 39698 1
= 39643 39700
subst 2459 142 17 39734 10344
refl 39626
law 39745
subst 39743 17 142 39744 39746
= 1 39643
subst 39748 39626 599 6009 39746
subst 7658 39626 39736 39747 39749
subst 39742 599 39736 39750 6009
mp 39737 39741 39751
mp 2169 39735 39752
intro 39753
intro 39754
mp 39627 6009 6009
intro 39756
intro 39757
mp 39629 6009 39758
intro 39759
dne 39760
mp 39627 39755 39761
intro 39762
mp 188 6009 6009
intro 39764
intro 39765
mp 39629 6009 39766
intro 39767
dne 39768
mp 188 39763 39769
intro 39770
+ 1244 17
= 39772 606
imp 39773 89
imp 12590 39774
imp 39775 89
subst 39776 282 208 6009 6009
mp 39630 39771 39777
intro 39778
mp 39621 6009 6009
intro 39780
intro 39781
mp 39623 6009 39782
intro 39783
dne 39784
mp 39621 39779 39785
intro 39786
mp 39618 6009 6009
intro 39788
intro 39789
mp 39623 6009 39790
intro 39791
dne 39792
mp 39618 39787 39793
intro 39794
+ 14434 142
= 39796 606
imp 39797 89
imp 12158 39798
imp 39799 89
subst 39800 282 208 6009 6009
mp 39624 39795 39801
mp 39614 6009 39802
intro 39803
gen 39804
mp 39594 39611 39805
intro 39806
dne 39807
intro 39808
intro 39809
gen 39810
gen 39811
gen 39812
gen 39813
gen 39814
gen 39815
mp 2181 39591 39816
intro 39817
= 1056 142
imp 39819 89
imp 510 39820
imp 39821 89
imp 39822 89
all 39823
imp 39824 89
imp 39825 89
all 39826
imp 39827 89
imp 332 39828
spec 1068 5 6009
spec 39829 1 39830
mp 332 39831 27384
imp 39132 89
imp 2207 206
imp 2168 89
all 39835
imp 39836 89
imp 447 39837
imp 39838 89
imp 39834 39839
imp 39840 89
imp 39841 89
all 39842
imp 39843 89
spec 39842 5 6009
imp 2127 39324
imp 2168 39229
all 39847
imp 39334 39255
all 39849
all 39850
spec 2138 127 6009
spec 39851 17 39852
spec 39848 5 39853
spec 39846 1 39854
mp 1060 39855 6009
mp 2134 39845 39856
intro 39857
mp 39844 6009 39858
intro 39859
gen 39860
mp 1062 6009 39861
intro 39862
dne 39863
mp 39833 6009 39864
intro 39865
gen 39866
mp 1065 39832 39867
intro 39868
dne 39869
mp 2147 6009 39870
intro 39871
imp 206 2920
+ 2601 1
= 39874 17
imp 39875 89
imp 466 39876
imp 39877 89
imp 39878 89
all 39879
imp 39880 89
imp 332 39881
imp 39882 89
imp 39873 39883
imp 39884 89
spec 2145 0 6009
mp 39873 6009 35294
spec 12480 1 12481
mp 332 39888 6009
mp 12478 39889 27413
intro 39890
dne 39891
intro 39892
mp 39882 39887 39893
intro 39894
mp 39885 39886 39895
intro 39896
mp 2147 6009 39897
intro 39898
mp 207 39872 39899
intro 39900
dne 39901
gen 39902
gen 39903
mp 2149 39818 39904
intro 39905
spec 12480 17 12481
= 319 183
imp 39908 89
all 39909
imp 39910 89
imp 201 332
imp 39911 39912
spec 7703 208 7704
spec 39913 17 39914
spec 39600 1 39601
mp 112 39916 27379
mp 323 39915 39917
mp 1059 6009 38845
intro 39919
dne 39920
mp 510 39918 39921
mp 580 39907 39922
subst 1626 17 0 6009 7143
mp 38833 39923 39924
intro 39925
dne 39926
intro 39927
mp 2118 6009 39928
spec 2128 1 6009
mp 1060 39930 6009
intro 39931
intro 39932
mp 2131 39929 39933
intro 39934
intro 39935
gen 39936
gen 39937
gen 39938
gen 39939
mp 2139 39906 39940
intro 39941
+ 127 69
+ 0 70
= 39943 39944
imp 39945 89
all 39946
imp 39947 89
imp 39948 89
all 39949
imp 39950 89
spec 1728 1 6009
spec 1727 5 39952
= 35748 39944
imp 39954 89
all 39955
imp 39956 89
imp 39957 89
all 39958
imp 39959 89
= 39943 2578
imp 39961 89
all 39962
imp 39963 89
imp 39964 89
all 39965
imp 39966 89
+ 142 163
= 39968 35764
imp 39969 89
all 39970
imp 39971 89
imp 39972 89
all 39973
imp 39974 89
= 39968 1387
imp 39976 89
all 39977
imp 39978 89
imp 39979 89
all 39980
imp 39981 89
imp 35763 39982
imp 39975 39983
+ 282 1101
= 39985 1113
imp 39986 89
all 39987
imp 39988 89
imp 39989 89
all 39990
imp 39991 89
= 39985 1104
imp 39993 89
all 39994
imp 39995 89
imp 39996 89
all 39997
imp 39998 89
imp 1111 39999
imp 39992 40000
all 40001
spec 1099 1 6009
spec 1098 5 40003
spec 40002 17 40004
spec 39984 0 40005
+ 127 70
= 35748 40007
imp 40008 89
all 40009
imp 40010 89
imp 40011 89
all 40012
imp 40013 89
spec 35772 5 35774
imp 36234 35763
imp 6788 40016
= 341 599
imp 40018 89
all 40019
imp 40020 89
imp 8666 1111
imp 40021 40022
all 40023
spec 2093 1 6009
spec 2092 127 40025
spec 40024 17 40026
spec 40017 5 40027
mp 2100 6009 6009
intro 40029
intro 40030
mp 2102 6009 40031
intro 40032
dne 40033
mp 584 6009 6009
intro 40035
intro 40036
mp 2099 40034 40037
intro 40038
dne 40039
mp 584 40028 40040
mp 1078 40041 6009
mp 40014 40015 40042
mp 39967 40006 40043
spec 1746 1 6009
spec 1745 17 40045
mp 2102 6009 37878
intro 40047
dne 40048
mp 503 40046 40049
mp 39960 40044 40050
mp 39951 39953 40051
mp 371 6009 40052
mp 584 6009 40040
imp 2275 503
imp 455 40055
all 40056
imp 40057 89
imp 6788 40058
imp 40059 89
imp 40060 89
imp 37302 40061
mp 40060 6009 6009
intro 40063
intro 40064
mp 40062 6009 40065
intro 40066
dne 40067
mp 40057 6009 6009
intro 40069
intro 40070
mp 40059 40068 40071
intro 40072
dne 40073
spec 40056 1 40074
= 2577 39944
imp 40076 89
all 40077
imp 40078 89
imp 40079 89
all 40080
imp 40081 89
spec 1727 127 39952
= 36018 1387
imp 40084 89
all 40085
imp 40086 89
imp 40087 89
all 40088
imp 40089 89
imp 35763 40090
imp 36025 40091
= 36030 1113
imp 40093 89
all 40094
imp 40095 89
imp 40096 89
all 40097
imp 40098 89
= 36030 1104
imp 40100 89
all 40101
imp 40102 89
imp 40103 89
all 40104
imp 40105 89
imp 1111 40106
imp 40099 40107
all 40108
spec 1098 127 40003
spec 40109 17 40110
spec 40092 0 40111
imp 8673 35763
imp 37283 40113
imp 8685 1111
imp 37289 40115
all 40116
spec 2092 142 40025
spec 40117 17 40118
spec 40114 127 40119
mp 455 40120 6009
= 14993 8659
imp 40122 89
all 40123
imp 40124 89
imp 40125 89
all 40126
imp 40127 89
= 1019 8945
imp 40129 89
all 40130
imp 40131 89
imp 40132 89
all 40133
imp 40134 89
imp 40128 40135
= 6029 8136
imp 40137 89
all 40138
imp 40139 89
imp 40140 89
all 40141
imp 40142 89
imp 8685 40143
all 40144
spec 1123 142 6009
spec 40145 127 40146
spec 40136 17 40147
mp 1421 40148 6009
mp 39038 40121 40149
mp 35755 35775 40150
mp 2585 40112 40151
mp 503 40046 6009
mp 39960 40152 40153
mp 40082 40083 40154
mp 584 40075 40155
mp 455 40156 6009
intro 40157
intro 40158
gen 40159
mp 2105 40054 40160
intro 40161
mp 2108 40053 40162
intro 40163
intro 40164
intro 40165
gen 40166
gen 40167
gen 40168
gen 40169
mp 2117 39942 40170
intro 40171
+ 142 1020
= 8650 40173
imp 40174 89
all 40175
imp 40176 89
imp 40177 89
all 40178
imp 40179 89
= 10043 10382
imp 40181 89
all 40182
imp 40183 89
imp 40184 89
all 40185
imp 40186 89
+ 282 28971
= 40188 40173
imp 40189 89
all 40190
imp 40191 89
spec 40185 69 6009
+ 142 29648
+ 127 29013
= 40194 40195
spec 40190 70 6009
= 40188 1
* 13043 5
+ 142 40199
* 20508 17
+ 282 40201
= 40202 1
+ 127 29012
* 20508 5
+ 142 40205
= 40206 1
* 1 28998
+ 40208 127
* 606 163
+ 142 40210
= 1 40211
= 40211 1
+ 127 40208
spec 10359 40208 10360
= 40211 143
= 40210 1
* 599 6536
* 606 1573
= 40219 1
* 1 13043
* 5 20508
= 40222 59
refl 40221
law 40224
subst 40223 13043 28998 29613 40225
* 28990 17
spec 32167 17 32168
* 973 17
* 1018 127
= 40230 1244
refl 40229
law 40232
subst 40231 973 28990 31991 40233
= 1 40230
spec 29017 17 32178
subst 40235 40229 40218 40236 40233
subst 40220 40229 40227 40234 40237
subst 40220 40227 40221 40228 40238
subst 40220 40221 40208 40226 40239
= 40210 1020
refl 29013
law 40242
subst 40241 70 6536 8184 40243
subst 40217 40218 40208 40240 40244
refl 40195
law 40246
subst 40216 29013 40208 40245 40247
subst 40213 40214 40209 40215 40248
subst 40212 40195 40209 40249 40247
= 40206 143
= 40205 1
* 8377 5
= 40253 1
* 17 28990
* 127 845
= 40256 1
* 6536 599
spec 38684 599 38685
* 70 599
* 163 606
= 40261 16169
refl 40260
law 40263
subst 40262 70 6536 8184 40264
= 1 40261
spec 23398 599 38695
subst 40266 40260 40255 40267 40264
subst 40257 40260 40258 40265 40268
subst 40257 40258 40208 40259 40269
* 127 1018
= 40271 341
refl 29000
law 40273
subst 40272 973 28990 31991 40274
* 8377 1
* 127 1020
= 40276 40277
spec 38693 599 38694
spec 40278 1 40279
subst 40254 29000 40255 40275 40280
subst 40254 40255 40208 40270 40281
= 40205 64
refl 29012
law 40284
subst 40283 13043 28998 29613 40285
subst 40252 28999 40208 40282 40286
refl 40204
law 40288
subst 40251 29012 40208 40287 40289
subst 40207 40214 40209 40215 40290
subst 40207 40209 40195 40250 40291
+ 142 64
= 8624 40293
= 1 20508
refl 13043
law 40296
subst 40295 13043 282 6009 40297
subst 40294 282 13043 40298 36469
subst 36466 40204 40195 40292 40299
subst 36492 1071 40195 40300 6009
+ 282 6536
= 40202 40302
refl 40200
law 40304
subst 40303 13043 282 6009 40305
subst 40203 1070 40195 40301 40306
+ 29597 142
= 1 40202
+ 142 29597
spec 14497 29597 14498
= 40202 2657
= 40201 1
* 28998 5
* 8377 17
= 40315 1
* 127 29618
= 40317 1
= 2249 38640
spec 38693 5 38694
spec 40319 599 40320
subst 29598 28973 32358 40321 29603
subst 40318 28973 29599 29604 40322
subst 40318 29599 29597 29600 40323
* 17 971
* 127 29625
= 40326 341
refl 40325
law 40328
subst 40327 971 1139 29628 40329
spec 40278 5 40279
subst 40316 40325 32358 40330 40331
subst 40316 32358 29597 40324 40332
= 40201 6536
refl 40199
law 40335
subst 40334 13043 28998 29613 40336
subst 40313 40314 29597 40333 40337
subst 40312 40199 29597 40338 40305
subst 40203 40310 40308 40311 40339
subst 40309 40200 40308 40340 40305
= 40188 2657
refl 40194
law 40343
subst 40342 29648 29597 29652 40344
subst 40198 40310 40308 40311 40345
subst 40198 40308 40200 40341 40346
subst 40198 40200 40195 40307 40347
mp 40196 40197 40348
intro 40349
mp 40192 40193 40350
intro 40351
mp 40187 6009 40352
intro 40353
gen 40354
mp 1074 6009 40355
intro 40356
dne 40357
mp 40180 6009 40358
intro 40359
gen 40360
mp 1077 6009 40361
intro 40362
dne 40363
mp 35830 6009 40364
intro 40365
gen 40366
mp 2087 6009 40367
intro 40368
dne 40369
intro 40370
intro 40371
gen 40372
gen 40373
gen 40374
gen 40375
mp 2094 40172 40376
intro 40377
mp 2068 6009 6009
intro 40379
intro 40380
mp 2070 6009 40381
intro 40382
dne 40383
mp 371 6009 6009
intro 40385
intro 40386
mp 2067 40384 40387
intro 40388
dne 40389
mp 371 6009 40390
mp 2070 6009 37878
intro 40392
dne 40393
mp 503 6009 40394
imp 584 503
imp 455 40396
all 40397
imp 40398 89
imp 6818 40399
imp 40400 89
imp 40401 89
imp 37302 40402
mp 40401 6009 6009
intro 40404
intro 40405
mp 40403 6009 40406
intro 40407
dne 40408
mp 40398 6009 6009
intro 40410
intro 40411
mp 40400 40409 40412
intro 40413
dne 40414
spec 40397 1 40415
mp 584 40416 6009
mp 503 40417 6009
intro 40418
intro 40419
gen 40420
mp 2074 40395 40421
intro 40422
mp 2077 40391 40423
intro 40424
intro 40425
gen 40426
gen 40427
gen 40428
mp 2084 40378 40429
intro 40430
imp 2039 89
all 40432
imp 40433 89
imp 39214 89
all 40435
imp 40436 89
spec 40435 1 6009
imp 2127 39214
imp 2168 39241
all 40440
imp 39334 39267
all 40442
all 40443
spec 2043 127 6009
spec 40444 17 40445
spec 40441 5 40446
spec 40439 1 40447
mp 1060 40448 6009
mp 2039 40438 40449
intro 40450
mp 40437 6009 40451
intro 40452
gen 40453
mp 1062 6009 40454
intro 40455
dne 40456
mp 40434 6009 40457
intro 40458
gen 40459
mp 1065 39832 40460
intro 40461
dne 40462
mp 2060 6009 40463
intro 40464
= 5 5
imp 206 40466
+ 59 17
= 40468 17
imp 40469 89
all 40470
imp 40471 89
imp 40472 89
imp 201 40473
imp 40474 89
imp 332 40475
imp 40476 89
imp 40467 40477
imp 40478 89
spec 2058 5 6009
intro 8580
mp 40467 6009 40481
mp 40476 40482 39893
intro 40483
mp 40479 40480 40484
intro 40485
mp 2060 6009 40486
intro 40487
mp 207 40465 40488
intro 40489
dne 40490
gen 40491
gen 40492
mp 2062 40431 40493
intro 40494
mp 2027 6009 39928
mp 510 6009 39921
spec 2030 5 6009
mp 1059 6009 39349
intro 40499
dne 40500
mp 1057 40498 40501
intro 40502
mp 2032 40497 40503
intro 40504
intro 40505
mp 2036 40496 40506
intro 40507
intro 40508
gen 40509
gen 40510
gen 40511
gen 40512
mp 2044 40495 40513
intro 40514
mp 102 6009 38537
spec 92 1 6009
mp 92 6009 40517
intro 6009
intro 40519
gen 40520
mp 2018 40518 40521
intro 40522
mp 2021 40516 40523
intro 40524
gen 40525
mp 2025 40515 40526
intro 40527
spec 7757 1 7758
mp 1781 6009 6009
intro 40530
intro 40531
mp 1787 6009 40532
intro 40533
dne 40534
mp 1781 40529 40535
subst 1782 1 51 6009 6340
mp 7755 40536 40537
intro 40538
spec 1599 1 6009
mp 1598 40540 6009
mp 1182 40539 40541
intro 40542
intro 40543
gen 40544
mp 2015 40528 40545
intro 40546
mp 1785 6009 6009
intro 40548
intro 40549
mp 1787 6009 40550
intro 40551
dne 40552
spec 1784 5 40553
mp 1506 40554 6009
= 51 5
spec 7757 5 7758
mp 1604 40557 8495
subst 1606 5 51 6009 8580
mp 40556 40558 40559
intro 40560
mp 1896 40555 40561
intro 40562
mp 2004 6009 40563
mp 2005 40564 38282
intro 40565
intro 40566
intro 40567
gen 40568
gen 40569
mp 2012 40547 40570
intro 40571
imp 466 2002
all 40573
all 40574
= 7 6
imp 40576 89
all 40577
imp 40578 89
= 7 183
imp 40580 89
all 40581
imp 40582 89
imp 40583 2002
spec 40574 208 6009
spec 40584 1 40585
mp 40579 40586 10763
gen 40587
intro 40588
all 40584
imp 40574 40590
all 40591
imp 2649 2002
all 40593
ind 40574
mp 40594 40595 35523
spec 1819 1 6009
imp 7756 1781
imp 332 40598
spec 225 51 6009
spec 40599 1 40600
mp 332 40601 27384
refl 51
law 40603
subst 1182 51 1 6009 40604
mp 1182 6009 40605
intro 40606
mp 7756 40602 40607
mp 1781 40597 40608
mp 1789 40609 6009
imp 37241 89
imp 510 2002
spec 40612 1 6009
mp 466 40613 6009
mp 1781 40529 6009
mp 7755 40615 40537
intro 40616
mp 1605 40614 40617
imp 584 89
imp 1788 40619
imp 40620 89
imp 40621 89
all 40622
imp 40623 89
spec 40622 1 6009
imp 1708 1506
imp 6818 40626
spec 1823 5 37305
spec 40627 17 40628
mp 371 40629 6009
mp 6818 40630 6009
mp 503 37884 40631
intro 40632
mp 37239 40625 40633
intro 40634
intro 40635
mp 1997 6009 40387
intro 40637
dne 40638
mp 371 40636 40639
intro 40640
mp 1997 6009 37886
intro 40642
dne 40643
mp 1788 40641 40644
intro 40645
mp 1998 40646 6009
mp 40624 6009 40647
intro 40648
gen 40649
mp 2000 40618 40650
intro 40651
dne 40652
intro 40653
mp 466 6009 6009
intro 40655
intro 40656
mp 1810 6009 40657
intro 40658
dne 40659
mp 466 40654 40660
intro 40661
mp 1810 6009 40532
intro 40663
dne 40664
mp 1781 40662 40665
intro 40666
mp 1811 6009 6009
intro 40668
intro 40669
mp 1813 6009 40670
intro 40671
dne 40672
mp 1811 40667 40673
intro 40674
mp 1813 6009 40387
intro 40676
dne 40677
mp 371 40675 40678
intro 40679
mp 1814 40680 6009
mp 40611 6009 40681
intro 40682
gen 40683
mp 1816 40610 40684
intro 40685
dne 40686
mp 2001 6009 40687
intro 40688
imp 92 89
imp 1788 40690
imp 40691 89
spec 1999 1 6009
mp 92 37884 40517
intro 40694
mp 40692 40693 40695
intro 40696
mp 2001 6009 40697
intro 40698
mp 1789 40689 40699
intro 40700
dne 40701
mp 2001 6009 40702
intro 40703
* 246 1
= 40705 5
imp 40706 89
all 40707
imp 40708 89
imp 40709 89
imp 1996 40710
imp 40711 89
spec 1999 246 6009
mp 1996 6009 6009
spec 102 246 6009
subst 40709 0 1 27413 40715
mp 40709 40714 40716
intro 40717
mp 40712 40713 40718
intro 40719
mp 2001 6009 40720
intro 40721
mp 207 40704 40722
intro 40723
dne 40724
intro 40725
intro 40726
imp 2122 2002
spec 40728 1 6009
imp 136 201
imp 827 40730
spec 12593 5 12594
spec 40731 17 40732
mp 466 40733 6009
spec 34853 17 34854
mp 673 40735 6009
mp 462 40734 40736
mp 510 40729 40737
intro 40738
gen 40739
mp 40574 40727 40740
intro 40741
gen 40742
intro 40743
gen 40744
mp 40592 40596 40745
mp 40575 40589 40746
mp 2003 40572 40747
intro 40748
= 8 51
imp 40750 89
all 40751
imp 40752 89
imp 1989 89
imp 40753 40754
imp 1781 40755
all 40756
s 246
+ 40758 1
* 246 246
= 40759 40760
imp 40761 89
all 40762
imp 40763 89
= 40759 1846
imp 40765 89
all 40766
imp 40767 89
imp 219 40754
imp 1781 40769
all 40770
imp 40771 1996
imp 40768 40772
imp 1985 40773
spec 1980 246 6009
spec 40774 51 40775
= 35220 246
spec 1983 0 6009
refl 246
law 40779
subst 1990 246 6343 6392 40780
subst 35223 6343 246 40781 35239
mp 40777 40778 40782
intro 40783
mp 1985 40776 40784
+ 40758 51
= 40786 40760
spec 40762 51 6009
= 40786 1
+ 51 6343
+ 51 40790
= 1 40760
= 40760 1
* 6343 6343
= 40794 1
+ 6343 6343
+ 6343 1
+ 51 319
= 40797 40798
spec 30393 51 30394
spec 40799 6343 40800
* 51 6343
+ 40802 40802
= 40803 1
+ 6343 40802
= 40805 40797
= 40802 1
+ 1832 1832
= 40808 1
+ 51 1832
= 40810 319
refl 40810
law 40812
subst 40811 1832 51 25077 40813
+ 1 1832
= 40808 40815
refl 40808
law 40817
subst 40816 1832 51 25077 40818
subst 40809 40810 6343 40814 40819
* 51 319
+ 1832 55
= 40821 40822
spec 31881 51 31882
spec 40823 51 40824
subst 40807 40808 6343 40820 40825
refl 40805
law 40827
subst 40806 40802 6343 40826 40828
+ 1 40802
= 40803 40830
refl 40803
law 40832
subst 40831 40802 6343 40826 40833
subst 40804 40805 40796 40829 40834
* 6343 1
+ 55 55
= 40836 40837
spec 14473 51 14474
spec 40838 6343 40839
subst 40795 40803 40796 40835 40840
subst 40795 40796 40791 40801 40841
* 6343 246
= 40843 40836
refl 40843
law 40845
subst 40844 246 6343 6392 40846
* 1 246
= 40760 40848
refl 40760
law 40850
subst 40849 246 6343 6392 40851
subst 40793 40843 40794 40847 40852
subst 40793 40794 40791 40842 40853
subst 40792 40760 40791 40854 40851
+ 40790 51
= 40856 1
+ 6343 51
+ 51 40858
= 40859 319
spec 40799 51 40800
refl 40859
law 40862
subst 40860 40858 40790 40861 40863
+ 40790 1
+ 51 40797
= 40865 40866
spec 30393 6343 30394
spec 40867 51 40868
subst 40857 40859 40791 40864 40869
= 40786 8841
= 40758 1
s 6343
= 1 40858
= 40858 1
s 35232
= 40876 208
refl 40876
law 40878
subst 40877 35232 6343 35234 40879
addS 6343 0
law 40881
subst 40875 40876 40873 40880 40882
refl 40858
law 40884
subst 40874 40858 40873 40883 40885
= 40758 208
refl 40758
law 40888
subst 40887 246 6343 6392 40889
subst 40872 40873 40858 40886 40890
subst 40872 40858 40790 40861 40891
refl 40786
law 40893
subst 40871 40758 40790 40892 40894
subst 40789 40856 40791 40870 40895
subst 40789 40791 40760 40855 40896
mp 40787 40788 40897
intro 40898
mp 40764 40785 40899
= 247 51
imp 40901 89
all 40902
imp 40903 89
spec 196 51 6009
imp 123 1781
imp 1604 40906
all 40907
spec 140 246 6009
spec 40908 1 40909
spec 40907 51 40910
mp 1781 40911 6009
mp 40753 40912 6009
mp 40904 40905 40913
intro 40914
intro 40915
intro 40916
gen 40917
mp 40757 40900 40918
mp 1996 40749 40919
intro 40920
= 1852 142
imp 40922 89
all 40923
imp 40924 89
= 649 1846
imp 40926 89
all 40927
imp 40928 89
imp 40929 89
imp 40925 40930
imp 40931 89
imp 40932 123
all 40933
imp 40934 1973
imp 1781 40935
all 40936
imp 40937 89
imp 1604 40938
imp 40939 89
imp 1612 40940
imp 40940 1612
imp 40942 89
imp 40941 40943
spec 1971 5 6009
mp 40942 6009 6009
intro 40946
intro 40947
mp 40944 40945 40948
intro 40949
dne 40950
imp 367 40619
imp 1781 40952
spec 40953 1 6009
mp 1781 40954 6009
imp 12590 89
imp 40956 367
spec 1842 5 6009
spec 40957 1 40958
imp 40932 89
all 40960
spec 1893 17 6009
spec 196 127 6009
* 386 386
+ 40964 1
= 40965 142
imp 40966 89
all 40967
imp 40968 89
= 649 40964
imp 40970 89
all 40971
imp 40972 89
* 648 648
= 2474 40974
imp 40975 89
all 40976
imp 40977 89
+ 40974 1
= 40979 5
imp 40980 89
all 40981
imp 40982 89
imp 40983 12158
imp 40978 40984
* 183 183
spec 12171 40986 12172
spec 40985 127 40987
mp 40973 40988 6009
= 40965 427
imp 40990 89
all 40991
imp 40992 89
= 40979 1937
imp 40994 89
all 40995
imp 40996 89
= 1938 5
imp 40998 89
all 40999
imp 41000 89
imp 41001 40983
imp 40997 41002
* 650 650
+ 41004 1
= 41005 17
imp 41006 89
all 41007
imp 41008 89
= 41005 5
imp 41010 89
all 41011
imp 41012 89
imp 123 41013
imp 41009 41014
all 41015
* 1 1
spec 140 40986 6009
spec 41016 41017 41018
spec 41003 127 41019
= 40979 69
imp 41021 89
all 41022
imp 41023 89
imp 26854 41024
imp 5328 41025
+ 14820 1
= 41027 163
imp 41028 89
all 41029
imp 41030 89
imp 123 41031
imp 11483 41032
all 41033
+ 30615 1
= 41035 163
imp 41036 89
all 41037
imp 41038 89
imp 123 41039
imp 28481 41040
all 41041
all 41042
spec 172 183 6009
spec 41043 1 41044
spec 41034 183 41045
spec 41026 1 41046
imp 136 26854
imp 1910 41048
imp 123 12158
imp 27489 41050
all 41051
spec 140 183 6009
spec 41052 5 41053
spec 41049 1 41054
mp 3688 41055 6009
= 1852 282
imp 41057 89
all 41058
imp 41059 89
= 2474 1846
imp 41061 89
all 41062
imp 41063 89
imp 41064 89
imp 41060 41065
imp 41066 89
imp 41067 136
spec 41068 1 6009
mp 40932 41069 6009
mp 123 41056 41070
mp 12590 41047 41071
mp 12590 41072 41071
mp 40993 41020 41073
mp 40925 6009 6009
intro 41075
intro 41076
mp 40931 6009 41077
intro 41078
dne 41079
mp 40925 41074 41080
mp 40969 40989 41081
mp 11427 40963 41082
mp 89 6009 41083
intro 41084
gen 41085
mp 40961 40962 41086
intro 41087
dne 41088
intro 41089
mp 1840 40959 41090
mp 219 40955 41091
mp 503 41092 6009
intro 41093
intro 41094
intro 41095
gen 41096
mp 40937 8490 41097
intro 41098
mp 40940 40951 41099
intro 41100
intro 41101
intro 41102
gen 41103
gen 41104
mp 1981 40921 41105
intro 41106
mp 1781 6009 40535
imp 1953 89
all 41109
spec 1893 5 6009
imp 12590 1789
imp 1625 41112
imp 1708 41113
spec 1905 5 6009
spec 41114 17 41115
mp 6818 41116 6009
mp 1604 41117 6009
imp 201 12590
imp 39641 41119
spec 33714 208 33715
spec 41120 17 41121
imp 136 34852
spec 190 5 6009
spec 41123 1 41124
imp 40932 136
spec 41126 1 6009
mp 1953 41127 6009
mp 123 41125 41128
mp 188 41122 41129
imp 40932 2122
spec 1935 17 6009
mp 1625 41132 7765
spec 41131 1 41133
mp 1953 41134 6009
mp 510 41130 41135
mp 827 41118 41136
mp 1632 41137 6009
mp 89 6009 41138
intro 41139
gen 41140
mp 41110 41111 41141
intro 41142
dne 41143
intro 41144
intro 41145
intro 41146
gen 41147
mp 1963 41108 41148
intro 41149
intro 41150
mp 1967 6009 41151
mp 1781 40597 6009
mp 1789 41153 6009
imp 41067 123
all 41155
imp 41156 40619
imp 1781 41157
spec 41158 1 6009
spec 1807 1 6009
spec 1806 17 41160
= 64 17
spec 501 5 6009
= 13309 1
subst 28949 59 64 13318 11286
subst 41164 59 17 6009 41165
mp 41162 41163 41166
intro 41167
mp 503 41161 41168
spec 7700 17 7705
mp 6213 41170 7707
mp 1625 41171 6009
mp 580 39907 41172
mp 38833 41173 39924
intro 41174
mp 2258 41169 41175
mp 206 41176 27381
intro 41177
mp 12479 27380 41178
mp 332 40601 41179
imp 12590 2171
spec 204 5 6009
spec 41181 17 41182
mp 827 41183 6009
spec 53 5 6009
subst 38772 51 1 40537 41185
subst 28949 59 5 41186 11286
subst 2170 59 17 6009 41187
mp 2208 41184 41188
intro 41189
mp 1182 41190 40605
intro 41191
mp 7756 41180 41192
mp 1781 41159 41193
= 1938 142
imp 41195 89
all 41196
imp 41197 89
* 127 127
+ 41199 1
= 41200 282
imp 41201 89
all 41202
imp 41203 89
imp 41204 41068
= 1938 599
imp 41206 89
all 41207
imp 41208 89
= 1852 599
imp 41210 89
all 41211
imp 41212 89
= 4952 1846
imp 41214 89
all 41215
imp 41216 89
imp 41217 89
imp 41213 41218
imp 41219 89
imp 41220 123
imp 41209 41221
all 41222
spec 1957 127 6009
spec 41223 5 41224
spec 41205 1 41225
all 2125
imp 41227 89
= 1938 436
imp 41229 89
all 41230
imp 41231 89
= 41200 2154
imp 41233 89
all 41234
imp 41235 89
= 39313 5
imp 41237 89
all 41238
imp 41239 89
= 41200 5
imp 41241 89
all 41242
imp 41243 89
imp 41240 41244
imp 41236 41245
* 142 142
+ 41247 1
= 41248 17
imp 41249 89
all 41250
imp 41251 89
= 41248 5
imp 41253 89
all 41254
imp 41255 89
imp 123 41256
imp 41252 41257
all 41258
spec 140 427 6009
spec 41259 69 41260
spec 41246 127 41261
= 41200 1101
imp 41263 89
all 41264
imp 41265 89
imp 136 41266
imp 3723 41267
= 162 924
imp 41269 89
all 41270
imp 41271 89
imp 123 41272
imp 3442 41273
all 41274
= 39218 163
imp 41276 89
all 41277
imp 41278 89
imp 123 41279
imp 12771 41280
all 41281
all 41282
spec 172 5 6009
spec 41283 17 41284
spec 41275 5 41285
spec 41268 5 41286
imp 132 89
imp 722 89
imp 41289 451
spec 221 17 6009
spec 41290 5 41291
mp 41288 41292 6009
mp 462 41287 41293
mp 5692 41294 12715
mp 41232 41262 41295
= 69 127
imp 39365 41240
spec 125 69 6009
spec 41298 127 41299
mp 41297 41300 6009
mp 41228 41296 41301
mp 41198 41226 41302
mp 40932 41303 6009
intro 41304
gen 41305
mp 40934 41194 41306
mp 503 41307 41168
mp 89 6009 41308
intro 41309
all 41126
spec 41158 5 6009
mp 1604 41312 6009
= 41200 142
imp 41314 89
all 41315
imp 41316 89
= 41248 282
imp 41318 89
all 41319
imp 41320 89
imp 41067 722
imp 41321 41322
spec 41223 17 41224
spec 41323 1 41324
= 41200 436
imp 41326 89
all 41327
imp 41328 89
= 41248 2154
imp 41330 89
all 41331
imp 41332 89
imp 41240 41256
imp 41333 41334
* 282 282
+ 41336 1
= 41337 17
imp 41338 89
all 41339
imp 41340 89
= 41337 5
imp 41342 89
all 41343
imp 41344 89
imp 123 41345
imp 41341 41346
all 41347
spec 140 1937 6009
spec 41348 69 41349
spec 41335 127 41350
= 41248 1101
imp 41352 89
all 41353
imp 41354 89
imp 722 41355
imp 11432 41356
= 39218 924
imp 41358 89
all 41359
imp 41360 89
imp 123 41361
imp 28430 41362
all 41363
= 3152 127
imp 41365 89
all 41366
imp 41367 89
+ 13043 1
= 41369 163
imp 41370 89
all 41371
imp 41372 89
imp 123 41373
imp 41368 41374
all 41375
all 41376
spec 172 17 6009
spec 41377 17 41378
spec 41364 17 41379
spec 41357 5 41380
spec 107 17 6009
mp 11377 41381 41382
mp 132 41383 6009
mp 41329 41351 41384
mp 41228 41385 41301
mp 41317 41325 41386
mp 40932 41387 6009
intro 41388
gen 41389
mp 41311 41313 41390
mp 6818 41391 6009
mp 89 6009 41392
intro 41393
mp 215 41310 41394
intro 41395
dne 41396
mp 89 6009 41397
intro 41398
gen 41399
mp 370 6009 41400
intro 41401
dne 41402
intro 41403
mp 466 41404 40660
intro 41405
mp 1781 41406 40665
intro 41407
mp 1811 41408 40673
intro 41409
mp 371 41410 40678
intro 41411
mp 1814 41412 6009
mp 89 6009 41413
intro 41414
gen 41415
mp 1816 41154 41416
intro 41417
dne 41418
intro 41419
dne 41420
intro 41421
mp 1963 6009 6009
intro 41423
intro 41424
mp 1965 6009 41425
intro 41426
dne 41427
mp 1963 41422 41428
intro 41429
mp 1965 6009 40532
intro 41431
dne 41432
mp 1781 41430 41433
intro 41434
mp 1966 41435 6009
intro 41436
mp 1968 41152 41437
intro 41438
gen 41439
mp 1972 41107 41440
intro 41441
spec 1842 1 6009
spec 1841 5 41443
spec 196 17 6009
+ 1846 1
= 41446 127
imp 41447 89
all 41448
imp 41449 89
= 649 40986
imp 41451 89
all 41452
imp 41453 89
+ 40986 1
= 41455 5
imp 41456 89
all 41457
imp 41458 89
imp 41459 26854
imp 41454 41460
* 208 208
spec 41052 41462 41053
spec 41461 17 41463
mp 1950 6009 6009
intro 41465
intro 41466
mp 1952 6009 41467
intro 41468
dne 41469
mp 1950 41464 41470
= 41446 1937
imp 41472 89
all 41473
imp 41474 89
= 41455 41199
imp 41476 89
all 41477
imp 41478 89
imp 41244 41459
imp 41479 41480
= 40965 17
imp 41482 89
all 41483
imp 41484 89
= 40965 5
imp 41486 89
all 41487
imp 41488 89
imp 123 41489
imp 41485 41490
all 41491
spec 140 41462 6009
spec 41492 427 41493
spec 41481 17 41494
= 41455 163
imp 41496 89
all 41497
imp 41498 89
imp 201 41499
imp 827 41500
+ 34467 1
= 41502 1101
imp 41503 89
all 41504
imp 41505 89
imp 123 41506
imp 3864 41507
all 41508
+ 14802 1
= 41510 163
imp 41511 89
all 41512
imp 41513 89
imp 123 41514
imp 1910 41515
all 41516
all 41517
spec 172 208 6009
spec 41518 5 41519
spec 41509 208 41520
spec 41501 5 41521
mp 466 41522 6009
mp 466 41523 6009
mp 41475 41495 41524
mp 1942 41525 6009
mp 41450 41471 41526
mp 11372 41445 41527
intro 41528
mp 1809 41444 41529
intro 41530
intro 41531
gen 41532
gen 41533
gen 41534
mp 1958 41442 41535
intro 41536
imp 1953 510
imp 1625 41538
spec 1932 5 6009
spec 41539 1 41540
mp 1604 41541 6009
mp 1871 41542 6009
intro 41543
gen 41544
intro 41545
gen 41546
mp 1936 41537 41547
intro 41548
imp 375 510
spec 646 5 6009
spec 41550 1 41551
= 1938 17
imp 41553 89
all 41554
imp 41555 89
= 184 1937
imp 41557 89
all 41558
imp 41559 89
= 752 41199
imp 41561 89
all 41562
imp 41563 89
imp 41244 12590
imp 41564 41565
spec 33714 427 33715
spec 41566 5 41567
spec 1928 5 6009
mp 1604 41569 6009
mp 41560 41568 41570
= 1938 427
imp 41572 89
all 41573
imp 41574 89
= 41200 1937
imp 41576 89
all 41577
imp 41578 89
imp 41001 41244
imp 41579 41580
spec 41259 41017 41260
spec 41581 5 41582
= 41200 69
imp 41584 89
all 41585
imp 41586 89
imp 136 41587
imp 132 41588
spec 41283 1 41284
spec 170 5 41590
spec 41589 1 41591
mp 123 41592 6009
mp 123 41593 6009
mp 41575 41583 41594
mp 1864 6009 6009
intro 41596
intro 41597
mp 1870 6009 41598
intro 41599
dne 41600
mp 1864 41595 41601
mp 41556 41571 41602
mp 5687 35269 41603
intro 41604
mp 215 41552 41605
intro 41606
intro 41607
gen 41608
gen 41609
mp 1933 41549 41610
intro 41611
+ 249 1
= 41613 427
imp 41614 89
all 41615
imp 41616 89
= 7 249
imp 41618 89
all 41619
imp 41620 89
= 184 25291
imp 41622 89
all 41623
imp 41624 89
+ 25291 1
= 41626 5
imp 41627 89
all 41628
imp 41629 89
imp 41630 201
imp 41625 41631
s 55
spec 12593 41633 12594
spec 41632 41017 41634
= 208 41633
spec 12598 41633 12599
= 1 249
= 249 1
= 249 208
refl 41633
law 41641
subst 41640 55 1 8034 41642
subst 41639 208 8841 8861 41643
subst 41639 8841 319 8846 41644
subst 41638 41633 319 41645 41642
subst 8844 319 41633 41646 8862
mp 41636 41637 41647
mp 41621 41635 41648
= 41626 1937
imp 41650 89
all 41651
imp 41652 89
imp 41001 41630
imp 41653 41654
+ 25320 1
= 41656 17
imp 41657 89
all 41658
imp 41659 89
= 41656 5
imp 41661 89
all 41662
imp 41663 89
imp 123 41664
imp 41660 41665
all 41666
spec 140 41633 6009
spec 41667 41017 41668
spec 41655 41017 41669
= 41626 69
imp 41671 89
all 41672
imp 41673 89
imp 123 41674
imp 328 41675
imp 1604 41676
= 41626 163
imp 41678 89
all 41679
imp 41680 89
imp 123 41681
imp 328 41682
imp 1625 41683
all 41684
all 41685
spec 1922 51 6009
spec 41686 1 41687
spec 41685 1 41688
spec 41677 1 41689
mp 1781 41690 6009
spec 7700 1 7705
mp 6213 41692 7707
mp 1781 41693 6009
mp 332 41691 41694
mp 107 41695 12676
mp 41617 41670 41696
= 41017 41017
= 427 1
imp 41699 41001
spec 125 41017 6009
spec 41700 41017 41701
refl 41017
law 41703
mp 41698 41702 41704
mp 1856 41697 41705
mp 41617 41649 41706
intro 41707
gen 41708
mp 1929 41612 41709
intro 41710
= 1912 14802
imp 41712 89
all 41713
imp 41714 89
= 1296 34346
imp 41716 89
all 41717
imp 41718 89
+ 34346 1
= 41720 5
imp 41721 89
all 41722
imp 41723 89
= 1296 5
imp 41725 89
all 41726
imp 41727 89
imp 41724 41728
imp 41719 41729
s 31722
+ 41731 1
= 41732 17
imp 41733 89
all 41734
imp 41735 89
= 41732 5
imp 41737 89
all 41738
imp 41739 89
imp 123 41740
imp 41736 41741
all 41742
s 163
spec 140 41744 6009
spec 41743 8279 41745
spec 41730 70 41746
+ 161 51
+ 41748 1
= 41749 14802
imp 41750 89
all 41751
imp 41752 89
= 1912 41748
imp 41754 89
all 41755
imp 41756 89
+ 1294 51
= 1296 41758
imp 41759 89
all 41760
imp 41761 89
+ 41758 1
= 41763 5
imp 41764 89
all 41765
imp 41766 89
imp 41767 41728
imp 41762 41768
+ 163 51
spec 41743 41770 41745
spec 41769 8279 41771
= 41744 41770
= 1911 1
imp 41774 41728
spec 125 41744 6009
spec 41775 41770 41776
+ 51 1573
= 1 41748
= 41748 1
+ 1573 51
+ 1397 1
+ 1 1397
= 41782 41783
spec 15 1573 6009
spec 41784 51 41785
= 41748 8841
refl 41770
law 41788
subst 41787 163 1573 13291 41789
subst 41780 41781 41778 41786 41790
subst 41779 41770 41778 41791 41789
s 1573
+ 1397 51
= 1 41794
= 41794 1
+ 1573 0
s 41797
+ 1397 0
s 41799
= 41800 208
add0 1573
law 41802
refl 41798
law 41804
subst 41801 41797 1573 41803 41805
addS 1573 0
law 41807
subst 41796 41798 41793 41806 41808
refl 41781
law 41810
subst 41795 41781 41793 41809 41811
= 1911 208
refl 41744
law 41814
subst 41813 163 1573 13291 41815
subst 41774 41793 41781 41812 41816
subst 41774 41781 41778 41786 41817
subst 41774 41778 41770 41792 41818
mp 41773 41777 41819
mp 41757 41772 41820
+ 161 17
+ 41822 1
= 41823 14802
imp 41824 89
all 41825
imp 41826 89
= 41749 41822
imp 41828 89
all 41829
imp 41830 89
+ 1294 127
= 41763 41832
imp 41833 89
all 41834
imp 41835 89
+ 41832 1
= 41837 5
imp 41838 89
all 41839
imp 41840 89
imp 41841 41767
imp 41836 41842
+ 31722 51
+ 41844 1
= 41845 17
imp 41846 89
all 41847
imp 41848 89
= 41845 5
imp 41850 89
all 41851
imp 41852 89
imp 123 41853
imp 41849 41854
all 41855
+ 163 5
spec 140 41770 6009
spec 41856 41857 41858
spec 41843 8279 41859
= 162 161
imp 41861 89
all 41862
imp 41863 89
+ 1294 1
= 41865 1294
imp 41866 89
all 41867
imp 41868 89
+ 1294 5
= 41763 41870
imp 41871 89
all 41872
imp 41873 89
imp 332 41874
imp 41869 41875
+ 31722 1
= 41877 31722
imp 41878 89
all 41879
imp 41880 89
+ 31722 17
+ 41882 1
+ 31722 5
= 41883 41884
imp 41885 89
all 41886
imp 41887 89
imp 123 41888
imp 41881 41889
all 41890
+ 32126 1
= 41892 127
imp 41893 89
all 41894
imp 41895 89
+ 32126 17
+ 41897 1
= 41898 150
imp 41899 89
all 41900
imp 41901 89
imp 123 41902
imp 41896 41903
all 41904
all 41905
spec 159 163 6009
spec 41906 163 41907
spec 41891 51 41908
spec 41876 5 41909
spec 107 163 6009
mp 41864 41910 41911
mp 328 41912 6009
mp 41831 41860 41913
= 41857 8279
= 41822 1
imp 41916 41841
spec 125 41857 6009
spec 41917 8279 41918
+ 5 1573
= 1 14802
= 14802 1
* 10355 5
* 14482 17
= 41924 1
+ 248 163
+ 11158 161
= 41927 1
+ 5 163
+ 17 161
= 41930 25
refl 41929
law 41932
subst 41931 163 1573 13291 41933
+ 1 161
= 41927 41935
refl 41926
law 41937
subst 41936 248 5 32029 41938
subst 41928 41929 41920 41934 41939
* 14482 1
+ 55 1103
= 41941 41942
spec 14473 127 14474
spec 41943 5 41944
subst 41925 41926 41920 41940 41945
= 14802 6536
refl 8279
law 41948
subst 41947 386 10355 10378 41949
subst 41922 41923 41920 41946 41950
subst 41921 8279 41920 41951 41949
+ 1573 5
spec 41784 5 41785
= 41822 42
refl 41857
law 41956
subst 41955 163 1573 13291 41957
subst 41916 41953 41920 41954 41958
subst 41916 41920 8279 41952 41959
mp 41915 41919 41960
mp 41827 41914 41961
mp 41753 41821 41962
mp 41715 41747 41963
= 41720 1101
imp 41965 89
all 41966
imp 41967 89
imp 136 41968
imp 3437 41969
= 41035 924
imp 41971 89
all 41972
imp 41973 89
imp 123 41974
imp 24363 41975
all 41976
= 3145 127
imp 41978 89
all 41979
imp 41980 89
+ 29864 1
= 41982 163
imp 41983 89
all 41984
imp 41985 89
imp 123 41986
imp 41981 41987
all 41988
all 41989
spec 172 386 6009
spec 41990 17 41991
spec 41977 5 41992
spec 41970 1 41993
mp 1910 41994 6009
mp 123 41995 6009
mp 41514 41964 41996
intro 41997
intro 41998
intro 41999
gen 42000
gen 42001
gen 42002
gen 42003
mp 1923 41711 42004
intro 42005
imp 7753 89
imp 2171 1789
imp 42007 42008
imp 1708 42009
spec 1900 5 6009
spec 42010 1 42011
mp 1506 42012 6009
mp 1604 40557 6009
mp 40556 42014 40559
intro 42015
mp 1896 42013 42016
spec 41181 1 41182
mp 201 42018 6009
mp 202 42017 42019
intro 42020
intro 42021
intro 42022
gen 42023
gen 42024
mp 1906 42006 42025
intro 42026
mp 1896 40555 6009
mp 119 6009 42028
intro 42029
intro 42030
intro 42031
intro 42032
gen 42033
gen 42034
mp 1901 42027 42035
intro 42036
= 1852 183
imp 42038 89
all 42039
imp 42040 89
= 27867 1846
imp 42042 89
all 42043
imp 42044 89
imp 42045 89
imp 42041 42046
imp 42047 89
imp 42048 89
all 42049
imp 42050 89
imp 1893 42051
all 42052
= 1852 0
imp 42054 89
all 42055
imp 42056 89
= 319 1846
imp 42058 89
all 42059
imp 42060 89
imp 42061 89
imp 42057 42062
imp 42063 89
imp 42064 89
all 42065
imp 42066 89
ind 1893
spec 42065 0 6009
mp 1839 42069 6009
intro 42070
mp 42067 42068 42071
= 1852 648
imp 42073 89
all 42074
imp 42075 89
= 3926 1846
imp 42077 89
all 42078
imp 42079 89
imp 42080 89
imp 42076 42081
imp 42082 89
imp 42083 89
all 42084
imp 42085 89
imp 1953 42086
spec 1889 5 6009
spec 42087 1 42088
mp 1871 42089 6009
mp 1887 6009 42090
intro 42091
gen 42092
mp 1892 6009 42093
intro 42094
dne 42095
intro 42096
gen 42097
mp 42053 42072 42098
mp 1894 42037 42099
intro 42100
= 41446 183
imp 42102 89
all 42103
imp 42104 89
* 11549 11549
= 27867 42106
imp 42107 89
all 42108
imp 42109 89
imp 42110 89
imp 42105 42111
imp 42112 89
spec 1885 208 6009
* 286 286
= 7 42115
imp 42116 89
all 42117
imp 42118 89
imp 42119 89
imp 41459 42120
imp 42121 89
= 8 40986
imp 42123 89
all 42124
imp 42125 89
= 1846 1
imp 42126 42127
imp 41459 42128
spec 229 41462 6009
spec 42129 6 42130
imp 27930 89
imp 42132 27935
spec 1842 6 6009
spec 42133 41462 42134
mp 42046 42135 6009
mp 42105 42131 42136
mp 1868 6009 6009
intro 42138
intro 42139
mp 1870 6009 42140
intro 42141
dne 42142
mp 1868 42137 42143
spec 1859 208 6009
subst 42122 41462 6 42144 42145
mp 42113 42114 42146
intro 42147
mp 1887 6009 42148
intro 42149
spec 1885 1 6009
imp 136 41001
imp 1942 42152
= 41200 17
imp 42154 89
all 42155
imp 42156 89
imp 123 41244
imp 42157 42158
all 42159
spec 140 41017 6009
spec 42160 5 42161
spec 42153 6 42162
mp 1864 42163 41601
mp 12692 42164 12705
mp 42041 6009 42165
mp 42045 42166 6009
intro 42167
mp 42048 42151 42168
intro 42169
mp 1887 6009 42170
intro 42171
mp 42046 42150 42172
intro 42173
dne 42174
intro 42175
gen 42176
gen 42177
mp 1890 42101 42178
intro 42179
spec 107 41017 6009
mp 1856 6009 42181
spec 1850 1 6009
mp 1850 42182 42183
intro 42184
gen 42185
mp 1860 42180 42186
intro 42187
s 41017
+ 1 1
+ 42189 42190
= 42191 41462
spec 1848 42190 6009
+ 5 5
+ 1844 42194
= 42195 1
+ 1 41017
+ 1 42197
+ 51 42198
= 1 1846
* 319 319
* 5843 5843
= 42202 1
+ 319 42197
spec 30393 1 30394
spec 30392 42197 42205
* 1 319
+ 40821 42207
* 51 5843
* 5 5843
+ 42209 42210
= 42211 1
+ 319 42207
+ 5843 42210
= 42214 12567
= 42210 1
+ 52 41017
+ 14547 427
+ 1 427
= 42218 42219
refl 42217
law 42221
subst 42220 52 1 14565 42222
spec 14572 1 14573
subst 42216 42217 42197 42223 42224
refl 42213
law 42226
subst 42215 42207 42197 42225 42227
+ 1 42210
= 42211 42229
= 42209 1
+ 1832 248
= 42232 1
+ 51 55
+ 51 248
= 42235 319
refl 42234
law 42237
subst 42236 55 1 8034 42238
+ 1 248
= 42232 42240
refl 40822
law 42242
subst 42241 1832 51 25077 42243
subst 42233 42234 319 42239 42244
spec 40823 1 40824
subst 42231 40822 319 42245 42246
refl 42208
law 42248
subst 42230 40821 319 42247 42249
subst 42212 42213 42204 42228 42250
spec 14473 1 14474
spec 14472 319 42252
subst 42203 42208 42204 42251 42253
subst 42203 42204 42199 42206 42254
* 319 208
* 5843 6
= 42257 14470
refl 42256
law 42259
subst 42258 208 319 8862 42260
* 1 6
= 1846 42262
refl 41462
law 42264
subst 42263 208 319 8862 42265
subst 42127 42256 42201 42261 42266
subst 42127 42201 42199 42255 42267
subst 42200 41462 42199 42268 42265
+ 51 41017
+ 42270 42190
+ 51 427
+ 42272 42194
= 42273 1
+ 41017 42190
+ 51 42275
+ 427 42194
+ 51 42277
= 42278 319
= 42277 1
+ 41017 1
+ 1 42281
+ 427 5
+ 5 42283
= 42284 8
= 1852 42219
spec 15 41017 6009
spec 42286 1 42287
refl 42282
law 42289
subst 42285 42281 42197 42288 42290
+ 427 8
+ 5 1852
= 42292 42293
+ 1937 8
+ 5 1938
= 42295 42296
all 42297
spec 34 41017 6009
spec 42298 1 42299
spec 42294 1 42300
subst 42280 42282 42198 42291 42301
refl 42276
law 42303
subst 42279 42275 42198 42302 42304
+ 42272 1
+ 51 1852
= 42306 42307
spec 30393 41017 30394
spec 42308 42190 42309
subst 42274 42276 42199 42305 42310
+ 1 42194
= 42195 42312
= 1844 1
+ 41017 51
spec 42286 51 42287
+ 427 51
= 1 42317
= 42317 1
+ 41017 0
s 42320
+ 427 0
s 42322
= 42323 208
add0 41017
law 42325
refl 42321
law 42327
subst 42324 42320 41017 42326 42328
addS 41017 0
law 42330
subst 42319 42321 42189 42329 42331
refl 42315
law 42333
subst 42318 42315 42189 42332 42334
subst 42314 42315 42270 42316 42335
refl 42191
law 42337
subst 42313 42189 42270 42336 42338
subst 42196 42271 42199 42311 42339
subst 42196 42199 41462 42269 42340
mp 42192 42193 42341
intro 42342
gen 42343
mp 1851 42188 42344
intro 42345
imp 219 89
spec 646 1 6009
spec 645 5 42348
mp 42347 42349 6009
mp 201 6009 42350
intro 42351
dne 42352
intro 42353
gen 42354
gen 42355
mp 1843 42346 42356
intro 42357
+ 1826 0
= 42359 0
spec 1829 0 6009
= 42359 1
= 42359 8848
mul0 0
law 42364
refl 42359
law 42366
subst 42363 1826 0 42365 42367
subst 42362 35486 0 28664 42368
mp 42360 42361 42369
intro 42370
mp 1831 6009 42371
= 6379 1832
spec 1834 0 6009
= 6379 1
= 1 1832
refl 1832
law 42377
subst 42376 1832 51 25077 42378
subst 42375 51 1832 42379 6383
mp 42373 42374 42380
intro 42381
mp 1836 42372 42382
intro 42383
mp 1839 42358 42384
intro 42385
imp 37254 89
= 38667 17
spec 37253 59 6009
= 28974 1
* 13032 5
= 42391 1
= 42391 64
refl 38474
law 42394
subst 42393 1101 127 6009 42395
subst 42392 341 17 6009 42396
= 1 42391
* 282 70
= 38430 42399
spec 32121 5 32122
spec 42400 1 42401
subst 42398 38474 38667 42402 42395
subst 42390 38474 17 42397 42403
mp 42388 42389 42404
intro 42405
mp 42387 6009 42406
intro 42407
gen 42408
mp 344 6009 42409
intro 42410
dne 42411
mp 7778 6009 42412
intro 42413
gen 42414
mp 344 6009 42415
intro 42416
dne 42417
intro 42418
intro 42419
gen 42420
gen 42421
gen 42422
mp 1825 42386 42423
intro 42424
spec 1801 1 6009
mp 1781 42426 6009
mp 1789 42427 6009
imp 510 89
imp 1781 42429
imp 42430 89
imp 42431 89
imp 503 42432
imp 42433 89
imp 42434 89
all 42435
imp 42436 89
spec 42435 1 6009
spec 1806 5 41160
mp 371 42439 6009
spec 12480 5 12481
mp 1604 8489 6009
mp 328 42441 42442
mp 12657 42443 38533
intro 42444
mp 1804 42440 42445
mp 206 42446 27381
intro 42447
mp 12479 27380 42448
mp 332 40601 42449
mp 7756 42450 40607
mp 1781 6009 42451
spec 224 5 26923
spec 1583 1 6009
spec 1582 5 42454
mp 371 42455 6009
mp 1804 42456 42445
mp 219 42453 42457
mp 1790 42458 6009
mp 466 42452 42459
intro 42460
mp 1811 40385 42461
intro 42462
mp 1814 42438 42463
intro 42464
intro 42465
mp 1790 6009 6009
intro 42467
intro 42468
mp 1792 6009 42469
intro 42470
dne 42471
mp 1790 42466 42472
intro 42473
mp 1605 6009 6009
intro 42475
intro 42476
mp 1792 6009 42477
intro 42478
dne 42479
mp 1605 42474 42480
intro 42481
mp 1793 6009 6009
intro 42483
intro 42484
mp 1795 6009 42485
intro 42486
dne 42487
mp 1793 42482 42488
intro 42489
mp 1795 6009 40387
intro 42491
dne 42492
mp 371 42490 42493
intro 42494
mp 1796 42495 6009
mp 42437 6009 42496
intro 42497
gen 42498
mp 1798 42428 42499
intro 42500
dne 42501
intro 42502
intro 42503
gen 42504
mp 1820 42425 42505
intro 42506
spec 1589 1 6009
subst 371 5 0 6009 6009
mp 1588 42508 42509
mp 206 6009 42510
intro 42511
intro 42512
intro 42513
gen 42514
gen 42515
mp 1808 42507 42516
intro 42517
imp 2503 89
imp 1605 42519
imp 42520 89
imp 42521 89
imp 503 42522
imp 42523 89
imp 42524 89
all 42525
imp 42526 89
spec 42525 1 6009
mp 1790 42475 6009
intro 42529
mp 1793 40385 42530
intro 42531
mp 1796 42528 42532
intro 42533
mp 42527 6009 42534
intro 42535
dne 42536
intro 42537
intro 42538
gen 42539
mp 1785 40530 42540
intro 42541
mp 1788 6009 42542
intro 42543
dne 42544
intro 42545
intro 42546
gen 42547
mp 1802 42518 42548
intro 42549
= 143 246
imp 42551 89
all 42552
imp 42553 89
imp 27986 11155
imp 12959 42555
spec 229 127 6009
spec 42556 246 42557
= 246 0
imp 42559 89
= 1103 246
imp 42561 89
all 42562
imp 42563 89
spec 14864 246 14865
+ 246 924
= 42566 8506
imp 42567 89
all 42568
imp 42569 89
imp 42570 89
all 42571
imp 42572 89
+ 0 973
= 972 42574
imp 42575 89
all 42576
imp 42577 89
imp 42578 89
all 42579
imp 42580 89
imp 42581 5600
spec 1728 127 6009
spec 42582 246 42583
+ 8867 924
= 42585 8506
imp 42586 89
all 42587
imp 42588 89
imp 42589 89
all 42590
imp 42591 89
+ 8867 926
= 42566 42593
imp 42594 89
all 42595
imp 42596 89
imp 42597 89
all 42598
imp 42599 89
+ 246 971
+ 6602 973
= 42601 42602
imp 42603 89
all 42604
imp 42605 89
imp 42606 89
all 42607
imp 42608 89
+ 6602 971
= 42610 1423
imp 42611 89
all 42612
imp 42613 89
imp 42614 89
all 42615
imp 42616 89
= 42601 1423
imp 42618 89
all 42619
imp 42620 89
imp 42621 89
all 42622
imp 42623 89
imp 42617 42624
imp 42609 42625
+ 246 1018
= 42627 8113
imp 42628 89
all 42629
imp 42630 89
imp 42631 89
all 42632
imp 42633 89
= 42627 8659
imp 42635 89
all 42636
imp 42637 89
imp 42638 89
all 42639
imp 42640 89
imp 8666 42641
imp 42634 42642
all 42643
spec 8696 246 8697
spec 42644 1613 42645
spec 42626 0 42646
+ 246 926
= 42585 42648
imp 42649 89
all 42650
imp 42651 89
imp 42652 89
all 42653
imp 42654 89
= 972 42602
imp 42656 89
all 42657
imp 42658 89
imp 42659 89
all 42660
imp 42661 89
imp 42617 42662
imp 8666 8266
all 42664
spec 1123 127 6009
spec 42665 1613 42666
spec 42663 246 42667
= 1079 927
imp 42669 89
all 42670
imp 42671 89
imp 42672 89
all 42673
imp 42674 89
= 8624 974
imp 42676 89
all 42677
imp 42678 89
imp 42679 89
all 42680
imp 42681 89
+ 148 971
+ 7354 973
= 42683 42684
imp 42685 89
all 42686
imp 42687 89
imp 42688 89
all 42689
imp 42690 89
imp 42682 42691
+ 8934 1018
= 42693 36205
imp 42694 89
all 42695
imp 42696 89
imp 42697 89
all 42698
imp 42699 89
imp 8657 42700
all 42701
+ 148 6028
= 42703 15022
imp 42704 89
all 42705
imp 42706 89
imp 42707 89
all 42708
imp 42709 89
imp 8143 42710
all 42711
all 42712
spec 1743 127 6009
spec 42713 5 42714
spec 42702 51 42715
spec 42692 51 42716
imp 1752 1268
imp 42718 89
imp 42719 89
imp 262 42720
imp 42721 89
imp 42722 89
all 42723
imp 42724 89
imp 42725 89
all 42726
imp 42727 89
imp 2416 2382
all 42729
all 42730
imp 42731 2435
imp 42732 89
imp 42733 89
imp 262 42734
imp 42735 89
imp 42736 89
all 42737
imp 42738 89
imp 42739 89
all 42740
imp 42741 89
imp 42731 2770
imp 42743 89
imp 42744 89
imp 262 42745
imp 42746 89
imp 42747 89
all 42748
imp 42749 89
imp 42750 89
all 42751
imp 42752 89
imp 42753 119
imp 42742 42754
imp 35358 2973
imp 42756 89
imp 42757 89
imp 262 42758
imp 42759 89
imp 42760 89
all 42761
imp 42762 89
imp 42763 89
all 42764
imp 42765 89
imp 35369 119
imp 42766 42767
all 42768
spec 11223 17 11224
spec 42769 1 42770
spec 42755 5 42771
mp 1763 42772 6009
mp 42728 42773 6009
subst 981 1 5 42774 6009
mp 42675 42717 42775
subst 42617 6343 246 40781 42776
mp 42655 42668 42777
mp 42600 42647 42778
imp 5600 42581
spec 1746 127 6009
spec 42780 1613 42781
mp 5956 42782 6009
mp 42592 42779 42783
mp 42573 42584 42784
mp 42564 42565 42785
= 0 246
spec 12480 246 12481
mp 6213 42788 6215
subst 1990 246 0 6009 40780
mp 42787 42789 42790
intro 42791
mp 42560 42786 42792
mp 42554 42558 42793
mp 5661 42794 8320
mp 5922 6009 42795
intro 42796
mp 934 6009 6009
intro 42798
intro 42799
mp 1764 6009 42800
intro 42801
dne 42802
mp 934 42797 42803
intro 42804
mp 1763 6009 6009
intro 42806
intro 42807
mp 1764 6009 42808
intro 42809
dne 42810
mp 1763 42805 42811
intro 42812
mp 1765 42813 6009
mp 89 6009 42814
intro 42815
gen 42816
mp 1767 6009 42817
intro 42818
dne 42819
intro 42820
intro 42821
intro 42822
intro 42823
intro 42824
gen 42825
gen 42826
gen 42827
gen 42828
mp 1777 42550 42829
intro 42830
+ 17 19319
= 42832 1719
imp 42833 89
all 42834
imp 42835 89
spec 8503 0 6009
+ 5 39159
= 42838 39944
spec 42834 1 6009
= 42832 1
= 163 1
+ 0 163
= 1 42843
= 42843 1
+ 0 6536
spec 3 6536 6009
= 42843 2
refl 39944
law 42849
subst 42848 70 6536 8184 42850
subst 42845 42846 6536 42847 42851
subst 42844 39944 6536 42852 42850
subst 42842 6536 39944 42853 8184
subst 8181 70 5 6009 8186
subst 2170 70 39944 42854 42855
= 42832 25
refl 42838
law 42858
subst 42857 39159 0 39171 42859
subst 42841 8328 5 8334 42860
subst 42841 5 39944 42856 42861
mp 42839 42840 42862
intro 42863
mp 42836 42837 42864
intro 42865
mp 8505 6009 42866
intro 42867
gen 42868
mp 1505 6009 42869
intro 42870
dne 42871
intro 42872
gen 42873
gen 42874
mp 1747 42831 42875
intro 42876
+ 3083 13043
= 42878 14918
imp 42879 89
all 42880
imp 42881 89
spec 14932 5 6009
spec 42880 1 6009
= 42878 1
+ 1070 17
+ 36426 127
= 42887 1
+ 1071 17
+ 8624 127
= 42890 1
= 1 14910
= 14910 1
= 14910 32404
refl 1732
law 42895
subst 42894 1731 2516 21269 42896
subst 42893 2517 36436 36462 42897
subst 42893 36436 36432 36458 42898
subst 42892 1732 36432 42899 42896
+ 36439 17
+ 1139 142
+ 42902 127
= 42903 1
+ 14434 1731
+ 1139 2922
= 42906 36441
refl 42905
law 42908
subst 42907 1731 2516 21269 42909
+ 42902 1
+ 1139 143
= 42911 42912
+ 29618 5
+ 42914 1
+ 29618 8
= 42915 42916
all 42917
spec 23 14434 6009
spec 42918 127 42919
spec 42913 17 42920
subst 42904 42905 36432 42910 42921
= 42890 8879
refl 42889
law 42924
subst 42923 1071 36439 36471 42925
subst 42891 42901 36432 42922 42926
subst 42891 36432 1732 42900 42927
= 42887 8879
refl 42886
law 42930
subst 42929 1070 1071 6009 42931
subst 42888 42889 1732 42928 42932
= 1 42887
+ 36484 17
+ 28998 282
+ 42936 127
= 42937 1
+ 283 148
+ 28998 3083
= 42940 36486
refl 42939
law 42942
subst 42941 148 2514 14531 42943
+ 42936 1
+ 28998 2657
= 42945 42946
+ 8377 5
+ 42948 1
+ 8377 8
= 42949 42950
all 42951
spec 23 283 6009
spec 42952 142 42953
spec 42947 17 42954
subst 42938 42939 36482 42944 42955
subst 42929 1070 36484 36499 42931
subst 42888 42935 36482 42956 42957
subst 42934 42886 36482 42958 42931
+ 1 13043
= 42878 42960
refl 1730
law 42962
subst 42961 148 2514 14531 42963
subst 42885 2515 36503 36519 42964
subst 42885 36503 36482 36515 42965
subst 42885 36482 42886 42959 42966
subst 42885 42886 1732 42933 42967
mp 1733 42884 42968
intro 42969
mp 42882 42883 42970
intro 42971
mp 14934 6009 42972
intro 42973
gen 42974
mp 1074 6009 42975
intro 42976
dne 42977
mp 14925 6009 42978
intro 42979
gen 42980
mp 1077 6009 42981
intro 42982
dne 42983
intro 42984
gen 42985
gen 42986
gen 42987
gen 42988
mp 1744 42877 42989
intro 42990
+ 127 161
= 1103 42992
imp 42993 89
all 42994
imp 42995 89
= 1103 161
imp 42997 89
all 42998
imp 42999 89
= 926 12643
imp 43001 89
all 43002
imp 43003 89
imp 43004 8155
imp 5600 43005
= 973 18
imp 43007 89
all 43008
imp 43009 89
imp 43010 12388
imp 7806 43011
all 43012
spec 1717 127 6009
spec 43013 17 43014
spec 43006 163 43015
= 163 163
spec 42998 5 6009
refl 163
law 43019
mp 43017 43018 43020
intro 43021
mp 43000 43016 43022
= 341 1386
spec 42994 1 6009
= 1 42992
refl 1386
law 43027
subst 43026 1386 1719 6009 43028
+ 0 1101
= 1 43030
= 43030 1
+ 0 1244
spec 3 1244 6009
= 43030 2
refl 1719
law 43036
subst 43035 341 1244 7678 43037
subst 43032 43033 1244 43034 43038
subst 43031 1719 1244 43039 43037
subst 14662 1244 1719 43040 7678
subst 14662 1719 1386 43029 43041
mp 43024 43025 43042
intro 43043
mp 42996 43023 43044
mp 2088 6009 43045
intro 43046
gen 43047
mp 1722 6009 43048
intro 43049
dne 43050
mp 345 6009 43051
intro 43052
gen 43053
mp 1725 6009 43054
intro 43055
dne 43056
intro 43057
gen 43058
gen 43059
mp 1729 42991 43060
intro 43061
= 341 21226
imp 43063 89
all 43064
imp 43065 89
spec 7784 5 7797
mp 1708 43067 6009
subst 2358 8 13 21261 6009
mp 43066 43068 43069
intro 43070
intro 43071
gen 43072
gen 43073
gen 43074
mp 1718 43062 43075
intro 43076
= 1103 1731
imp 43078 89
all 43079
+ 2922 1
= 43081 142
imp 43082 89
all 43083
imp 43084 89
spec 102 142 6009
subst 7806 0 17 39924 43086
intro 43087
imp 28095 89
all 43089
imp 43090 89
spec 1699 17 6009
= 21214 34069
imp 43093 89
all 43094
imp 43095 89
= 14506 24968
imp 43097 89
all 43098
imp 43099 89
= 143 0
imp 43101 89
all 43102
imp 43103 89
imp 43100 43104
+ 562 1
= 43106 18
imp 43107 89
all 43108
imp 43109 89
imp 43110 5565
all 43111
spec 181 17 6009
spec 43112 0 43113
spec 43105 127 43114
= 43081 34069
imp 43116 89
all 43117
imp 43118 89
= 21214 2922
imp 43120 89
all 43121
imp 43122 89
+ 32450 1
= 43124 1346
imp 43125 89
all 43126
imp 43127 89
+ 1346 1
= 43129 5
imp 43130 89
all 43131
imp 43132 89
= 43124 5
imp 43134 89
all 43135
imp 43136 89
imp 43133 43137
imp 43128 43138
+ 30340 1
= 43140 17
imp 43141 89
all 43142
imp 43143 89
= 43140 5
imp 43145 89
all 43146
imp 43147 89
imp 123 43148
imp 43144 43149
all 43150
spec 140 2516 6009
spec 43151 1731 43152
spec 43139 3274 43153
= 2516 1731
= 21157 1
imp 43156 43137
spec 125 2516 6009
spec 43157 1731 43158
= 1 2922
refl 1731
law 43161
subst 43160 1731 2516 21269 43162
mp 43155 43159 43163
mp 43123 43154 43164
= 143 34069
imp 43166 89
all 43167
imp 43168 89
= 43129 282
imp 43170 89
all 43171
imp 43172 89
imp 12959 43133
imp 43173 43174
+ 13325 1
= 43176 17
imp 43177 89
all 43178
imp 43179 89
= 43176 5
imp 43181 89
all 43182
imp 43183 89
imp 123 43184
imp 43180 43185
all 43186
spec 140 1731 6009
spec 43187 127 43188
spec 43175 3274 43189
mp 43085 43190 6009
= 127 3274
imp 11155 12959
spec 125 127 6009
spec 43193 3274 43194
= 1 34069
spec 3 127 6009
refl 3274
law 43198
subst 43196 3274 127 43197 43199
mp 43192 43195 43200
mp 43169 43191 43201
mp 43119 43165 43202
mp 43096 43115 43203
mp 43091 43092 43204
mp 2026 43088 43205
intro 43206
= 39429 142
imp 43208 89
all 43209
imp 43210 89
= 43081 924
imp 43212 89
all 43213
imp 43214 89
= 43129 13043
imp 43216 89
all 43217
imp 43218 89
= 41369 5
imp 43220 89
all 43221
imp 43222 89
imp 43223 43133
imp 43219 43224
spec 43187 1103 43188
spec 43225 127 43226
= 1731 1103
imp 18397 43133
spec 125 1731 6009
spec 43229 1103 43230
= 1 924
refl 1103
law 43233
subst 43232 1103 1731 6009 43234
mp 43228 43231 43235
mp 43215 43227 43236
= 39218 142
imp 43238 89
all 43239
imp 43240 89
= 39429 13032
imp 43242 89
all 43243
imp 43244 89
= 41369 13182
imp 43246 89
all 43247
imp 43248 89
+ 13182 1
= 43250 5
imp 43251 89
all 43252
imp 43253 89
imp 43254 43223
imp 43249 43255
+ 20508 1
= 43257 17
imp 43258 89
all 43259
imp 43260 89
= 43257 5
imp 43262 89
all 43263
imp 43264 89
imp 123 43265
imp 43261 43266
all 43267
spec 140 1103 6009
spec 43268 1101 43269
spec 43256 127 43270
= 41369 971
imp 43272 89
all 43273
imp 43274 89
imp 123 43275
imp 5726 43276
+ 29625 1
= 43278 1018
imp 43279 89
all 43280
imp 43281 89
imp 123 43282
imp 11243 43283
all 43284
= 7357 127
imp 43286 89
all 43287
imp 43288 89
* 777 17
+ 43290 1
= 43291 163
imp 43292 89
all 43293
imp 43294 89
imp 123 43295
imp 43289 43296
all 43297
all 43298
spec 172 142 6009
spec 43299 142 43300
spec 43285 1 43301
spec 43277 5 43302
spec 107 142 6009
mp 28430 43303 43304
imp 375 367
spec 221 5 6009
spec 43306 1 43307
mp 215 43308 6009
mp 219 43305 43309
mp 43245 43271 43310
= 1101 127
= 13032 1
imp 43313 43254
spec 125 1101 6009
spec 43314 127 43315
mp 43312 43316 6009
mp 43241 43311 43317
mp 43211 43237 43318
mp 43085 43207 43319
mp 42387 6009 43320
intro 43321
= 973 142
imp 43323 89
all 43324
imp 43325 89
spec 43324 1 6009
= 8911 2922
= 32404 10358
= 971 142
imp 43329 43330
= 32027 13
= 29625 5
imp 43332 43333
all 43334
spec 46 926 6009
spec 43335 127 43336
spec 43331 142 43337
= 1413 1
+ 13032 926
+ 13182 971
= 43341 1
* 282 25
* 599 150
= 43344 1
= 43344 973
refl 43343
law 43347
subst 43346 25 5 6009 43348
subst 43345 924 2922 6009 43349
= 1 43344
* 599 128
+ 13182 973
= 43352 43353
spec 31843 17 31844
spec 43354 1 43355
subst 43351 43343 43340 43356 43348
subst 43342 43343 2922 43350 43357
= 1413 32404
= 1 13182
refl 13032
law 43361
subst 43360 13032 142 6009 43362
refl 8911
law 43364
subst 43359 142 13032 43363 43365
subst 43339 43340 2922 43358 43366
mp 43328 43338 43367
mp 37252 43327 43368
intro 43369
mp 43326 6009 43370
intro 43371
gen 43372
mp 122 6009 43373
intro 43374
dne 43375
mp 42387 6009 43376
intro 43377
mp 215 43322 43378
intro 43379
dne 43380
mp 42387 6009 43381
intro 43382
gen 43383
mp 43080 6009 43384
intro 43385
dne 43386
mp 7778 6009 43387
intro 43388
gen 43389
mp 344 6009 43390
intro 43391
dne 43392
intro 43393
intro 43394
gen 43395
gen 43396
gen 43397
mp 1713 43077 43398
intro 43399
spec 229 1 6009
spec 228 0 43401
mp 1698 43402 6009
mp 112 43403 27379
intro 43404
gen 43405
mp 1700 43400 43406
intro 43407
imp 3723 459
imp 147 206
imp 43410 89
imp 43409 43411
imp 43412 89
imp 43413 89
all 43414
imp 43415 89
spec 43414 1 6009
mp 1686 6009 40519
mp 132 6009 6009
intro 43419
dne 43420
intro 43421
mp 1687 43418 43422
intro 43423
mp 1690 43417 43424
intro 43425
mp 43416 6009 43426
intro 43427
gen 43428
mp 218 43309 43429
intro 43430
dne 43431
mp 1693 6009 43432
intro 43433
= 8848 5
imp 219 43435
imp 123 2920
imp 43437 89
imp 43436 43438
imp 43439 89
spec 1691 0 6009
= 8328 1
spec 228 5 43401
mp 219 43443 6009
mp 123 43444 6009
subst 43442 1 5 43445 8852
intro 43446
mp 43436 6009 43447
mp 43437 43448 35294
intro 43449
mp 43440 43441 43450
intro 43451
mp 1693 6009 43452
intro 43453
mp 215 43434 43454
intro 43455
dne 43456
gen 43457
gen 43458
mp 1695 43408 43459
intro 43460
+ 599 599
= 184 43462
imp 43463 89
all 43464
imp 43465 89
imp 43466 956
all 43467
all 43468
s 41199
+ 43470 1
s 7079
* 43472 5
s 43473
= 43471 43474
imp 43475 89
all 43476
imp 43477 89
* 1 43474
+ 43479 41199
= 17 43480
imp 43481 89
all 43482
imp 43483 89
imp 43484 89
imp 43478 43485
imp 43486 89
imp 43487 89
imp 43469 43488
imp 43489 89
imp 43490 89
imp 262 43491
imp 43492 89
imp 43493 89
all 43494
imp 43495 89
imp 43496 89
all 43497
imp 43498 89
+ 1937 1101
= 43500 11594
imp 43501 89
all 43502
imp 43503 89
imp 43504 89
all 43505
imp 43506 89
imp 43507 89
imp 43499 43508
imp 43509 89
spec 1676 41017 6009
s 2154
+ 43512 1
= 43513 1648
imp 43514 89
all 43515
imp 43516 89
+ 1653 2154
= 17 43518
imp 43519 89
all 43520
imp 43521 89
imp 43522 89
imp 43517 43523
imp 43524 89
imp 43525 89
imp 1644 43526
imp 43527 89
imp 43528 89
imp 262 43529
imp 43530 89
imp 43531 89
all 43532
imp 43533 89
imp 43534 89
all 43535
imp 43536 89
imp 1763 43537
imp 1290 2382
all 43539
all 43540
imp 43541 1314
imp 43542 89
imp 43543 89
imp 262 43544
imp 43545 89
imp 43546 89
all 43547
imp 43548 89
imp 43549 89
all 43550
imp 43551 89
imp 2396 43552
all 43553
= 184 29206
imp 43555 89
all 43556
imp 43557 89
imp 43558 4612
all 43559
all 43560
s 28097
* 43562 5
s 43563
= 1296 43564
imp 43565 89
all 43566
imp 43567 89
* 1 43564
+ 43569 1294
= 17 43570
imp 43571 89
all 43572
imp 43573 89
imp 43574 89
imp 43568 43575
imp 43576 89
imp 43577 89
imp 43561 43578
imp 43579 89
imp 43580 89
imp 262 43581
imp 43582 89
imp 43583 89
all 43584
imp 43585 89
imp 43586 89
all 43587
imp 43588 89
imp 6069 43589
all 43590
all 43591
imp 1763 43592
imp 1290 2831
all 43594
all 43595
imp 43596 1314
imp 43597 89
imp 43598 89
imp 262 43599
imp 43600 89
imp 43601 89
all 43602
imp 43603 89
imp 43604 89
all 43605
imp 43606 89
imp 6088 43607
all 43608
all 43609
imp 2396 43610
all 43611
spec 1331 127 6009
spec 43612 5 43613
spec 43593 1 43614
mp 970 43615 6009
spec 43554 5 43616
spec 43538 1 43617
mp 970 43618 6009
mp 43499 6009 43619
+ 41199 924
= 43621 927
imp 43622 89
all 43623
imp 43624 89
imp 43625 89
all 43626
imp 43627 89
imp 6416 332
imp 2465 43629
spec 1620 127 6009
spec 43630 5 43631
mp 5668 43632 6009
mp 5956 43633 6009
mp 328 8487 43634
+ 41247 971
= 43636 974
imp 43637 89
all 43638
imp 43639 89
imp 43640 89
all 43641
imp 43642 89
* 282 0
+ 41199 43644
= 43645 927
imp 43646 89
all 43647
imp 43648 89
spec 43641 0 6009
+ 1937 19321
+ 51 38667
= 43651 43652
spec 43647 59 6009
= 43645 1
* 5952 1
+ 51 43656
* 8867 5
+ 51 43658
= 43659 1
+ 51 38474
+ 51 42391
= 43662 1
+ 51 31235
+ 51 28974
= 1 43665
= 43665 319
* 142 64
= 28984 1
* 1 1101
= 28987 59
refl 43670
law 43672
subst 43671 1101 7664 38589 43673
* 7651 5
* 283 1
* 5 926
= 43676 43677
spec 85 142 13298
spec 43678 5 43679
* 1103 5
= 29004 6536
refl 43681
law 43683
subst 43682 1103 7651 14437 43684
= 1 29004
spec 32121 1 32122
spec 31716 5 43687
subst 43686 43681 43668 43688 43684
subst 43669 43681 43675 43685 43689
subst 43669 43675 43670 43680 43690
subst 43669 43670 31235 43674 43691
= 28974 926
refl 38667
law 43694
subst 43693 59 64 13318 43695
subst 42390 43668 31235 43692 43696
refl 43652
law 43698
subst 43667 38667 31235 43697 43699
subst 43666 43652 43664 43700 43699
= 43662 319
* 2285 5
= 43703 1
* 5 7651
* 17 283
= 43706 1
= 28977 14434
refl 3143
law 43709
subst 43708 59 64 13318 43710
= 1 28977
spec 84 142 23401
subst 43712 3143 43705 43713 43710
subst 43707 3143 32300 43711 43714
subst 43707 32300 31235 32339 43715
* 17 924
= 43717 70
refl 13296
law 43719
subst 43718 1103 7651 14437 43720
* 2285 1
* 17 926
= 43722 43723
spec 23399 142 23400
spec 43724 1 43725
subst 43704 13296 43705 43721 43726
subst 43704 43705 31235 43716 43727
subst 42393 1101 7664 38589 42395
subst 42392 13295 31235 43728 43729
refl 43661
law 43731
subst 43702 38474 31235 43730 43732
subst 43663 43664 43652 43701 43733
+ 51 64
= 43659 43735
= 1 13032
refl 1101
law 43738
subst 43737 1101 5952 6009 43739
refl 43657
law 43741
subst 43736 5952 1101 43740 43742
subst 43660 43661 43652 43734 43743
+ 41017 43644
* 8841 5
+ 51 43746
= 43745 43747
subst 1626 17 208 6009 7143
+ 1846 43644
= 43750 1
+ 208 51
* 43752 1
+ 51 43753
+ 6 51
* 43755 5
+ 51 43756
= 1 43757
= 43757 319
= 43756 1
* 40798 1
+ 51 5843
* 43762 5
= 43763 1
* 319 1
+ 55 43765
* 5843 5
+ 248 43767
= 43768 1
+ 1 43765
+ 5 43767
= 43771 8
= 43767 1
+ 55 41017
+ 248 427
= 43775 42219
refl 43774
law 43777
subst 43776 55 1 8034 43778
spec 14472 1 42252
subst 43773 43774 42197 43779 43780
refl 43770
law 43782
subst 43772 43765 42197 43781 43783
+ 1 43767
= 43768 43785
refl 43766
law 43787
subst 43786 55 1 8034 43788
subst 43769 43770 42198 43784 43789
* 43762 1
+ 55 14470
= 43791 43792
spec 14473 319 14474
spec 43793 1 43794
subst 43764 43766 42198 43790 43795
= 43756 64
= 43755 1
+ 319 51
+ 5843 51
= 43800 1
+ 51 8841
+ 51 1613
= 43803 319
refl 43802
law 43805
subst 43804 8841 319 8846 43806
spec 30392 51 42205
subst 43801 43802 40798 43807 43808
= 43755 8841
refl 43752
law 43811
subst 43810 208 319 8862 43812
subst 43798 43799 40798 43809 43813
refl 43753
law 43815
subst 43797 43752 40798 43814 43816
subst 43760 43761 42198 43796 43817
refl 43754
law 43819
subst 43759 43753 42198 43818 43820
subst 43758 43754 42199 43821 43820
+ 42199 0
add0 42199
law 43824
+ 42199 19321
+ 5 427
+ 5 43827
+ 51 43828
+ 43829 43644
+ 43829 1
= 43830 43831
mul0 142
law 43833
refl 43826
law 43835
subst 43832 19321 0 43834 43836
+ 1 43644
= 43750 43838
+ 41462 19321
refl 43840
law 43841
subst 43839 41462 42199 42268 43842
subst 43751 43826 43823 43837 43843
subst 43751 43823 42199 43825 43844
subst 43751 42199 43754 43822 43845
subst 43748 208 17 43749 43846
subst 43655 43657 43652 43744 43847
mp 43653 43654 43848
intro 43849
mp 43649 43650 43850
intro 43851
mp 43643 6009 43852
intro 43853
gen 43854
mp 8486 43635 43855
intro 43856
dne 43857
mp 43628 6009 43858
intro 43859
gen 43860
mp 1635 6009 43861
intro 43862
dne 43863
mp 43507 43620 43864
intro 43865
mp 43510 43511 43866
intro 43867
intro 43868
intro 43869
intro 43870
gen 43871
gen 43872
gen 43873
gen 43874
mp 1685 43461 43875
intro 43876
= 8841 51
subst 43878 0 1 27413 24971
subst 1708 8841 51 43879 6009
mp 14725 37225 43880
mp 1895 40561 43881
intro 43882
mp 206 43883 27381
intro 43884
mp 12479 27380 43885
intro 43886
intro 43887
gen 43888
gen 43889
mp 1621 43877 43890
intro 43891
spec 1593 1 6009
spec 1592 51 43893
mp 1598 43894 6009
mp 97 43895 38259
intro 43896
gen 43897
mp 1600 43892 43898
intro 43899
imp 367 2170
imp 136 43901
spec 229 5 6009
spec 43902 1 43903
imp 207 136
imp 1708 43905
spec 1583 5 6009
spec 43906 1 43907
mp 1506 43908 6009
mp 207 43909 6009
mp 123 43904 43910
mp 1804 42456 6009
mp 219 43911 43912
mp 119 6009 43913
intro 43914
subst 119 0 5 38533 6009
intro 43916
= 48 17
imp 43918 89
all 43919
imp 43920 89
spec 1589 5 6009
subst 503 1 0 6009 6009
mp 43921 43922 43923
mp 1803 43917 43924
subst 1782 1 5 43925 6340
mp 119 6009 43926
intro 43927
mp 207 43915 43928
intro 43929
dne 43930
mp 119 6009 43931
intro 43932
subst 2170 0 1 27413 6009
intro 43934
mp 206 43935 42510
mp 119 6009 43936
intro 43937
mp 1804 43933 43938
intro 43939
dne 43940
intro 43941
intro 43942
gen 43943
gen 43944
mp 1594 43900 43945
intro 43946
= 1 39366
refl 48
law 43949
subst 43948 48 5 6009 43950
subst 2170 48 0 17539 43951
mp 1803 6009 43952
intro 43953
gen 43954
mp 1587 6009 43955
intro 43956
dne 43957
intro 43958
gen 43959
mp 1590 43947 43960
intro 43961
= 39119 17
imp 43963 89
all 43964
imp 43965 89
= 128 163
imp 43967 89
all 43968
imp 43969 89
= 143 161
imp 43971 89
all 43972
imp 43973 89
= 162 5
imp 43975 89
all 43976
imp 43977 89
imp 43978 722
imp 43974 43979
imp 123 12959
imp 5565 43981
all 43982
spec 140 17 6009
spec 43983 70 43984
spec 43980 5 43985
= 143 1101
imp 43987 89
all 43988
imp 43989 89
imp 332 43990
spec 362 17 6009
spec 43991 1 43992
mp 332 43993 27384
mp 43970 43986 43994
imp 42842 43978
spec 125 70 6009
spec 43996 5 43997
mp 1503 43998 6009
mp 43966 43995 43999
intro 44000
= 163 341
subst 44002 1 0 6009 8186
subst 42842 39159 0 39171 44003
subst 2170 70 0 44004 42855
mp 1803 6009 44005
intro 44006
mp 207 44001 44007
mp 132 6009 44008
intro 44009
gen 44010
mp 1505 6009 44011
intro 44012
dne 44013
intro 44014
intro 44015
gen 44016
gen 44017
mp 1584 43962 44018
intro 44019
= 8278 1547
imp 44021 89
all 44022
imp 44023 89
+ 1552 8276
= 17 44025
imp 44026 89
all 44027
imp 44028 89
imp 44029 89
imp 44024 44030
imp 44031 89
imp 44032 89
imp 1544 44033
imp 44034 89
imp 44035 89
imp 262 44036
imp 44037 89
imp 44038 89
all 44039
imp 44040 89
imp 44041 89
all 44042
imp 44043 89
imp 2473 33401
imp 44045 89
imp 44046 89
imp 262 44047
imp 44048 89
imp 44049 89
all 44050
imp 44051 89
imp 44052 89
all 44053
imp 44054 89
imp 44055 119
imp 37279 44056
imp 36608 37669
imp 44058 89
imp 44059 89
imp 262 44060
imp 44061 89
imp 44062 89
all 44063
imp 44064 89
imp 44065 89
all 44066
imp 44067 89
imp 36619 119
imp 44068 44069
all 44070
imp 1213 4612
all 44072
all 44073
imp 44074 1268
imp 44075 89
imp 44076 89
imp 262 44077
imp 44078 89
imp 44079 89
all 44080
imp 44081 89
imp 44082 89
all 44083
imp 44084 89
imp 44074 1232
imp 44086 89
imp 44087 89
imp 262 44088
imp 44089 89
imp 44090 89
all 44091
imp 44092 89
imp 44093 89
all 44094
imp 44095 89
imp 44096 119
imp 44085 44097
all 44098
all 44099
spec 1284 127 6009
spec 44100 183 44101
spec 44071 1 44102
spec 44057 1573 44103
mp 1572 44104 6009
= 8379 2477
imp 44106 89
all 44107
imp 44108 89
+ 2482 8377
= 17 44110
imp 44111 89
all 44112
imp 44113 89
imp 44114 89
imp 44109 44115
imp 44116 89
imp 44117 89
imp 2473 44118
imp 44119 89
imp 44120 89
imp 262 44121
imp 44122 89
imp 44123 89
all 44124
imp 44125 89
imp 44126 89
all 44127
imp 44128 89
imp 5394 44129
imp 880 2382
all 44131
all 44132
s 32565
+ 44134 1
= 44135 889
imp 44136 89
all 44137
imp 44138 89
+ 894 32565
= 17 44140
imp 44141 89
all 44142
imp 44143 89
imp 44144 89
imp 44139 44145
imp 44146 89
imp 44147 89
imp 44133 44148
imp 44149 89
imp 44150 89
imp 262 44151
imp 44152 89
imp 44153 89
all 44154
imp 44155 89
imp 44156 89
all 44157
imp 44158 89
imp 2396 44159
all 44160
spec 917 127 6009
spec 44161 17 44162
spec 44130 5 44163
mp 1279 44164 6009
mp 44044 44105 44165
intro 44166
intro 44167
gen 44168
gen 44169
gen 44170
gen 44171
mp 1580 44020 44172
intro 44173
imp 1209 332
all 44175
imp 1533 44176
all 44177
imp 1181 332
all 44179
ind 1533
subst 1782 1 51 37954 6340
spec 107 51 6009
subst 332 51 1 44182 44183
intro 44184
gen 44185
mp 44180 44181 44186
subst 1606 5 1244 38060 8580
spec 339 1 6009
spec 338 127 44189
imp 5394 332
spec 44191 1 6009
mp 1243 44192 38068
mp 332 44190 44193
mp 447 44194 6009
subst 332 1244 5 44188 44195
mp 328 6009 44196
intro 44197
gen 44198
mp 1250 37994 44199
intro 44200
dne 44201
intro 44202
gen 44203
intro 44204
gen 44205
mp 44178 44187 44206
intro 44207
gen 44208
mp 1536 44174 44209
intro 44210
imp 2396 6039
imp 44212 89
imp 44213 89
all 44214
imp 44215 89
imp 44216 89
imp 466 44217
imp 332 44218
all 44219
imp 44220 89
imp 1034 44221
imp 44222 89
imp 44223 89
imp 219 44224
imp 44225 89
imp 44226 89
imp 332 44227
imp 44228 89
imp 44229 89
all 44230
imp 44231 89
imp 987 44232
imp 332 44233
imp 875 1029
imp 44235 89
imp 44236 89
all 44237
imp 44238 89
imp 970 6039
imp 44240 89
imp 44241 89
all 44242
imp 44243 89
imp 1017 6119
imp 44245 89
imp 44246 89
all 44247
imp 44248 89
imp 44249 89
imp 466 44250
imp 332 44251
all 44252
imp 44253 89
imp 44244 44254
imp 44255 89
imp 44256 89
imp 219 44257
imp 44258 89
imp 44259 89
imp 332 44260
imp 44261 89
imp 44262 89
all 44263
imp 44264 89
imp 44239 44265
imp 332 44266
all 44267
spec 1054 17 6009
spec 44268 5 44269
spec 44234 1 44270
mp 332 44271 6009
mp 940 44272 6009
imp 44216 1506
imp 1506 44216
imp 44275 89
imp 44274 44276
imp 44277 89
all 44278
imp 44279 89
imp 332 44280
imp 44281 89
imp 44282 89
all 44283
imp 44284 89
spec 44283 1 6009
mp 332 6009 6009
imp 510 44217
imp 332 44288
all 44289
imp 1763 1029
imp 44291 89
imp 44292 89
all 44293
imp 44294 89
imp 42753 6039
imp 44296 89
imp 44297 89
all 44298
imp 44299 89
imp 6069 6119
imp 44301 89
imp 44302 89
all 44303
imp 44304 89
imp 44305 89
imp 2122 44306
imp 332 44307
all 44308
imp 44216 1708
imp 44309 44310
imp 44300 44311
imp 580 44312
imp 44096 6119
imp 44314 89
imp 44315 89
all 44316
imp 44317 89
imp 6088 6155
imp 44319 89
imp 44320 89
all 44321
imp 44322 89
imp 44323 89
imp 510 44324
imp 332 44325
all 44326
imp 44305 1506
imp 44327 44328
imp 44318 44329
imp 328 44330
all 44331
imp 1243 6155
imp 44333 89
imp 44334 89
all 44335
imp 44336 89
imp 7455 89
imp 1017 44338
imp 44339 89
imp 44340 89
all 44341
imp 44342 89
imp 44343 89
imp 510 44344
imp 332 44345
all 44346
imp 970 6155
imp 44348 89
imp 44349 89
all 44350
imp 44351 89
imp 44352 1506
imp 44347 44353
imp 44337 44354
imp 328 44355
all 44356
all 44357
spec 1513 142 6009
spec 44358 127 44359
spec 44332 5 44360
spec 44313 1 44361
mp 328 44362 6009
mp 44295 44363 6009
mp 44290 44364 6009
mp 1034 44365 6009
intro 44366
mp 1515 6009 44367
imp 7880 6039
imp 44369 89
imp 44370 89
all 44371
imp 44372 89
* 810 599
= 184 44374
imp 44375 89
all 44376
imp 44377 89
imp 44378 4612
all 44379
all 44380
* 36891 5
s 44382
= 752 44383
imp 44384 89
all 44385
imp 44386 89
* 1 44383
+ 44388 127
= 17 44389
imp 44390 89
all 44391
imp 44392 89
imp 44393 89
imp 44387 44394
imp 44395 89
imp 44396 89
imp 44381 44397
imp 44398 89
imp 44399 89
imp 262 44400
imp 44401 89
imp 44402 89
all 44403
imp 44404 89
imp 44405 89
all 44406
imp 44407 89
imp 44408 6119
imp 44409 89
imp 44410 89
all 44411
imp 44412 89
imp 1457 2831
all 44414
all 44415
imp 44416 1478
imp 44417 89
imp 44418 89
imp 262 44419
imp 44420 89
imp 44421 89
all 44422
imp 44423 89
imp 44424 89
all 44425
imp 44426 89
imp 44427 6155
imp 44428 89
imp 44429 89
all 44430
imp 44431 89
all 44432
imp 44305 44433
imp 875 6155
imp 44435 89
imp 44436 89
all 44437
imp 44438 89
imp 1489 44338
imp 44440 89
imp 44441 89
all 44442
imp 44443 89
all 44444
imp 44439 44445
all 44446
spec 1498 282 6009
spec 44447 142 44448
spec 44434 17 44449
mp 44300 44450 6009
spec 44413 1 44451
subst 44305 70 5 6009 44452
mp 44373 6009 44453
intro 44454
gen 44455
mp 1505 6009 44456
intro 44457
dne 44458
intro 44459
mp 1516 44368 44460
intro 44461
gen 44462
mp 1520 44287 44463
intro 44464
mp 1523 44286 44465
intro 44466
intro 44467
mp 1038 6009 6009
intro 44469
intro 44470
mp 1040 6009 44471
intro 44472
dne 44473
mp 1038 44468 44474
intro 44475
mp 987 6009 6009
intro 44477
intro 44478
mp 1040 6009 44479
intro 44480
dne 44481
mp 987 44476 44482
intro 44483
mp 1041 6009 6009
intro 44485
intro 44486
mp 1043 6009 44487
intro 44488
dne 44489
mp 1041 44484 44490
intro 44491
mp 219 6009 6009
intro 44493
intro 44494
mp 1043 6009 44495
intro 44496
dne 44497
mp 219 44492 44498
intro 44499
mp 1044 6009 6009
intro 44501
intro 44502
mp 1046 6009 44503
intro 44504
dne 44505
mp 1044 44500 44506
intro 44507
intro 44287
intro 44509
mp 1046 6009 44510
intro 44511
dne 44512
mp 332 44508 44513
intro 44514
mp 1047 44515 6009
mp 44285 6009 44516
intro 44517
gen 44518
mp 1049 44273 44519
intro 44520
dne 44521
intro 44522
intro 44523
gen 44524
gen 44525
gen 44526
mp 1531 44211 44527
intro 44528
imp 2122 43964
imp 44530 89
imp 44531 89
all 44532
imp 44533 89
imp 44534 89
all 44535
spec 1068 1 6009
spec 1067 5 44537
mp 328 44538 6009
imp 2163 44306
imp 332 44540
spec 44541 1 6009
mp 332 44542 27384
mp 2122 44543 6009
* 810 606
+ 44545 599
= 184 44546
imp 44547 89
all 44548
imp 44549 89
imp 44550 2382
all 44551
all 44552
+ 32126 142
s 44554
* 44555 5
s 44556
= 752 44557
imp 44558 89
all 44559
imp 44560 89
* 1 44557
+ 44562 127
= 17 44563
imp 44564 89
all 44565
imp 44566 89
imp 44567 89
imp 44561 44568
imp 44569 89
imp 44570 89
imp 44553 44571
imp 44572 89
imp 44573 89
imp 262 44574
imp 44575 89
imp 44576 89
all 44577
imp 44578 89
imp 44579 89
all 44580
imp 44581 89
imp 44582 6039
imp 44583 89
imp 44584 89
all 44585
imp 44586 89
= 184 44545
imp 44588 89
all 44589
imp 44590 89
imp 44591 2382
all 44592
all 44593
s 32126
* 44595 5
s 44596
= 752 44597
imp 44598 89
all 44599
imp 44600 89
* 1 44597
+ 44602 127
= 17 44603
imp 44604 89
all 44605
imp 44606 89
imp 44607 89
imp 44601 44608
imp 44609 89
imp 44610 89
imp 44594 44611
imp 44612 89
imp 44613 89
imp 262 44614
imp 44615 89
imp 44616 89
all 44617
imp 44618 89
imp 44619 89
all 44620
imp 44621 89
imp 44622 6039
imp 44623 89
imp 44624 89
all 44625
imp 44626 89
* 2366 777
= 184 44628
imp 44629 89
all 44630
imp 44631 89
imp 44632 4612
all 44633
all 44634
* 777 599
s 44636
* 44637 5
s 44638
= 752 44639
imp 44640 89
all 44641
imp 44642 89
* 1 44639
+ 44644 127
= 17 44645
imp 44646 89
all 44647
imp 44648 89
imp 44649 89
imp 44643 44650
imp 44651 89
imp 44652 89
imp 44635 44653
imp 44654 89
imp 44655 89
imp 262 44656
imp 44657 89
imp 44658 89
all 44659
imp 44660 89
imp 44661 89
all 44662
imp 44663 89
imp 44664 6119
imp 44665 89
imp 44666 89
all 44667
imp 44668 89
+ 44628 599
= 184 44670
imp 44671 89
all 44672
imp 44673 89
imp 44674 4612
all 44675
all 44676
+ 44636 142
s 44678
* 44679 5
s 44680
= 752 44681
imp 44682 89
all 44683
imp 44684 89
* 1 44681
+ 44686 127
= 17 44687
imp 44688 89
all 44689
imp 44690 89
imp 44691 89
imp 44685 44692
imp 44693 89
imp 44694 89
imp 44677 44695
imp 44696 89
imp 44697 89
imp 262 44698
imp 44699 89
imp 44700 89
all 44701
imp 44702 89
imp 44703 89
all 44704
imp 44705 89
imp 44706 6119
imp 44707 89
imp 44708 89
all 44709
imp 44710 89
imp 44711 44305
imp 44669 44712
imp 7942 6155
imp 44714 89
imp 44715 89
all 44716
imp 44717 89
imp 1342 2831
all 44719
all 44720
imp 44721 1363
imp 44722 89
imp 44723 89
imp 262 44724
imp 44725 89
imp 44726 89
all 44727
imp 44728 89
imp 44729 89
all 44730
imp 44731 89
imp 44732 6155
imp 44733 89
imp 44734 89
all 44735
imp 44736 89
imp 44737 44323
imp 44718 44738
all 44739
imp 1243 44338
imp 44741 89
imp 44742 89
all 44743
imp 44744 89
imp 1374 44338
imp 44746 89
imp 44747 89
all 44748
imp 44749 89
imp 970 44338
imp 44751 89
imp 44752 89
all 44753
imp 44754 89
imp 44750 44755
imp 44745 44756
all 44757
all 44758
spec 1384 282 6009
spec 44759 142 44760
spec 44740 163 44761
spec 44713 1 44762
= 184 21116
imp 44764 89
all 44765
imp 44766 89
imp 44767 4612
all 44768
all 44769
s 20511
* 44771 5
s 44772
= 752 44773
imp 44774 89
all 44775
imp 44776 89
* 1 44773
+ 44778 127
= 17 44779
imp 44780 89
all 44781
imp 44782 89
imp 44783 89
imp 44777 44784
imp 44785 89
imp 44786 89
imp 44770 44787
imp 44788 89
imp 44789 89
imp 262 44790
imp 44791 89
imp 44792 89
all 44793
imp 44794 89
imp 44795 89
all 44796
imp 44797 89
imp 44798 6119
imp 44799 89
imp 44800 89
all 44801
imp 44802 89
imp 4179 6039
imp 44804 89
imp 44805 89
all 44806
imp 44807 89
spec 44434 127 44449
mp 44808 44809 6009
spec 44803 5 44810
mp 44627 44763 44811
+ 161 5
= 1 44813
refl 39119
law 44815
subst 44814 39119 17 6009 44816
subst 44305 17 39119 44817 6009
mp 44587 44812 44818
mp 44216 44544 44819
intro 44820
dne 44821
mp 2088 6009 44822
intro 44823
spec 2086 5 6009
= 161 1
= 161 162
+ 163 0
+ 161 0
= 1 44829
= 44829 1
= 44829 8848
refl 44828
law 44833
subst 44832 163 1573 13291 44834
subst 44831 41797 1573 41803 44835
subst 44830 44828 1573 44836 44834
subst 44826 1573 44828 44837 13291
subst 44827 0 1 27413 44838
subst 44826 39119 17 6009 44839
mp 37432 44825 44840
intro 44841
mp 2088 6009 44842
intro 44843
mp 207 44824 44844
intro 44845
dne 44846
intro 44847
mp 43963 6009 6009
intro 44849
intro 44850
mp 44530 6009 44851
intro 44852
dne 44853
mp 43963 44848 44854
intro 44855
mp 44530 6009 39570
intro 44857
dne 44858
mp 2122 44856 44859
intro 44860
mp 44531 44861 6009
mp 2088 6009 44862
intro 44863
gen 44864
mp 44533 6009 44865
intro 44866
dne 44867
mp 345 6009 44868
intro 44869
gen 44870
mp 44536 44539 44871
intro 44872
dne 44873
intro 44874
intro 44875
intro 44876
intro 44877
gen 44878
gen 44879
gen 44880
gen 44881
mp 1514 44529 44882
intro 44883
* 606 876
= 184 44885
imp 44886 89
all 44887
imp 44888 89
imp 44889 956
all 44890
all 44891
* 282 648
s 44893
* 44894 5
s 44895
= 752 44896
imp 44897 89
all 44898
imp 44899 89
* 1 44896
+ 44901 127
= 17 44902
imp 44903 89
all 44904
imp 44905 89
imp 44906 89
imp 44900 44907
imp 44908 89
imp 44909 89
imp 44892 44910
imp 44911 89
imp 44912 89
imp 262 44913
imp 44914 89
imp 44915 89
all 44916
imp 44917 89
imp 44918 89
all 44919
imp 44920 89
imp 44921 982
imp 44922 89
imp 44923 89
all 44924
imp 44925 89
imp 1494 44926
all 44927
* 599 0
= 184 44929
imp 44930 89
all 44931
imp 44932 89
imp 44933 860
all 44934
all 44935
s 19321
* 44937 5
s 44938
= 752 44939
imp 44940 89
all 44941
imp 44942 89
* 1 44939
+ 44944 127
= 17 44945
imp 44946 89
all 44947
imp 44948 89
imp 44949 89
imp 44943 44950
imp 44951 89
imp 44952 89
imp 44936 44953
imp 44954 89
imp 44955 89
imp 262 44956
imp 44957 89
imp 44958 89
all 44959
imp 44960 89
imp 44961 89
all 44962
imp 44963 89
imp 44964 935
imp 44965 89
imp 44966 89
all 44967
imp 44968 89
ind 1494
= 1 2601
refl 35550
law 44972
subst 44971 35550 0 35599 44973
imp 1157 306
imp 44975 89
imp 44976 89
imp 262 44977
imp 44978 89
imp 44979 89
all 44980
imp 44981 89
imp 44982 89
all 44983
imp 44984 89
= 7661 11594
imp 44986 89
all 44987
imp 44988 89
imp 44989 89
all 44990
imp 44991 89
imp 44992 89
imp 44985 44993
imp 44994 89
imp 37191 935
imp 44996 89
imp 44997 89
spec 44998 51 6009
spec 317 5 6009
mp 44985 6009 45000
mp 44992 45001 11661
intro 45002
mp 44995 44999 45003
intro 45004
subst 987 0 35550 44974 45005
mp 44969 44970 45006
+ 59 5
+ 69 17
= 45009 1
+ 64 5
* 17 6
= 1 45012
= 45012 1
* 17 5843
= 45015 1
+ 5 64
spec 8323 64 8324
+ 6347 69
= 45019 1
+ 5 59
+ 17 69
= 45022 25
refl 45021
law 45024
subst 45023 59 64 13318 45025
+ 1 69
= 45019 45027
refl 14571
law 45029
subst 45028 14547 5 41185 45030
subst 45020 45021 45017 45026 45031
* 17 319
+ 6347 70
= 45033 45034
spec 32388 51 32389
spec 45035 1 45036
subst 45016 14571 45017 45032 45037
subst 45016 45017 45011 45018 45038
= 45012 70
refl 236
law 45041
subst 45040 208 319 8862 45042
subst 45014 14570 45011 45039 45043
subst 45013 236 45011 45044 45042
= 45009 42
refl 45008
law 45047
subst 45046 59 64 13318 45048
subst 45010 45011 236 45045 45049
* 777 606
= 184 45051
imp 45052 89
all 45053
imp 45054 89
imp 45055 1003
all 45056
all 45057
s 23286
* 45059 5
s 45060
= 752 45061
imp 45062 89
all 45063
imp 45064 89
* 1 45061
+ 45066 127
= 17 45067
imp 45068 89
all 45069
imp 45070 89
imp 45071 89
imp 45065 45072
imp 45073 89
imp 45074 89
imp 45058 45075
imp 45076 89
imp 45077 89
imp 262 45078
imp 45079 89
imp 45080 89
all 45081
imp 45082 89
imp 45083 89
all 45084
imp 45085 89
imp 45086 1029
imp 45087 89
imp 45088 89
all 45089
imp 45090 89
+ 45051 599
= 184 45092
imp 45093 89
all 45094
imp 45095 89
imp 45096 1003
all 45097
all 45098
+ 23286 142
s 45100
* 45101 5
s 45102
= 752 45103
imp 45104 89
all 45105
imp 45106 89
* 1 45103
+ 45108 127
= 17 45109
imp 45110 89
all 45111
imp 45112 89
imp 45113 89
imp 45107 45114
imp 45115 89
imp 45116 89
imp 45099 45117
imp 45118 89
imp 45119 89
imp 262 45120
imp 45121 89
imp 45122 89
all 45123
imp 45124 89
imp 45125 89
all 45126
imp 45127 89
imp 45128 1029
imp 45129 89
imp 45130 89
all 45131
imp 45132 89
imp 1034 45133
imp 45091 45134
imp 1342 2382
all 45136
all 45137
imp 45138 1363
imp 45139 89
imp 45140 89
imp 262 45141
imp 45142 89
imp 45143 89
all 45144
imp 45145 89
imp 45146 89
all 45147
imp 45148 89
imp 45149 6039
imp 45150 89
imp 45151 89
all 45152
imp 45153 89
imp 44216 45154
imp 44373 45155
all 45156
imp 1243 6119
imp 45158 89
imp 45159 89
all 45160
imp 45161 89
imp 970 6119
imp 45163 89
imp 45164 89
all 45165
imp 45166 89
imp 1374 6119
imp 45168 89
imp 45169 89
all 45170
imp 45171 89
imp 45167 45172
imp 45162 45173
all 45174
all 45175
spec 1451 127 6009
spec 45176 17 45177
spec 45157 59 45178
spec 45135 5 45179
mp 1494 45180 6009
mp 1337 45181 6009
subst 1034 45008 236 45050 45182
intro 45183
gen 45184
mp 44928 45007 45185
intro 45186
gen 45187
gen 45188
gen 45189
mp 1499 44884 45190
intro 45191
= 184 13485
imp 45193 89
all 45194
imp 45195 89
imp 45196 1003
all 45197
all 45198
* 26317 5
s 45200
= 752 45201
imp 45202 89
all 45203
imp 45204 89
* 1 45201
+ 45206 127
= 17 45207
imp 45208 89
all 45209
imp 45210 89
imp 45211 89
imp 45205 45212
imp 45213 89
imp 45214 89
imp 45199 45215
imp 45216 89
imp 45217 89
imp 262 45218
imp 45219 89
imp 45220 89
all 45221
imp 45222 89
imp 45223 89
all 45224
imp 45225 89
imp 45226 1029
imp 45227 89
imp 45228 89
all 45229
imp 45230 89
= 184 13538
imp 45232 89
all 45233
imp 45234 89
imp 45235 2382
all 45236
all 45237
* 26406 5
s 45239
= 752 45240
imp 45241 89
all 45242
imp 45243 89
* 1 45240
+ 45245 127
= 17 45246
imp 45247 89
all 45248
imp 45249 89
imp 45250 89
imp 45244 45251
imp 45252 89
imp 45253 89
imp 45238 45254
imp 45255 89
imp 45256 89
imp 262 45257
imp 45258 89
imp 45259 89
all 45260
imp 45261 89
imp 45262 89
all 45263
imp 45264 89
imp 45265 6039
imp 45266 89
imp 45267 89
all 45268
imp 45269 89
= 43513 45201
imp 45271 89
all 45272
imp 45273 89
+ 45206 2154
= 17 45275
imp 45276 89
all 45277
imp 45278 89
imp 45279 89
imp 45274 45280
imp 45281 89
imp 45282 89
imp 45199 45283
imp 45284 89
imp 45285 89
imp 262 45286
imp 45287 89
imp 45288 89
all 45289
imp 45290 89
imp 45291 89
all 45292
imp 45293 89
+ 436 1018
= 45295 1021
imp 45296 89
all 45297
imp 45298 89
imp 45299 89
all 45300
imp 45301 89
imp 45302 89
imp 45294 45303
imp 45304 89
spec 45268 59 6009
= 1296 45240
imp 45307 89
all 45308
imp 45309 89
+ 45245 1294
= 17 45311
imp 45312 89
all 45313
imp 45314 89
imp 45315 89
imp 45310 45316
imp 45317 89
imp 45318 89
imp 45238 45319
imp 45320 89
imp 45321 89
imp 262 45322
imp 45323 89
imp 45324 89
all 45325
imp 45326 89
imp 45327 89
all 45328
imp 45329 89
imp 42753 45330
imp 13846 4612
all 45332
all 45333
= 36866 13853
imp 45335 89
all 45336
imp 45337 89
+ 13858 13182
= 17 45339
imp 45340 89
all 45341
imp 45342 89
imp 45343 89
imp 45338 45344
imp 45345 89
imp 45346 89
imp 45334 45347
imp 45348 89
imp 45349 89
imp 262 45350
imp 45351 89
imp 45352 89
all 45353
imp 45354 89
imp 45355 89
all 45356
imp 45357 89
imp 6069 45358
all 45359
imp 13884 2831
all 45361
all 45362
= 1296 13891
imp 45364 89
all 45365
imp 45366 89
+ 13896 1294
= 17 45368
imp 45369 89
all 45370
imp 45371 89
imp 45372 89
imp 45367 45373
imp 45374 89
imp 45375 89
imp 45363 45376
imp 45377 89
imp 45378 89
imp 262 45379
imp 45380 89
imp 45381 89
all 45382
imp 45383 89
imp 45384 89
all 45385
imp 45386 89
imp 6088 45387
all 45388
all 45389
imp 4179 45390
imp 1290 4751
all 45392
all 45393
imp 45394 1314
imp 45395 89
imp 45396 89
imp 262 45397
imp 45398 89
imp 45399 89
all 45400
imp 45401 89
imp 45402 89
all 45403
imp 45404 89
imp 6027 45405
all 45406
all 45407
imp 6069 45408
all 45409
spec 1331 142 6009
spec 45410 127 45411
spec 45391 5 45412
mp 2446 45413 6009
spec 45360 17 45414
spec 45331 1 45415
mp 1763 45416 6009
mp 45294 6009 45417
+ 2154 6028
= 45419 8678
imp 45420 89
all 45421
imp 45422 89
imp 45423 89
all 45424
imp 45425 89
+ 1832 6030
= 6029 45427
imp 45428 89
all 45429
imp 45430 89
imp 45431 89
all 45432
imp 45433 89
+ 11158 6030
= 45419 45435
imp 45436 89
all 45437
imp 45438 89
imp 45439 89
all 45440
imp 45441 89
imp 8685 45442
imp 12047 45443
+ 1294 6108
+ 11158 6110
= 45445 45446
imp 45447 89
all 45448
imp 45449 89
imp 45450 89
all 45451
imp 45452 89
imp 9005 45453
imp 12064 45454
all 45455
+ 13182 6144
+ 161 6146
= 45457 45458
imp 45459 89
all 45460
imp 45461 89
imp 45462 89
all 45463
imp 45464 89
imp 10431 45465
imp 12083 45466
all 45467
all 45468
+ 1294 7445
+ 161 7447
= 45470 45471
imp 45472 89
all 45473
imp 45474 89
imp 45475 89
all 45476
imp 45477 89
imp 10461 45478
imp 12104 45479
all 45480
all 45481
all 45482
spec 1445 282 6009
spec 45483 5 45484
spec 45469 51 45485
spec 45456 1 45486
spec 45444 51 45487
mp 12040 45488 6009
mp 1028 45489 6009
subst 45434 59 59 11286 45490
subst 45426 1832 51 25077 45491
mp 45302 45418 45492
intro 45493
mp 45305 45306 45494
intro 45495
intro 45496
mp 1028 6009 6009
intro 45498
intro 45499
mp 44291 6009 45500
intro 45501
dne 45502
mp 1028 45497 45503
intro 45504
mp 44291 6009 42808
intro 45506
dne 45507
mp 1763 45505 45508
intro 45509
mp 44292 45510 6009
mp 45270 6009 45511
intro 45512
gen 45513
mp 44294 6009 45514
intro 45515
dne 45516
intro 45517
mp 981 6009 6009
intro 45519
intro 45520
mp 1333 6009 45521
intro 45522
dne 45523
mp 981 45518 45524
intro 45525
mp 1333 6009 38065
intro 45527
dne 45528
mp 1243 45526 45529
intro 45530
mp 1334 45531 6009
mp 45231 6009 45532
intro 45533
gen 45534
mp 1336 6009 45535
intro 45536
dne 45537
intro 45538
intro 45539
gen 45540
gen 45541
gen 45542
gen 45543
mp 1452 45192 45544
intro 45545
+ 2154 971
= 45547 1432
imp 45548 89
all 45549
imp 45550 89
imp 45551 89
all 45552
imp 45553 89
+ 2154 973
= 1431 45555
imp 45556 89
all 45557
imp 45558 89
imp 45559 89
all 45560
imp 45561 89
+ 31722 1018
+ 1461 1020
= 45563 45564
imp 45565 89
all 45566
imp 45567 89
imp 45568 89
all 45569
imp 45570 89
+ 1461 1018
= 45572 8659
imp 45573 89
all 45574
imp 45575 89
imp 45576 89
all 45577
imp 45578 89
= 45563 8659
imp 45580 89
all 45581
imp 45582 89
imp 45583 89
all 45584
imp 45585 89
imp 45579 45586
imp 45571 45587
+ 32126 6028
= 45589 8136
imp 45590 89
all 45591
imp 45592 89
imp 45593 89
all 45594
imp 45595 89
= 45589 8678
imp 45597 89
all 45598
imp 45599 89
imp 45600 89
all 45601
imp 45602 89
imp 8685 45603
imp 45596 45604
all 45605
spec 14988 163 14989
spec 45606 69 45607
spec 45588 70 45608
+ 13043 1018
+ 13032 1020
= 45610 45611
imp 45612 89
all 45613
imp 45614 89
imp 45615 89
all 45616
imp 45617 89
imp 15001 45618
+ 29625 6028
+ 436 6030
= 45620 45621
imp 45622 89
all 45623
imp 45624 89
imp 45625 89
all 45626
imp 45627 89
imp 15019 45628
all 45629
+ 161 6108
+ 436 6110
= 45631 45632
imp 45633 89
all 45634
imp 45635 89
imp 45636 89
all 45637
imp 45638 89
imp 14977 45639
all 45640
all 45641
spec 1137 142 6009
spec 45642 127 45643
spec 45630 17 45644
spec 45619 5 45645
mp 1421 45646 6009
mp 45562 45609 45647
imp 8120 8111
+ 2285 6028
= 45650 8127
imp 45651 89
all 45652
imp 45653 89
imp 45654 89
all 45655
imp 45656 89
imp 15066 45657
all 45658
+ 1397 6108
+ 1399 6110
= 45660 45661
imp 45662 89
all 45663
imp 45664 89
imp 45665 89
all 45666
imp 45667 89
imp 14977 45668
all 45669
all 45670
spec 1411 142 6009
spec 45671 5 45672
spec 45659 1 45673
spec 45649 17 45674
mp 1430 45675 6009
mp 45554 45648 45676
intro 45677
intro 45678
gen 45679
gen 45680
gen 45681
gen 45682
gen 45683
mp 1446 45546 45684
intro 45685
+ 884 28981
= 45687 2563
imp 45688 89
all 45689
imp 45690 89
spec 35974 69 6009
+ 1397 28974
+ 1399 42399
= 45693 45694
spec 45689 70 6009
= 45687 1
* 17 1070
* 127 36426
= 45699 1
* 17 1071
* 127 8624
= 45702 1
+ 32223 1399
* 599 163
+ 2562 45705
= 1 45706
= 45706 1
+ 1399 32223
spec 23328 32223 23329
= 45706 23326
= 45705 1
* 282 6536
* 599 1573
= 45714 1
* 1 13032
= 31920 59
refl 45716
law 45718
subst 45717 13032 2285 28993 45719
* 14434 17
spec 31762 17 31763
* 926 17
* 971 127
= 45724 1244
refl 45723
law 45726
subst 45725 926 14434 31769 45727
= 1 45724
spec 31776 17 31777
subst 45729 45723 45713 45730 45727
subst 45715 45723 45721 45728 45731
subst 45715 45721 45716 45722 45732
subst 45715 45716 32223 45720 45733
= 45705 973
refl 42399
law 45736
subst 45735 70 6536 8184 45737
subst 45712 45713 32223 45734 45738
refl 45694
law 45740
subst 45711 42399 32223 45739 45741
subst 45708 45709 45704 45710 45742
subst 45707 45694 45704 45743 45741
* 17 36439
* 127 42902
= 45746 1
* 17 14434
+ 45748 1399
* 127 1139
+ 45750 2562
= 45751 23327
= 45750 1
* 6536 282
spec 38684 282 38685
* 163 599
= 45756 28990
refl 30866
law 45758
subst 45757 70 6536 8184 45759
= 1 45756
spec 23398 282 38695
subst 45761 30866 45748 45762 45759
subst 45753 30866 45754 45760 45763
subst 45753 45754 32223 45755 45764
refl 45749
law 45766
subst 45752 45748 32223 45765 45767
* 127 36441
+ 45750 341
= 45769 45770
spec 6371 14434 6372
spec 45771 127 45772
subst 45747 45749 45704 45768 45773
= 45702 341
refl 45701
law 45776
subst 45775 1071 36439 36471 45777
subst 45703 45745 45704 45774 45778
subst 45703 45704 45694 45744 45779
= 45699 341
refl 45698
law 45782
subst 45781 1070 1071 6009 45783
subst 45700 45701 45694 45780 45784
+ 28980 1397
= 1 45699
* 17 36484
* 127 42936
= 45789 1
+ 43706 1397
* 127 28998
+ 45792 884
= 45793 36129
= 45792 1
spec 40319 282 40320
subst 29045 28977 43706 45796 29041
subst 45795 28977 29033 29042 45797
subst 45795 29033 28980 29038 45798
refl 45791
law 45800
subst 45794 43706 28980 45799 45801
* 127 36486
+ 45792 341
= 45803 45804
spec 6371 283 6372
spec 45805 142 45806
subst 45790 45791 45786 45802 45807
subst 45781 1070 36484 36499 45783
subst 45700 45788 45786 45808 45809
subst 45787 45698 45786 45810 45783
+ 1397 28980
spec 36141 28980 36142
= 45687 36076
refl 45693
law 45815
subst 45814 28974 28980 29031 45816
subst 45697 45812 45786 45813 45817
subst 45697 45786 45698 45811 45818
subst 45697 45698 45694 45785 45819
mp 45695 45696 45820
intro 45821
mp 45691 45692 45822
intro 45823
mp 35976 6009 45824
intro 45825
gen 45826
mp 1074 6009 45827
intro 45828
dne 45829
mp 2570 6009 45830
intro 45831
gen 45832
mp 1077 6009 45833
intro 45834
dne 45835
intro 45836
gen 45837
gen 45838
gen 45839
gen 45840
mp 1412 45686 45841
intro 45842
= 42838 39158
imp 45844 89
all 45845
imp 45846 89
spec 1392 0 6009
+ 1 2601
= 45849 45849
spec 45845 0 6009
refl 45849
law 45852
mp 45850 45851 45853
intro 45854
mp 45847 45848 45855
intro 45856
gen 45857
gen 45858
mp 1396 45843 45859
intro 45860
imp 42753 89
all 45862
imp 36666 89
spec 922 142 6009
spec 45864 17 45865
imp 35369 6119
imp 45867 89
imp 45868 89
all 45869
imp 45870 89
spec 45869 1 6009
mp 42753 6009 6009
+ 161 6028
= 45874 6031
imp 45875 89
all 45876
imp 45877 89
imp 45878 89
all 45879
imp 45880 89
+ 161 6030
= 6029 45882
imp 45883 89
all 45884
imp 45885 89
imp 45886 89
all 45887
imp 45888 89
+ 1294 6110
= 8997 45890
imp 45891 89
all 45892
imp 45893 89
imp 45894 89
all 45895
imp 45896 89
= 45445 8998
imp 45898 89
all 45899
imp 45900 89
imp 45901 89
all 45902
imp 45903 89
imp 45904 9005
imp 45897 45905
= 35903 10424
imp 45907 89
all 45908
imp 45909 89
imp 45910 89
all 45911
imp 45912 89
imp 10431 45913
imp 35911 45914
all 45915
+ 142 7445
= 45917 21637
imp 45918 89
all 45919
imp 45920 89
imp 45921 89
all 45922
imp 45923 89
= 45917 10454
imp 45925 89
all 45926
imp 45927 89
imp 45928 89
all 45929
imp 45930 89
imp 10461 45931
imp 45924 45932
all 45933
all 45934
spec 1099 599 6009
spec 45935 1 45936
spec 45916 70 45937
spec 45906 51 45938
= 45874 8678
imp 45940 89
all 45941
imp 45942 89
imp 45943 89
all 45944
imp 45945 89
= 6109 45890
imp 45947 89
all 45948
imp 45949 89
imp 45950 89
all 45951
imp 45952 89
imp 45904 45953
= 6145 35904
imp 45955 89
all 45956
imp 45957 89
imp 45958 89
all 45959
imp 45960 89
imp 10431 45961
all 45962
spec 1123 599 6009
spec 45963 70 45964
spec 45954 1 45965
+ 25319 6110
= 6109 45967
imp 45968 89
all 45969
imp 45970 89
imp 45971 89
all 45972
imp 45973 89
+ 13032 6108
= 45975 45446
imp 45976 89
all 45977
imp 45978 89
imp 45979 89
all 45980
imp 45981 89
imp 12064 45982
= 12075 35904
imp 45984 89
all 45985
imp 45986 89
imp 45987 89
all 45988
imp 45989 89
+ 13043 6144
+ 436 6146
= 45991 45992
imp 45993 89
all 45994
imp 45995 89
imp 45996 89
all 45997
imp 45998 89
imp 45990 45999
all 46000
+ 161 7445
+ 436 7447
= 46002 46003
imp 46004 89
all 46005
imp 46006 89
imp 46007 89
all 46008
imp 46009 89
imp 45924 46010
all 46011
all 46012
spec 1137 599 6009
spec 46013 17 46014
spec 46001 51 46015
spec 45983 1 46016
mp 12047 46017 6009
subst 45974 70 70 8186 46018
subst 45904 55 1 8034 46019
mp 45946 45966 46020
mp 45889 45939 46021
= 649 45240
imp 46023 89
all 46024
imp 46025 89
+ 45245 142
= 17 46027
imp 46028 89
all 46029
imp 46030 89
imp 46031 89
imp 46026 46032
imp 46033 89
imp 46034 89
imp 45238 46035
imp 46036 89
imp 46037 89
imp 262 46038
imp 46039 89
imp 46040 89
all 46041
imp 46042 89
imp 46043 89
all 46044
imp 46045 89
= 184 30090
imp 46047 89
all 46048
imp 46049 89
imp 46050 4612
all 46051
all 46052
* 26431 5
s 46054
= 41732 46055
imp 46056 89
all 46057
imp 46058 89
* 1 46055
+ 46060 31722
= 17 46061
imp 46062 89
all 46063
imp 46064 89
imp 46065 89
imp 46059 46066
imp 46067 89
imp 46068 89
imp 46053 46069
imp 46070 89
imp 46071 89
imp 262 46072
imp 46073 89
imp 46074 89
all 46075
imp 46076 89
imp 46077 89
all 46078
imp 46079 89
= 752 46055
imp 46081 89
all 46082
imp 46083 89
+ 46060 127
= 17 46085
imp 46086 89
all 46087
imp 46088 89
imp 46089 89
imp 46084 46090
imp 46091 89
imp 46092 89
imp 46053 46093
imp 46094 89
imp 46095 89
imp 262 46096
imp 46097 89
imp 46098 89
all 46099
imp 46100 89
imp 46101 89
all 46102
imp 46103 89
imp 46104 42842
imp 46080 46105
= 184 30151
imp 46107 89
all 46108
imp 46109 89
imp 46110 2831
all 46111
all 46112
s 13538
* 46114 5
s 46115
= 649 46116
imp 46117 89
all 46118
imp 46119 89
* 1 46116
+ 46121 142
= 17 46122
imp 46123 89
all 46124
imp 46125 89
imp 46126 89
imp 46120 46127
imp 46128 89
imp 46129 89
imp 46113 46130
imp 46131 89
imp 46132 89
imp 262 46133
imp 46134 89
imp 46135 89
all 46136
imp 46137 89
imp 46138 89
all 46139
imp 46140 89
= 752 46116
imp 46142 89
all 46143
imp 46144 89
+ 46121 127
= 17 46146
imp 46147 89
all 46148
imp 46149 89
imp 46150 89
imp 46145 46151
imp 46152 89
imp 46153 89
imp 46113 46154
imp 46155 89
imp 46156 89
imp 262 46157
imp 46158 89
imp 46159 89
all 46160
imp 46161 89
imp 46162 89
all 46163
imp 46164 89
imp 46165 119
imp 46141 46166
all 46167
imp 7961 1268
imp 46169 89
imp 46170 89
imp 262 46171
imp 46172 89
imp 46173 89
all 46174
imp 46175 89
imp 46176 89
all 46177
imp 46178 89
imp 7972 119
imp 46179 46180
all 46181
all 46182
spec 1284 282 6009
spec 46183 2922 46184
spec 46168 70 46185
spec 46106 5 46186
= 36866 46055
imp 46188 89
all 46189
imp 46190 89
+ 46060 13182
= 17 46192
imp 46193 89
all 46194
imp 46195 89
imp 46196 89
imp 46191 46197
imp 46198 89
imp 46199 89
imp 46053 46200
imp 46201 89
imp 46202 89
imp 262 46203
imp 46204 89
imp 46205 89
all 46206
imp 46207 89
imp 46208 89
all 46209
imp 46210 89
imp 35369 46211
= 37002 13891
imp 46213 89
all 46214
imp 46215 89
+ 13896 20508
= 17 46217
imp 46218 89
all 46219
imp 46220 89
imp 46221 89
imp 46216 46222
imp 46223 89
imp 46224 89
imp 45363 46225
imp 46226 89
imp 46227 89
imp 262 46228
imp 46229 89
imp 46230 89
all 46231
imp 46232 89
imp 46233 89
all 46234
imp 46235 89
imp 6088 46236
all 46237
imp 4168 3288
imp 46239 89
imp 46240 89
imp 262 46241
imp 46242 89
imp 46243 89
all 46244
imp 46245 89
imp 46246 89
all 46247
imp 46248 89
= 1296 13930
imp 46250 89
all 46251
imp 46252 89
+ 13935 1294
= 17 46254
imp 46255 89
all 46256
imp 46257 89
imp 46258 89
imp 46253 46259
imp 46260 89
imp 46261 89
imp 37034 46262
imp 46263 89
imp 46264 89
imp 262 46265
imp 46266 89
imp 46267 89
all 46268
imp 46269 89
imp 46270 89
all 46271
imp 46272 89
imp 6027 46273
all 46274
all 46275
imp 4639 46276
imp 1290 4313
all 46278
all 46279
imp 46280 1314
imp 46281 89
imp 46282 89
imp 262 46283
imp 46284 89
imp 46285 89
all 46286
imp 46287 89
imp 46288 89
all 46289
imp 46290 89
imp 6107 46291
all 46292
all 46293
imp 6088 46294
all 46295
spec 1331 282 6009
spec 46296 142 46297
spec 46277 17 46298
mp 46249 46299 6009
spec 46238 127 46300
spec 46212 1 46301
mp 42753 46302 6009
mp 45330 46187 46303
mp 46046 46304 6009
subst 8181 70 5 46305 8186
subst 6118 5 70 46306 6009
mp 45881 46022 46307
mp 6038 45873 46308
intro 46309
mp 44297 45872 46310
intro 46311
mp 45871 6009 46312
intro 46313
gen 46314
mp 45863 45866 46315
intro 46316
dne 46317
intro 46318
mp 45227 6009 45500
intro 46320
dne 46321
mp 1028 46319 46322
intro 46323
mp 45226 6009 6009
intro 46325
intro 46326
mp 45227 6009 46327
intro 46328
dne 46329
mp 45226 46324 46330
intro 46331
mp 45228 46332 6009
mp 44300 6009 46333
intro 46334
gen 46335
mp 45230 6009 46336
intro 46337
dne 46338
intro 46339
mp 981 46340 45524
intro 46341
mp 1243 46342 45529
intro 46343
mp 1334 46344 6009
mp 44295 6009 46345
intro 46346
gen 46347
mp 1336 6009 46348
intro 46349
dne 46350
intro 46351
intro 46352
gen 46353
gen 46354
gen 46355
gen 46356
mp 1385 45861 46357
intro 46358
imp 14004 1003
all 46360
all 46361
= 1296 14011
imp 46363 89
all 46364
imp 46365 89
+ 14016 1294
= 17 46367
imp 46368 89
all 46369
imp 46370 89
imp 46371 89
imp 46366 46372
imp 46373 89
imp 46374 89
imp 46362 46375
imp 46376 89
imp 46377 89
imp 262 46378
imp 46379 89
imp 46380 89
all 46381
imp 46382 89
imp 46383 89
all 46384
imp 46385 89
imp 37981 46386
all 46387
imp 1327 46388
all 46389
imp 14045 956
all 46391
all 46392
= 43513 14052
imp 46394 89
all 46395
imp 46396 89
+ 14057 2154
= 17 46398
imp 46399 89
all 46400
imp 46401 89
imp 46402 89
imp 46397 46403
imp 46404 89
imp 46405 89
imp 46393 46406
imp 46407 89
imp 46408 89
imp 262 46409
imp 46410 89
imp 46411 89
all 46412
imp 46413 89
imp 46414 89
all 46415
imp 46416 89
imp 4853 46417
all 46418
ind 1327
+ 777 0
= 184 46421
imp 46422 89
all 46423
imp 46424 89
imp 46425 1003
all 46426
all 46427
* 16148 5
s 46429
= 752 46430
imp 46431 89
all 46432
imp 46433 89
* 1 46430
+ 46435 127
= 17 46436
imp 46437 89
all 46438
imp 46439 89
imp 46440 89
imp 46434 46441
imp 46442 89
imp 46443 89
imp 46428 46444
imp 46445 89
imp 46446 89
imp 262 46447
imp 46448 89
imp 46449 89
all 46450
imp 46451 89
imp 46452 89
all 46453
imp 46454 89
subst 38772 51 1 37216 41185
subst 28949 59 5 46456 11286
imp 598 1003
all 46458
all 46459
imp 46460 8565
imp 46461 89
imp 46462 89
imp 262 46463
imp 46464 89
imp 46465 89
all 46466
imp 46467 89
imp 46468 89
all 46469
imp 46470 89
= 1 8884
refl 8330
law 46473
subst 46472 8330 17 8888 46474
subst 46471 17 8330 46475 6009
subst 46455 5 59 46457 46476
intro 46477
gen 46478
mp 46419 46420 46479
imp 1541 2382
all 46481
all 46482
imp 46483 1561
imp 46484 89
imp 46485 89
imp 262 46486
imp 46487 89
imp 46488 89
all 46489
imp 46490 89
imp 46491 89
all 46492
imp 46493 89
= 5 28990
imp 46495 89
imp 6412 46496
imp 46497 89
imp 46498 89
all 46499
imp 46500 89
imp 46494 46501
imp 880 4612
all 46503
all 46504
imp 46505 1198
imp 46506 89
imp 46507 89
imp 262 46508
imp 46509 89
imp 46510 89
all 46511
imp 46512 89
imp 46513 89
all 46514
imp 46515 89
imp 7942 37340
imp 46517 89
imp 46518 89
all 46519
imp 46520 89
imp 46516 46521
all 46522
spec 1254 142 6009
spec 46523 5 46524
spec 46502 1 46525
mp 37981 46526 6009
+ 810 1537
= 184 46528
imp 46529 89
all 46530
imp 46531 89
imp 46532 2382
all 46533
all 46534
+ 606 650
s 46536
* 46537 5
s 46538
= 41732 46539
imp 46540 89
all 46541
imp 46542 89
* 1 46539
+ 46544 31722
= 17 46545
imp 46546 89
all 46547
imp 46548 89
imp 46549 89
imp 46543 46550
imp 46551 89
imp 46552 89
imp 46535 46553
imp 46554 89
imp 46555 89
imp 262 46556
imp 46557 89
imp 46558 89
all 46559
imp 46560 89
imp 46561 89
all 46562
imp 46563 89
+ 2366 2466
= 184 46565
imp 46566 89
all 46567
imp 46568 89
imp 46569 4612
all 46570
all 46571
s 14000
* 46573 5
s 46574
= 752 46575
imp 46576 89
all 46577
imp 46578 89
* 1 46575
+ 46580 127
= 17 46581
imp 46582 89
all 46583
imp 46584 89
imp 46585 89
imp 46579 46586
imp 46587 89
imp 46588 89
imp 46572 46589
imp 46590 89
imp 46591 89
imp 262 46592
imp 46593 89
imp 46594 89
all 46595
imp 46596 89
imp 46597 89
all 46598
imp 46599 89
* 341 282
* 1101 599
= 46602 1
* 127 14434
* 142 1139
= 46605 1103
subst 1606 5 14434 6009 8580
refl 46604
law 46608
subst 46606 14434 5 46607 46609
* 1 884
= 1 46605
= 46605 1
* 1244 282
spec 13297 282 13299
= 46602 28990
refl 46601
law 46617
subst 46616 341 1244 7678 46618
= 1 46602
spec 38668 282 38669
subst 46620 46601 46604 46621 46618
subst 46613 46601 46614 46619 46622
subst 46613 46614 46611 46615 46623
subst 46612 46604 46611 46624 46609
subst 46603 46614 46611 46615 46619
subst 46603 46611 46604 46625 46626
subst 46603 46604 163 46610 46627
* 16102 810
s 46629
+ 46630 1
= 46631 8280
imp 46632 89
all 46633
imp 46634 89
+ 8285 46629
= 17 46636
imp 46637 89
all 46638
imp 46639 89
imp 46640 89
imp 46635 46641
imp 46642 89
imp 46643 89
imp 36782 46644
imp 46645 89
imp 46646 89
imp 262 46647
imp 46648 89
imp 46649 89
all 46650
imp 46651 89
imp 46652 89
all 46653
imp 46654 89
+ 282 386
= 1 46656
= 46656 1
+ 282 10355
= 46659 1
+ 51 3083
= 46661 319
refl 14379
law 46663
subst 46662 148 2514 14531 46664
+ 282 319
+ 51 2657
= 46666 46667
+ 599 8
+ 5 3152
= 46669 46670
all 46671
spec 34 142 6009
spec 46672 51 46673
spec 46668 17 46674
subst 46660 14379 14412 46665 46675
= 46656 2657
refl 14313
law 46678
subst 46677 183 7354 8898 46679
subst 46658 14376 14412 46676 46680
subst 46657 14313 14412 46681 46679
subst 14479 14412 14313 46682 14536
imp 14151 2382
all 46684
all 46685
= 36866 14158
imp 46687 89
all 46688
imp 46689 89
+ 14163 13182
= 17 46691
imp 46692 89
all 46693
imp 46694 89
imp 46695 89
imp 46690 46696
imp 46697 89
imp 46698 89
imp 46686 46699
imp 46700 89
imp 46701 89
imp 262 46702
imp 46703 89
imp 46704 89
all 46705
imp 46706 89
imp 46707 89
all 46708
imp 46709 89
imp 14268 4612
all 46711
all 46712
imp 46713 14287
imp 46714 89
imp 46715 89
imp 262 46716
imp 46717 89
imp 46718 89
all 46719
imp 46720 89
imp 46721 89
all 46722
imp 46723 89
s 14264
= 184 46725
imp 46726 89
all 46727
imp 46728 89
imp 46729 4612
all 46730
all 46731
* 127 810
s 46733
+ 46734 1
s 14192
* 46736 5
s 46737
= 46735 46738
imp 46739 89
all 46740
imp 46741 89
* 1 46738
+ 46743 46733
= 17 46744
imp 46745 89
all 46746
imp 46747 89
imp 46748 89
imp 46742 46749
imp 46750 89
imp 46751 89
imp 46732 46752
imp 46753 89
imp 46754 89
imp 262 46755
imp 46756 89
imp 46757 89
all 46758
imp 46759 89
imp 46760 89
all 46761
imp 46762 89
imp 46724 46763
* 127 2366
s 46765
+ 46766 1
= 46767 889
imp 46768 89
all 46769
imp 46770 89
+ 894 46765
= 17 46772
imp 46773 89
all 46774
imp 46775 89
imp 46776 89
imp 46771 46777
imp 46778 89
imp 46779 89
imp 37349 46780
imp 46781 89
imp 46782 89
imp 262 46783
imp 46784 89
imp 46785 89
all 46786
imp 46787 89
imp 46788 89
all 46789
imp 46790 89
imp 6088 46791
all 46792
spec 917 282 6009
spec 46793 148 46794
spec 46764 341 46795
= 37002 14273
imp 46797 89
all 46798
imp 46799 89
+ 14278 20508
= 17 46801
imp 46802 89
all 46803
imp 46804 89
imp 46805 89
imp 46800 46806
imp 46807 89
imp 46808 89
imp 46713 46809
imp 46810 89
imp 46811 89
imp 262 46812
imp 46813 89
imp 46814 89
all 46815
imp 46816 89
imp 46817 89
all 46818
imp 46819 89
imp 6412 46820
spec 46821 1 6009
mp 7880 46822 6009
mp 46710 46796 46823
subst 46655 14184 14313 46683 46824
subst 46600 46601 163 46628 46825
intro 46826
mp 37982 6009 6009
intro 46828
intro 46829
mp 37984 6009 46830
intro 46831
dne 46832
mp 37982 46827 46833
intro 46834
mp 7880 6009 6009
intro 46836
intro 46837
mp 37984 6009 46838
intro 46839
dne 46840
mp 7880 46835 46841
intro 46842
mp 37985 46843 6009
mp 46564 6009 46844
intro 46845
gen 46846
mp 37987 46527 46847
intro 46848
dne 46849
intro 46850
gen 46851
intro 46852
gen 46853
mp 46390 46480 46854
intro 46855
gen 46856
gen 46857
gen 46858
mp 1332 46359 46859
intro 46860
imp 1544 15511
imp 46862 89
imp 46863 89
imp 262 46864
imp 46865 89
imp 46866 89
all 46867
imp 46868 89
imp 46869 89
all 46870
imp 46871 89
imp 1572 119
imp 46872 46873
all 46874
all 46875
imp 1283 46876
all 46877
imp 37180 3312
imp 46879 89
imp 46880 89
imp 262 46881
imp 46882 89
imp 46883 89
all 46884
imp 46885 89
imp 46886 89
all 46887
imp 46888 89
imp 37191 119
imp 46889 46890
all 46891
all 46892
ind 1283
subst 1782 1 51 37229 6340
spec 37226 5 37227
mp 46889 46896 6009
subst 2170 51 1 46895 46897
intro 46898
intro 46899
gen 46900
gen 46901
mp 46893 46894 46902
= 17 7651
imp 46904 89
imp 5394 46905
imp 46906 89
imp 46907 89
all 46908
imp 4179 37983
imp 46910 89
imp 46911 89
all 46912
imp 46913 89
imp 44055 46914
imp 44133 1198
imp 46916 89
imp 46917 89
imp 262 46918
imp 46919 89
imp 46920 89
all 46921
imp 46922 89
imp 46923 89
all 46924
imp 46925 89
imp 44096 46496
imp 46927 89
imp 46928 89
all 46929
imp 46930 89
imp 46926 46931
all 46932
spec 1254 127 6009
spec 46933 17 46934
spec 46915 5 46935
mp 46872 46936 6009
= 17 14434
imp 46938 89
imp 4179 46939
imp 46940 89
imp 46941 89
all 46942
imp 4639 46496
imp 46944 89
imp 46945 89
all 46946
imp 46947 89
imp 36619 46948
spec 46523 127 46524
spec 46949 5 46950
mp 37279 46951 6009
= 28998 1
mp 46938 6009 6009
intro 46954
intro 46955
mp 46940 6009 46956
intro 46957
dne 46958
subst 1626 17 14434 46959 7143
= 28998 28990
imp 4168 2973
imp 46962 89
imp 46963 89
imp 262 46964
imp 46965 89
imp 46966 89
all 46967
imp 46968 89
imp 46969 89
all 46970
imp 46971 89
imp 4615 2946
imp 46973 89
imp 46974 89
imp 262 46975
imp 46976 89
imp 46977 89
all 46978
imp 46979 89
imp 46980 89
all 46981
imp 46982 89
imp 4639 2170
imp 46983 46984
imp 17754 3762
imp 46986 89
imp 46987 89
imp 262 46988
imp 46989 89
imp 46990 89
all 46991
imp 46992 89
imp 46993 89
all 46994
imp 46995 89
imp 17765 119
imp 46996 46997
all 46998
spec 46999 5 6009
spec 46985 1 47000
= 127 283
imp 47002 89
imp 46972 47003
mp 46972 6009 6009
intro 47005
intro 47006
mp 47004 6009 47007
intro 47008
dne 47009
mp 46972 47001 47010
mp 4179 6009 6009
intro 47012
intro 47013
mp 46940 6009 47014
intro 47015
dne 47016
mp 4179 47011 47017
refl 283
law 47019
subst 46961 5 1 47018 47020
subst 46953 14434 17 46960 47021
mp 47002 6009 6009
intro 47023
intro 47024
mp 47004 6009 47025
intro 47026
dne 47027
subst 11155 283 17 47022 47028
mp 11154 6009 47029
intro 47030
gen 47031
mp 46943 46952 47032
intro 47033
dne 47034
mp 37 6009 47035
intro 47036
gen 47037
mp 46909 46937 47038
intro 47039
dne 47040
intro 47041
intro 47042
gen 47043
gen 47044
intro 47045
gen 47046
mp 46878 46903 47047
gen 47048
mp 1285 46861 47049
intro 47050
imp 46909 89
= 127 14434
imp 47053 89
imp 4179 47054
imp 47055 89
imp 47056 89
all 47057
imp 47058 89
= 142 28990
imp 47060 89
imp 4639 47061
imp 47062 89
imp 47063 89
all 47064
imp 47065 89
spec 47064 1 6009
= 599 995
imp 47068 89
all 47069
imp 47070 89
imp 47071 89
imp 994 47072
imp 47073 89
imp 33591 47074
imp 2416 47075
all 47076
all 47077
imp 47078 33615
imp 47079 89
imp 47080 89
imp 33584 47081
imp 47082 89
imp 47083 89
all 47084
imp 47085 89
spec 4177 17 6009
= 943 33638
imp 47088 89
all 47089
imp 47090 89
+ 33643 941
= 282 47092
imp 47093 89
all 47094
imp 47095 89
imp 47096 89
imp 47091 47097
imp 47098 89
imp 834 47099
imp 1213 47100
all 47101
all 47102
imp 47103 33554
imp 47104 89
imp 47105 89
imp 33636 47106
imp 47107 89
spec 47084 5 6009
= 990 26947
imp 47110 89
all 47111
imp 47112 89
+ 26952 988
= 599 47114
imp 47115 89
all 47116
imp 47117 89
imp 47118 89
imp 47113 47119
imp 47120 89
imp 33674 47121
imp 24597 47122
= 2369 33691
imp 47124 89
all 47125
imp 47126 89
+ 33696 2367
= 606 47128
imp 47129 89
all 47130
imp 47131 89
imp 47132 89
imp 47127 47133
imp 47134 89
imp 615 47135
imp 5960 47136
all 47137
spec 47138 5 6009
spec 47123 1 47139
mp 1541 47140 33719
mp 834 47141 6009
intro 47142
intro 47143
gen 47144
gen 47145
mp 47103 6009 47146
mp 33553 47147 6009
intro 47148
mp 47105 33662 47149
intro 47150
mp 47108 47109 47151
intro 47152
mp 47086 47087 47153
intro 47154
mp 4179 6009 47155
= 1141 33738
imp 47157 89
all 47158
imp 47159 89
+ 33743 1139
= 127 47161
imp 47162 89
all 47163
imp 47164 89
imp 47165 89
imp 47160 47166
imp 47167 89
spec 33777 14434 33819
mp 33763 47169 6009
= 847 25455
imp 47171 89
all 47172
imp 47173 89
+ 25460 845
= 142 47175
imp 47176 89
all 47177
imp 47178 89
imp 47179 89
imp 47174 47180
imp 47181 89
imp 33837 47182
imp 16184 47183
imp 1541 47100
all 47185
spec 47186 142 6009
spec 47184 1 47187
mp 33825 47188 33857
mp 33553 47189 6009
mp 47168 47170 47190
mp 47053 47156 47191
intro 47192
mp 47056 47067 47193
intro 47194
mp 47066 6009 47195
intro 47196
gen 47197
mp 33555 33569 47198
intro 47199
dne 47200
intro 47201
mp 1199 6009 25890
intro 47203
dne 47204
mp 1197 47202 47205
intro 47206
mp 883 6009 6009
intro 47208
intro 47209
mp 1199 6009 47210
intro 47211
dne 47212
mp 883 47207 47213
intro 47214
mp 1200 6009 6009
intro 47216
intro 47217
mp 1202 6009 47218
intro 47219
dne 47220
mp 1200 47215 47221
intro 47222
mp 1202 6009 33895
intro 47224
dne 47225
mp 262 47223 47226
intro 47227
mp 1203 47228 6009
mp 47059 6009 47229
intro 47230
gen 47231
mp 1205 6009 47232
intro 47233
dne 47234
mp 47052 6009 47235
intro 47236
gen 47237
mp 1208 6009 47238
intro 47239
dne 47240
intro 47241
gen 47242
gen 47243
gen 47244
mp 1255 47051 47245
intro 47246
mp 1171 6009 25386
intro 47248
dne 47249
mp 1169 33922 47250
intro 47251
mp 1157 6009 6009
intro 47253
intro 47254
mp 1171 6009 47255
intro 47256
dne 47257
mp 1157 47252 47258
intro 47259
mp 1172 6009 6009
intro 47261
intro 47262
mp 1174 6009 47263
intro 47264
dne 47265
mp 1172 47260 47266
intro 47267
mp 1174 6009 33895
intro 47269
dne 47270
mp 262 47268 47271
intro 47272
mp 1175 47273 6009
mp 7753 6009 47274
intro 47275
gen 47276
mp 1177 6009 47277
intro 47278
dne 47279
mp 1895 6009 47280
intro 47281
gen 47282
mp 1180 6009 47283
intro 47284
dne 47285
intro 47286
gen 47287
gen 47288
mp 1185 47247 47289
intro 47290
+ 1294 28981
= 47292 45555
imp 47293 89
all 47294
imp 47295 89
spec 45569 69 6009
+ 161 28974
+ 436 42399
= 47298 47299
spec 47294 70 6009
= 47292 1
* 1070 17
* 36426 127
= 47304 1
* 1071 17
* 8624 127
= 47307 1
+ 2154 45705
= 1 47309
= 47309 1
+ 1 45705
= 47309 47312
refl 47299
law 47314
subst 47313 436 1399 23379 47315
subst 47311 45694 45709 45742 47316
subst 47311 45709 45704 45710 47317
subst 47310 47299 45704 47318 47315
* 36439 17
* 42902 127
= 47321 1
+ 45721 436
+ 31914 2154
= 47324 1
+ 32223 436
+ 31233 2154
+ 31233 1
= 47327 47328
refl 47326
law 47330
subst 47329 436 1399 23379 47331
+ 1 2154
= 47324 47333
= 31914 1
subst 47335 45716 32223 45720 45722
refl 47323
law 47337
subst 47334 45721 32223 47336 47338
subst 47325 47326 45704 47332 47339
* 42902 1
+ 31760 1103
= 47341 47342
* 42914 1
+ 29619 59
= 47344 47345
all 47346
spec 80 14434 6009
spec 47347 127 47348
spec 47343 17 47349
subst 47322 47323 45704 47340 47350
= 47307 1244
refl 47306
law 47353
subst 47352 1071 36439 36471 47354
subst 47308 47320 45704 47351 47355
subst 47308 45704 47299 47319 47356
= 47304 1244
refl 47303
law 47359
subst 47358 1070 1071 6009 47360
subst 47305 47306 47299 47357 47361
= 1 47304
* 36484 17
* 42936 127
= 47365 1
+ 28997 161
* 28998 127
+ 47368 1294
= 47369 1
+ 28980 161
+ 31316 1294
= 47372 31318
refl 47371
law 47374
subst 47373 161 1397 38564 47375
+ 1 1294
= 47369 47377
= 47368 1
subst 47379 28987 28980 28996 29003
refl 47367
law 47381
subst 47378 28997 28980 47380 47382
subst 47370 47371 45786 47376 47383
* 42936 1
+ 28999 926
= 47385 47386
* 42948 1
+ 40276 59
= 47388 47389
all 47390
spec 80 283 6009
spec 47391 142 47392
spec 47387 17 47393
subst 47366 47367 45786 47384 47394
subst 47358 1070 36484 36499 47360
subst 47305 47364 45786 47395 47396
subst 47363 47303 45786 47397 47360
+ 1 28981
= 47292 47399
refl 47298
law 47401
subst 47400 161 1397 38564 47402
subst 47302 45693 45812 45817 47403
subst 47302 45812 45786 45813 47404
subst 47302 45786 47303 47398 47405
subst 47302 47303 47299 47362 47406
mp 47300 47301 47407
intro 47408
mp 47296 47297 47409
intro 47410
mp 45571 6009 47411
intro 47412
gen 47413
mp 1074 6009 47414
intro 47415
dne 47416
mp 45562 6009 47417
intro 47418
gen 47419
mp 1077 6009 47420
intro 47421
dne 47422
intro 47423
gen 47424
gen 47425
gen 47426
gen 47427
mp 1138 47291 47428
intro 47429
spec 39036 1 6009
= 1104 1102
spec 39026 5 6009
+ 142 13032
= 1 47434
refl 1102
law 47436
subst 47435 1102 1104 6009 47437
mp 47432 47433 47438
intro 47439
mp 39028 47431 47440
intro 47441
mp 39038 6009 47442
intro 47443
gen 47444
mp 1107 6009 47445
intro 47446
dne 47447
mp 39031 6009 47448
intro 47449
gen 47450
mp 1110 6009 47451
intro 47452
dne 47453
intro 47454
gen 47455
gen 47456
gen 47457
mp 1124 47430 47458
intro 47459
= 1413 35823
imp 47461 89
all 47462
imp 47463 89
imp 47464 89
all 47465
imp 47466 89
= 14993 40173
imp 47468 89
all 47469
imp 47470 89
imp 47471 89
all 47472
imp 47473 89
= 15012 10382
imp 47475 89
all 47476
imp 47477 89
imp 47478 89
all 47479
imp 47480 89
+ 777 6108
+ 599 6110
= 47482 47483
imp 47484 89
all 47485
imp 47486 89
imp 47487 89
all 47488
imp 47489 89
* 777 148
+ 606 47491
= 47492 10382
imp 47493 89
all 47494
imp 47495 89
spec 47488 150 6009
* 606 150
+ 599 47498
* 606 25
+ 142 47500
= 47499 47501
spec 47494 25 6009
= 47492 1
+ 36558 1018
+ 606 20511
+ 47506 43290
= 47507 1
+ 282 29625
+ 47509 1018
+ 599 37035
+ 47511 43290
= 47512 1
+ 8650 29625
+ 599 43290
+ 47515 37035
= 47516 1
+ 40173 29625
+ 8966 37035
= 47519 1
+ 29618 142
+ 16169 47521
* 777 150
+ 282 47523
= 1 47524
= 47524 1
+ 16169 29618
+ 142 47527
+ 941 32565
+ 282 47529
= 47530 1
+ 142 29618
+ 16169 47532
+ 282 32565
+ 941 47534
+ 941 1
= 47535 47536
spec 14497 29618 14498
refl 47533
law 47539
subst 47537 47532 47521 47538 47540
+ 282 47536
+ 941 2657
= 47542 47543
spec 46672 16169 46673
spec 47544 29618 47545
subst 47531 47533 47522 47541 47546
= 47524 2657
= 47523 1
* 606 42
* 777 14315
= 47551 1
+ 1020 29625
+ 6028 37035
= 47554 1
+ 16169 29625
+ 941 37035
= 47557 47536
= 6030 37361
spec 66 606 6009
spec 47559 17 47560
refl 47556
law 47562
subst 47558 29625 29618 47561 47563
+ 1 37035
= 47554 47565
spec 47559 1 47560
refl 47553
law 47568
subst 47566 1020 16169 47567 47569
subst 47555 47556 47527 47564 47570
* 810 8
+ 6108 6110
= 47572 47573
all 47574
spec 74 606 6009
spec 47575 1 47576
spec 32243 17 47577
subst 47552 47553 47527 47571 47578
= 47523 6030
spec 8880 1 8881
refl 47500
law 47582
subst 47580 25 42 47581 47583
subst 47549 47550 47527 47579 47584
refl 47501
law 47586
subst 47548 47500 47527 47585 47587
subst 47526 47528 47522 47547 47588
subst 47525 47501 47522 47589 47587
+ 16169 142
+ 47591 29618
+ 941 282
+ 47593 32565
= 47594 1
+ 47593 1
= 47596 47543
+ 37470 5
+ 47598 1
+ 37470 8
= 47599 47600
all 47601
spec 23 16169 6009
spec 47602 142 47603
spec 47597 29618 47604
subst 47595 47533 47522 47541 47605
+ 47591 29625
+ 47593 37035
= 47608 47596
refl 47607
law 47610
subst 47609 29625 29618 47561 47611
= 47519 47565
= 8966 1
+ 142 16169
spec 14497 16169 14498
= 8966 2657
refl 40173
law 47618
subst 47617 1020 16169 47567 47619
subst 47614 47615 47591 47616 47620
refl 47518
law 47622
subst 47613 40173 47591 47621 47623
subst 47520 47607 47592 47612 47624
subst 47520 47592 47522 47606 47625
subst 47520 47522 47501 47590 47626
= 47516 47565
refl 47514
law 47629
subst 47628 8650 40173 6009 47630
subst 47517 47518 47501 47627 47631
+ 29618 282
+ 845 47633
= 1 47516
+ 845 282
+ 47636 29618
+ 37453 599
+ 47638 32565
= 47639 1
+ 282 29618
+ 845 47641
+ 599 32565
+ 37453 47643
+ 37453 1
= 47644 47645
spec 30472 29618 30473
refl 47642
law 47648
subst 47646 47641 47633 47647 47649
+ 47638 1
+ 37453 3152
= 47651 47652
+ 46733 5
+ 47654 1
+ 46733 8
= 47655 47656
all 47657
spec 23 845 6009
spec 47658 282 47659
spec 47653 29618 47660
subst 47640 47642 47634 47650 47661
+ 47636 29625
+ 47638 37035
= 47664 47651
refl 47663
law 47666
subst 47665 29625 29618 47561 47667
= 47515 1
+ 282 845
spec 30472 845 30473
= 47515 3152
spec 47559 5 47560
refl 8650
law 47674
subst 47672 1018 845 47673 47675
subst 47669 47670 47636 47671 47676
subst 47628 8650 47636 47677 47630
subst 47517 47663 47637 47668 47678
subst 47517 47637 47634 47662 47679
subst 47635 47514 47634 47680 47630
+ 47633 845
+ 32565 599
+ 47683 37453
= 47684 1
+ 29618 47636
+ 32565 47645
+ 32565 1
+ 37453 47688
= 47687 47689
+ 37466 8
+ 37466 1
+ 5 47692
= 47691 47693
all 47694
spec 34 29618 6009
spec 47695 845 47696
spec 47690 282 47697
+ 29618 47670
+ 599 37453
+ 32565 47700
= 47701 47688
refl 47699
law 47703
subst 47702 47670 47636 47671 47704
+ 47683 1
+ 32565 3152
= 47706 47707
+ 37466 5
+ 47709 1
= 47710 47691
all 47711
spec 23 29618 6009
spec 47712 282 47713
spec 47708 845 47714
subst 47685 47699 47686 47705 47715
subst 47685 47686 47634 47698 47716
+ 47633 1018
+ 47683 43290
= 47719 47706
refl 47718
law 47721
subst 47720 1018 845 47673 47722
+ 1 43290
= 47512 47724
= 47511 1
= 47511 3152
refl 47509
law 47728
subst 47727 29625 29618 47561 47729
subst 47726 47641 47633 47647 47730
refl 47510
law 47732
subst 47725 47509 47633 47731 47733
subst 47513 47718 47682 47723 47734
subst 47513 47682 47634 47717 47735
subst 47513 47634 47514 47681 47736
subst 47513 47514 47501 47632 47737
= 47507 47724
refl 47505
law 47740
subst 47739 36558 47509 6009 47741
subst 47508 47510 47501 47738 47742
+ 8377 599
+ 845 47744
= 1 47507
+ 47744 845
+ 30745 606
+ 47748 37453
= 47749 1
+ 845 599
+ 8377 47751
+ 30745 47645
+ 37453 30747
= 47753 47754
* 282 810
+ 47756 8
+ 47756 1
+ 5 47758
= 47757 47759
all 47760
spec 34 8377 6009
spec 47761 845 47762
spec 47755 599 47763
+ 599 845
+ 8377 47765
+ 606 37453
+ 30745 47767
= 47768 30747
spec 16141 845 16142
refl 47766
law 47771
subst 47769 47765 47751 47770 47772
+ 47748 1
+ 30745 6564
= 47774 47775
+ 47756 5
+ 47777 1
= 47778 47757
all 47779
spec 23 8377 6009
spec 47780 599 47781
spec 47776 845 47782
subst 47750 47766 47752 47773 47783
subst 47750 47752 47745 47764 47784
+ 47744 1018
+ 47748 43290
= 47787 47774
refl 47786
law 47789
subst 47788 1018 845 47673 47790
= 47506 1
+ 599 8377
spec 16141 8377 16142
= 47506 6564
spec 47559 127 47560
refl 36558
law 47797
subst 47795 20508 8377 47796 47798
subst 47792 47793 47744 47794 47799
subst 47739 36558 47744 47800 47741
subst 47508 47786 47747 47791 47801
subst 47508 47747 47745 47785 47802
subst 47746 47505 47745 47803 47741
+ 845 8377
+ 599 47805
+ 37453 30745
+ 606 47807
= 47808 1
+ 845 47793
+ 606 30745
+ 37453 47811
= 47812 47645
refl 47810
law 47814
subst 47813 47793 47744 47794 47815
+ 606 47645
+ 37453 6564
= 47817 47818
spec 30458 845 30459
spec 47819 8377 47820
subst 47809 47810 47745 47816 47821
= 47492 6564
= 47491 1
* 606 14315
* 777 2514
= 47826 1
+ 1018 20508
+ 43290 20511
= 47829 1
+ 845 20508
+ 37453 20511
= 47832 47645
refl 47831
law 47834
subst 47833 20508 8377 47796 47835
+ 1 20511
= 47829 47837
refl 47828
law 47839
subst 47838 1018 845 47673 47840
subst 47830 47831 47805 47836 47841
* 777 25
+ 43290 6030
= 47843 47844
spec 47575 5 47576
spec 47845 127 47846
subst 47827 47828 47805 47842 47847
= 47491 6030
refl 47498
law 47850
subst 47849 150 14315 14368 47851
subst 47824 47825 47805 47848 47852
refl 47499
law 47854
subst 47823 47498 47805 47853 47855
subst 47504 47806 47745 47822 47856
subst 47504 47745 47505 47804 47857
subst 47504 47505 47501 47743 47858
mp 47502 47503 47859
intro 47860
mp 47496 47497 47861
intro 47862
mp 47490 6009 47863
intro 47864
gen 47865
mp 40176 6009 47866
intro 47867
dne 47868
mp 47481 6009 47869
intro 47870
gen 47871
mp 40179 6009 47872
intro 47873
dne 47874
mp 47474 6009 47875
intro 47876
gen 47877
mp 1074 6009 47878
intro 47879
dne 47880
mp 47467 6009 47881
intro 47882
gen 47883
mp 1077 6009 47884
intro 47885
dne 47886
intro 47887
intro 47888
gen 47889
gen 47890
gen 47891
gen 47892
mp 1100 47460 47893
intro 47894
spec 425 1 6009
mp 332 47896 6009
imp 39126 89
all 47898
imp 47899 89
imp 39139 89
all 47901
imp 47902 89
subst 1606 5 208 6009 8580
+ 3393 5
= 47905 142
imp 47906 89
all 47907
imp 47908 89
imp 47909 89
imp 40583 47910
imp 47911 89
imp 47912 89
all 47913
spec 403 1 6009
spec 402 17 47915
+ 8279 1
= 47917 282
imp 47918 89
imp 10534 47919
imp 47920 89
imp 47921 89
all 47922
imp 47923 89
imp 47924 89
all 47925
imp 47926 89
+ 655 1
= 47928 599
imp 47929 89
imp 4373 47930
imp 47931 89
imp 47932 89
all 47933
imp 47934 89
imp 47935 89
all 47936
imp 47937 89
spec 47936 1 6009
imp 673 47907
imp 47940 89
spec 47922 5 6009
mp 673 6009 6009
mp 47906 47943 6009
intro 47944
mp 47941 47942 47945
intro 47946
mp 47924 47939 47947
intro 47948
mp 47938 6009 47949
intro 47950
gen 47951
mp 47908 6009 47952
intro 47953
dne 47954
intro 47955
mp 47909 6009 6009
intro 47957
intro 47958
mp 47911 6009 47959
intro 47960
dne 47961
mp 47909 47956 47962
intro 47963
mp 40583 6009 6009
intro 47965
intro 47966
mp 47911 6009 47967
intro 47968
dne 47969
mp 40583 47964 47970
intro 47971
mp 47912 47972 6009
mp 47927 6009 47973
intro 47974
gen 47975
mp 47914 47916 47976
intro 47977
dne 47978
subst 47903 208 5 47904 47979
mp 47900 6009 47980
intro 47981
gen 47982
mp 211 47897 47983
intro 47984
dne 47985
intro 47986
gen 47987
gen 47988
mp 1069 47895 47989
intro 47990
imp 466 44234
all 47992
all 47993
imp 40583 44234
imp 466 44306
imp 332 47996
all 47997
imp 47998 89
imp 44216 47999
imp 48000 89
imp 48001 89
imp 219 48002
imp 48003 89
imp 48004 89
imp 332 48005
imp 48006 89
imp 48007 89
all 48008
imp 48009 89
imp 1034 48010
imp 332 48011
imp 466 48012
all 48013
spec 48014 208 6009
spec 47995 1 48015
mp 40579 48016 10763
gen 48017
intro 48018
all 47995
imp 47993 48020
all 48021
imp 2649 1052
all 48023
ind 47993
mp 48024 48025 35523
imp 1036 89
imp 48027 89
imp 332 48028
imp 48029 89
imp 48030 89
all 48031
imp 48032 89
imp 48033 89
imp 107 1042
imp 48035 89
imp 48036 89
imp 332 48037
imp 48038 89
spec 44230 1 6009
mp 107 6009 12676
imp 44288 89
imp 48042 89
imp 332 48043
imp 48044 89
imp 48045 89
all 48046
imp 48047 89
spec 48046 1 6009
mp 1034 40655 6009
intro 48050
mp 48027 44287 48051
intro 48052
mp 48030 48049 48053
intro 48054
mp 48048 6009 48055
intro 48056
intro 48057
intro 48058
gen 48059
mp 1038 44477 48060
intro 48061
mp 1041 48041 48062
intro 48063
mp 48036 44287 48064
intro 48065
mp 48039 48040 48066
intro 48067
mp 44232 6009 48068
intro 48069
imp 367 48002
imp 48071 89
imp 48072 89
imp 332 48073
imp 48074 89
imp 48075 89
all 48076
imp 48077 89
imp 466 44324
imp 332 48079
all 48080
imp 48081 89
imp 44305 48082
imp 48083 89
imp 48084 89
imp 219 48085
imp 48086 89
imp 48087 89
imp 332 48088
imp 48089 89
imp 48090 89
all 48091
imp 48092 89
imp 44216 48093
imp 332 48094
imp 510 48095
spec 48096 1 6009
mp 466 48097 6009
mp 332 48098 6009
mp 1034 48099 6009
imp 451 48085
imp 48101 89
imp 48102 89
imp 332 48103
imp 48104 89
imp 48105 89
all 48106
imp 48107 89
spec 48106 1 6009
imp 136 123
imp 462 48110
spec 140 1 6009
spec 139 5 48112
spec 48111 17 48113
mp 219 48114 6009
mp 462 48115 12707
mp 367 6009 48116
mp 44216 6009 6009
mp 47998 48118 6009
intro 48119
mp 48001 48117 48120
intro 48121
mp 48072 44287 48122
intro 48123
mp 48075 48109 48124
intro 48125
intro 48126
mp 47998 6009 6009
intro 48128
intro 48129
mp 48000 6009 48130
intro 48131
dne 48132
mp 47998 48127 48133
intro 48134
intro 48118
intro 48136
mp 48000 6009 48137
intro 48138
dne 48139
mp 44216 48135 48140
intro 48141
mp 48001 6009 6009
intro 48143
intro 48144
mp 48003 6009 48145
intro 48146
dne 48147
mp 48001 48142 48148
intro 48149
mp 48003 6009 44495
intro 48151
dne 48152
mp 219 48150 48153
intro 48154
mp 48004 6009 6009
intro 48156
intro 48157
mp 48006 6009 48158
intro 48159
dne 48160
mp 48004 48155 48161
intro 48162
mp 48006 6009 44510
intro 48164
dne 48165
mp 332 48163 48166
intro 48167
mp 48007 48168 6009
mp 48108 6009 48169
intro 48170
gen 48171
mp 48009 48100 48172
intro 48173
dne 48174
intro 48175
mp 1034 6009 6009
intro 48177
intro 48178
mp 1036 6009 48179
intro 48180
dne 48181
mp 1034 48176 48182
intro 48183
mp 1036 6009 40657
intro 48185
dne 48186
mp 466 48184 48187
intro 48188
mp 48027 6009 6009
intro 48190
intro 48191
mp 48029 6009 48192
intro 48193
dne 48194
mp 48027 48189 48195
intro 48196
mp 48029 6009 44510
intro 48198
dne 48199
mp 332 48197 48200
intro 48201
mp 48030 48202 6009
mp 48078 6009 48203
intro 48204
gen 48205
mp 48032 6009 48206
intro 48207
dne 48208
mp 44232 6009 48209
intro 48210
mp 48034 48070 48211
intro 48212
dne 48213
intro 48214
intro 48215
intro 48216
imp 2122 48095
spec 48218 1 6009
mp 510 48219 40737
intro 48220
gen 48221
mp 48014 48217 48222
intro 48223
gen 48224
intro 48225
gen 48226
mp 48022 48026 48227
mp 47994 48019 48228
gen 48229
gen 48230
mp 1055 47991 48231
intro 48232
imp 1209 89
all 48234
imp 48235 89
imp 921 48236
all 48237
imp 1181 89
all 48239
imp 48240 89
ind 921
spec 48239 51 6009
mp 317 48243 8065
intro 48244
mp 48241 48242 48245
imp 1572 89
all 48247
imp 48248 89
spec 48247 6536 6009
mp 914 48250 8409
intro 48251
mp 48249 6009 48252
intro 48253
gen 48254
mp 920 6009 48255
intro 48256
dne 48257
intro 48258
gen 48259
mp 48238 48246 48260
gen 48261
mp 923 48233 48262
intro 48263
s 31261
+ 48265 1
= 48266 2477
imp 48267 89
all 48268
imp 48269 89
+ 2482 31261
= 17 48271
imp 48272 89
all 48273
imp 48274 89
imp 48275 89
imp 48270 48276
imp 48277 89
imp 48278 89
imp 2473 48279
imp 48280 89
imp 48281 89
imp 262 48282
imp 48283 89
imp 48284 89
all 48285
imp 48286 89
imp 48287 89
all 48288
imp 48289 89
imp 48278 34447
imp 48291 89
imp 48292 89
all 48293
imp 48294 89
imp 48295 89
all 48296
spec 34466 1397 34468
s 31538
+ 48299 1
= 48300 5966
imp 48301 89
all 48302
imp 48303 89
+ 5971 31538
= 17 48305
imp 48306 89
all 48307
imp 48308 89
imp 48309 89
imp 48304 48310
imp 48311 89
imp 48312 89
imp 36608 48313
imp 48314 89
imp 48315 89
imp 262 48316
imp 48317 89
imp 48318 89
all 48319
imp 48320 89
imp 48321 89
all 48322
imp 48323 89
* 606 810
s 48325
+ 48326 1
= 48327 5061
imp 48328 89
all 48329
imp 48330 89
+ 5066 48325
= 17 48332
imp 48333 89
all 48334
imp 48335 89
imp 48336 89
imp 48331 48337
imp 48338 89
imp 48339 89
imp 5059 48340
imp 48341 89
imp 48342 89
imp 262 48343
imp 48344 89
imp 48345 89
all 48346
imp 48347 89
imp 48348 89
all 48349
imp 48350 89
= 282 2374
imp 48352 89
all 48353
imp 48354 89
imp 48355 89
imp 2373 48356
imp 48357 89
imp 33562 48358
imp 5960 48359
all 48360
all 48361
= 127 48305
imp 48363 89
all 48364
imp 48365 89
imp 48366 89
imp 48304 48367
imp 48368 89
imp 48369 89
imp 48362 48370
imp 48371 89
imp 48372 89
imp 34530 48373
imp 48374 89
imp 48375 89
all 48376
imp 48377 89
spec 48349 5 6009
spec 48376 1 6009
= 990 34586
imp 48381 89
all 48382
imp 48383 89
+ 34591 988
= 599 48385
imp 48386 89
all 48387
imp 48388 89
imp 48389 89
imp 48384 48390
imp 48391 89
spec 34633 37361 34637
mp 34603 48393 34646
= 2369 25612
imp 48395 89
all 48396
imp 48397 89
+ 25617 2367
= 606 48399
imp 48400 89
all 48401
imp 48402 89
imp 48403 89
imp 48398 48404
imp 48405 89
imp 25803 48406
imp 12911 48407
= 4599 34663
imp 48409 89
all 48410
imp 48411 89
+ 34668 4597
= 777 48413
imp 48414 89
all 48415
imp 48416 89
imp 48417 89
imp 48412 48418
imp 48419 89
imp 786 48420
imp 2927 48421
all 48422
spec 48423 5 6009
spec 48408 1 48424
mp 2416 48425 6009
mp 26354 48426 34841
mp 48392 48394 48427
intro 48428
mp 2416 48429 34858
mp 1002 6009 48430
intro 48431
* 17 2366
s 48433
+ 48434 1
= 48435 34866
imp 48436 89
all 48437
imp 48438 89
+ 34871 48433
= 282 48440
imp 48441 89
all 48442
imp 48443 89
imp 48444 89
imp 48439 48445
imp 48446 89
= 2369 34883
imp 48448 89
all 48449
imp 48450 89
+ 34888 2367
= 282 48452
imp 48453 89
all 48454
imp 48455 89
imp 48456 89
imp 48451 48457
imp 48458 89
subst 48459 599 1 35031 6009
subst 48447 606 5 34880 48460
mp 1002 6009 48461
intro 48462
mp 34584 48432 48463
intro 48464
dne 48465
intro 48466
intro 48467
gen 48468
gen 48469
mp 2473 6009 48470
mp 48278 48471 6009
intro 48472
mp 48281 34582 48473
intro 48474
mp 48284 48380 48475
intro 48476
mp 48378 48379 48477
intro 48478
intro 48479
mp 48291 6009 35055
intro 48481
dne 48482
mp 34446 48480 48483
intro 48484
mp 48278 6009 6009
intro 48486
intro 48487
mp 48291 6009 48488
intro 48489
dne 48490
mp 48278 48485 48491
intro 48492
mp 48292 48493 6009
mp 48351 6009 48494
intro 48495
gen 48496
mp 48294 6009 48497
intro 48498
dne 48499
mp 48324 6009 48500
intro 48501
gen 48502
mp 48297 48298 48503
intro 48504
dne 48505
intro 48506
mp 865 6009 35085
intro 48508
dne 48509
mp 766 48507 48510
intro 48511
mp 863 6009 6009
intro 48513
intro 48514
mp 865 6009 48515
intro 48516
dne 48517
mp 863 48512 48518
intro 48519
mp 866 6009 6009
intro 48521
intro 48522
mp 868 6009 48523
intro 48524
dne 48525
mp 866 48520 48526
intro 48527
mp 868 6009 33895
intro 48529
dne 48530
mp 262 48528 48531
intro 48532
mp 869 48533 6009
mp 48290 6009 48534
intro 48535
gen 48536
mp 871 6009 48537
intro 48538
dne 48539
mp 44044 6009 48540
intro 48541
gen 48542
mp 874 6009 48543
intro 48544
dne 48545
intro 48546
gen 48547
gen 48548
gen 48549
mp 918 48264 48550
intro 48551
= 7 25650
imp 48553 89
all 48554
imp 48555 89
+ 25655 5
= 777 48557
imp 48558 89
all 48559
imp 48560 89
imp 48561 89
imp 48556 48562
imp 48563 89
imp 48564 89
all 48565
imp 819 89
all 48567
imp 48568 89
= 2366 274
imp 48570 89
all 48571
imp 48572 89
imp 48573 89
imp 272 48574
imp 48575 89
imp 48576 89
all 48577
imp 48578 89
all 48579
spec 423 599 6009
spec 48580 282 48581
spec 48569 5 48582
* 648 777
s 48584
= 7 48585
imp 48586 89
all 48587
imp 48588 89
* 1 48585
+ 48590 5
= 810 48591
imp 48592 89
all 48593
imp 48594 89
imp 48595 89
imp 48589 48596
imp 48597 89
* 648 599
s 48599
= 184 48600
imp 48601 89
all 48602
imp 48603 89
* 1 48600
+ 48605 17
= 606 48606
imp 48607 89
all 48608
imp 48609 89
imp 48610 89
imp 48604 48611
imp 48612 89
= 7 48600
imp 48614 89
all 48615
imp 48616 89
+ 48605 5
= 606 48618
imp 48619 89
all 48620
imp 48621 89
imp 48622 89
imp 48617 48623
imp 48624 89
imp 48625 119
imp 48613 48626
* 650 606
s 48628
= 184 48629
imp 48630 89
all 48631
imp 48632 89
* 1 48629
+ 48634 17
= 777 48635
imp 48636 89
all 48637
imp 48638 89
imp 48639 89
imp 48633 48640
imp 48641 89
= 7 48629
imp 48643 89
all 48644
imp 48645 89
+ 48634 5
= 777 48647
imp 48648 89
all 48649
imp 48650 89
imp 48651 89
imp 48646 48652
imp 48653 89
imp 48654 119
imp 48642 48655
all 48656
* 386 777
s 48658
= 184 48659
imp 48660 89
all 48661
imp 48662 89
* 1 48659
+ 48664 17
= 810 48665
imp 48666 89
all 48667
imp 48668 89
imp 48669 89
imp 48663 48670
imp 48671 89
= 7 48659
imp 48673 89
all 48674
imp 48675 89
+ 48664 5
= 810 48677
imp 48678 89
all 48679
imp 48680 89
imp 48681 89
imp 48676 48682
imp 48683 89
imp 48684 119
imp 48672 48685
all 48686
all 48687
= 2366 549
imp 48689 89
all 48690
imp 48691 89
imp 48692 89
imp 547 48693
imp 48694 89
= 2366 704
imp 48696 89
all 48697
imp 48698 89
imp 48699 89
imp 703 48700
imp 48701 89
imp 48702 119
imp 48695 48703
all 48704
all 48705
all 48706
spec 717 282 6009
spec 48707 142 48708
spec 48688 17 48709
spec 48657 1 48710
spec 48627 5 48711
imp 48598 48625
imp 3536 48713
imp 770 34709
all 48715
spec 48716 17 6009
spec 48714 1 48717
mp 3864 48718 6009
mp 48564 48719 6009
mp 33674 48712 48720
mp 26945 48721 6009
subst 48598 1 5 48722 6009
mp 25663 6009 48723
intro 48724
gen 48725
mp 48566 48583 48726
intro 48727
dne 48728
intro 48729
intro 48730
intro 48731
gen 48732
gen 48733
gen 48734
gen 48735
gen 48736
gen 48737
gen 48738
mp 844 48552 48739
intro 48740
imp 451 371
imp 332 48742
all 48743
+ 8934 1
= 48745 5
imp 48746 89
all 48747
imp 48748 89
imp 48749 89
imp 48744 48750
imp 48751 89
imp 48752 89
imp 332 48753
imp 48754 89
imp 48755 89
all 48756
+ 3724 1
= 48758 5
imp 48759 89
all 48760
imp 48761 89
imp 48762 89
imp 374 48763
imp 48764 89
imp 48765 89
imp 332 48766
imp 48767 89
imp 48768 89
all 48769
imp 48770 89
spec 384 128 6009
spec 48771 5 48772
imp 819 281
imp 1213 48774
all 48775
all 48776
imp 48777 89
imp 1267 48778
imp 48779 89
imp 48780 89
all 48781
imp 48782 89
imp 48783 89
all 48784
imp 48785 89
imp 786 737
imp 770 48787
all 48788
all 48789
imp 48790 89
all 48791
imp 27986 371
imp 332 48793
all 48794
imp 819 737
imp 1213 48796
all 48797
all 48798
imp 48799 89
all 48800
imp 48801 89
imp 12965 48802
imp 48795 48803
imp 332 48804
imp 34708 737
imp 598 48806
all 48807
all 48808
imp 48809 89
all 48810
imp 48811 89
imp 34173 48812
imp 374 48813
imp 332 48814
all 48815
= 2726 608
imp 48817 89
all 48818
imp 48819 89
imp 48820 89
imp 605 48821
imp 48822 89
imp 48823 737
imp 598 48824
all 48825
all 48826
imp 48827 89
all 48828
imp 48829 89
imp 25700 48830
imp 374 48831
imp 332 48832
all 48833
all 48834
spec 750 142 6009
spec 48835 127 48836
spec 48816 17 48837
spec 48805 1 48838
mp 332 48839 6009
mp 48744 48840 6009
= 2657 8934
imp 48842 89
all 48843
imp 48844 89
= 3152 3724
imp 48846 89
all 48847
imp 48848 89
imp 48762 12965
imp 48849 48850
imp 123 34173
imp 6568 48852
all 48853
spec 140 142 6009
spec 48854 12643 48855
spec 48851 1 48856
= 12643 12643
spec 48843 5 6009
refl 12643
law 48860
mp 48858 48859 48861
intro 48862
mp 48845 48857 48863
mp 48749 48864 6009
mp 12959 48841 48865
imp 34708 281
imp 2416 48867
all 48868
all 48869
imp 48870 89
imp 14095 48871
imp 48872 89
imp 48873 89
all 48874
imp 48875 89
imp 48876 89
all 48877
imp 48878 89
= 649 34347
imp 48880 89
all 48881
imp 48882 89
* 1 34347
+ 48884 142
= 5 48885
imp 48886 89
all 48887
imp 48888 89
imp 48889 89
imp 48883 48890
imp 48891 89
= 142 26347
imp 48893 89
all 48894
imp 48895 89
imp 48896 89
imp 26345 48897
imp 48898 89
= 127 26347
imp 48900 89
all 48901
imp 48902 89
imp 48903 89
imp 26345 48904
imp 48905 89
imp 48899 48906
imp 1213 48907
all 48908
all 48909
imp 48910 89
imp 48892 48911
imp 48912 89
imp 48913 89
all 48914
imp 27986 503
imp 332 48916
all 48917
imp 39633 584
imp 332 48919
all 48920
* 876 142
s 48922
= 184 48923
imp 48924 89
all 48925
imp 48926 89
* 1 48923
+ 48928 17
= 5 48929
imp 48930 89
all 48931
imp 48932 89
imp 48933 89
imp 48927 48934
imp 48935 89
= 282 608
imp 48937 89
all 48938
imp 48939 89
imp 48940 89
imp 605 48941
imp 48942 89
imp 48943 622
imp 2416 48944
all 48945
all 48946
imp 48947 89
imp 48936 48948
imp 48949 89
imp 48950 89
all 48951
imp 48952 89
imp 367 48953
imp 48921 48954
imp 580 48955
imp 367 455
imp 332 48957
all 48958
= 5 26938
imp 48960 89
all 48961
imp 48962 89
imp 48963 89
imp 26936 48964
imp 48965 89
= 599 779
imp 48967 89
all 48968
imp 48969 89
imp 48970 89
imp 776 48971
imp 48972 89
= 127 779
imp 48974 89
all 48975
imp 48976 89
imp 48977 89
imp 776 48978
imp 48979 89
imp 48973 48980
imp 598 48981
all 48982
all 48983
imp 48984 89
imp 48966 48985
imp 48986 89
imp 48987 89
all 48988
imp 48989 89
imp 451 48990
imp 48959 48991
imp 447 48992
all 48993
spec 638 1 6009
spec 637 5 48995
spec 48994 127 48996
spec 48956 17 48997
mp 328 48998 6009
mp 48918 48999 6009
= 48758 17
imp 49001 89
all 49002
imp 49003 89
= 128 3724
imp 49005 89
all 49006
imp 49007 89
= 143 28097
imp 49009 89
all 49010
imp 49011 89
+ 28097 1
= 49013 5
imp 49014 89
all 49015
imp 49016 89
imp 49017 722
imp 49012 49018
spec 43983 8934 43984
spec 49019 5 49020
= 15067 8934
spec 49006 282 6009
spec 8880 282 8881
mp 49022 49023 49024
intro 49025
mp 49008 49021 49026
mp 49004 49027 6009
mp 132 49000 49028
imp 34731 281
imp 2815 49030
all 49031
all 49032
imp 49033 89
imp 6618 49034
imp 49035 89
imp 49036 89
all 49037
imp 49038 89
imp 49039 89
all 49040
imp 49041 89
spec 49040 1 6009
imp 819 48906
imp 1213 49044
all 49045
all 49046
imp 49047 89
imp 48892 49048
imp 49049 89
spec 48874 17 6009
mp 48892 6009 6009
= 282 25796
imp 49053 89
all 49054
imp 49055 89
imp 49056 89
imp 25795 49057
imp 49058 89
= 142 25796
imp 49060 89
all 49061
imp 49062 89
imp 49063 89
imp 25795 49064
imp 49065 89
imp 49059 49066
imp 12867 49067
= 282 779
imp 49069 89
all 49070
imp 49071 89
imp 49072 89
imp 776 49073
imp 49074 89
imp 48973 49075
imp 2815 49076
all 49077
spec 49078 5 6009
spec 49068 1 49079
mp 1213 49080 6009
* 386 810
s 49082
= 7 49083
imp 49084 89
all 49085
imp 49086 89
* 1 49083
+ 49088 5
= 2366 49089
imp 49090 89
all 49091
imp 49092 89
imp 49093 89
imp 49087 49094
imp 49095 89
imp 49096 49059
imp 12867 49097
imp 34731 48973
imp 2815 49099
all 49100
spec 49101 5 6009
spec 49098 1 49102
mp 1213 49103 6009
mp 819 49104 6009
mp 48899 49081 49105
intro 49106
intro 49107
gen 49108
gen 49109
mp 49047 49052 49110
intro 49111
mp 49050 49051 49112
intro 49113
mp 48876 49043 49114
intro 49115
intro 49116
mp 48910 6009 6009
intro 49118
intro 49119
mp 48912 6009 49120
intro 49121
dne 49122
mp 48910 49117 49123
intro 49124
intro 49052
intro 49126
mp 48912 6009 49127
intro 49128
dne 49129
mp 48892 49125 49130
intro 49131
mp 48913 49132 6009
mp 49042 6009 49133
intro 49134
gen 49135
mp 48915 49029 49136
intro 49137
dne 49138
mp 48879 6009 49139
intro 49140
gen 49141
mp 48792 48866 49142
intro 49143
dne 49144
intro 49145
mp 48749 6009 6009
intro 49147
intro 49148
mp 48751 6009 49149
intro 49150
dne 49151
mp 48749 49146 49152
intro 49153
mp 48744 6009 6009
intro 49155
intro 49156
mp 48751 6009 49157
intro 49158
dne 49159
mp 48744 49154 49160
intro 49161
mp 48752 6009 6009
intro 49163
intro 49164
mp 48754 6009 49165
intro 49166
dne 49167
mp 48752 49162 49168
intro 49169
mp 48754 6009 44510
intro 49171
dne 49172
mp 332 49170 49173
intro 49174
mp 48755 49175 6009
mp 48786 6009 49176
intro 49177
gen 49178
mp 48757 48773 49179
intro 49180
dne 49181
gen 49182
gen 49183
gen 49184
gen 49185
mp 803 48741 49186
intro 49187
imp 786 48906
imp 2213 49189
all 49190
all 49191
imp 49192 89
all 49193
imp 49194 89
imp 367 49195
all 49196
spec 49196 5 6009
mp 5692 49198 12715
intro 49199
= 184 648
imp 49201 89
all 49202
imp 49203 89
imp 49204 49189
all 49205
all 49206
imp 49207 89
all 49208
imp 49209 89
imp 510 49210
imp 49196 49211
all 49212
imp 266 738
all 49214
all 49215
imp 49216 89
all 49217
imp 49218 89
imp 12662 49219
ind 49196
= 0 274
imp 49222 89
all 49223
imp 49224 89
imp 49225 89
imp 272 49226
imp 49227 89
imp 26354 49228
imp 266 49229
all 49230
all 49231
spec 49217 0 6009
mp 49232 49233 35282
intro 49234
intro 49235
mp 49220 49221 49236
mp 367 6009 6009
imp 819 622
imp 8517 49239
all 49240
all 49241
imp 49242 89
all 49243
imp 49244 89
imp 25803 89
all 49246
imp 786 89
all 49248
imp 49249 89
= 810 274
imp 49251 89
all 49252
imp 49253 89
imp 49254 89
imp 272 49255
imp 49256 89
imp 49257 89
all 49258
imp 49259 89
all 49260
spec 423 282 6009
spec 49261 142 49262
spec 49250 5 49263
imp 34708 48980
imp 880 49265
all 49266
all 49267
imp 49268 89
all 49269
imp 49270 89
= 5 26569
imp 49272 89
all 49273
imp 49274 89
imp 49275 89
imp 26567 49276
imp 49277 89
imp 49075 48980
imp 770 49279
all 49280
all 49281
imp 49282 89
imp 49278 49283
imp 49284 89
imp 49285 89
all 49286
imp 27986 2275
imp 332 49288
all 49289
= 5 26636
imp 49291 89
all 49292
imp 49293 89
imp 49294 89
imp 26634 49295
imp 49296 89
= 599 812
imp 49298 89
all 49299
imp 49300 89
imp 49301 89
imp 809 49302
imp 49303 89
= 127 812
imp 49305 89
all 49306
imp 49307 89
imp 49308 89
imp 809 49309
imp 49310 89
imp 49304 49311
imp 1213 49312
all 49313
all 49314
imp 49315 89
imp 49297 49316
imp 49317 89
imp 49318 89
all 49319
imp 49320 89
imp 27986 49321
imp 49290 49322
imp 13756 49323
imp 367 6468
imp 332 49325
all 49326
= 5 25656
imp 49328 89
all 49329
imp 49330 89
imp 49331 89
imp 25654 49332
imp 49333 89
= 606 34701
imp 49335 89
all 49336
imp 49337 89
imp 49338 89
imp 34699 49339
imp 49340 89
= 127 34701
imp 49342 89
all 49343
imp 49344 89
imp 49345 89
imp 34699 49346
imp 49347 89
imp 49341 49348
imp 598 49349
all 49350
all 49351
imp 49352 89
imp 49334 49353
imp 49354 89
imp 49355 89
all 49356
imp 49357 89
imp 39633 49358
imp 49327 49359
imp 6545 49360
all 49361
= 777 608
imp 49363 89
all 49364
imp 49365 89
imp 49366 89
imp 605 49367
imp 49368 89
imp 49369 622
imp 598 49370
all 49371
all 49372
imp 49373 89
imp 594 49374
imp 49375 89
imp 49376 89
all 49377
imp 49378 89
imp 367 49379
imp 587 49380
imp 580 49381
all 49382
all 49383
spec 638 5 6009
spec 49384 127 49385
spec 49362 17 49386
spec 49324 1 49387
mp 447 49388 6009
imp 37386 2275
imp 332 49390
spec 49391 1 6009
mp 332 49392 6009
imp 12959 123
imp 27494 49394
spec 139 127 48112
spec 49395 282 49396
mp 451 49397 6009
mp 5337 49398 6009
mp 39633 49393 49399
intro 49400
intro 49401
gen 49402
mp 458 49389 49403
= 6564 142
imp 49405 89
all 49406
imp 49407 89
imp 25700 123
imp 12446 49409
spec 139 599 48112
spec 49410 127 49411
imp 26785 26922
imp 819 37404
all 49414
= 8 2366
imp 49416 89
all 49417
imp 49418 89
imp 48576 49419
all 49420
all 49421
spec 643 599 6009
spec 49422 282 49423
spec 49415 17 49424
spec 49413 1 49425
mp 25803 49426 6009
mp 37386 49412 49427
mp 49408 49428 6009
mp 451 49404 49429
imp 34731 49311
imp 1541 49431
all 49432
all 49433
imp 49434 89
all 49435
imp 49436 89
spec 49435 1 6009
= 5 282
imp 49439 89
= 599 48677
imp 49441 89
all 49442
imp 49443 89
imp 49444 89
imp 48676 49445
imp 49446 89
= 142 48677
imp 49448 89
all 49449
imp 49450 89
imp 49451 89
imp 48676 49452
imp 49453 89
imp 49447 49454
imp 12821 49455
= 282 34701
imp 49457 89
all 49458
imp 49459 89
imp 49460 89
imp 34699 49461
imp 49462 89
imp 49341 49463
imp 2416 49464
all 49465
spec 49466 5 6009
spec 49456 1 49467
mp 770 49468 6009
* 386 2366
s 49470
= 7 49471
imp 49472 89
all 49473
imp 49474 89
* 1 49471
+ 49476 5
= 2726 49477
imp 49478 89
all 49479
imp 49480 89
imp 49481 89
imp 49475 49482
imp 49483 89
imp 49484 49447
imp 12821 49485
imp 34755 49341
imp 2416 49487
all 49488
spec 49489 5 6009
spec 49486 1 49490
mp 770 49491 6009
mp 34708 49492 6009
mp 49075 49469 49493
intro 49494
spec 34846 282 34847
mp 880 36740 6009
mp 25988 49496 49497
mp 49440 49498 6009
mp 770 49495 49499
mp 48980 6009 49500
intro 49501
* 6 777
s 49503
= 184 49504
imp 49505 89
all 49506
imp 49507 89
* 1 49504
+ 49509 17
= 142 49510
imp 49511 89
all 49512
imp 49513 89
imp 49514 89
imp 49508 49515
imp 49516 89
subst 1606 5 282 6009 8580
* 876 810
s 49519
= 7 49520
imp 49521 89
all 49522
imp 49523 89
* 1 49520
+ 49525 5
= 2366 49526
imp 49527 89
all 49528
imp 49529 89
imp 49530 89
imp 49524 49531
imp 49532 89
* 1537 777
s 49534
= 7 49535
imp 49536 89
all 49537
imp 49538 89
* 1 49535
+ 49540 5
= 142 49541
imp 49542 89
all 49543
imp 49544 89
imp 49545 89
imp 49539 49546
imp 49547 89
= 649 49520
imp 49549 89
all 49550
imp 49551 89
+ 49525 142
= 2366 49553
imp 49554 89
all 49555
imp 49556 89
imp 49557 89
imp 49552 49558
imp 49559 89
* 1537 2366
s 49561
= 2474 49562
imp 49563 89
all 49564
imp 49565 89
* 1 49562
+ 49567 282
= 2726 49568
imp 49569 89
all 49570
imp 49571 89
imp 49572 89
imp 49566 49573
imp 49574 89
= 7 49562
imp 49576 89
all 49577
imp 49578 89
+ 49567 5
= 2726 49580
imp 49581 89
all 49582
imp 49583 89
imp 49584 89
imp 49579 49585
imp 49586 89
imp 49587 11155
imp 49575 49588
* 2466 2726
s 49590
= 184 49591
imp 49592 89
all 49593
imp 49594 89
* 1 49591
+ 49596 17
= 2663 49597
imp 49598 89
all 49599
imp 49600 89
imp 49601 89
imp 49595 49602
imp 49603 89
= 7 49591
imp 49605 89
all 49606
imp 49607 89
+ 49596 5
= 2663 49609
imp 49610 89
all 49611
imp 49612 89
imp 49613 89
imp 49608 49614
imp 49615 89
imp 49616 119
imp 49604 49617
all 49618
* 386 2663
s 49620
= 184 49621
imp 49622 89
all 49623
imp 49624 89
* 1 49621
+ 49626 17
= 2718 49627
imp 49628 89
all 49629
imp 49630 89
imp 49631 89
imp 49625 49632
imp 49633 89
= 7 49621
imp 49635 89
all 49636
imp 49637 89
+ 49626 5
= 2718 49639
imp 49640 89
all 49641
imp 49642 89
imp 49643 89
imp 49638 49644
imp 49645 89
imp 49646 119
imp 49634 49647
all 49648
all 49649
= 3194 549
imp 49651 89
all 49652
imp 49653 89
imp 49654 89
imp 547 49655
imp 49656 89
= 3194 704
imp 49658 89
all 49659
imp 49660 89
imp 49661 89
imp 703 49662
imp 49663 89
imp 49664 119
imp 49657 49665
all 49666
all 49667
all 49668
spec 717 810 6009
spec 49669 777 49670
spec 49650 282 49671
spec 49619 127 49672
spec 49589 1 49673
mp 49560 49674 6009
mp 49533 49675 6009
subst 49548 127 1 49676 6009
intro 49677
* 6 2366
s 49679
= 184 49680
imp 49681 89
all 49682
imp 49683 89
* 1 49680
+ 49685 17
= 2726 49686
imp 49687 89
all 49688
imp 49689 89
imp 49690 89
imp 49684 49691
imp 49692 89
subst 6469 282 5 49518 33173
subst 49693 5 282 49694 6009
mp 49533 49678 49695
subst 49517 282 5 49518 49696
mp 48980 6009 49697
intro 49698
mp 49440 49502 49699
intro 49700
dne 49701
intro 49702
intro 49703
gen 49704
gen 49705
mp 49268 49438 49706
intro 49707
intro 49708
mp 49282 6009 6009
intro 49710
intro 49711
mp 49284 6009 49712
intro 49713
dne 49714
mp 49282 49709 49715
intro 49716
mp 49278 6009 6009
intro 49718
intro 49719
mp 49284 6009 49720
intro 49721
dne 49722
mp 49278 49717 49723
intro 49724
mp 49285 49725 6009
mp 49437 6009 49726
intro 49727
gen 49728
mp 49287 49430 49729
intro 49730
dne 49731
mp 49271 6009 49732
intro 49733
gen 49734
mp 49247 49264 49735
intro 49736
dne 49737
mp 49245 6009 49738
intro 49739
gen 49740
mp 49194 49238 49741
intro 49742
dne 49743
intro 49744
imp 201 123
imp 12692 49746
spec 139 208 48112
spec 49747 17 49748
spec 117 1 6009
mp 117 49749 49750
mp 510 49751 6009
mp 367 49745 49752
intro 49753
intro 49754
gen 49755
mp 49213 49237 49756
mp 49197 49200 49757
intro 49758
intro 49759
intro 49760
gen 49761
gen 49762
gen 49763
gen 49764
mp 751 49188 49765
intro 49766
+ 557 5
= 49768 282
imp 49769 89
all 49770
imp 49771 89
imp 49772 89
imp 703 49773
imp 49774 89
+ 557 17
= 49776 282
imp 49777 89
all 49778
imp 49779 89
imp 49780 89
imp 547 49781
imp 49782 89
* 26563 1
+ 49784 127
= 49785 599
imp 49786 89
all 49787
imp 49788 89
imp 49789 89
imp 26730 49790
imp 49791 89
+ 49784 5
= 49793 599
imp 49794 89
all 49795
imp 49796 89
imp 49797 89
imp 26789 49798
imp 49799 89
imp 49800 2170
imp 49792 49801
* 26630 1
+ 49803 17
= 49804 606
imp 49805 89
all 49806
imp 49807 89
imp 49808 89
imp 26634 49809
imp 49810 89
= 7 26630
imp 49812 89
all 49813
imp 49814 89
+ 49803 5
= 49816 606
imp 49817 89
all 49818
imp 49819 89
imp 49820 89
imp 49815 49821
imp 49822 89
imp 49823 119
imp 49811 49824
all 49825
= 674 777
imp 49827 89
all 49828
imp 49829 89
imp 49830 89
imp 673 49831
imp 49832 89
= 392 777
imp 49834 89
all 49835
imp 49836 89
imp 49837 89
imp 390 49838
imp 49839 89
imp 49840 119
imp 49833 49841
all 49842
all 49843
spec 693 142 6009
spec 49844 267 49845
spec 49826 5 49846
spec 49802 1 49847
imp 26797 49800
* 601 1
+ 49850 5
= 49851 606
imp 49852 89
all 49853
imp 49854 89
imp 49855 89
imp 605 49856
imp 49857 89
imp 615 49858
all 49859
= 777 274
imp 49861 89
all 49862
imp 49863 89
imp 49864 89
imp 272 49865
imp 49866 89
= 406 777
imp 49868 89
all 49869
imp 49870 89
imp 49871 89
imp 272 49872
imp 49873 89
imp 49867 49874
all 49875
all 49876
spec 698 142 6009
spec 49877 127 49878
spec 49860 17 49879
spec 49849 5 49880
mp 556 49881 6009
mp 49783 49848 49882
spec 49849 1 49880
mp 711 49884 6009
mp 49775 49883 49885
intro 49886
intro 49887
gen 49888
gen 49889
gen 49890
gen 49891
gen 49892
mp 718 49767 49893
intro 49894
mp 272 6009 6009
intro 49896
intro 49897
mp 280 6009 49898
intro 49899
dne 49900
mp 272 6009 49901
mp 278 6009 6009
intro 49903
intro 49904
mp 280 6009 49905
intro 49906
dne 49907
spec 49778 1 6009
* 515 5
+ 49910 17
= 49911 1
subst 2459 142 274 6009 10344
= 49911 42
= 557 548
spec 66 268 6009
spec 49915 1 49916
refl 406
law 49918
subst 49914 405 273 49917 49919
subst 49912 274 142 49913 49920
mp 407 49909 49921
intro 49922
mp 49780 6009 49923
intro 49924
gen 49925
mp 277 49908 49926
intro 49927
dne 49928
mp 410 49902 49929
intro 49930
intro 49931
gen 49932
gen 49933
gen 49934
gen 49935
mp 699 49895 49936
intro 49937
imp 660 89
all 49939
+ 655 17
= 656 49941
= 10358 8879
imp 49943 18394
spec 33241 17 33242
spec 49944 655 49945
+ 14820 142
= 49947 1
+ 29861 127
+ 14820 127
= 49949 49950
= 752 650
imp 49952 89
all 49953
imp 49954 89
+ 1217 127
= 49956 599
+ 29861 142
= 49958 599
imp 49959 219
imp 49957 49960
imp 27747 49961
+ 2420 142
= 49963 606
+ 30983 282
= 49965 606
imp 49966 219
imp 49964 49967
imp 27810 49968
all 49969
+ 2835 282
= 49971 777
+ 30836 17
= 49973 777
imp 49974 219
imp 49972 49975
imp 4956 49976
all 49977
all 49978
+ 2931 127
= 49980 810
* 2466 1
+ 49982 17
= 49983 810
imp 49984 219
imp 49981 49985
imp 28304 49986
all 49987
all 49988
all 49989
all 39673
spec 668 282 6009
spec 49991 142 49992
spec 49990 17 49993
spec 49979 127 49994
spec 49970 1 49995
spec 49962 5 49996
mp 49955 49997 6009
mp 660 49998 6009
mp 657 49999 6009
mp 123 43904 50000
= 49947 599
= 49949 599
imp 50003 367
imp 50002 50004
imp 24137 50005
+ 2420 282
= 50007 606
+ 30983 142
= 50009 606
imp 50010 219
imp 50008 50011
imp 24223 50012
all 50013
+ 2835 599
= 50015 777
imp 50016 49975
imp 28206 50017
all 50018
all 50019
spec 49990 127 49993
spec 50020 17 50021
spec 50014 5 50022
spec 50006 1 50023
mp 654 50024 6009
mp 657 50025 6009
mp 660 50026 6009
mp 219 50001 50027
subst 1606 5 1 50028 8580
subst 1782 1 5 50029 6340
refl 49941
law 50031
subst 49951 5 1 50030 50032
= 1 49956
refl 659
law 50035
subst 50034 659 282 6009 50036
subst 18396 659 49941 50033 50037
subst 49948 282 49941 50038 6009
mp 49942 49946 50039
mp 11154 6009 50040
intro 50041
gen 50042
mp 49940 6009 50043
intro 50044
dne 50045
mp 37 6009 50046
intro 50047
gen 50048
mp 677 6009 50049
intro 50050
dne 50051
intro 50052
mp 685 6009 6009
intro 50054
intro 50055
mp 687 6009 50056
intro 50057
dne 50058
mp 685 50053 50059
intro 50060
mp 390 6009 6009
intro 50062
intro 50063
mp 687 6009 50064
intro 50065
dne 50066
mp 390 50061 50067
intro 50068
mp 688 50069 6009
intro 50070
mp 678 6009 6009
intro 50072
intro 50073
mp 680 6009 50074
intro 50075
dne 50076
mp 678 50071 50077
intro 50078
intro 47943
intro 50080
mp 680 6009 50081
intro 50082
dne 50083
mp 673 50079 50084
intro 50085
mp 681 50086 6009
intro 50087
intro 50088
gen 50089
gen 50090
gen 50091
gen 50092
mp 694 49938 50093
intro 50094
s 49947
+ 50096 1
= 50097 49947
imp 50098 89
all 50099
imp 50100 89
spec 196 656 6009
+ 49956 1
= 50103 49947
imp 50104 89
all 50105
imp 50106 89
= 50097 49956
imp 50108 89
all 50109
imp 50110 89
+ 25439 282
s 50112
+ 50113 1
+ 30615 142
= 50114 50115
imp 50116 89
all 50117
imp 50118 89
+ 50115 1
= 50120 5
imp 50121 89
all 50122
imp 50123 89
= 50114 5
imp 50125 89
all 50126
imp 50127 89
imp 50124 50128
imp 50119 50129
* 1537 142
+ 50131 599
s 50132
+ 50133 1
= 50134 17
imp 50135 89
all 50136
imp 50137 89
= 50134 5
imp 50139 89
all 50140
imp 50141 89
imp 123 50142
imp 50138 50143
all 50144
s 656
spec 140 50146 6009
spec 50145 659 50147
spec 50130 656 50148
+ 14820 650
+ 50150 1
= 50151 49956
imp 50152 89
all 50153
imp 50154 89
= 50097 50150
imp 50156 89
all 50157
imp 50158 89
+ 25439 876
= 50114 50160
imp 50161 89
all 50162
imp 50163 89
+ 50160 1
= 50165 5
imp 50166 89
all 50167
imp 50168 89
imp 50169 50128
imp 50164 50170
+ 655 648
spec 50145 50172 50147
spec 50171 659 50173
+ 14820 648
+ 50175 1
= 50176 50150
imp 50177 89
all 50178
imp 50179 89
= 50097 50175
imp 50181 89
all 50182
imp 50183 89
+ 25439 650
= 50114 50185
imp 50186 89
all 50187
imp 50188 89
+ 50185 1
= 50190 5
imp 50191 89
all 50192
imp 50193 89
imp 50194 50128
imp 50189 50195
+ 655 386
spec 50145 50197 50147
spec 50196 50172 50198
= 50146 50197
= 50096 1
imp 50201 50128
spec 125 50146 6009
spec 50202 50197 50203
= 1 50175
addS 655 127
law 50206
refl 50197
law 50208
subst 50205 50197 50146 50207 50209
mp 50200 50204 50210
mp 50184 50199 50211
= 41027 14820
imp 50213 89
all 50214
imp 50215 89
+ 25439 1
= 50217 25439
imp 50218 89
all 50219
imp 50220 89
+ 25439 5
= 50190 50222
imp 50223 89
all 50224
imp 50225 89
imp 12158 50226
imp 50221 50227
+ 50131 1
= 50229 50131
imp 50230 89
all 50231
imp 50232 89
+ 50131 17
+ 50234 1
+ 50131 5
= 50235 50236
imp 50237 89
all 50238
imp 50239 89
imp 123 50240
imp 50233 50241
all 50242
+ 34980 1
= 50244 127
imp 50245 89
all 50246
imp 50247 89
+ 34980 17
+ 50249 1
= 50250 150
imp 50251 89
all 50252
imp 50253 89
imp 123 50254
imp 50248 50255
all 50256
all 50257
spec 159 655 6009
spec 50258 655 50259
spec 50243 386 50260
spec 50228 648 50261
spec 107 655 6009
mp 50216 50262 50263
mp 654 50264 6009
mp 50180 50212 50265
mp 50159 50174 50266
+ 1217 1
= 50268 49956
imp 50269 89
all 50270
imp 50271 89
= 50151 1217
imp 50273 89
all 50274
imp 50275 89
= 50165 30615
imp 50277 89
all 50278
imp 50279 89
= 41035 5
imp 50281 89
all 50282
imp 50283 89
imp 50284 50169
imp 50280 50285
+ 50131 1537
+ 50287 1
= 50288 17
imp 50289 89
all 50290
imp 50291 89
= 50288 5
imp 50293 89
all 50294
imp 50295 89
imp 123 50296
imp 50292 50297
all 50298
spec 140 50172 6009
spec 50299 658 50300
spec 50286 659 50301
* 650 183
+ 50303 1
= 50304 1217
imp 50305 89
all 50306
imp 50307 89
= 50151 50303
imp 50309 89
all 50310
imp 50311 89
* 876 386
= 50165 50313
imp 50314 89
all 50315
imp 50316 89
+ 50313 1
= 50318 5
imp 50319 89
all 50320
imp 50321 89
imp 50322 50169
imp 50317 50323
* 648 6
spec 50299 50325 50300
spec 50324 658 50326
= 50172 50325
= 50150 1
imp 50329 50169
spec 125 50172 6009
spec 50330 50325 50331
= 1 50303
mulS 648 5
law 50334
refl 50325
law 50336
subst 50333 50325 50172 50335 50337
mp 50328 50332 50338
mp 50312 50327 50339
= 50318 2420
imp 50341 89
all 50342
imp 50343 89
imp 12590 50344
imp 16184 50345
= 41982 2835
imp 50347 89
all 50348
imp 50349 89
imp 123 50350
imp 16188 50351
all 50352
+ 27068 1
= 50354 163
imp 50355 89
all 50356
imp 50357 89
imp 123 50358
imp 24534 50359
all 50360
all 50361
spec 172 648 6009
spec 50362 648 50363
spec 50353 6 50364
spec 50346 1 50365
mp 33825 50366 33857
mp 201 50367 6009
mp 50308 50340 50368
mp 50276 50302 50369
= 659 659
spec 50270 17 6009
mp 50371 50372 50036
intro 50373
mp 50272 50370 50374
mp 50155 50267 50375
mp 50111 50149 50376
= 659 656
= 49956 1
imp 50379 50124
spec 125 659 6009
spec 50380 656 50381
= 1 49947
refl 656
law 50384
subst 50383 656 282 6009 50385
subst 50379 282 656 50386 6009
mp 50378 50382 50387
mp 50107 50377 50388
mp 50101 50102 50389
intro 50390
mp 201 50391 42350
intro 50392
dne 50393
intro 50394
intro 50395
intro 50396
gen 50397
gen 50398
gen 50399
gen 50400
gen 50401
gen 50402
mp 669 50095 50403
intro 50404
mp 219 42453 43309
imp 2170 136
spec 125 5 6009
spec 50407 1 50408
subst 1782 1 5 6009 6340
mp 119 50409 50410
mp 123 6009 50411
intro 50412
mp 1790 50406 50413
intro 50414
gen 50415
gen 50416
mp 647 50405 50417
intro 50418
+ 5 273
= 50420 142
spec 27492 273 6009
* 5 515
+ 17 50423
= 50424 1
spec 8323 273 8324
subst 50425 274 142 49913 50426
mp 50421 50422 50427
intro 50428
mp 27494 6009 50429
intro 50430
gen 50431
mp 277 49908 50432
intro 50433
dne 50434
intro 50435
gen 50436
gen 50437
gen 50438
gen 50439
mp 644 50419 50440
intro 50441
s 39697
* 50443 1
* 26563 17
s 50445
= 50444 50446
imp 50447 89
all 50448
imp 50449 89
imp 2122 50450
all 50451
imp 50452 89
all 50453
imp 219 455
imp 332 50455
all 50456
* 6 599
s 50458
* 50459 1
* 25597 17
s 50461
= 50460 50462
imp 50463 89
all 50464
imp 50465 89
imp 510 50466
all 50467
imp 50468 89
all 50469
imp 50470 89
imp 50457 50471
imp 447 50472
spec 529 17 6009
spec 50473 5 50474
mp 580 50475 6009
mp 587 50476 6009
= 5 26731
imp 50478 89
all 50479
imp 50480 89
imp 50481 89
imp 26730 50482
imp 50483 89
imp 786 48980
imp 770 50485
all 50486
all 50487
imp 50488 89
imp 50484 50489
imp 50490 89
imp 50491 89
all 50492
imp 50493 89
s 49910
* 514 282
+ 50496 17
* 50495 50497
+ 282 50498
= 50499 549
imp 50500 89
all 50501
imp 50502 89
imp 50503 89
imp 547 50504
imp 50505 89
* 26630 127
s 50507
* 26629 606
+ 50509 142
* 50508 50510
+ 606 50511
= 50512 608
imp 50513 89
all 50514
imp 50515 89
imp 50516 89
imp 605 50517
imp 50518 89
imp 615 50519
imp 598 50520
all 50521
all 50522
imp 50523 89
imp 50506 50524
imp 50525 89
s 405
* 267 142
+ 50528 5
* 50527 50529
+ 142 50530
spec 50492 50531 6009
= 25 514
imp 50533 89
all 50534
imp 50535 89
spec 41123 267 41124
= 143 514
imp 50538 89
all 50539
imp 50540 89
imp 12959 136
imp 11488 50542
spec 12701 127 12702
spec 50543 267 50544
mp 12734 50545 6009
+ 26513 1
= 50547 514
imp 50548 89
all 50549
imp 50550 89
= 143 26513
imp 50552 89
all 50553
imp 50554 89
* 51 282
= 2657 50556
imp 50557 89
all 50558
imp 50559 89
+ 50556 1
= 50561 5
imp 50562 89
all 50563
imp 50564 89
imp 50565 12959
imp 50560 50566
spec 12968 25319 12969
spec 50567 267 50568
= 127 25319
spec 43193 25319 43194
= 1 26513
spec 56 127 6009
refl 25319
law 50574
subst 50572 25319 127 50573 50575
mp 50570 50571 50576
mp 50555 50569 50577
= 50561 655
imp 50579 89
all 50580
imp 50581 89
imp 12959 50582
imp 12200 50583
+ 11158 1
= 50585 1217
imp 50586 89
all 50587
imp 50588 89
imp 123 50589
imp 12204 50590
all 50591
= 50585 163
imp 50593 89
all 50594
imp 50595 89
imp 123 50596
imp 580 50597
all 50598
all 50599
spec 172 51 6009
spec 50600 183 50601
spec 50592 127 50602
spec 50584 127 50603
mp 29738 50604 29747
spec 107 127 6009
mp 11432 50605 50606
mp 50551 50578 50607
mp 50541 50546 50608
mp 50536 50537 50609
mp 547 6009 50610
* 1 50529
+ 50612 142
* 50613 268
+ 50614 5
= 50531 50615
spec 50501 50613 6009
s 557
* 50618 50497
+ 282 50619
* 1 50497
+ 50621 282
* 50622 515
+ 50623 17
= 50620 50624
s 49784
* 26562 599
+ 50627 5
* 50626 50628
+ 599 50629
* 1 50628
+ 50631 599
* 50632 26563
+ 50633 5
= 50630 50634
all 50635
s 49803
* 26629 17
+ 50638 5
* 50637 50639
+ 17 50640
* 1 50639
+ 50642 17
* 50643 26630
+ 50644 5
= 50641 50645
all 50646
all 50647
spec 542 267 6009
spec 50648 142 50649
spec 50636 5 50650
spec 50625 1 50651
mp 50616 50617 50652
intro 50653
mp 50503 50611 50654
intro 50655
mp 50506 6009 50656
= 49850 50511
imp 50658 89
all 50659
imp 50660 89
* 25650 1
= 50662 5
imp 50663 89
all 50664
imp 50665 89
= 27000 25656
imp 50667 89
all 50668
imp 50669 89
imp 50670 89
imp 25654 50671
imp 50672 89
imp 50666 50673
imp 25663 50674
+ 50627 127
* 50446 50676
= 184 48585
imp 50678 89
all 50679
imp 50680 89
+ 48590 17
= 810 50682
imp 50683 89
all 50684
imp 50685 89
imp 50686 89
imp 50681 50687
imp 50688 89
* 48585 1
= 50690 5
imp 50691 89
all 50692
imp 50693 89
+ 810 5
= 50695 50682
imp 50696 89
all 50697
imp 50698 89
imp 50699 89
imp 50681 50700
imp 50701 89
imp 50694 50702
imp 50689 50703
all 50704
= 184 49083
imp 50706 89
all 50707
imp 50708 89
+ 49088 17
= 2366 50710
imp 50711 89
all 50712
imp 50713 89
imp 50714 89
imp 50709 50715
imp 50716 89
* 49083 1
= 50718 5
imp 50719 89
all 50720
imp 50721 89
+ 2366 5
= 50723 50710
imp 50724 89
all 50725
imp 50726 89
imp 50727 89
imp 50709 50728
imp 50729 89
imp 50722 50730
imp 50717 50731
all 50732
all 50733
= 2726 549
imp 50735 89
all 50736
imp 50737 89
imp 50738 89
imp 547 50739
imp 50740 89
+ 2726 5
= 50742 549
imp 50743 89
all 50744
imp 50745 89
imp 50746 89
imp 547 50747
imp 50748 89
imp 561 50749
imp 50741 50750
all 50751
all 50752
all 50753
spec 575 599 6009
spec 50754 282 50755
spec 50734 5 50756
spec 50705 1 50757
spec 50675 50677 50758
mp 615 50759 6009
= 49850 50508
imp 50761 89
all 50762
imp 50763 89
* 876 606
s 50765
* 50766 142
s 50767
= 50662 50768
imp 50769 89
all 50770
imp 50771 89
* 50768 5
= 50662 50773
imp 50774 89
all 50775
imp 50776 89
imp 50772 50777
= 50690 17
imp 50779 89
all 50780
imp 50781 89
= 50690 69
imp 50783 89
all 50784
imp 50785 89
imp 50782 50786
all 50787
spec 352 50443 6009
spec 50788 50446 50789
spec 50778 50676 50790
* 6 606
s 50792
* 50793 1
= 50794 50768
imp 50795 89
all 50796
imp 50797 89
imp 3999 50798
spec 50799 5 6009
mp 598 50800 6009
mp 50764 50791 50801
mp 50661 50760 50802
intro 50803
intro 50804
gen 50805
gen 50806
mp 50523 50657 50807
intro 50808
mp 50526 50532 50809
intro 50810
mp 50494 6009 50811
intro 50812
gen 50813
mp 50454 50477 50814
intro 50815
dne 50816
intro 50817
intro 50818
intro 50819
gen 50820
gen 50821
gen 50822
gen 50823
mp 639 50442 50824
intro 50825
mp 547 6009 6009
intro 50827
intro 50828
mp 555 6009 50829
intro 50830
dne 50831
mp 547 6009 50832
mp 553 6009 6009
intro 50834
intro 50835
mp 555 6009 50836
intro 50837
dne 50838
= 8954 26731
imp 50840 89
all 50841
imp 50842 89
= 49784 17
imp 50844 89
all 50845
+ 26635 142
= 3443 50847
imp 50848 89
all 50849
imp 50850 89
* 8 26563
+ 50852 127
= 8954 50853
spec 50849 8 6009
* 18 26630
+ 50856 142
= 8879 50857
* 5 26563
+ 50859 127
subst 6641 599 50860 6009 21139
* 17 26630
+ 50862 142
+ 50863 1
= 50864 50857
* 26630 5
= 1 50866
refl 49784
law 50868
subst 50867 49784 17 6009 50869
subst 1626 17 49784 50870 7143
+ 50863 50866
= 50872 1
* 1 23292
+ 283 127
+ 31236 50875
+ 5 50876
+ 14434 50877
+ 50874 50878
+ 1 50879
= 1 50857
= 50857 1
+ 31236 283
+ 5 50883
+ 14434 50884
+ 50874 50885
+ 1 50886
+ 50887 127
+ 31255 28998
+ 17 50889
+ 1139 50890
+ 32439 50891
+ 5 50892
+ 50893 142
= 50894 1
+ 50886 127
+ 1 50896
+ 50892 142
+ 5 50898
= 50899 8
= 50898 1
+ 50885 127
+ 50874 50902
+ 50891 142
+ 32439 50904
+ 32439 1
= 50905 50906
= 50904 1
+ 50884 127
+ 14434 50909
+ 50890 142
+ 1139 50911
= 50912 36441
= 50911 1
+ 50883 127
+ 5 50915
+ 50889 142
+ 17 50917
= 50918 25
+ 50889 1
+ 31255 36486
= 50920 50921
+ 31390 5
+ 50923 1
+ 31390 8
= 50924 50925
all 50926
spec 23 31236 6009
spec 50927 283 50928
spec 50922 127 50929
refl 50916
law 50931
subst 50919 50915 50876 50930 50932
+ 50890 1
+ 17 50920
= 50934 50935
spec 14343 50883 14344
spec 50936 127 50937
subst 50914 50916 50877 50933 50938
refl 50910
law 50940
subst 50913 50909 50877 50939 50941
+ 50891 1
+ 1139 50934
= 50943 50944
spec 42918 50884 42919
spec 50945 127 50946
subst 50908 50910 50878 50942 50947
refl 50903
law 50949
subst 50907 50902 50878 50948 50950
+ 50892 1
+ 32439 50943
= 50952 50953
+ 32445 5
+ 50955 1
+ 32445 8
= 50956 50957
all 50958
spec 23 50874 6009
spec 50959 50885 50960
spec 50954 127 50961
subst 50901 50903 50879 50951 50962
refl 50897
law 50964
subst 50900 50896 50879 50963 50965
+ 50893 1
+ 5 50952
= 50967 50968
spec 23 1 6009
spec 22 50886 50970
spec 50969 127 50971
subst 50895 50897 50880 50966 50972
= 50857 10358
= 50856 1
+ 23292 282
+ 51 50976
* 13 50977
+ 31229 599
+ 51 50979
* 21226 50980
= 50981 1
+ 50874 14434
+ 1 50983
+ 50984 50884
+ 32439 1139
+ 5 50986
+ 50987 50890
= 50988 1
+ 50983 50884
+ 1 50990
+ 50986 50890
+ 5 50992
= 50993 8
+ 50986 1
+ 32439 36441
= 50995 50996
spec 50959 14434 50960
spec 50997 50884 50998
refl 50991
law 51000
subst 50994 50990 50886 50999 51001
+ 50987 1
+ 5 50995
= 51003 51004
spec 22 50983 50970
spec 51005 50884 51006
subst 50989 50991 50887 51002 51007
* 1 50977
* 5 50977
+ 51009 51010
* 5 50980
* 17 50980
+ 51012 51013
= 51014 1
+ 50984 51010
+ 50987 51013
= 51017 51003
= 51013 1
* 5 50976
+ 14547 51020
* 17 50979
+ 6347 51022
= 51023 1
+ 5 51020
+ 17 51022
= 51026 25
+ 31229 1
* 17 51028
+ 31255 70
= 51029 51030
spec 32388 23292 32389
spec 51031 282 51032
refl 51025
law 51034
subst 51027 51020 50883 51033 51035
+ 1 51022
= 51023 51037
refl 51021
law 51039
subst 51038 14547 5 41185 51040
subst 51024 51025 50884 51036 51041
spec 45035 50976 45036
subst 51019 51021 50884 51042 51043
refl 51016
law 51045
subst 51018 51010 50884 51044 51046
+ 1 51013
= 51014 51048
= 51012 1
* 1 50976
+ 52 51051
* 5 50979
+ 14547 51053
= 51054 1
+ 1 51051
+ 5 51053
= 51057 8
* 5 51028
+ 32439 59
= 51059 51060
spec 73 23292 14557
spec 51061 282 51062
refl 51056
law 51064
subst 51058 51051 50983 51063 51065
+ 1 51053
= 51054 51067
refl 51052
law 51069
subst 51068 52 1 14565 51070
subst 51055 51056 50984 51066 51071
spec 14572 50976 14573
subst 51050 51052 50984 51072 51073
refl 51011
law 51075
subst 51049 51009 50984 51074 51076
subst 51015 51016 50985 51047 51077
* 21226 1
+ 59 70
= 51079 51080
spec 80 1 6009
spec 79 5 51082
spec 51081 50977 51083
subst 50982 51011 50985 51078 51084
subst 50982 50985 50887 51008 51085
* 13 26563
* 21226 26630
= 51088 51079
= 26630 1
+ 50976 51
+ 50979 51
= 51092 1
+ 23292 30443
+ 31229 319
+ 51 51028
= 51095 51096
+ 31257 8
+ 31257 1
+ 5 51099
= 51098 51100
all 51101
spec 34 23292 6009
spec 51102 51 51103
spec 51097 282 51104
+ 23292 7467
+ 31229 16139
= 51107 51028
refl 51106
law 51109
subst 51108 7467 30443 30474 51110
+ 50979 1
+ 31229 3152
= 51112 51113
+ 31257 5
+ 51115 1
= 51116 51098
all 51117
spec 23 23292 6009
spec 51118 282 51119
spec 51114 51 51120
subst 51093 51106 51094 51111 51121
subst 51093 51094 50977 51105 51122
s 50976
= 1 51092
+ 50976 0
s 51126
+ 50979 0
s 51128
= 51129 208
add0 50976
law 51131
refl 51127
law 51133
subst 51130 51126 50976 51132 51134
addS 50976 0
law 51136
subst 51093 51127 51124 51135 51137
refl 51091
law 51139
subst 51125 51091 51124 51138 51140
= 26630 208
= 26629 1
* 14482 282
* 30443 599
= 51145 1
+ 282 23292
spec 30472 23292 30473
+ 50556 23292
* 51 599
+ 51150 31229
+ 1 31229
= 51151 51152
spec 56 282 6009
refl 51149
law 51155
subst 51153 50556 282 51154 51156
= 32395 32397
spec 14473 142 14474
spec 51158 282 51159
subst 51146 51149 51147 51157 51160
subst 51146 51147 50976 51148 51161
= 26629 28990
= 650 1
= 1 7467
= 7467 1
= 14050 208
add0 142
law 51168
refl 10365
law 51170
subst 51167 10364 142 51169 51171
addS 142 0
law 51173
subst 51166 10365 648 51172 51174
refl 6602
law 51176
subst 51165 6602 648 51175 51177
subst 51164 6602 14482 14499 51178
refl 26562
law 51180
subst 51163 648 14482 51179 51181
subst 51143 51144 50976 51162 51182
refl 26563
law 51184
subst 51142 26562 50976 51183 51185
subst 51090 51124 51091 51141 51186
subst 51090 51091 50977 51123 51187
refl 51087
law 51189
subst 51089 26563 50977 51188 51190
= 50856 26635
refl 50852
law 51193
subst 51192 8 13 21261 51194
subst 50975 51087 50978 51191 51195
subst 50975 50978 50887 51086 51196
refl 50853
law 51198
subst 50974 50852 50887 51197 51199
subst 50882 50888 50880 50973 51200
subst 50881 50853 50880 51201 51199
+ 50877 50984
+ 28998 142
+ 31255 51204
+ 17 51205
+ 51206 50987
= 51207 1
+ 14434 50876
+ 50874 51209
+ 1 51210
+ 5 51211
+ 1139 51205
+ 32439 51213
+ 5 51214
+ 17 51215
= 51216 1
+ 5 51210
+ 1 51218
+ 17 51214
+ 5 51220
= 51221 8
= 51220 1
+ 5 51209
+ 50874 51224
+ 17 51213
+ 32439 51226
= 51227 50906
+ 17 36441
+ 1139 25
= 51229 51230
spec 14329 14434 14330
spec 51231 50876 51232
refl 51225
law 51234
subst 51228 51224 50878 51233 51235
+ 17 50906
+ 32439 25
= 51237 51238
spec 14329 50874 14330
spec 51239 51209 51240
subst 51223 51225 50879 51236 51241
refl 51219
law 51243
subst 51222 51218 50879 51242 51244
spec 14329 1 14330
spec 32 51210 51246
subst 51217 51219 50880 51245 51247
+ 50876 50984
+ 5 51249
+ 51205 50987
+ 17 51251
= 51252 25
= 51251 1
+ 14434 50875
+ 50874 51255
+ 1 51256
+ 31236 51257
+ 1139 51204
+ 32439 51259
+ 5 51260
+ 31255 51261
= 51262 1
+ 31236 51256
+ 1 51264
+ 31255 51260
+ 5 51266
= 51267 8
= 51266 1
+ 31236 51255
+ 50874 51270
+ 31255 51259
+ 32439 51272
= 51273 50906
+ 31255 36441
+ 31255 1
+ 1139 51276
= 51275 51277
+ 31390 1
+ 5 51279
= 50925 51280
all 51281
spec 34 31236 6009
spec 51282 14434 51283
spec 51278 50875 51284
refl 51271
law 51286
subst 51274 51270 51209 51285 51287
+ 31255 50906
+ 32439 51276
= 51289 51290
spec 51282 50874 51283
spec 51291 51255 51292
subst 51269 51271 51210 51288 51293
refl 51265
law 51295
subst 51268 51264 51210 51294 51296
+ 31255 8
+ 5 51276
= 51298 51299
spec 51282 1 51283
spec 51300 51256 51301
subst 51263 51265 51211 51297 51302
+ 50875 50984
+ 31236 51304
+ 51204 50987
+ 31255 51306
= 51307 51276
= 51306 1
+ 50874 36439
+ 1 51310
+ 283 51311
+ 32439 42902
+ 5 51313
+ 28998 51314
= 51315 1
+ 283 51310
+ 1 51317
+ 28998 51313
+ 5 51319
= 51320 8
= 51319 1
+ 283 36439
+ 50874 51323
+ 28998 42902
+ 32439 51325
= 51326 50906
+ 28998 36441
+ 1139 36486
= 51328 51329
+ 5 30734
= 42950 51331
all 51332
spec 34 283 6009
spec 51333 14434 51334
spec 51330 127 51335
refl 51324
law 51337
subst 51327 51323 51255 51336 51338
+ 28998 50906
+ 32439 36486
= 51340 51341
spec 51333 50874 51334
spec 51342 36439 51343
subst 51322 51324 51256 51339 51344
refl 51318
law 51346
subst 51321 51317 51256 51345 51347
+ 28998 8
+ 5 36486
= 51349 51350
spec 51333 1 51334
spec 51351 51310 51352
subst 51316 51318 51257 51348 51353
+ 127 50984
+ 283 51355
+ 142 50987
+ 28998 51357
= 51358 36486
= 51357 1
+ 127 50983
+ 1 51361
+ 142 50986
+ 5 51363
= 51364 8
= 51363 1
+ 50874 36447
+ 32439 36449
= 51368 50906
refl 51367
law 51370
subst 51369 36447 36439 36452 51371
+ 142 50906
+ 32439 143
= 51373 51374
spec 14390 50874 14391
spec 51375 14434 51376
subst 51366 51367 51310 51372 51377
refl 51362
law 51379
subst 51365 51361 51310 51378 51380
spec 14390 1 14391
spec 14489 50983 51382
subst 51360 51362 51311 51381 51383
refl 51356
law 51385
subst 51359 51355 51311 51384 51386
+ 51204 1
+ 28998 143
= 51388 51389
spec 42952 127 42953
spec 51390 50984 51391
subst 51309 51356 51312 51387 51392
subst 51309 51312 51257 51354 51393
refl 51305
law 51395
subst 51308 51304 51257 51394 51396
+ 51205 1
+ 31255 51388
= 51398 51399
spec 50927 50875 50928
spec 51400 50984 51401
subst 51254 51305 51258 51397 51402
subst 51254 51258 51211 51303 51403
refl 51250
law 51405
subst 51253 51249 51211 51404 51406
+ 51206 1
+ 17 51398
= 51408 51409
spec 14343 50876 14344
spec 51410 50984 51411
subst 51208 51250 51212 51407 51412
subst 51208 51212 50880 51248 51413
+ 50877 49784
+ 51206 50866
= 51416 51408
= 50866 1
* 50977 1
* 50980 5
= 51420 1
* 50976 1
+ 55 51422
* 50979 5
+ 248 51424
= 51425 1
+ 1 51422
+ 5 51424
= 51428 8
= 51424 1
+ 38593 926
* 31229 5
+ 51432 971
= 51433 1
+ 50874 926
+ 32439 971
= 51436 50906
refl 51435
law 51438
subst 51437 926 14434 31769 51439
= 51433 32404
= 51432 1
* 142 14434
* 282 1139
= 51444 1
* 7651 282
spec 43678 282 43679
* 1103 282
* 924 599
= 51449 28990
refl 51448
law 51451
subst 51450 1103 7651 14437 51452
= 1 51449
spec 31716 282 43687
subst 51454 51448 51443 51455 51452
subst 51445 51448 51446 51453 51456
subst 51445 51446 50874 51447 51457
* 282 971
= 51459 926
refl 38594
law 51461
subst 51460 926 14434 31769 51462
spec 32612 1 32613
subst 51442 38594 51443 51463 51464
subst 51442 51443 50874 51458 51465
refl 51431
law 51467
subst 51441 38593 50874 51466 51468
subst 51434 51435 50983 51440 51469
* 50979 1
+ 32610 973
= 51471 51472
* 51115 1
+ 32636 59
= 51474 51475
all 51476
spec 80 23292 6009
spec 51477 282 51478
spec 51473 1 51479
subst 51430 51431 50983 51470 51480
refl 51427
law 51482
subst 51429 51422 50983 51481 51483
+ 1 51424
= 51425 51485
refl 51423
law 51487
subst 51486 55 1 8034 51488
subst 51426 51427 50984 51484 51489
* 50980 1
+ 55 51471
= 51491 51492
spec 14473 50976 14474
spec 51493 1 51494
subst 51421 51423 50984 51490 51495
= 50866 64
subst 51497 26563 50977 51188 50869
subst 51418 51419 50984 51496 51498
refl 51415
law 51500
subst 51417 49784 50984 51499 51501
+ 1 50866
= 50872 51503
= 50863 1
= 50863 10358
= 50862 1
= 50862 70
refl 50859
law 51509
subst 51508 26563 50977 51188 51510
subst 51507 51010 50884 51044 51511
refl 50860
law 51513
subst 51506 50859 50884 51512 51514
subst 51505 50909 50877 50939 51515
+ 50860 49784
refl 51517
law 51518
subst 51504 50860 50877 51516 51519
subst 50873 51415 51203 51502 51520
subst 50873 51203 50880 51414 51521
subst 50873 50880 50853 51202 51522
subst 50865 49784 17 50871 51523
subst 50858 50860 599 50861 51524
mp 50854 50855 51525
intro 51526
mp 50851 6009 51527
intro 51528
gen 51529
mp 50846 6009 51530
intro 51531
dne 51532
mp 50843 6009 51533
intro 51534
gen 51535
mp 552 50839 51536
intro 51537
dne 51538
mp 566 50833 51539
intro 51540
intro 51541
intro 51542
gen 51543
gen 51544
gen 51545
gen 51546
gen 51547
mp 576 50826 51548
intro 51549
* 753 2155
+ 127 51551
= 51552 1
* 17 41199
* 1 51554
+ 17 1399
+ 5 51556
+ 51555 51557
+ 38646 51558
+ 13282 51559
+ 64 51560
* 5 2155
+ 51562 127
* 51563 648
+ 51564 17
= 1 51565
= 51565 1
+ 51555 51556
+ 38646 51568
+ 13282 51569
+ 64 51570
+ 51571 5
* 127 41247
* 5 51573
+ 127 2562
+ 51574 51575
+ 38566 51576
+ 31267 51577
+ 13309 51578
+ 51579 17
= 51580 1
+ 51570 5
+ 64 51582
+ 51578 17
+ 13309 51584
= 51585 31971
= 51584 1
+ 51569 5
+ 13282 51588
+ 51577 17
+ 31267 51590
= 51591 31295
= 51590 1
+ 51568 5
+ 38646 51594
+ 51576 17
+ 38566 51596
+ 38566 1
= 51597 51598
= 51596 1
+ 51556 5
+ 51555 51601
+ 51575 17
+ 51574 51603
+ 51574 1
= 51604 51605
= 51603 1
+ 5 1399
+ 17 51608
+ 127 25
+ 17 128
= 51610 51611
spec 14490 5 14491
spec 51612 1399 51613
+ 17 31949
+ 2562 17
+ 127 51616
= 51617 128
spec 23328 5 23329
refl 51615
law 51620
subst 51618 31949 51608 51619 51621
+ 51575 1
+ 127 23326
= 51623 51624
spec 14508 1399 14509
spec 51625 5 51626
subst 51607 51615 51609 51622 51627
subst 51607 51609 51557 51614 51628
refl 51602
law 51630
subst 51606 51601 51557 51629 51631
+ 51576 1
+ 51574 51623
= 51633 51634
* 142 41336
* 17 51636
+ 51637 5
+ 51638 1
+ 51637 8
= 51639 51640
all 51641
spec 23 51555 6009
spec 51642 51556 51643
spec 51635 5 51644
subst 51600 51602 51558 51632 51645
refl 51595
law 51647
subst 51599 51594 51558 51646 51648
+ 51577 1
+ 38566 51633
= 51650 51651
* 17 23292
+ 51653 5
+ 51654 1
+ 51653 8
= 51655 51656
all 51657
spec 23 38646 6009
spec 51658 51568 51659
spec 51652 5 51660
subst 51593 51595 51559 51649 51661
refl 51589
law 51663
subst 51592 51588 51559 51662 51664
+ 51578 1
+ 31267 51650
= 51666 51667
spec 31671 51569 31672
spec 51668 5 51669
subst 51587 51589 51560 51665 51670
refl 51583
law 51672
subst 51586 51582 51560 51671 51673
+ 51579 1
+ 13309 51666
= 51675 51676
spec 32864 51570 32865
spec 51677 5 51678
subst 51581 51583 51561 51674 51679
= 51565 42
= 51564 1
+ 38646 17
+ 64 51683
* 51684 10355
+ 38566 127
+ 13309 51686
* 51687 14482
= 51688 1
+ 64 13282
+ 51690 51569
+ 13309 31267
+ 51692 1
+ 13309 31295
= 51693 51694
spec 32864 13282 32865
spec 51695 51569 51696
* 64 10355
* 51683 10355
+ 51698 51699
* 13309 14482
* 51686 14482
+ 51701 51702
= 51703 1
+ 51690 51699
+ 51692 51702
= 51706 51693
= 51702 1
+ 38646 51555
+ 51709 51556
+ 38566 51574
+ 51711 1
+ 38566 51605
= 51712 51713
spec 51658 51555 51659
spec 51714 51556 51715
* 38646 10355
* 17 10355
+ 51717 51718
* 38566 14482
* 127 14482
+ 51720 51721
= 51722 1
+ 51709 51718
+ 51711 51721
= 51725 51712
= 51721 1
+ 6347 1399
+ 6349 2562
= 51729 23327
refl 51728
law 51731
subst 51730 6347 17 6355 51732
spec 6367 127 6373
subst 51727 51728 51556 51733 51734
refl 51724
law 51736
subst 51726 51718 51556 51735 51737
+ 1 51721
= 51722 51739
= 51720 1
* 38646 51
* 38646 127
+ 51742 51743
* 38566 51
* 38566 142
+ 51745 51746
= 51747 1
+ 38646 51743
+ 38566 51746
= 51750 51598
= 51746 1
* 1399 127
* 1 51753
* 2562 142
* 5 51755
= 51756 59
spec 38706 127 38707
refl 51754
law 51759
subst 51757 51753 51554 51758 51760
* 38566 1
* 5 38704
= 51762 51763
spec 85 1399 13298
spec 51764 127 51765
subst 51752 51754 51555 51761 51766
refl 51749
law 51768
subst 51751 51743 51555 51767 51769
+ 1 51746
= 51747 51771
spec 53 38646 6009
refl 51744
law 51774
subst 51772 51742 38646 51773 51775
subst 51748 51749 51709 51770 51776
* 38566 319
+ 51745 51762
= 51778 51779
* 51653 8
* 51653 5
* 51653 1
+ 51782 51783
= 51781 51784
all 51785
spec 74 38646 6009
spec 51786 51 51787
spec 51780 127 51788
subst 51741 51744 51709 51777 51789
refl 51719
law 51791
subst 51740 51717 51709 51790 51792
subst 51723 51724 51710 51738 51793
* 51686 1
+ 51762 341
= 51795 51796
* 51654 1
+ 51783 59
= 51798 51799
all 51800
spec 80 38646 6009
spec 51801 17 51802
spec 51797 10355 51803
subst 51708 51719 51710 51794 51804
subst 51708 51710 51569 51716 51805
refl 51705
law 51807
subst 51707 51699 51569 51806 51808
+ 1 51702
= 51703 51810
= 51701 1
* 64 51
+ 51813 13308
* 13309 51
+ 51815 31906
= 51816 1
+ 64 13308
+ 13309 31906
= 51819 31971
refl 51818
law 51821
subst 51820 13308 13282 13314 51822
+ 1 31906
= 51816 51824
spec 53 64 6009
refl 51814
law 51827
subst 51825 51813 64 51826 51828
subst 51817 51818 51690 51823 51829
* 13309 319
+ 51815 13310
= 51831 51832
spec 32827 51 32828
spec 51833 127 51834
subst 51812 51814 51690 51830 51835
refl 51700
law 51837
subst 51811 51698 51690 51836 51838
subst 51704 51705 51691 51809 51839
* 51687 1
+ 13310 51795
= 51841 51842
spec 31953 51683 31954
spec 51843 10355 51844
subst 51689 51700 51691 51840 51845
subst 51689 51691 51571 51697 51846
* 51684 386
* 51687 648
= 51849 51841
refl 51848
law 51851
subst 51850 386 10355 10378 51852
* 1 648
= 51564 51854
= 51563 1
+ 64 38646
+ 51857 17
+ 13309 38566
+ 51859 1
+ 13309 51598
= 51860 51861
spec 32864 38646 32865
spec 51862 17 51863
= 51563 8879
= 51562 1
* 1 51608
* 5 25
+ 13309 59
= 51868 51869
spec 73 5 14557
spec 51870 1399 51871
= 51562 59
= 2155 1
= 2155 42
refl 532
law 51876
subst 51875 436 1399 23379 51877
subst 51874 31949 51608 51619 51878
refl 535
law 51880
subst 51873 532 51608 51879 51881
subst 51866 51867 51857 51872 51882
refl 536
law 51884
subst 51865 535 51857 51883 51885
subst 51856 51858 51684 51864 51886
refl 537
law 51888
subst 51855 536 51684 51887 51889
subst 51682 51848 51685 51853 51890
subst 51682 51685 51571 51847 51891
refl 538
law 51893
subst 51681 537 51571 51892 51894
subst 51567 51572 51561 51680 51895
subst 51566 538 51561 51896 51894
+ 51555 51608
+ 38646 51898
+ 13282 51899
+ 64 51900
+ 17 51901
+ 17 2562
+ 51574 51903
+ 38566 51904
+ 31267 51905
+ 13309 51906
+ 127 51907
= 51908 1
+ 17 51900
+ 64 51910
+ 127 51906
+ 13309 51912
= 51913 31971
= 51912 1
+ 17 51899
+ 13282 51916
+ 127 51905
+ 31267 51918
= 51919 31295
= 51918 1
+ 17 51898
+ 38646 51922
+ 127 51904
+ 38566 51924
= 51925 51598
= 51924 1
+ 51555 51609
+ 127 51903
+ 51574 51929
= 51930 51605
refl 51928
law 51932
subst 51931 51609 51557 51614 51933
+ 127 51605
+ 51574 128
= 51935 51936
spec 14490 51555 14491
spec 51937 51608 51938
subst 51927 51928 51558 51934 51939
refl 51923
law 51941
subst 51926 51922 51558 51940 51942
+ 127 51598
+ 38566 128
= 51944 51945
spec 14490 38646 14491
spec 51946 51898 51947
subst 51921 51923 51559 51943 51948
refl 51917
law 51950
subst 51920 51916 51559 51949 51951
+ 127 31295
+ 31267 128
= 51953 51954
spec 14490 13282 14491
spec 51955 51899 51956
subst 51915 51917 51560 51952 51957
refl 51911
law 51959
subst 51914 51910 51560 51958 51960
+ 127 31971
+ 13309 128
= 51962 51963
spec 14490 64 14491
spec 51964 51900 51965
subst 51909 51911 51561 51961 51966
= 51552 128
= 51551 1
+ 1 1244
+ 51 51970
* 51971 51608
+ 5 7664
+ 51 51973
* 51974 51903
= 51975 1
+ 13282 51709
+ 64 51977
+ 51608 51978
+ 31267 51711
+ 13309 51980
+ 51903 51981
= 51982 1
+ 51555 1399
+ 38646 51984
+ 13282 51985
+ 64 51986
+ 5 51987
+ 51574 2562
+ 38566 51989
+ 31267 51990
+ 13309 51991
+ 17 51992
= 51993 1
+ 5 51986
+ 64 51995
+ 17 51991
+ 13309 51997
= 51998 31971
= 51997 1
+ 5 51985
+ 13282 52001
+ 17 51990
+ 31267 52003
= 52004 31295
= 52003 1
+ 5 51984
+ 38646 52007
+ 17 51989
+ 38566 52009
= 52010 51598
+ 17 51605
+ 51574 25
= 52012 52013
spec 14329 51555 14330
spec 52014 1399 52015
refl 52008
law 52017
subst 52011 52007 51898 52016 52018
+ 17 51598
+ 38566 25
= 52020 52021
spec 14329 38646 14330
spec 52022 51984 52023
subst 52006 52008 51899 52019 52024
refl 52002
law 52026
subst 52005 52001 51899 52025 52027
+ 17 31295
+ 31267 25
= 52029 52030
spec 14329 13282 14330
spec 52031 51985 52032
subst 52000 52002 51900 52028 52033
refl 51996
law 52035
subst 51999 51995 51900 52034 52036
+ 17 31971
+ 13309 25
= 52038 52039
spec 14329 64 14330
spec 52040 51986 52041
subst 51994 51996 51901 52037 52042
+ 1399 51978
+ 5 52044
+ 2562 51981
+ 17 52046
= 52047 25
= 52046 1
+ 1399 51977
+ 64 52050
+ 2562 51980
+ 13309 52052
= 52053 31971
= 52052 1
+ 1399 51709
+ 13282 52056
+ 2562 51711
+ 31267 52058
= 52059 31295
= 52058 1
+ 1399 51555
+ 38646 52062
+ 2562 51574
+ 38566 52064
= 52065 51598
spec 23328 51555 23329
refl 52063
law 52068
subst 52066 52062 51984 52067 52069
+ 2562 51598
+ 38566 23326
= 52071 52072
+ 23292 8
+ 5 23596
= 52074 52075
all 52076
spec 34 1399 6009
spec 52077 38646 52078
spec 52073 51555 52079
subst 52061 52063 51985 52070 52080
refl 52057
law 52082
subst 52060 52056 51985 52081 52083
+ 2562 31295
+ 31267 23326
= 52085 52086
spec 52077 13282 52078
spec 52087 51709 52088
subst 52055 52057 51986 52084 52089
refl 52051
law 52091
subst 52054 52050 51986 52090 52092
+ 2562 31971
+ 13309 23326
= 52094 52095
spec 52077 64 52078
spec 52096 51977 52097
subst 52049 52051 51987 52093 52098
refl 52045
law 52100
subst 52048 52044 51987 52099 52101
+ 51903 1
+ 17 23326
= 52103 52104
spec 14343 1399 14344
spec 52105 51978 52106
subst 51983 52045 51988 52102 52107
subst 51983 51988 51901 52043 52108
* 51 51608
* 51970 51608
+ 52110 52111
* 51 51903
* 51973 51903
+ 52113 52114
= 52115 1
+ 51608 52111
+ 51903 52114
= 52118 52103
= 52114 1
+ 13282 51555
+ 51857 52121
+ 31267 51574
+ 51859 52123
= 52124 1
+ 38646 52121
+ 64 52126
+ 38566 52123
+ 13309 52128
= 52129 31971
+ 38566 31295
+ 31267 51598
= 52131 52132
+ 51653 1
+ 5 52134
= 51656 52135
all 52136
spec 34 38646 6009
spec 52137 13282 52138
spec 52133 51555 52139
refl 52127
law 52141
subst 52130 52126 51977 52140 52142
spec 51862 52121 51863
subst 52125 52127 51978 52143 52144
* 1244 51608
+ 51867 52146
* 5 51903
* 7664 51903
+ 52148 52149
= 52150 1
+ 51857 52146
+ 51859 52149
= 52153 51860
= 52149 1
* 1244 1399
+ 13285 52156
* 7664 2562
+ 13286 52158
= 52159 1
+ 13282 52156
+ 31267 52158
= 52162 31295
= 52158 1
* 127 1399
* 1 52165
* 142 2562
* 5 52167
= 52168 59
= 52167 1
* 436 127
* 2154 142
= 52172 7651
refl 52171
law 52174
subst 52173 436 1399 23379 52175
= 1 52172
* 142 341
= 38633 52178
spec 31717 17 31718
spec 52179 127 52180
subst 52177 52171 52165 52181 52175
subst 52170 52171 51753 52176 52182
subst 52170 51753 51554 51758 52183
refl 52166
law 52185
subst 52169 52165 51554 52184 52186
spec 13297 1399 13299
subst 52164 52166 51555 52187 52188
refl 52161
law 52190
subst 52163 52156 51555 52189 52191
+ 1 52158
= 52159 52193
refl 52157
law 52195
subst 52194 13285 13282 13301 52196
subst 52160 52161 52121 52192 52197
* 7664 25
+ 13286 13295
= 52199 52200
* 2285 8
+ 43703 43722
= 52202 52203
all 52204
spec 74 1244 6009
spec 52205 5 52206
spec 52201 1399 52207
subst 52155 52157 52121 52198 52208
refl 52152
law 52210
subst 52154 52146 52121 52209 52211
+ 1 52149
= 52150 52213
refl 52147
law 52215
subst 52214 51867 51857 51872 52216
subst 52151 52152 52122 52212 52217
* 51973 1
+ 59 13295
= 52219 52220
spec 79 1244 51082
spec 52221 51608 52222
subst 52120 52147 52122 52218 52223
subst 52120 52122 51978 52145 52224
refl 52117
law 52226
subst 52119 52111 51978 52225 52227
+ 1 52114
= 52115 52229
= 52113 1
* 51 1399
+ 248 52232
* 51 2562
+ 11158 52234
= 52235 1
+ 5 52232
+ 17 52234
= 52238 25
spec 56 1399 6009
refl 52237
law 52241
subst 52239 52232 1399 52240 52242
+ 1 52234
= 52235 52244
refl 52233
law 52246
subst 52245 248 5 32029 52247
subst 52236 52237 51608 52243 52248
* 51 25
+ 11158 55
= 52250 52251
spec 31881 5 31882
spec 52252 1399 52253
subst 52231 52233 51608 52249 52254
refl 52112
law 52256
subst 52230 52110 51608 52255 52257
subst 52116 52117 51979 52228 52258
* 51974 1
+ 55 52219
= 52260 52261
spec 14473 51970 14474
spec 52262 51608 52263
subst 51976 52112 51979 52259 52264
subst 51976 51979 51901 52109 52265
* 51971 532
* 51974 2155
= 52268 52260
refl 52267
law 52270
subst 52269 532 51608 51879 52271
* 1 2155
= 51551 52273
= 753 1
+ 51970 51
+ 51973 51
= 52277 1
+ 1 7663
+ 5 319
= 52280 30391
spec 34 1 6009
spec 33 51 52282
spec 52281 1244 52283
+ 1 6578
+ 5 7665
= 52286 8
refl 52285
law 52288
subst 52287 6578 7663 7671 52289
+ 51973 1
+ 5 7667
= 52291 52292
spec 22 1244 50970
spec 52293 51 52294
subst 52278 52285 52279 52290 52295
subst 52278 52279 51971 52284 52296
s 51970
= 1 52277
+ 51970 0
s 52300
+ 51973 0
s 52302
= 52303 208
add0 51970
law 52305
refl 52301
law 52307
subst 52304 52300 51970 52306 52308
addS 51970 0
law 52310
subst 52278 52301 52298 52309 52311
refl 52276
law 52313
subst 52299 52276 52298 52312 52314
= 753 208
= 655 1
* 10355 1
* 14482 5
= 52319 1
+ 55 341
+ 248 1101
= 52322 1
+ 1 341
+ 5 1101
= 52325 8
refl 52324
law 52327
subst 52326 341 1244 7678 52328
+ 1 1101
= 52322 52330
refl 52321
law 52332
subst 52331 55 1 8034 52333
subst 52323 52324 51970 52329 52334
spec 41943 1 41944
subst 52320 52321 51970 52335 52336
= 655 64
refl 391
law 52339
subst 52338 386 10355 10378 52340
subst 52317 52318 51970 52337 52341
refl 531
law 52343
subst 52316 391 51970 52342 52344
subst 52275 52298 52276 52315 52345
subst 52275 52276 51971 52297 52346
refl 533
law 52348
subst 52274 531 51971 52347 52349
subst 51969 52267 51972 52272 52350
subst 51969 51972 51901 52266 52351
refl 534
law 52353
subst 51968 533 51901 52352 52354
subst 51553 51902 51561 51967 52355
subst 51553 51561 538 51897 52356
gen 52357
gen 52358
gen 52359
gen 52360
mp 543 51550 52361
intro 52362
imp 510 50450
all 52364
imp 52365 89
all 52366
imp 52367 89
imp 219 52368
all 52369
spec 52369 1 6009
mp 107 52371 12676
intro 52372
imp 390 50450
all 52374
imp 52375 89
all 52376
imp 52377 89
imp 466 52378
imp 52369 52379
all 52380
imp 2649 521
all 52382
imp 52383 89
all 52384
imp 52385 89
imp 112 52386
ind 52369
s 39642
* 52389 1
* 268 0
s 52391
= 52390 52392
imp 52393 89
all 52394
imp 52395 89
imp 2649 52396
all 52397
spec 52384 0 6009
mp 52398 52399 35523
intro 52400
intro 52401
mp 52387 52388 52402
spec 49747 5 49748
mp 117 52404 49750
mp 466 52405 6009
mp 219 6009 52406
* 26630 17
s 52408
= 50460 52409
imp 52410 89
all 52411
imp 52412 89
imp 10534 52413
all 52414
imp 52415 89
all 52416
imp 52417 89
* 471 5
= 52419 50626
imp 52420 89
all 52421
imp 52422 89
imp 52423 89
all 52424
* 601 5
= 52426 50637
imp 52427 89
all 52428
imp 52429 89
imp 52430 89
all 52431
imp 52432 89
imp 2122 52433
imp 11432 52434
imp 49290 52435
imp 13756 52436
imp 39633 6468
imp 332 52438
all 52439
* 772 5
s 50662
= 52441 52442
imp 52443 89
all 52444
imp 52445 89
imp 52446 89
all 52447
imp 52448 89
imp 466 52449
imp 27494 52450
imp 52440 52451
imp 6545 52452
all 52453
imp 451 6640
imp 332 52455
all 52456
* 805 5
* 48659 1
s 52459
= 52458 52460
imp 52461 89
all 52462
imp 52463 89
imp 52464 89
all 52465
imp 52466 89
imp 466 52467
imp 462 52468
imp 52457 52469
imp 7329 52470
all 52471
all 52472
spec 487 127 6009
spec 52473 17 52474
spec 52454 17 52475
spec 52437 5 52476
mp 447 52477 6009
mp 458 52478 6009
mp 11377 52479 41382
mp 827 52480 6009
* 50766 17
s 52482
= 50794 52483
imp 52484 89
all 52485
imp 52486 89
imp 4373 52487
all 52488
imp 52489 89
all 52490
imp 52491 89
* 49504 1
* 49535 17
s 52494
= 52493 52495
imp 52496 89
all 52497
imp 52498 89
imp 4208 52499
all 52500
imp 52501 89
all 52502
imp 52503 89
* 142 52483
+ 52505 17
* 50766 52506
s 52507
= 50794 52508
imp 52509 89
all 52510
imp 52511 89
imp 4373 52512
all 52513
* 17 50626
+ 52515 1
spec 52502 52516 6009
* 805 1
= 52518 5
imp 52519 89
all 52520
imp 52521 89
s 50866
* 50508 52523
* 127 52523
+ 52525 5
* 26630 52526
s 52527
= 1 52508
* 50766 1
s 52530
* 142 52531
+ 52532 1
* 50766 52533
s 52534
* 50768 52531
= 52535 52536
* 49535 1
s 52538
* 5 52539
+ 52540 1
* 49535 52541
s 52542
* 49535 5
s 52544
* 52545 52539
= 52543 52546
all 52547
spec 498 26630 6009
spec 52548 127 52549
spec 52537 5 52550
refl 52528
law 52552
subst 52529 52528 52524 52551 52553
* 50768 52483
= 50794 52555
imp 52556 89
all 52557
imp 52558 89
* 49535 282
s 52560
= 52518 52561
imp 52562 89
all 52563
imp 52564 89
* 52561 5
= 52518 52566
imp 52567 89
all 52568
imp 52569 89
imp 52565 52570
= 50718 17
imp 52572 89
all 52573
imp 52574 89
= 50718 69
imp 52576 89
all 52577
imp 52578 89
imp 52575 52579
all 52580
* 208 599
s 52582
spec 352 52583 6009
spec 52581 50508 52584
spec 52571 52523 52585
= 52493 52561
imp 52587 89
all 52588
imp 52589 89
imp 3999 52590
spec 52591 1 6009
spec 224 142 26923
spec 354 142 26925
mp 4373 52594 6009
mp 27986 52593 52595
mp 6968 52596 6009
mp 2163 52592 52597
mp 50798 52586 52598
mp 52559 6009 52599
intro 52600
* 49535 127
s 52602
* 52561 52603
= 52493 52604
imp 52605 89
all 52606
imp 52607 89
subst 1782 1 142 6009 6340
* 876 777
s 52610
* 52611 1
= 52612 5
imp 52613 89
all 52614
imp 52615 89
* 52523 50508
= 1 52555
* 50768 1
* 1 50768
= 52619 52620
spec 66 50508 6009
spec 52621 52523 52622
refl 52524
law 52624
subst 52618 52524 52617 52623 52625
* 48629 1
= 52627 52483
imp 52628 89
all 52629
imp 52630 89
= 52612 52603
imp 52632 89
all 52633
imp 52634 89
* 52603 5
= 52612 52636
imp 52637 89
all 52638
imp 52639 89
imp 52635 52640
* 1537 810
s 52642
* 52643 1
= 52644 17
imp 52645 89
all 52646
imp 52647 89
= 52644 69
imp 52649 89
all 52650
imp 52651 89
imp 52648 52652
all 52653
spec 352 48600 6009
spec 52654 52523 52655
spec 52641 50508 52656
* 48600 17
= 52658 52523
spec 52629 17 6009
mp 52659 52660 6009
intro 52661
mp 52631 52657 52662
subst 52616 52617 52524 52626 52663
subst 52608 142 1 52609 52664
mp 52559 6009 52665
intro 52666
mp 6968 52601 52667
intro 52668
dne 52669
subst 52522 52524 52528 52554 52670
intro 52671
gen 52672
mp 52514 52517 52673
intro 52674
mp 52504 6009 52675
intro 52676
gen 52677
mp 52422 6009 52678
intro 52679
dne 52680
mp 52492 6009 52681
intro 52682
gen 52683
mp 52425 52481 52684
intro 52685
dne 52686
mp 52418 6009 52687
intro 52688
gen 52689
mp 52367 52407 52690
intro 52691
dne 52692
intro 52693
intro 52694
gen 52695
mp 52381 52403 52696
mp 52370 52373 52697
intro 52698
intro 52699
gen 52700
gen 52701
mp 530 52363 52702
intro 52703
* 17 41744
+ 52705 5
* 127 52706
s 52707
= 52708 1
* 5 1937
* 1 52710
+ 6536 13309
+ 52711 52712
+ 51 52713
s 436
* 52715 41744
= 1 52716
= 52716 1
+ 51 13309
+ 51 6536
* 52719 52720
+ 51 1399
* 52722 41778
= 52723 1
+ 52711 13309
+ 52720 52725
* 5 51554
+ 52727 1399
+ 41778 52728
= 52729 1
+ 6536 52725
+ 51 52731
+ 1573 52728
+ 51 52733
= 52734 319
+ 52727 1
+ 1573 52736
+ 52727 14432
= 52737 52738
+ 1397 8
+ 5 41782
= 52740 52741
all 52742
spec 34 6536 6009
spec 52743 52711 52744
spec 52739 13309 52745
refl 52732
law 52747
subst 52735 52731 52713 52746 52748
+ 41778 1
+ 51 14432
= 52750 52751
spec 30393 6536 30394
spec 52752 52725 52753
subst 52730 52732 52714 52749 52754
* 51 52720
* 13309 52720
+ 52756 52757
* 51 41778
* 1399 41778
+ 52759 52760
= 52761 1
+ 52720 52757
+ 41778 52760
= 52764 52750
= 52760 1
+ 13309 52711
+ 1399 1
+ 1 1399
= 52768 52769
spec 15 13309 6009
spec 52770 52711 52771
* 13309 6536
+ 51815 52773
* 1399 51
* 1399 1573
+ 52775 52776
= 52777 1
+ 13309 52773
+ 1399 52776
= 52780 52768
= 52776 1
* 1 1937
* 5 52783
* 5 41199
* 17 52785
= 52786 1
* 64 1937
spec 13312 1937 13313
* 59 1937
* 69 41199
* 1 41199
= 52791 52792
refl 52790
law 52794
subst 52793 59 64 13318 52795
= 1 52791
spec 84 1937 23401
subst 52797 52790 52784 52798 52795
subst 52787 52790 52788 52796 52799
subst 52787 52788 52711 52789 52800
* 17 6536
* 5 52802
* 127 1573
* 17 52804
= 52805 70
= 52804 1
* 6536 17
spec 38684 17 38685
* 70 17
* 163 127
= 52811 1244
refl 52810
law 52813
subst 52812 70 6536 8184 52814
= 1 52811
spec 23398 17 38695
subst 52816 52810 52802 52817 52814
subst 52807 52810 52808 52815 52818
subst 52807 52808 52783 52809 52819
refl 52803
law 52821
subst 52806 52802 52783 52820 52822
spec 29036 6536 29037
subst 52782 52803 52784 52823 52824
subst 52782 52784 52711 52801 52825
refl 52779
law 52827
subst 52781 52773 52711 52826 52828
+ 1 52776
= 52777 52830
spec 53 13309 6009
refl 52774
law 52833
subst 52831 51815 13309 52832 52834
subst 52778 52779 52767 52829 52835
* 1399 319
+ 52775 29034
= 52837 52838
* 2562 8
+ 38568 38704
= 52840 52841
all 52842
spec 74 13309 6009
spec 52843 51 52844
spec 52839 6536 52845
subst 52766 52774 52767 52836 52846
subst 52766 52767 52725 52772 52847
refl 52763
law 52849
subst 52765 52757 52725 52848 52850
+ 1 52760
= 52761 52852
= 52759 1
* 51 6536
+ 1832 52855
* 51 1573
+ 1832 52857
= 52858 1
+ 51 52855
+ 51 52857
= 52861 319
spec 56 6536 6009
refl 52860
law 52864
subst 52862 52855 6536 52863 52865
+ 1 52857
= 52858 52867
refl 52856
law 52869
subst 52868 1832 51 25077 52870
subst 52859 52860 52720 52866 52871
spec 40823 6536 40824
subst 52854 52856 52720 52872 52873
refl 52758
law 52875
subst 52853 52756 52720 52874 52876
subst 52762 52763 52726 52851 52877
* 52722 1
+ 55 29034
= 52879 52880
spec 14473 13309 14474
spec 52881 52720 52882
subst 52724 52758 52726 52878 52883
subst 52724 52726 52714 52755 52884
* 52719 489
* 52722 41744
= 52887 52879
= 41744 1
+ 1 1573
= 14432 52890
spec 15 6536 6009
spec 52891 51 52892
s 6536
= 1 41781
= 41781 1
+ 6536 0
s 52897
= 41798 208
add0 6536
law 52900
refl 52898
law 52902
subst 52899 52897 6536 52901 52903
addS 6536 0
law 52905
subst 52896 52898 52894 52904 52906
refl 6537
law 52908
subst 52895 6537 52894 52907 52909
= 41744 208
refl 489
law 52912
subst 52911 70 6536 8184 52913
subst 52889 52894 6537 52910 52914
subst 52889 6537 52720 52893 52915
refl 52886
law 52917
subst 52888 489 52720 52916 52918
* 1 41744
= 52716 52920
= 52715 1
+ 13309 51
spec 52770 51 52771
s 13309
+ 1399 51
= 1 52926
= 52926 1
+ 13309 0
s 52929
+ 1399 0
s 52931
= 52932 208
add0 13309
law 52934
refl 52930
law 52936
subst 52933 52929 13309 52935 52937
addS 13309 0
law 52939
subst 52928 52930 52925 52938 52940
refl 52923
law 52942
subst 52927 52923 52925 52941 52943
= 52715 208
refl 494
law 52946
subst 52945 69 13309 29027 52947
subst 52922 52925 52923 52944 52948
subst 52922 52923 52719 52924 52949
refl 495
law 52951
subst 52921 494 52719 52950 52952
subst 52718 52886 52721 52919 52953
subst 52718 52721 52714 52885 52954
subst 52717 495 52714 52955 52952
+ 52713 51
+ 1573 1399
+ 52727 52958
+ 52959 51
= 52960 1
+ 51 52712
+ 52711 52962
+ 52727 319
+ 51 52736
= 52964 52965
* 17 51573
+ 52967 8
+ 52967 1
+ 5 52969
= 52968 52970
all 52971
spec 34 52711 6009
spec 52972 51 52973
spec 52966 52712 52974
+ 52712 51
+ 52711 52976
+ 52958 51
+ 52727 52978
= 52979 52736
= 52978 1
+ 6536 52719
+ 1573 319
= 52983 52751
spec 52743 51 52744
spec 52984 13309 52985
+ 6536 52923
+ 1573 52926
= 52988 14432
refl 52987
law 52990
subst 52989 52923 52719 52924 52991
+ 52958 1
+ 1573 52768
= 52993 52994
+ 1397 5
+ 52996 1
= 52997 52740
all 52998
spec 23 6536 6009
spec 52999 13309 53000
spec 52995 51 53001
subst 52981 52987 52982 52992 53002
subst 52981 52982 52962 52986 53003
refl 52977
law 53005
subst 52980 52976 52962 53004 53006
+ 52959 1
+ 52727 52993
= 53008 53009
+ 52967 5
+ 53011 1
= 53012 52968
all 53013
spec 23 52711 6009
spec 53014 52712 53015
spec 53010 51 53016
subst 52961 52977 52963 53007 53017
subst 52961 52963 52714 52975 53018
s 52713
= 1 52960
+ 52713 0
s 53022
+ 52959 0
s 53024
= 53025 208
add0 52713
law 53027
refl 53023
law 53029
subst 53026 53022 52713 53028 53030
addS 52713 0
law 53032
subst 52961 53023 53020 53031 53033
refl 52957
law 53035
subst 53021 52957 53020 53034 53036
= 52708 208
= 52707 1
* 1 13309
+ 53040 5
+ 1 53041
* 17 53042
* 5 1399
+ 53044 17
+ 5 53045
* 127 53046
= 53047 1
* 17 53041
+ 70 53049
* 127 53045
+ 163 53051
= 53052 1
+ 6536 53049
+ 1573 53051
= 53055 14432
= 53051 1
* 17 53040
+ 53058 69
* 127 53044
+ 53060 436
= 53061 1
+ 52711 69
+ 52727 436
= 53064 52736
refl 53063
law 53066
subst 53065 69 13309 29027 53067
+ 1 436
= 53061 53069
= 53060 1
* 17 13309
* 1 53072
* 5 52165
= 53074 59
= 52165 1
* 13309 17
spec 29036 17 29037
* 69 17
= 52171 1244
refl 53079
law 53081
subst 53080 69 13309 29027 53082
= 1 52171
spec 40319 17 40320
subst 53084 53079 53072 53085 53082
subst 53076 53079 53077 53083 53086
subst 53076 53077 52710 53078 53087
refl 53073
law 53089
subst 53075 53072 52710 53088 53090
* 6536 13309
spec 38684 13309 38685
* 70 13309
* 163 1399
= 53095 38646
refl 53094
law 53097
subst 53096 70 6536 8184 53098
= 1 53095
spec 23398 13309 38695
subst 53100 53094 53058 53101 53098
subst 53071 53094 53092 53099 53102
subst 53071 53092 53073 53093 53103
subst 53071 53073 52711 53091 53104
refl 53059
law 53106
subst 53070 53058 52711 53105 53107
subst 53062 53063 52725 53068 53108
+ 53044 1
* 127 53110
+ 53060 341
= 53111 53112
spec 6371 53040 6372
spec 53113 5 53114
subst 53057 53059 52725 53109 53115
refl 53054
law 53117
subst 53056 53049 52725 53116 53118
+ 1 53051
= 53052 53120
refl 53050
law 53122
subst 53121 70 6536 8184 53123
subst 53053 53054 52731 53119 53124
spec 32387 53041 35945
subst 53048 53050 52731 53125 53126
subst 53048 52731 52713 52746 53127
= 52707 341
= 52706 1
+ 53041 1
+ 53045 5
= 53132 1
+ 53040 13
+ 53044 8
+ 5 53110
= 53135 53136
* 17 2562
+ 53138 8
+ 53138 1
+ 5 53140
= 53139 53141
all 53142
spec 34 53040 6009
spec 53143 1 53144
spec 53137 5 53145
+ 53040 8
+ 53044 18
= 53148 53110
refl 53147
law 53150
subst 53149 8 13 21261 53151
+ 53045 1
+ 53044 25
= 53153 53154
+ 53138 5
+ 53156 1
= 53157 53139
all 53158
spec 23 53040 6009
spec 53159 5 53160
spec 53155 1 53161
subst 53133 53147 53134 53152 53162
subst 53133 53134 53042 53146 53163
= 52706 13
= 52705 1
* 5 52720
* 17 41778
= 53168 1
+ 5 53040
spec 8323 53040 8324
* 5 6536
+ 14547 53172
* 17 1573
+ 6347 53174
= 53175 1
+ 5 53172
+ 17 53174
= 53178 25
= 53174 1
* 64 17
spec 13312 17 13313
* 59 17
* 69 127
= 53184 1244
refl 53183
law 53186
subst 53185 59 64 13318 53187
= 1 53184
spec 84 17 23401
subst 53189 53183 53172 53190 53187
subst 53180 53183 53181 53188 53191
subst 53180 53181 53040 53182 53192
refl 53177
law 53194
subst 53179 53172 53040 53193 53195
+ 1 53174
= 53175 53197
refl 53173
law 53199
subst 53198 14547 5 41185 53200
subst 53176 53177 53170 53196 53201
spec 45035 6536 45036
subst 53169 53173 53170 53202 53203
subst 53169 53170 53041 53171 53204
= 52705 70
refl 490
law 53207
subst 53206 489 52720 52916 53208
subst 53166 53167 53041 53205 53209
refl 491
law 53211
subst 53165 490 53041 53210 53212
subst 53130 53131 53042 53164 53213
refl 492
law 53215
subst 53129 491 53042 53214 53216
subst 53039 53043 52713 53128 53217
refl 493
law 53219
subst 53038 492 52713 53218 53220
subst 52709 53020 52957 53037 53221
subst 52709 52957 52714 53019 53222
subst 52709 52714 495 52956 53223
gen 53224
gen 53225
gen 53226
mp 499 52704 53227
intro 53228
* 25597 5
* 48600 1
s 53231
= 53230 53232
imp 53233 89
all 53234
imp 53235 89
imp 53236 89
all 53237
imp 53238 89
= 58 282
imp 53240 89
all 53241
spec 49289 208 6009
spec 323 1 6009
mp 323 53243 53244
spec 38824 127 38825
+ 208 5
= 53247 17
spec 508 5 6009
+ 6 17
= 53250 1
+ 51 13
+ 183 5
= 1 53253
= 53253 1
+ 7354 5
= 53256 1
+ 51 18
= 53258 319
refl 30391
law 53260
subst 53259 8 13 21261 53261
= 12580 14324
spec 30393 5 30394
spec 53263 1 53264
subst 53257 30391 53252 53262 53265
= 53253 13
refl 7
law 53268
subst 53267 6 5843 8344 53269
subst 53255 12567 53252 53266 53270
subst 53254 7 53252 53271 53269
+ 319 5
spec 30392 5 42205
= 53250 42
refl 53247
law 53276
subst 53275 208 319 8862 53277
subst 53251 53273 53252 53274 53278
subst 53251 53252 7 53272 53279
subst 53251 7 17 6009 53280
mp 53248 53249 53281
intro 53282
mp 510 53246 53283
mp 3723 53284 6009
mp 2122 53245 53285
* 26772 5
s 52627
= 53287 53288
imp 53289 89
all 53290
imp 53291 89
imp 53292 89
all 53293
imp 53294 89
* 25597 1
* 25596 25596
* 25596 53297
s 53298
= 53296 53299
imp 53300 89
all 53301
= 319 25596
imp 53303 89
all 53304
imp 53305 89
spec 434 467 6009
spec 29744 282 29745
mp 29738 53308 29747
mp 6545 53309 6009
mp 53306 53307 53310
* 650 777
s 53312
* 53313 5
s 52612
= 53314 53315
imp 53316 89
all 53317
imp 53318 89
imp 53319 89
all 53320
imp 53321 89
* 648 26771
* 14802 53323
+ 53324 5
* 26772 53325
= 53326 53288
imp 53327 89
all 53328
imp 53329 89
* 386 25596
* 8279 53331
+ 53332 1
spec 53320 53333 6009
* 25597 53333
* 48600 53332
s 53336
= 53335 53337
spec 53328 53332 6009
= 53326 1
* 25597 53332
+ 53341 53296
* 26772 53324
+ 53343 53287
= 53344 1
+ 53341 53299
* 26771 26771
* 26771 53347
s 53348
+ 53343 53349
= 53350 1
* 600 53332
s 53352
+ 53341 53353
* 25649 53324
s 53355
+ 53343 53356
= 53357 1
+ 25597 600
* 53359 53332
s 53360
+ 26772 25649
* 53362 53324
s 53363
* 1 53324
s 53365
= 53364 53366
= 1 48629
= 48629 1
+ 386 183
* 53370 599
s 53371
+ 648 386
* 53373 606
s 53374
= 53375 1
+ 25596 600
s 53377
= 1 53362
+ 26772 1
+ 26771 1
s 53381
= 53380 53382
spec 11 25596 6009
spec 53383 600 53384
refl 53359
law 53386
subst 53379 53359 53378 53385 53387
= 53375 208
* 53373 1
+ 658 391
= 53390 53391
+ 650 5
* 53393 1
+ 29861 59
= 53394 53395
all 53396
spec 80 386 6009
spec 53397 183 53398
spec 53392 599 53399
refl 53372
law 53401
subst 53389 53371 53377 53400 53402
subst 53376 53378 53359 53388 53403
s 16169
= 48629 53405
s 3432
= 1 53373
addS 386 17
law 53409
refl 53370
law 53411
subst 53408 53370 53407 53410 53412
= 650 208
+ 648 127
= 1 53415
refl 3432
law 53417
subst 53416 3432 142 6009 53418
refl 648
law 53420
subst 53414 142 3432 53419 53421
subst 51164 53407 53370 53413 53422
refl 48600
law 53424
subst 53406 648 53370 53423 53425
subst 53369 53372 53359 53404 53426
subst 53368 48600 53359 53427 53425
refl 53361
law 53429
subst 53367 53359 48600 53428 53430
+ 53341 53352
s 53432
+ 53343 53355
s 53434
= 53435 208
= 1 53363
* 53362 1
* 26772 1
* 25649 1
+ 53439 53440
= 53438 53441
+ 53313 5
* 53443 1
* 53313 1
+ 53445 59
= 53444 53446
all 53447
spec 80 25597 6009
spec 53448 600 53449
spec 53442 53332 53450
refl 53360
law 53452
subst 53437 53360 53432 53451 53453
refl 53433
law 53455
subst 53436 53432 53360 53454 53456
addS 53341 53352
law 53458
subst 53358 53433 53361 53457 53459
subst 53358 53361 53337 53431 53460
+ 53343 208
= 53350 53462
= 1 53355
= 53355 1
* 183 8279
* 599 53331
* 53466 53467
* 606 53323
* 1 53469
= 53470 53348
* 386 14802
= 1 53472
= 53472 1
* 386 2670
* 648 34467
= 53476 658
refl 53475
law 53478
subst 53477 2670 599 6009 53479
+ 53044 1573
+ 13309 53481
+ 5 53482
= 1 53476
= 53476 1
+ 5 13309
* 10355 53486
* 14482 51556
= 53488 1
+ 53486 53481
+ 51556 1
+ 17 52768
= 53491 53492
spec 14343 13309 14344
spec 53493 53481 53494
* 51 53486
* 127 53486
+ 53496 53497
* 51 51556
* 142 51556
+ 53499 53500
= 53501 1
+ 53486 53497
+ 51556 53500
= 53504 53491
= 53500 1
+ 1573 53044
spec 41784 53044 41785
* 127 13309
+ 163 53509
* 142 1399
+ 161 53511
= 53512 1
+ 1573 53509
+ 1397 53511
= 53515 41782
= 53511 1
* 5 436
* 17 2154
= 53519 70
refl 53518
law 53521
subst 53520 436 1399 23379 53522
* 1573 17
spec 37476 17 37477
* 163 17
* 161 127
= 53527 1244
refl 53526
law 53529
subst 53528 163 1573 13291 53530
= 1 53527
spec 37487 17 37488
subst 53532 53526 53509 53533 53530
subst 53517 53526 53524 53531 53534
subst 53517 53524 53518 53525 53535
subst 53517 53518 53044 53523 53536
refl 53514
law 53538
subst 53516 53509 53044 53537 53539
+ 1 53511
= 53512 53541
refl 53510
law 53543
subst 53542 163 1573 13291 53544
subst 53513 53514 53507 53540 53545
* 142 25
+ 161 1103
= 53547 53548
spec 16132 5 16133
spec 53549 13309 53550
subst 53506 53510 53507 53546 53551
subst 53506 53507 53481 53508 53552
refl 53503
law 53554
subst 53505 53497 53481 53553 53555
+ 1 53500
= 53501 53557
= 53499 1
* 51 13309
+ 248 53560
+ 11158 52232
= 53562 1
+ 5 53560
+ 17 52232
= 53565 25
spec 56 13309 6009
refl 53564
law 53568
subst 53566 53560 13309 53567 53569
+ 1 52232
= 53562 53571
refl 53561
law 53573
subst 53572 248 5 32029 53574
subst 53563 53564 53486 53570 53575
spec 52252 13309 52253
subst 53559 53561 53486 53576 53577
refl 53498
law 53579
subst 53558 53496 53486 53578 53580
subst 53502 53503 53490 53556 53581
spec 41943 53486 41944
subst 53489 53498 53490 53582 53583
subst 53489 53490 53483 53495 53584
* 10355 2670
* 14482 34467
= 53587 41941
= 34467 1
* 7354 5
* 10355 17
= 53591 1
+ 248 69
+ 11158 436
= 53594 1
+ 5 69
+ 17 436
= 53597 25
refl 53596
law 53599
subst 53598 69 13309 29027 53600
= 53594 53069
refl 53593
law 53603
subst 53602 248 5 32029 53604
subst 53595 53596 53486 53601 53605
= 52318 52321
spec 14473 17 14474
spec 53607 5 53608
subst 53592 53593 53486 53606 53609
= 34467 6536
refl 2670
law 53612
subst 53611 183 7354 8898 53613
subst 53589 53590 53486 53610 53614
refl 53586
law 53616
subst 53588 2670 53486 53615 53617
* 1 34467
= 53476 53619
subst 53620 386 10355 10378 53479
subst 53485 53586 53487 53618 53621
subst 53485 53487 53483 53585 53622
subst 53484 53475 53483 53623 53479
* 7354 41920
+ 17 1397
* 10355 53626
= 53627 1
+ 13309 53044
+ 41920 53629
+ 1399 53138
+ 53626 53631
= 53632 1
+ 1573 53629
+ 5 53634
+ 1397 53631
+ 17 53636
= 53637 25
= 53636 1
+ 13309 53507
+ 1397 53138
+ 1399 53641
= 53642 52768
refl 53640
law 53644
subst 53643 53507 53481 53508 53645
+ 1397 52768
+ 1399 41782
= 53647 53648
+ 884 8
+ 5 36076
= 53650 53651
all 53652
spec 34 1573 6009
spec 53653 13309 53654
spec 53649 53044 53655
subst 53639 53640 53482 53646 53656
refl 53635
law 53658
subst 53638 53634 53482 53657 53659
+ 53626 1
+ 17 41782
= 53661 53662
spec 14343 1573 14344
spec 53663 53629 53664
subst 53633 53635 53483 53660 53665
* 51 41920
* 17 41920
+ 53667 53668
* 51 53626
* 127 53626
+ 53670 53671
= 53672 1
+ 41920 53668
+ 53626 53671
= 53675 53661
= 53671 1
+ 69 53174
* 127 1397
+ 436 53679
= 53680 1
+ 13309 53174
+ 1399 53679
= 53683 52768
= 53679 1
* 13309 127
spec 29036 127 29037
* 436 142
= 53688 7651
refl 53184
law 53690
subst 53689 69 13309 29027 53691
= 1 53688
spec 40319 127 40320
subst 53693 53184 53174 53694 53691
subst 53685 53184 53686 53692 53695
subst 53685 53686 53044 53687 53696
refl 53682
law 53698
subst 53684 53174 53044 53697 53699
+ 1 53679
= 53680 53701
refl 53678
law 53703
subst 53702 69 13309 29027 53704
subst 53681 53682 53629 53700 53705
* 127 25
+ 436 341
= 53707 53708
spec 6371 5 6372
spec 53709 1573 53710
subst 53677 53678 53629 53706 53711
refl 53674
law 53713
subst 53676 53668 53629 53712 53714
+ 1 53671
= 53672 53716
= 53670 1
+ 248 52857
* 51 1397
+ 11158 53720
= 53721 1
+ 5 52857
+ 17 53720
= 53724 25
spec 56 1573 6009
refl 53723
law 53727
subst 53725 52857 1573 53726 53728
+ 1 53720
= 53721 53730
refl 53719
law 53732
subst 53731 248 5 32029 53733
subst 53722 53723 41920 53729 53734
spec 52252 1573 52253
subst 53718 53719 41920 53735 53736
refl 53669
law 53738
subst 53717 53667 41920 53737 53739
subst 53673 53674 53630 53715 53740
spec 53607 41920 53608
subst 53628 53669 53630 53741 53742
subst 53628 53630 53483 53666 53743
* 7354 8279
* 10355 14802
= 53746 52318
refl 53745
law 53748
subst 53747 8279 41920 41951 53749
* 1 14802
= 53472 53751
refl 53466
law 53753
subst 53752 183 7354 8898 53754
subst 53474 53745 53625 53750 53755
subst 53474 53625 53483 53744 53756
subst 53474 53483 53475 53624 53757
subst 53474 53475 25596 53480 53758
subst 53473 53466 25596 53759 53754
* 26771 1
= 53761 53348
= 1 53469
= 53469 1
* 599 386
* 53765 25596
* 606 648
* 53767 26771
* 1 26771
= 53768 53769
spec 16170 386 16171
refl 53766
law 53772
subst 53770 53765 25596 53771 53773
= 1 53768
* 53767 1
* 606 658
= 53776 53777
spec 29639 386 29640
spec 53778 25596 53779
subst 53775 53766 53467 53780 53773
subst 53764 53766 53297 53774 53781
refl 53467
law 53783
subst 53763 53467 53297 53782 53784
refl 53298
law 53786
subst 53762 53297 53467 53785 53787
subst 53471 25596 53466 53760 53788
* 14802 1
* 25649 53790
* 53472 1020
= 53791 53792
* 48584 59
* 655 6030
= 53794 53795
all 53796
* 14820 59
* 1217 70
= 53798 53799
all 53800
all 53801
spec 442 183 6009
spec 53802 599 53803
spec 53797 8279 53804
spec 53793 53331 53805
subst 53465 53468 53298 53789 53806
refl 53352
law 53808
subst 53464 53352 53298 53807 53809
refl 53346
law 53811
subst 53463 53298 53352 53810 53812
subst 53351 53354 53337 53461 53813
+ 53343 1
= 53344 53815
refl 53342
law 53817
subst 53816 53296 53299 6009 53818
subst 53345 53346 53337 53814 53819
+ 53324 1
* 26772 53821
+ 53343 53439
= 53822 53823
* 53313 8
+ 53314 53445
= 53825 53826
all 53827
spec 74 25597 6009
spec 53828 53332 53829
spec 53824 1 53830
subst 53340 53342 53337 53820 53831
mp 53338 53339 53832
intro 53833
mp 53330 53334 53834
intro 53835
mp 53322 6009 53836
intro 53837
gen 53838
mp 53302 53311 53839
intro 53840
dne 53841
mp 53295 6009 53842
intro 53843
gen 53844
mp 53242 53286 53845
intro 53846
dne 53847
mp 53239 6009 53848
intro 53849
gen 53850
mp 465 6009 53851
intro 53852
dne 53853
intro 53854
intro 53855
intro 53856
intro 53857
gen 53858
gen 53859
gen 53860
gen 53861
mp 488 53229 53862
intro 53863
* 2154 69
= 53865 1
* 127 83
* 127 69
* 142 53868
= 53869 1
* 127 13311
* 161 163
= 1 53872
spec 37487 70 37488
refl 438
law 53875
subst 53873 438 53871 53874 53876
= 53869 1103
= 53868 1
* 17 163
= 1 53880
= 53880 1
= 53880 70
refl 13311
law 53884
subst 53883 70 6536 8184 53885
subst 53882 53172 53040 53193 53886
subst 53881 13311 53040 53887 53885
* 17 64
= 53509 1
* 1 69
= 53518 59
refl 53891
law 53893
subst 53892 69 13309 29027 53894
* 6536 5
spec 38684 5 38685
* 70 5
= 53526 6536
refl 53898
law 53900
subst 53899 70 6536 8184 53901
= 1 53526
spec 23398 5 38695
subst 53903 53898 53889 53904 53901
subst 53890 53898 53896 53902 53905
subst 53890 53896 53891 53897 53906
subst 53890 53891 53040 53895 53907
= 53868 341
refl 83
law 53910
subst 53909 59 64 13318 53911
subst 53879 53889 53040 53908 53912
subst 53879 53040 13311 53888 53913
refl 53867
law 53915
subst 53878 83 13311 53914 53916
subst 53870 53871 438 53877 53917
spec 52179 59 52180
subst 53866 53867 438 53918 53919
gen 53920
gen 53921
gen 53922
gen 53923
mp 443 53864 53924
intro 53925
* 17 1937
s 53927
= 3393 53928
imp 53929 89
all 53930
imp 53931 89
s 59
* 6 53933
= 53934 429
spec 53930 53933 6009
s 64
* 208 53937
* 1 41017
s 53939
= 53938 53940
* 6 5
s 53942
* 11549 53943
= 53944 1
+ 41017 53939
+ 41017 53946
+ 41017 53947
+ 1 53948
+ 1 53949
+ 1 53950
+ 51 53951
+ 51 53952
* 208 41462
s 53954
* 6 1846
s 53956
= 1 53957
= 53957 1
+ 53952 51
+ 427 428
+ 427 53961
+ 427 53962
+ 5 53963
+ 5 53964
+ 5 53965
+ 51 53966
+ 53967 51
= 53968 1
+ 53951 51
+ 51 53970
+ 53966 51
+ 51 53972
= 53973 319
= 53972 1
+ 51 53950
+ 1 53976
spec 52281 53950 52283
+ 53950 51
+ 1 53979
+ 53965 51
+ 5 53981
= 53982 8
= 53981 1
+ 51 53949
+ 1 53985
spec 52281 53949 52283
+ 53949 51
+ 1 53988
+ 53964 51
+ 5 53990
= 53991 8
= 53990 1
+ 51 53948
+ 1 53994
spec 52281 53948 52283
+ 53948 51
+ 1 53997
+ 53963 51
+ 5 53999
= 54000 8
= 53999 1
+ 51 53947
+ 41017 54003
+ 427 319
= 54005 42307
spec 42298 51 42299
spec 54006 53947 54007
+ 53947 51
+ 41017 54009
+ 53962 51
+ 427 54011
= 54012 1852
= 54011 1
+ 51 53946
+ 41017 54015
spec 54006 53946 54007
+ 53946 51
+ 41017 54018
+ 53961 51
+ 427 54020
= 54021 1852
= 54020 1
+ 51 53939
+ 41017 54024
spec 54006 53939 54007
+ 53939 51
+ 41017 54027
+ 428 51
+ 427 54029
= 54030 1852
+ 428 1
+ 1 428
= 54032 54033
spec 15 53939 6009
spec 54034 51 54035
refl 54028
law 54037
subst 54031 54027 54024 54036 54038
+ 53961 1
+ 427 54032
= 54040 54041
+ 1937 5
+ 54043 1
= 54044 42295
all 54045
spec 23 41017 6009
spec 54046 53939 54047
spec 54042 51 54048
subst 54023 54028 54025 54039 54049
subst 54023 54025 54015 54026 54050
refl 54019
law 54052
subst 54022 54018 54015 54051 54053
+ 53962 1
+ 427 54040
= 54055 54056
spec 54046 53946 54047
spec 54057 51 54058
subst 54014 54019 54016 54054 54059
subst 54014 54016 54003 54017 54060
refl 54010
law 54062
subst 54013 54009 54003 54061 54063
+ 53963 1
+ 427 54055
= 54065 54066
spec 54046 53947 54047
spec 54067 51 54068
subst 54002 54010 54004 54064 54069
subst 54002 54004 53994 54008 54070
refl 53998
law 54072
subst 54001 53997 53994 54071 54073
+ 53964 1
+ 5 54065
= 54075 54076
spec 22 53948 50970
spec 54077 51 54078
subst 53993 53998 53995 54074 54079
subst 53993 53995 53985 53996 54080
refl 53989
law 54082
subst 53992 53988 53985 54081 54083
+ 53965 1
+ 5 54075
= 54085 54086
spec 22 53949 50970
spec 54087 51 54088
subst 53984 53989 53986 54084 54089
subst 53984 53986 53976 53987 54090
refl 53980
law 54092
subst 53983 53979 53976 54091 54093
+ 53966 1
+ 5 54085
= 54095 54096
spec 22 53950 50970
spec 54097 51 54098
subst 53975 53980 53977 54094 54099
subst 53975 53977 53952 53978 54100
refl 53971
law 54102
subst 53974 53970 53952 54101 54103
+ 53967 1
+ 51 54095
= 54105 54106
spec 30393 53951 30394
spec 54107 51 54108
subst 53969 53971 53953 54104 54109
s 53952
= 1 53968
+ 53952 0
s 54113
+ 53967 0
s 54115
= 54116 208
add0 53952
law 54118
refl 54114
law 54120
subst 54117 54113 53952 54119 54121
addS 53952 0
law 54123
subst 53969 54114 54111 54122 54124
refl 53960
law 54126
subst 54112 53960 54111 54125 54127
= 53957 208
= 53956 1
* 319 42199
* 5843 43829
= 54132 1
+ 1 53947
+ 42199 54134
+ 5 53962
+ 43829 54136
= 54137 1
+ 42198 54134
+ 51 54139
+ 43828 54136
+ 51 54141
= 54142 319
= 54141 1
+ 42197 54134
+ 1 54145
+ 43827 54136
+ 5 54147
= 54148 8
= 54147 1
+ 41017 54134
+ 1 54151
+ 427 54136
+ 5 54153
= 54154 8
spec 42294 53947 42300
refl 54152
law 54157
subst 54155 54151 53949 54156 54158
+ 43827 1
= 54160 42293
spec 22 41017 50970
spec 54161 54134 54162
subst 54150 54152 53950 54159 54163
refl 54146
law 54165
subst 54149 54145 53950 54164 54166
+ 43828 1
+ 5 54160
= 54168 54169
spec 22 42197 50970
spec 54170 54134 54171
subst 54144 54146 53951 54167 54172
refl 54140
law 54174
subst 54143 54139 53951 54173 54175
+ 51 54168
= 43831 54177
spec 30393 42198 30394
spec 54178 54134 54179
subst 54138 54140 53952 54176 54180
* 51 42199
* 1 42199
+ 54182 54183
* 51 43829
* 5 43829
+ 54185 54186
= 54187 1
+ 42199 54183
+ 43829 54186
= 54190 43831
= 54186 1
* 1 42198
+ 52 54193
* 5 43828
+ 14547 54195
= 54196 1
+ 1 54193
+ 5 54195
= 54199 8
= 54195 1
* 1 42197
+ 41017 54202
* 5 43827
+ 427 54204
= 54205 1852
* 5 8
+ 427 59
= 54207 54208
spec 73 1 14557
spec 54209 41017 54210
refl 54203
law 54212
subst 54206 54202 53946 54211 54213
spec 54209 42197 54210
subst 54201 54203 53947 54214 54215
refl 54198
law 54217
subst 54200 54193 53947 54216 54218
+ 1 54195
= 54196 54220
refl 54194
law 54222
subst 54221 52 1 14565 54223
subst 54197 54198 54134 54219 54224
spec 14572 42198 14573
subst 54192 54194 54134 54225 54226
refl 54189
law 54228
subst 54191 54183 54134 54227 54229
+ 1 54186
= 54187 54231
= 54185 1
* 51 42198
+ 1832 54234
* 51 43828
+ 1832 54236
= 54237 1
+ 51 54234
+ 51 54236
= 54240 319
= 54236 1
* 51 42197
+ 55 54243
* 51 43827
+ 248 54245
= 54246 1
+ 1 54243
+ 5 54245
= 54249 8
= 54245 1
* 51 41017
+ 55 54252
* 51 427
+ 248 54254
= 54255 1
+ 1 54252
+ 5 54254
= 54258 8
spec 56 41017 6009
refl 54257
law 54261
subst 54259 54252 41017 54260 54262
+ 1 54254
= 54255 54264
refl 54253
law 54266
subst 54265 55 1 8034 54267
subst 54256 54257 42197 54263 54268
spec 31881 1 31882
spec 31880 41017 54270
subst 54251 54253 42197 54269 54271
refl 54248
law 54273
subst 54250 54243 42197 54272 54274
+ 1 54245
= 54246 54276
refl 54244
law 54278
subst 54277 55 1 8034 54279
subst 54247 54248 42198 54275 54280
spec 31880 42197 54270
subst 54242 54244 42198 54281 54282
refl 54239
law 54284
subst 54241 54234 42198 54283 54285
+ 1 54236
= 54237 54287
refl 54235
law 54289
subst 54288 1832 51 25077 54290
subst 54238 54239 42199 54286 54291
spec 40823 42198 40824
subst 54233 54235 42199 54292 54293
refl 54184
law 54295
subst 54232 54182 42199 54294 54296
subst 54188 54189 54135 54230 54297
spec 14472 42199 42252
subst 54133 54184 54135 54298 54299
subst 54133 54135 53952 54181 54300
* 319 41462
* 5843 1846
= 54303 14470
refl 54302
law 54305
subst 54304 41462 42199 42268 54306
* 1 1846
= 53956 54308
refl 53954
law 54310
subst 54309 208 319 8862 54311
subst 54130 54302 54131 54307 54312
subst 54130 54131 53952 54301 54313
refl 53955
law 54315
subst 54129 53954 53952 54314 54316
subst 53959 54111 53960 54128 54317
subst 53959 53960 53953 54110 54318
subst 53958 53955 53953 54319 54316
+ 51 42197
* 40798 54321
+ 51 43827
* 43762 54323
= 54324 1
+ 1 54134
+ 51 54326
+ 54321 54327
+ 5 54136
+ 51 54329
+ 54323 54330
= 54331 1
+ 42197 54327
+ 51 54333
+ 43827 54330
+ 51 54335
= 54336 319
= 54335 1
+ 41017 54327
+ 1 54339
+ 427 54330
+ 5 54341
= 54342 8
= 54341 1
+ 41017 54326
+ 51 54345
+ 427 54329
+ 51 54347
= 54348 319
= 54347 1
spec 42294 54134 42300
subst 54350 54152 53950 54159 54351
refl 54346
law 54353
subst 54349 54345 53950 54352 54354
spec 54006 54326 54007
subst 54344 54346 53976 54355 54356
refl 54340
law 54358
subst 54343 54339 53976 54357 54359
spec 54161 54327 54162
subst 54338 54340 53977 54360 54361
subst 54338 53977 53952 53978 54362
refl 54334
law 54364
subst 54337 54333 53952 54363 54365
+ 54323 1
+ 51 54160
= 54367 54368
spec 30393 42197 30394
spec 54369 54327 54370
subst 54332 54334 53953 54366 54371
* 51 54321
* 319 54321
+ 54373 54374
* 51 54323
* 5843 54323
+ 54376 54377
= 54378 1
+ 54321 54374
+ 54323 54377
= 54381 54367
= 54377 1
+ 1 53946
+ 54321 54384
+ 5 53961
+ 54323 54386
= 54387 1
+ 42197 54384
+ 51 54389
+ 43827 54386
+ 51 54391
= 54392 319
= 54391 1
+ 41017 54384
+ 1 54395
+ 427 54386
+ 5 54397
= 54398 8
spec 42294 53946 42300
refl 54396
law 54401
subst 54399 54395 54134 54400 54402
spec 54161 54384 54162
subst 54394 54396 54326 54403 54404
refl 54390
law 54406
subst 54393 54389 54326 54405 54407
spec 54369 54384 54370
subst 54388 54390 54327 54408 54409
* 1 54321
+ 54373 54411
* 5 54323
+ 54376 54413
= 54414 1
+ 54321 54411
+ 54323 54413
= 54417 54367
= 54413 1
+ 52 54202
+ 14547 54204
= 54421 1
+ 1 54202
+ 5 54204
= 54424 8
refl 54423
law 54426
subst 54425 54202 53946 54211 54427
+ 1 54204
= 54421 54429
refl 54420
law 54431
subst 54430 52 1 14565 54432
subst 54422 54423 54384 54428 54433
spec 14572 42197 14573
subst 54419 54420 54384 54434 54435
refl 54416
law 54437
subst 54418 54411 54384 54436 54438
+ 1 54413
= 54414 54440
= 54376 1
+ 1832 54243
+ 1832 54245
= 54444 1
+ 51 54243
+ 51 54245
= 54447 319
refl 54446
law 54449
subst 54448 54243 42197 54272 54450
= 54444 54276
refl 54443
law 54453
subst 54452 1832 51 25077 54454
subst 54445 54446 54321 54451 54455
spec 40823 42197 40824
subst 54442 54443 54321 54456 54457
refl 54412
law 54459
subst 54441 54373 54321 54458 54460
subst 54415 54416 54385 54439 54461
spec 14472 54321 42252
subst 54383 54412 54385 54462 54463
subst 54383 54385 54327 54410 54464
refl 54380
law 54466
subst 54382 54374 54327 54465 54467
+ 1 54377
= 54378 54469
refl 54375
law 54471
subst 54470 54373 54321 54458 54472
subst 54379 54380 54328 54468 54473
spec 43793 54321 43794
subst 54325 54375 54328 54474 54475
subst 54325 54328 53953 54372 54476
* 208 1
s 54478
* 40798 54479
* 43762 53943
= 54481 43791
= 53943 1
+ 42197 51
+ 43827 51
= 54485 1
+ 1 42270
spec 52281 41017 52283
+ 1 42315
+ 5 42317
= 54490 8
refl 54489
law 54492
subst 54491 42315 42270 42316 54493
spec 54161 51 54162
subst 54486 54489 54487 54494 54495
subst 54486 54487 54321 54488 54496
s 42197
= 1 54485
+ 42197 0
s 54500
+ 43827 0
s 54502
= 54503 208
add0 42197
law 54505
refl 54501
law 54507
subst 54504 54500 42197 54506 54508
addS 42197 0
law 54510
subst 54486 54501 54498 54509 54511
refl 54484
law 54513
subst 54499 54484 54498 54512 54514
= 53943 208
= 53942 1
= 53942 64
refl 54478
law 54519
subst 54518 208 319 8862 54520
subst 54517 43765 42197 43781 54521
refl 54479
law 54523
subst 54516 54478 42197 54522 54524
subst 54483 54498 54484 54515 54525
subst 54483 54484 54321 54497 54526
refl 54480
law 54528
subst 54482 54479 54321 54527 54529
* 1 53943
= 53944 54531
s 208
= 11549 1
s 319
= 1 43800
+ 319 0
s 54537
+ 5843 0
s 54539
= 54540 208
add0 319
law 54542
refl 54538
law 54544
subst 54541 54537 319 54543 54545
addS 319 0
law 54547
subst 43801 54538 54535 54546 54548
refl 43799
law 54550
subst 54536 43799 54535 54549 54551
= 11549 208
refl 54533
law 54554
subst 54553 208 319 8862 54555
subst 54534 54535 43799 54552 54556
subst 54534 43799 40798 43809 54557
* 54533 54479
refl 54559
law 54560
subst 54532 54533 40798 54558 54561
subst 53945 54480 54322 54530 54562
subst 53945 54322 53953 54477 54563
subst 53945 53953 53955 54320 54564
subst 53941 208 5 47904 54565
mp 53935 53936 54566
intro 54567
mp 53932 6009 54568
intro 54569
gen 54570
mp 211 47897 54571
intro 54572
dne 54573
intro 54574
gen 54575
mp 435 53926 54576
intro 54577
mp 207 27425 39891
intro 54579
gen 54580
mp 426 54578 54581
intro 54582
imp 413 89
all 54584
= 49768 17
imp 54586 89
all 54587
imp 54588 89
imp 54589 89
imp 703 54590
imp 54591 89
imp 54592 89
all 54593
imp 54594 89
* 208 5
spec 403 54596 6009
spec 54595 17 54597
imp 711 89
all 54599
imp 54600 89
spec 54599 1 6009
imp 49775 711
* 468 1
+ 54604 5
= 54605 599
imp 54606 89
all 54607
imp 54608 89
imp 54609 89
imp 26345 54610
imp 54611 89
imp 54612 26354
all 54613
= 406 606
imp 54615 89
all 54616
imp 54617 89
imp 54618 89
imp 272 54619
imp 54620 89
= 606 274
imp 54622 89
all 54623
imp 54624 89
imp 54625 89
imp 272 54626
imp 54627 89
imp 54621 54628
all 54629
all 54630
spec 417 127 6009
spec 54631 17 54632
spec 54614 5 54633
spec 54603 1 54634
mp 413 54635 6009
mp 281 54602 54636
intro 54637
mp 54601 6009 54638
intro 54639
gen 54640
mp 54585 54598 54641
intro 54642
dne 54643
gen 54644
gen 54645
gen 54646
mp 424 54583 54647
intro 54648
mp 412 6009 49898
intro 54650
dne 54651
mp 272 6009 54652
mp 410 6009 6009
intro 54654
intro 54655
mp 412 6009 54656
intro 54657
dne 54658
spec 551 1 6009
= 1 49911
subst 54661 406 142 6009 49919
subst 10155 406 274 49920 54662
mp 275 54660 54663
intro 54664
mp 553 6009 54665
intro 54666
gen 54667
mp 409 54659 54668
intro 54669
dne 54670
mp 278 54653 54671
intro 54672
intro 54673
gen 54674
gen 54675
gen 54676
gen 54677
mp 418 54649 54678
intro 54679
= 392 183
imp 54681 89
all 54682
imp 54683 89
imp 54684 89
imp 390 54685
imp 54686 89
imp 54687 89
all 54688
imp 54689 89
imp 402 54690
all 54691
= 47905 0
imp 54693 89
all 54694
imp 54695 89
imp 54696 89
imp 40583 54697
imp 54698 89
imp 54699 89
all 54700
imp 54701 89
ind 402
+ 58 0
= 54704 0
imp 54705 89
all 54706
imp 54707 89
imp 54708 89
imp 323 54709
imp 54710 89
spec 54700 0 6009
mp 323 6009 53244
* 208 0
+ 54714 0
= 54715 0
spec 54706 0 6009
* 6 0
+ 54718 0
= 54719 1
mul0 208
law 54721
add0 54714
law 54723
subst 54720 54714 0 54722 54724
mp 54716 54717 54725
intro 54726
mp 54708 54713 54727
intro 54728
mp 54711 54712 54729
intro 54730
mp 54702 54703 54731
+ 658 5
= 54733 386
imp 54734 89
all 54735
imp 54736 89
imp 54737 89
imp 10534 54738
imp 54739 89
imp 54740 89
all 54741
imp 54742 89
mp 396 6009 6009
intro 54744
intro 54745
mp 398 6009 54746
intro 54747
dne 54748
+ 29861 5
= 54750 648
imp 54751 89
all 54752
imp 54753 89
imp 54754 89
imp 4373 54755
imp 54756 89
imp 54757 89
all 54758
imp 54759 89
= 6 386
imp 54761 89
= 27867 648
imp 54763 89
all 54764
imp 54765 89
+ 658 183
= 54767 386
imp 54768 89
all 54769
imp 54770 89
imp 54771 89
imp 54766 54772
imp 54773 89
spec 54758 6 6009
imp 8306 89
imp 54776 27930
imp 12590 54777
spec 225 6 6009
spec 54778 386 54779
mp 49204 54780 6009
mp 54762 54781 6009
mp 54766 6009 54782
+ 391 6
= 54784 183
spec 54769 1 6009
+ 655 183
= 54787 1
s 392
s 49941
= 54790 208
refl 54789
law 54792
subst 54791 392 17 6009 54793
addS 391 5
law 54795
subst 54788 54789 183 54794 54796
mp 54785 54786 54797
intro 54798
mp 54771 54783 54799
intro 54800
mp 54774 54775 54801
intro 54802
mp 54760 6009 54803
intro 54804
+ 658 0
= 54806 386
imp 54807 89
all 54808
imp 54809 89
imp 54810 89
imp 12200 54811
imp 54812 89
spec 54758 0 6009
mp 12200 6009 12318
* 386 208
+ 54816 0
= 54817 183
spec 54808 208 6009
+ 50325 0
= 54820 1
+ 391 386
= 50172 1
+ 64 1
+ 64 183
= 54824 54825
= 1 183
refl 6
law 54828
subst 54827 6 386 6009 54829
subst 10356 386 6 54830 10380
+ 58 6
refl 54832
law 54833
subst 54826 6 386 54831 54834
subst 54823 54784 183 54797 54835
mulS 386 1
law 54837
add0 54816
law 54839
subst 54821 54816 54822 54838 54840
subst 54821 54822 183 54836 54841
mp 54818 54819 54842
intro 54843
mp 54810 54815 54844
intro 54845
mp 54813 54814 54846
intro 54847
mp 54760 6009 54848
intro 54849
mp 54762 54805 54850
intro 54851
dne 54852
mp 54760 6009 54853
intro 54854
gen 54855
mp 395 54749 54856
intro 54857
dne 54858
intro 54859
mp 398 6009 50064
intro 54861
dne 54862
mp 390 54860 54863
mp 54743 6009 54864
intro 54865
gen 54866
mp 401 6009 54867
intro 54868
dne 54869
intro 54870
gen 54871
mp 54692 54732 54872
gen 54873
mp 404 54680 54874
intro 54875
imp 27935 371
imp 332 54877
all 54878
imp 54879 375
imp 54880 89
imp 54881 89
imp 332 54882
imp 54883 89
imp 54884 89
all 54885
imp 54886 89
imp 383 54887
all 54888
imp 1698 371
imp 332 54890
all 54891
imp 54892 215
imp 54893 89
imp 54894 89
imp 332 54895
imp 54896 89
imp 54897 89
all 54898
imp 54899 89
ind 383
= 59 183
imp 54902 89
all 54903
imp 54904 89
imp 1698 54905
imp 332 54906
all 54907
imp 117 89
imp 54908 54909
imp 54910 89
imp 54911 89
imp 323 54912
imp 54913 89
spec 54898 208 6009
= 319 0
imp 54916 89
all 54917
imp 54918 89
spec 196 0 6009
spec 7703 1 7704
spec 7702 0 54921
mp 332 54922 6009
mp 1698 54923 6009
mp 54919 54920 54924
intro 54925
dne 54926
intro 54927
intro 54928
gen 54929
mp 54908 6009 54930
mp 117 54931 49750
intro 54932
mp 54911 54713 54933
intro 54934
mp 54914 54915 54935
intro 54936
mp 54900 54901 54937
imp 37166 371
imp 332 54939
all 54940
imp 54941 41289
imp 54942 89
imp 54943 89
imp 332 54944
imp 54945 89
imp 54946 89
all 54947
imp 54948 89
* 5 183
= 319 54950
imp 54951 89
all 54952
imp 54953 89
* 17 386
= 59 54955
imp 54956 89
all 54957
imp 54958 89
imp 27935 54959
imp 332 54960
all 54961
= 128 54950
imp 54963 89
all 54964
imp 54965 89
imp 54966 89
imp 54962 54967
imp 54968 89
imp 54969 89
imp 54954 54970
imp 54971 89
spec 54947 42262 6009
spec 338 6 44189
mp 332 54974 6009
spec 323 5 6009
mp 39911 54975 54976
mp 54954 6009 54977
imp 54827 89
spec 38135 183 38137
imp 451 503
imp 332 54981
spec 54982 1 6009
mp 332 54983 6009
spec 354 17 26925
spec 224 183 26923
mp 27935 54986 6009
mp 54979 54987 6009
mp 390 54985 54988
mp 367 54984 54989
mp 371 54980 54990
mp 54959 6009 54991
intro 54992
= 64 54950
spec 54957 5 6009
= 6536 54955
subst 1782 1 183 6009 6340
* 1 386
= 391 54998
spec 66 183 6009
spec 54999 5 55000
subst 54996 183 1 54997 55001
mp 54994 54995 55002
intro 55003
mp 54959 6009 55004
intro 55005
mp 54979 54993 55006
intro 55007
dne 55008
intro 55009
intro 55010
gen 55011
mp 54962 6009 55012
= 8 54950
imp 55014 89
all 55015
imp 55016 89
spec 43983 1 43984
spec 12700 42262 55018
mp 136 55019 6009
spec 362 1 6009
spec 361 6 55021
mp 39911 55022 54976
mp 55017 55020 55023
mp 54966 55013 55024
intro 55025
mp 54969 54978 55026
intro 55027
mp 54972 54973 55028
intro 55029
intro 55030
mp 136 6009 6009
intro 55032
intro 55033
mp 376 6009 55034
intro 55035
dne 55036
mp 136 55031 55037
intro 55038
mp 374 6009 6009
intro 55040
intro 55041
mp 376 6009 55042
intro 55043
dne 55044
mp 374 55039 55045
intro 55046
mp 377 6009 6009
intro 55048
intro 55049
mp 379 6009 55050
intro 55051
dne 55052
mp 377 55047 55053
intro 55054
mp 379 6009 44510
intro 55056
dne 55057
mp 332 55055 55058
intro 55059
mp 380 55060 6009
mp 54949 6009 55061
intro 55062
gen 55063
mp 382 6009 55064
intro 55065
dne 55066
intro 55067
gen 55068
mp 54889 54938 55069
gen 55070
mp 385 54876 55071
intro 55072
+ 6347 1
= 55074 69
imp 55075 89
all 55076
imp 55077 89
= 25 6347
imp 55079 89
all 55080
imp 55081 89
= 128 6349
imp 55083 89
all 55084
imp 55085 89
+ 6349 1
= 55087 5
imp 55088 89
all 55089
imp 55090 89
imp 55091 136
imp 55086 55092
spec 12701 14547 12702
spec 55093 59 55094
= 5 14547
spec 50407 14547 50408
= 1 6347
refl 14547
law 55099
subst 55098 14547 5 41185 55100
mp 55096 55097 55101
mp 55082 55095 55102
= 55087 163
imp 55104 89
all 55105
imp 55106 89
imp 332 55107
imp 11377 55108
= 162 1101
imp 55110 89
all 55111
imp 55112 89
imp 123 55113
imp 11432 55114
all 55115
spec 41283 5 41284
spec 55116 51 55117
spec 55109 1 55118
mp 5692 55119 12715
mp 332 55120 6009
mp 55078 55103 55121
intro 55122
gen 55123
gen 55124
mp 363 55073 55125
intro 55126
+ 5952 1
= 55128 1613
imp 55129 89
all 55130
imp 55131 89
= 14506 18
imp 55133 89
all 55134
imp 55135 89
imp 55136 5571
all 55137
spec 181 5 6009
spec 55138 1 55139
spec 179 51 55140
= 184 1613
imp 55142 89
all 55143
imp 55144 89
= 55128 183
imp 55146 89
all 55147
imp 55148 89
+ 8867 1
= 55150 386
imp 55151 89
all 55152
imp 55153 89
= 55150 5
imp 55155 89
all 55156
imp 55157 89
imp 12590 55158
imp 55154 55159
+ 6602 1
= 55161 17
imp 55162 89
all 55163
imp 55164 89
= 55161 5
imp 55166 89
all 55167
imp 55168 89
imp 123 55169
imp 55165 55170
all 55171
spec 140 1613 6009
spec 55172 6 55173
spec 55160 8841 55174
= 1613 6
imp 8327 55158
spec 125 1613 6009
spec 55177 6 55178
subst 54827 6 5843 8344 54829
subst 8327 5843 6 55180 8325
mp 55176 55179 55181
mp 55149 55175 55182
= 7 1613
imp 55184 89
all 55185
imp 55186 89
spec 41120 8841 41121
mp 188 55188 6009
= 208 8841
spec 12598 8841 12599
subst 8847 8841 319 8846 8860
subst 8844 319 8841 55192 8862
mp 55190 55191 55193
mp 55187 55189 55194
mp 55145 55183 55195
mp 55132 55141 55196
intro 55197
gen 55198
gen 55199
mp 356 55127 55200
intro 55201
= 1103 436
imp 55203 89
all 55204
imp 55205 89
* 127 64
= 55207 69
spec 55204 64 6009
* 142 13309
= 55210 1
subst 13302 341 17 6009 13304
spec 38668 5 38669
subst 13283 13279 55207 55213 13304
subst 55211 13279 69 55212 55214
mp 55208 55209 55215
intro 55216
mp 55206 6009 55217
intro 55218
gen 55219
mp 344 6009 55220
intro 55221
dne 55222
intro 55223
gen 55224
gen 55225
gen 55226
mp 353 55202 55227
intro 55228
+ 1832 1
= 55230 69
imp 55231 89
all 55232
imp 55233 89
= 55230 5
imp 55235 89
all 55236
imp 55237 89
imp 55238 332
imp 1836 55239
spec 7703 1832 7704
spec 55240 59 55241
= 51 1832
imp 7755 332
spec 125 51 6009
spec 55244 1832 55245
mp 55243 55246 42379
mp 1836 55242 55247
= 55230 163
imp 55249 89
all 55250
imp 55251 89
imp 332 55252
imp 580 55253
= 50585 1101
imp 55255 89
all 55256
imp 55257 89
imp 123 55258
imp 447 55259
all 55260
spec 50600 5 50601
spec 55261 51 55262
spec 55254 1 55263
mp 328 55264 6009
mp 332 55265 6009
mp 55234 55248 55266
intro 55267
intro 55268
gen 55269
gen 55270
mp 340 55229 55271
intro 55272
gen 39917
mp 324 55273 55274
intro 55275
s 7664
+ 55277 1
= 55278 288
imp 55279 89
all 55280
imp 55281 89
+ 293 7664
= 51 55283
imp 55284 89
all 55285
imp 55286 89
imp 55287 89
imp 55282 55288
imp 55289 89
imp 35143 55290
imp 266 55291
all 55292
all 55293
imp 55294 35155
imp 55295 89
imp 55296 89
imp 35136 55297
imp 55298 89
imp 55299 89
all 55300
imp 55301 89
spec 315 51 6009
+ 41793 1
= 55304 35195
imp 55305 89
all 55306
imp 55307 89
+ 35200 1573
= 51 55309
imp 55310 89
all 55311
imp 55312 89
imp 55313 89
imp 55308 55314
imp 55315 89
imp 35193 55316
imp 266 55317
all 55318
all 55319
imp 55320 35213
imp 55321 89
imp 55322 89
imp 35178 55323
imp 55324 89
spec 55300 51 6009
mp 55320 6009 35282
mp 35178 55327 35267
intro 55328
mp 55322 35268 55329
intro 55330
mp 55325 55326 55331
intro 55332
mp 55302 55303 55333
intro 55334
gen 55335
mp 318 55276 55336
intro 55337
= 236 235
= 235 37436
imp 55340 27975
imp 3723 55341
= 37436 236
imp 55343 2169
imp 5571 55344
all 55345
spec 241 5 6009
spec 55346 17 55347
spec 55342 1 55348
mp 462 55349 41293
* 127 6
= 1 55351
refl 235
law 55353
subst 55352 235 236 6009 55354
mp 55339 55350 55355
subst 1606 5 17 55356 8580
mp 37 6009 55357
intro 55358
= 37436 235
imp 55360 11154
imp 147 55361
* 142 208
= 55363 236
imp 55364 39434
imp 5565 55365
all 55366
spec 241 17 6009
spec 55367 5 55368
spec 55362 1 55369
mp 132 55370 6009
mp 237 55371 6009
mp 37 6009 55372
intro 55373
mp 41288 55359 55374
intro 55375
dne 55376
intro 55377
gen 55378
gen 55379
gen 55380
mp 245 55338 55381
intro 55382
= 42262 0
= 142 143
= 1 10364
refl 8884
law 55387
subst 55386 8884 127 10368 55388
subst 55385 0 1 27413 55389
subst 11155 128 17 6009 55390
intro 55391
= 54824 0
= 31971 0
imp 55394 206
spec 233 64 6009
spec 55395 1 55396
+ 13309 5
= 55398 1
= 1 54950
mulS 1 5
law 55401
refl 42262
law 55403
subst 55400 42262 54824 55402 55404
subst 55399 42262 0 6009 55405
mp 55393 55397 55406
mp 206 55392 55407
intro 55408
+ 55351 42262
+ 55351 0
= 55410 55411
+ 1 54950
= 55413 8848
= 54950 0
imp 55414 55415
+ 1 54955
= 55417 13
= 54955 5
imp 55418 55419
all 55420
spec 46 42262 6009
spec 55421 0 55422
spec 55416 55351 55423
* 142 183
+ 55425 54950
= 55426 1
* 128 6
* 12643 183
= 55429 1
* 127 183
= 55431 1
+ 55425 0
= 1 55433
add0 55351
law 55435
refl 55411
law 55437
subst 55434 55411 55351 55436 55438
= 1 55425
refl 55351
law 55441
subst 55440 55351 45012 6009 55442
subst 55432 55351 55411 55439 55443
* 1 183
= 55429 55445
refl 55428
law 55447
subst 55446 128 17 6009 55448
subst 55430 45012 55411 55444 55449
+ 1573 127
+ 64 55451
+ 1 55452
= 1 55429
* 8879 5843
* 35936 7354
= 55456 1
+ 1 64
+ 55458 55451
+ 53486 1
+ 5 31971
= 55460 55461
spec 22 64 50970
spec 55462 55451 55463
* 1 5843
* 127 5843
+ 55465 55466
* 5 7354
* 142 7354
+ 55468 55469
= 55470 1
+ 55458 55466
+ 53486 55469
= 55473 55460
= 55469 1
+ 127 1573
spec 10359 1573 10360
+ 6349 163
+ 7149 161
= 55479 1
+ 127 163
+ 142 161
= 55482 143
refl 55481
law 55484
subst 55483 163 1573 13291 55485
= 55479 41935
refl 55478
law 55488
subst 55487 6349 127 16122 55489
subst 55480 55481 55476 55486 55490
spec 16128 5 16134
subst 55475 55478 55476 55491 55492
subst 55475 55476 55451 55477 55493
refl 55472
law 55495
subst 55474 55466 55451 55494 55496
+ 1 55469
= 55470 55498
= 55468 1
+ 52 64
+ 14547 13309
+ 1 13309
= 55502 55503
refl 55501
law 55505
subst 55504 52 1 14565 55506
spec 14572 5 14573
subst 55500 55501 55458 55507 55508
refl 55467
law 55510
subst 55499 55465 55458 55509 55511
subst 55471 55472 55459 55497 55512
* 35936 1
+ 59 1103
= 55514 55515
spec 79 127 51082
spec 55516 5843 55517
subst 55457 55467 55459 55513 55518
subst 55457 55459 55453 55464 55519
* 8879 6
* 35936 183
= 55522 55514
refl 55521
law 55524
subst 55523 6 5843 8344 55525
subst 55446 128 8879 35948 55448
subst 55430 55521 55455 55526 55527
subst 55430 55455 55453 55520 55528
subst 55454 55428 55453 55529 55448
+ 55451 55458
+ 1397 142
+ 55532 53486
= 55533 1
+ 64 127
+ 1 55535
+ 1573 55536
+ 13309 142
+ 5 55538
+ 1397 55539
= 55540 1
+ 1573 55535
+ 1 55542
+ 1397 55538
+ 5 55544
= 55545 8
+ 1397 31971
+ 13309 41782
= 55547 55548
spec 53653 64 53654
spec 55549 127 55550
refl 55543
law 55552
subst 55546 55542 55452 55551 55553
spec 53653 1 53654
spec 52742 55535 55555
subst 55541 55543 55453 55554 55556
+ 127 55458
+ 1573 55558
+ 142 53486
+ 1397 55560
= 55561 41782
= 55560 1
+ 127 64
+ 1 55564
+ 142 13309
+ 5 55566
= 55567 8
spec 10359 64 10360
refl 55565
law 55570
subst 55568 55564 55535 55569 55571
spec 14489 64 51382
subst 55563 55565 55536 55572 55573
refl 55559
law 55575
subst 55562 55558 55536 55574 55576
+ 55532 1
+ 1397 143
= 55578 55579
+ 884 5
+ 55581 1
= 55582 53650
all 55583
spec 23 1573 6009
spec 55584 127 55585
spec 55580 55458 55586
subst 55534 55559 55537 55577 55587
subst 55534 55537 55453 55557 55588
+ 55451 42262
+ 55532 54950
= 55591 55578
= 54950 1
= 54950 59
subst 55594 6 5843 8344 55404
subst 55593 55465 55458 55509 55595
refl 55590
law 55597
subst 55592 42262 55458 55596 55598
= 55426 55413
= 55425 1
= 55425 1103
subst 55602 6 5843 8344 55442
subst 55601 55466 55451 55494 55603
refl 55410
law 55605
subst 55600 55351 55451 55604 55606
subst 55427 55590 55531 55599 55607
subst 55427 55531 55453 55589 55608
subst 55427 55453 55428 55530 55609
subst 55427 55428 55411 55450 55610
mp 55412 55424 55611
mp 55384 55409 55612
mp 11154 6009 55613
intro 55614
gen 55615
mp 131 6009 55616
intro 55617
dne 55618
intro 55619
intro 55620
gen 55621
gen 55622
gen 55623
mp 242 55383 55624
intro 55625
+ 5 208
= 55627 0
= 208 0
imp 55628 55629
imp 232 55630
all 55631
= 8848 0
imp 55633 2920
ind 232
mp 55634 55635 35294
= 9 0
nz 8
law 55638
= 2875 1
+ 17 6
= 1 55641
addS 5 1
law 55643
refl 55627
law 55645
subst 55642 55627 9 55644 55646
subst 55640 55627 0 6009 55647
mp 55637 55639 55648
intro 55649
dne 55650
intro 55651
intro 55652
gen 55653
mp 55632 55636 55654
gen 55655
mp 234 55626 55656
intro 55657
spec 34846 1 34847
mp 123 55659 6009
mp 202 55660 6009
mp 201 35297 55661
mp 219 55662 6009
mp 5687 35269 55663
intro 55664
dne 55665
intro 55666
intro 55667
gen 55668
gen 55669
mp 230 55658 55670
intro 55671
spec 1908 1 6009
= 28068 1
= 1 148
refl 150
law 55676
subst 55675 150 17 6009 55677
subst 1626 17 150 55678 7143
= 28068 143
+ 51 8879
+ 127 208
+ 142 6
= 1 55683
= 55683 1
+ 142 5843
= 55686 1
+ 51 12643
= 55688 319
refl 14485
law 55690
subst 55689 128 8879 35948 55691
spec 14386 1 14392
subst 55687 14485 55681 55692 55693
= 55683 143
refl 55682
law 55696
subst 55695 208 319 8862 55697
subst 55685 14484 55681 55694 55698
subst 55684 55682 55681 55699 55697
+ 14482 5
= 55701 1
+ 14482 1
= 55703 14385
spec 30393 127 30394
spec 55704 1 55705
subst 55702 14485 55681 55692 55706
= 28068 13
refl 752
law 55709
subst 55708 386 10355 10378 55710
subst 55674 12622 55681 55707 55711
subst 55674 55681 55682 55700 55712
subst 55680 208 5 47904 55713
subst 55674 150 17 55679 55714
mp 3685 55673 55715
intro 55716
mp 1910 6009 55717
intro 55718
gen 55719
mp 211 27426 55720
intro 55721
dne 55722
mp 3688 6009 55723
intro 55724
= 127 128
subst 55726 0 1 27413 46475
subst 2397 25 5 6009 55727
mp 37 6009 55728
intro 55729
dne 55730
mp 3688 6009 55731
intro 55732
mp 207 55725 55733
intro 55734
dne 55735
mp 3688 6009 55736
intro 55737
gen 55738
mp 122 6009 55739
intro 55740
dne 55741
intro 55742
intro 55743
gen 55744
gen 55745
mp 226 55672 55746
intro 55747
imp 1840 27876
all 55749
imp 221 55750
all 55751
imp 112 89
imp 55753 1698
all 55754
ind 221
mp 112 6009 27379
intro 55757
dne 55758
intro 55759
gen 55760
mp 55755 55756 55761
spec 189 17 37566
spec 41290 1 6009
imp 722 39618
spec 190 17 6009
spec 55765 1 55766
mp 136 55767 6009
subst 26854 208 5 47904 55768
mp 3688 6009 55769
intro 55770
mp 375 55764 55771
mp 367 55763 55772
subst 37166 208 5 47904 55773
mp 27283 6009 55774
intro 55775
gen 55776
mp 211 27426 55777
intro 55778
dne 55779
mp 27876 6009 55780
intro 55781
spec 112 6 6009
subst 27935 0 1 27413 55783
mp 27876 6009 55784
intro 55785
mp 207 55782 55786
intro 55787
dne 55788
intro 55789
gen 55790
intro 55791
gen 55792
mp 55752 55762 55793
mp 222 55748 55794
intro 55795
imp 55629 89
= 6 208
imp 55798 89
all 55799
imp 55800 89
imp 55797 55801
imp 213 55802
all 55803
imp 2920 89
= 0 208
imp 55806 89
all 55807
imp 55808 89
imp 55805 55809
ind 213
mp 2920 6009 12670
intro 55812
dne 55813
intro 55814
mp 55810 55811 55815
= 208 208
spec 55799 1 6009
mp 55817 55818 8864
intro 55819
intro 55820
intro 55821
gen 55822
mp 55804 55816 55823
mp 214 55796 55824
intro 55825
spec 125 1 6009
spec 124 5 55827
subst 1606 5 1 6009 8580
mp 1782 55828 55829
mp 219 35298 55830
mp 5687 35269 55831
intro 55832
intro 55833
gen 55834
gen 55835
mp 205 55826 55836
intro 55837
nz 1
law 55839
= 55627 8328
+ 1 6
= 55842 8848
= 6 0
imp 55843 55844
+ 1 183
= 55846 13
= 183 5
imp 55847 55848
all 55849
spec 46 208 6009
spec 55850 0 55851
spec 55845 5 55852
= 55641 1
subst 53255 5 8328 36326 6009
+ 17 5843
= 55856 1
spec 14325 1 14331
subst 55857 30391 53252 53262 55858
= 55641 25
subst 55860 208 319 8862 55646
subst 55854 52280 53252 55859 55861
subst 55854 53252 7 53272 55862
subst 55854 7 8328 55855 55863
mp 55841 55853 55864
mp 55629 55840 55865
mp 89 6009 55866
intro 55867
gen 55868
mp 194 6009 55869
intro 55870
dne 55871
intro 55872
gen 55873
mp 197 55838 55874
intro 55875
spec 39639 1 6009
+ 386 5
= 55878 208
subst 1606 5 25 36238 8580
= 55878 1
+ 51 42
s 25
= 1 14312
= 14312 1
+ 42 51
= 14319 1
+ 1 7354
spec 52281 17 52283
+ 1 5952
= 14333 8
refl 55890
law 55892
subst 55891 5952 7354 8882 55893
+ 14315 1
= 55895 14327
spec 22 17 50970
spec 55896 51 55897
subst 55887 55890 55888 55894 55898
subst 55887 55888 55882 55889 55899
s 42
= 1 14319
+ 42 0
s 55903
= 14352 208
add0 42
law 55906
refl 55904
law 55908
subst 55905 55903 42 55907 55909
addS 42 0
law 55911
subst 55887 55904 55901 55910 55912
refl 55886
law 55914
subst 55902 55886 55901 55913 55915
= 14312 208
refl 55883
law 55918
subst 55917 25 42 47581 55919
subst 55885 55901 55886 55916 55920
subst 55885 55886 55882 55900 55921
subst 55884 55883 55882 55922 55919
+ 10355 5
= 55924 1
= 14378 319
refl 14324
law 55927
subst 55926 25 42 47581 55928
= 12622 14485
spec 30393 17 30394
spec 55930 1 55931
subst 55925 14324 55882 55929 55932
= 55878 13
refl 184
law 55935
subst 55934 183 7354 8898 55936
subst 55881 12580 55882 55933 55937
subst 55881 55882 55883 55923 55938
subst 55879 25 5 55880 55939
mp 185 55877 55940
intro 55941
mp 39641 6009 55942
intro 55943
gen 55944
mp 122 6009 55945
intro 55946
dne 55947
intro 55948
gen 55949
gen 55950
mp 191 55876 55951
intro 55952
spec 145 1 6009
+ 128 5
= 55955 18
= 14506 128
imp 55957 12780
= 48745 8
imp 55959 12822
all 55960
spec 40 128 6009
spec 55961 17 55962
spec 55958 5 55963
+ 12643 17
= 55965 1
+ 1 14315
+ 148 5
= 1 55968
= 55968 1
+ 2514 5
= 55971 1
+ 5 8879
spec 32 127 51246
+ 17 12643
= 55975 25
refl 14327
law 55977
subst 55976 128 8879 35948 55978
spec 14341 1 14345
subst 55972 14327 55973 55979 55980
subst 55972 55973 55967 55974 55981
= 55968 13
refl 174
law 55984
subst 55983 150 14315 14368 55985
subst 55970 55895 55967 55982 55986
subst 55969 174 55967 55987 55985
+ 8879 5
+ 35936 17
= 55990 1
+ 1 150
+ 5 148
= 55993 8
refl 55992
law 55995
subst 55994 150 14315 14368 55996
+ 35936 1
= 55998 14488
spec 22 127 50970
spec 55999 5 56000
subst 55991 55992 55967 55997 56001
= 55965 42
refl 55955
law 56004
subst 56003 128 8879 35948 56005
subst 55966 55989 55967 56002 56006
subst 55966 55967 174 55988 56007
subst 55966 174 18 6009 56008
mp 55956 55964 56009
mp 129 55954 56010
intro 56011
mp 147 6009 56012
intro 56013
gen 56014
mp 177 6009 56015
intro 56016
dne 56017
intro 56018
gen 56019
gen 56020
gen 56021
mp 182 55953 56022
intro 56023
= 41865 161
imp 56025 89
all 56026
imp 56027 89
= 41877 1294
imp 56029 89
all 56030
imp 56031 89
+ 1573 1103
+ 1294 56033
= 56034 161
spec 56030 56033 6009
+ 1397 64
+ 31722 56037
= 56038 1244
= 1 8954
refl 562
law 56041
subst 56040 562 142 6009 56042
subst 2459 142 562 56043 10344
* 8954 5
+ 1397 56045
+ 31722 56046
* 8954 1
= 56047 56048
= 1 12643
subst 56050 128 17 6009 16231
subst 1626 17 128 56051 7143
= 56047 1
+ 1573 884
+ 14434 56054
+ 64 56055
* 562 128
* 8954 12643
= 1 56058
= 56058 1
* 36124 8879
+ 17 599
* 56062 35936
= 56063 1
+ 64 1573
+ 14434 884
+ 56065 56066
+ 13309 1397
+ 1139 8276
+ 56068 56069
= 56070 1
+ 1573 56066
+ 64 56072
+ 1397 56069
+ 13309 56074
= 56075 31971
+ 1397 36441
+ 1139 41782
= 56077 56078
spec 53653 14434 53654
spec 56079 884 56080
refl 56073
law 56082
subst 56076 56072 56055 56081 56083
+ 56068 1
= 56085 55548
spec 32864 1573 32865
spec 56086 56066 56087
subst 56071 56073 56056 56084 56088
* 5 8879
* 282 8879
+ 56090 56091
* 17 35936
* 599 35936
+ 56093 56094
= 56095 1
+ 56065 56091
+ 56068 56094
= 56098 56085
= 56094 1
+ 926 1294
+ 971 31722
= 56102 1
+ 14434 1294
+ 1139 31722
= 56105 36441
refl 56104
law 56107
subst 56106 1294 884 31725 56108
+ 1 31722
= 56102 56110
refl 56101
law 56112
subst 56111 926 14434 31769 56113
subst 56103 56104 56066 56109 56114
spec 31843 1 31844
spec 7172 127 56116
subst 56100 56101 56066 56115 56117
refl 56097
law 56119
subst 56099 56091 56066 56118 56120
+ 1 56094
= 56095 56122
= 56093 1
+ 59 1573
+ 69 1397
= 56126 41783
refl 56125
law 56128
subst 56127 59 64 13318 56129
spec 72 127 32390
subst 56124 56125 56065 56130 56131
refl 56092
law 56133
subst 56123 56090 56065 56132 56134
subst 56096 56097 56067 56121 56135
* 56062 1
+ 70 973
= 56137 56138
spec 23606 282 23607
spec 56139 8879 56140
subst 56064 56092 56067 56136 56141
subst 56064 56067 56056 56089 56142
* 36124 128
* 56062 12643
= 56145 56137
refl 56144
law 56147
subst 56146 128 8879 35948 56148
* 1 12643
= 56058 56150
spec 30472 5 30473
refl 56057
law 56153
subst 56151 562 36124 56152 56154
subst 56060 56144 56061 56149 56155
subst 56060 56061 56056 56143 56156
subst 56059 56057 56056 56157 56154
+ 14434 1573
+ 64 56159
+ 884 56160
+ 1139 1397
+ 13309 56162
+ 8276 56163
= 56164 1
+ 884 56159
+ 64 56166
+ 8276 56162
+ 13309 56168
= 56169 31971
= 56168 1
+ 884 1573
+ 14434 56172
+ 8276 1397
+ 1139 56174
= 56175 36441
+ 1 8276
= 36092 56177
spec 15 884 6009
spec 56178 1573 56179
refl 56173
law 56181
subst 56176 56172 56054 56180 56182
+ 8276 36441
+ 1139 36092
= 56184 56185
+ 31261 8
+ 31261 1
+ 5 56188
= 56187 56189
all 56190
spec 34 884 6009
spec 56191 14434 56192
spec 56186 1573 56193
subst 56171 56173 56055 56183 56194
refl 56167
law 56196
subst 56170 56166 56055 56195 56197
+ 8276 31971
+ 13309 36092
= 56199 56200
spec 56191 64 56192
spec 56201 56159 56202
subst 56165 56167 56056 56198 56203
* 562 1
+ 1573 56205
+ 884 56206
+ 8276 56046
= 56208 36092
= 56046 1
+ 64 14434
+ 1573 56211
+ 13309 1139
+ 1397 56213
= 56214 1
+ 1573 14434
+ 64 56216
+ 1397 1139
+ 13309 56218
= 56219 31971
spec 41784 14434 41785
refl 56217
law 56222
subst 56220 56216 56159 56221 56223
spec 55549 14434 55550
subst 56215 56217 56160 56224 56225
= 56046 41782
= 56045 1
* 36124 1
* 56062 5
= 56230 1
+ 59 926
+ 69 971
= 56233 1
+ 64 926
+ 13309 971
= 56236 31971
refl 56235
law 56238
subst 56237 926 14434 31769 56239
= 56233 32404
refl 56232
law 56242
subst 56241 59 64 13318 56243
subst 56234 56235 56211 56240 56244
spec 56139 1 56140
subst 56231 56232 56211 56245 56246
= 56045 64
refl 56205
law 56249
subst 56248 562 36124 56152 56250
subst 56228 56229 56211 56247 56251
refl 56206
law 56253
subst 56227 56205 56211 56252 56254
subst 56210 56212 56160 56226 56255
refl 56207
law 56257
subst 56209 56206 56160 56256 56258
+ 1 56046
= 56047 56260
+ 1294 56206
refl 56262
law 56263
subst 56261 1294 884 31725 56264
subst 56053 56207 56161 56259 56265
subst 56053 56161 56056 56204 56266
subst 56053 56056 56057 56158 56267
subst 56049 128 17 56052 56268
subst 56039 562 142 56044 56269
mp 56035 56036 56270
intro 56271
mp 56032 6009 56272
intro 56273
gen 56274
mp 131 6009 56275
intro 56276
dne 56277
mp 56028 6009 56278
intro 56279
gen 56280
mp 146 6009 56281
intro 56282
dne 56283
intro 56284
intro 56285
gen 56286
gen 56287
gen 56288
gen 56289
mp 173 56024 56290
intro 56291
+ 3083 1
= 56293 148
imp 56294 89
all 56295
imp 56296 89
+ 1297 1
= 56298 3083
imp 56299 89
all 56300
imp 56301 89
+ 3083 8
= 56303 148
spec 56300 8 6009
+ 1297 18
= 56306 8879
+ 8954 1
= 56306 56308
= 56306 1
+ 5 14414
+ 1 56311
+ 562 128
+ 8954 12643
= 1 56314
= 56314 1
+ 36124 8879
+ 56062 35936
= 56318 1
+ 1 14414
+ 5 56320
spec 32 14414 51246
+ 282 8879
+ 5 56323
+ 599 35936
+ 17 56325
= 56326 25
= 56325 1
+ 1 3083
+ 5 1297
= 56330 8
spec 30472 127 30473
refl 56329
law 56333
subst 56331 3083 14414 56332 56334
spec 30363 1 30364
spec 46671 127 56336
subst 56328 56329 56320 56335 56337
refl 56324
law 56339
subst 56327 56323 56320 56338 56340
+ 56062 1
+ 17 3152
= 56342 56343
spec 14343 282 14344
spec 56344 8879 56345
subst 56319 56324 56321 56341 56346
subst 56319 56321 56312 56322 56347
+ 36124 128
+ 56062 12643
= 56350 56342
refl 56349
law 56352
subst 56351 128 8879 35948 56353
+ 1 12643
= 56314 56355
refl 56313
law 56357
subst 56356 562 36124 56152 56358
subst 56316 56349 56317 56354 56359
subst 56316 56317 56312 56348 56360
subst 56315 56313 56312 56361 56358
+ 14414 13
+ 36407 21226
= 56364 1
+ 1 36124
+ 127 56366
+ 5 56062
+ 142 56368
= 56369 1
+ 127 36124
+ 1 56371
+ 142 56062
+ 5 56373
= 56374 8
+ 142 25
= 56376 14340
spec 14390 5 14391
spec 56377 282 56378
refl 56372
law 56380
subst 56375 56371 56311 56379 56381
spec 14489 36124 51382
subst 56370 56372 56312 56382 56383
+ 282 13
+ 127 56385
+ 599 21226
+ 142 56387
= 56388 143
= 56387 1
+ 1 562
+ 5 8954
= 56392 8
refl 56391
law 56394
subst 56393 562 36124 56152 56395
spec 46671 5 56336
subst 56390 56391 56366 56396 56397
refl 56386
law 56399
subst 56389 56385 56366 56398 56400
+ 36407 1
+ 142 3152
= 56402 56403
= 43106 14387
all 56405
spec 23 127 6009
spec 56406 282 56407
spec 56404 13 56408
subst 56365 56386 56367 56401 56409
subst 56365 56367 56312 56384 56410
+ 14414 8
+ 36407 18
= 56413 56402
refl 56412
law 56415
subst 56414 8 13 21261 56416
+ 1 18
= 56306 56418
refl 56303
law 56420
subst 56419 3083 14414 56332 56421
subst 56310 56412 56363 56417 56422
subst 56310 56363 56312 56411 56423
subst 56310 56312 56313 56362 56424
subst 56309 128 17 56052 56425
subst 56307 562 142 56044 56426
mp 56304 56305 56427
intro 56428
mp 56302 6009 56429
intro 56430
gen 56431
mp 131 6009 56432
intro 56433
dne 56434
mp 56297 6009 56435
intro 56436
gen 56437
mp 146 6009 56438
intro 56439
dne 56440
intro 56441
intro 56442
gen 56443
gen 56444
gen 56445
gen 56446
mp 160 56292 56447
intro 56448
= 14487 17
spec 12769 8 6009
+ 282 18
= 56452 1
= 56452 13
= 1 8934
subst 56455 12643 127 6009 48861
subst 5662 127 12643 56456 12485
+ 1 35936
+ 8934 5
= 1 56459
= 56459 1
+ 15067 5
= 56462 1
+ 5 10358
spec 32 142 51246
+ 17 562
= 56466 25
refl 14488
law 56468
subst 56467 143 10358 36136 56469
+ 15067 1
+ 17 2657
= 56471 56472
spec 14343 142 14344
spec 56473 1 56474
subst 56463 14488 56464 56470 56475
subst 56463 56464 56458 56465 56476
= 56459 13
spec 14497 5 14498
refl 14506
law 56480
subst 56478 12643 35936 56479 56481
subst 56461 55998 56458 56477 56482
subst 56460 14506 56458 56483 56481
+ 142 13
+ 282 21226
= 56486 1
+ 5 8934
= 56488 8
refl 56355
law 56490
subst 56489 12643 35936 56479 56491
spec 46672 1 46673
spec 14389 5 56493
subst 56487 56355 56458 56492 56494
= 56452 2657
refl 14487
law 56497
subst 56496 8 13 21261 56498
subst 56453 56485 56458 56495 56499
subst 56453 56458 14506 56484 56500
subst 56454 12643 127 56457 56501
subst 56453 128 17 56052 56502
mp 56450 56451 56503
intro 56504
mp 12771 6009 56505
intro 56506
gen 56507
mp 131 6009 56508
intro 56509
dne 56510
mp 5571 6009 56511
intro 56512
gen 56513
mp 131 6009 56514
intro 56515
dne 56516
intro 56517
intro 56518
gen 56519
gen 56520
gen 56521
mp 141 56449 56522
intro 56523
spec 121 0 6009
= 8330 1
subst 56526 5 1 6009 8334
mp 43442 56525 56527
intro 56528
intro 56529
gen 56530
gen 56531
mp 126 56524 56532
intro 56533
= 8841 208
spec 115 51 6009
mp 56535 56536 8866
intro 56537
gen 56538
mp 118 56534 56539
intro 56540
spec 110 1 6009
mp 3 56542 39363
intro 56543
gen 56544
mp 113 56541 56545
intro 56546
= 8848 1
spec 105 0 6009
mp 56548 56549 8852
intro 56550
gen 56551
mp 108 56547 56552
intro 56553
= 35550 0
spec 100 0 6009
mp 56555 56556 35599
intro 56557
gen 56558
mp 103 56554 56559
intro 56560
spec 95 1 6009
mp 56 56562 8034
intro 56563
gen 56564
mp 98 56561 56565
intro 56566
spec 90 51 6009
mp 53 56568 14565
intro 56569
gen 56570
mp 93 56567 56571
intro 56572
* 69 208
* 17 236
= 56574 56575
imp 84 56576
all 56577
* 5 35550
= 2985 56579
ind 84
* 69 0
= 56582 1
= 39159 70
refl 2601
law 56585
subst 56584 0 35550 44974 56586
= 1 39159
mul0 5
law 56589
subst 56588 2601 0 56590 56586
subst 12478 2601 56579 56587 56591
mul0 59
law 56593
subst 56583 0 56579 56592 56594
mp 56580 56581 56595
* 436 6
= 56597 1
+ 82 69
* 436 5
+ 56600 436
= 56601 1
+ 83 69
+ 53868 436
= 56604 1
* 17 45008
* 127 45009
= 56607 341
mulS 5 1
law 56609
subst 45013 236 45008 56610 45042
refl 56606
law 56612
subst 56608 45008 236 56611 56613
= 1 56607
* 127 1056
+ 53868 341
= 56616 56617
spec 6371 59 6372
spec 56618 5 56619
subst 56615 56606 56603 56620 56613
subst 56605 56606 56575 56614 56621
= 56601 53069
refl 56599
law 56624
subst 56623 82 83 6009 56625
subst 56602 56603 56575 56622 56626
mulS 69 1
law 56628
subst 56598 56599 56575 56627 56629
intro 56630
gen 56631
mp 56578 56596 56632
gen 56633
gen 56634
mp 87 56573 56635
intro 56636
* 1731 5
= 56638 1
* 1 18
* 5 1731
= 56641 1
+ 6536 64
+ 1573 13309
= 56644 1
+ 70 64
+ 163 13309
= 56647 39119
spec 66 1 6009
spec 65 5 56649
refl 56646
law 56651
subst 56648 64 59 56650 56652
= 56644 55503
spec 65 17 56649
refl 56643
law 56656
subst 56654 6536 70 56655 56657
subst 56645 56646 77 56653 56658
spec 14556 5 14558
subst 56642 56643 77 56659 56660
* 1731 1
* 1 1731
= 56662 56663
spec 66 18 6009
spec 56664 1 56665
subst 56639 56640 77 56661 56666
gen 56667
gen 56668
gen 56669
mp 81 56637 56670
intro 56671
* 17 55627
+ 69 235
= 56673 56674
imp 72 56675
all 56676
* 5 8848
+ 59 2601
= 56678 56679
ind 72
* 17 8328
= 56682 1
+ 59 0
+ 69 0
= 56685 1056
refl 56684
law 56687
subst 56686 0 2601 56591 56688
= 1 56685
add0 59
law 56691
subst 56690 56684 59 56692 56688
subst 11156 56684 56679 56689 56693
= 56682 70
refl 56678
law 56696
subst 56695 8848 1 8852 56697
subst 56683 59 56679 56694 56698
mp 56680 56681 56699
* 127 55641
= 56701 1
* 17 9
* 127 2875
= 56704 1
+ 68 17
* 127 18
+ 56707 127
= 56708 1
+ 71 17
+ 436 163
+ 56711 127
= 56712 1
+ 70 17
+ 69 56714
+ 163 127
+ 436 56716
= 56717 2123
mulS 17 1
law 56719
subst 55352 235 56714 56720 55354
refl 56715
law 56722
subst 56718 56714 235 56721 56723
+ 56711 1
+ 436 39119
= 56725 56726
+ 39415 1
+ 2154 8
= 56728 56729
all 56730
spec 23 69 6009
spec 56731 70 56732
spec 56727 17 56733
subst 56713 56715 56674 56724 56734
= 56708 8879
refl 56706
law 56737
subst 56736 68 71 6009 56738
subst 56709 56710 56674 56735 56739
mulS 17 8
law 56741
subst 56705 56706 56674 56740 56742
= 56701 341
refl 56673
law 56745
subst 56744 55627 9 55644 56746
subst 56702 56703 56674 56743 56747
intro 56748
gen 56749
mp 56677 56700 56750
gen 56751
gen 56752
mp 75 56672 56753
intro 56754
= 236 54596
imp 65 56756
all 56757
= 35550 48
ind 65
= 2601 1
subst 43948 48 0 17539 43950
subst 56761 0 48 56762 35599
mp 56759 56760 56763
= 1 34862
spec 62 1 6009
spec 61 5 56766
refl 54596
law 56768
subst 56765 54596 45011 56767 56769
subst 45046 59 64 6009 45048
subst 45010 45011 54596 56770 56771
subst 45014 45008 54596 56772 56610
intro 56773
gen 56774
mp 56758 56764 56775
gen 56776
mp 67 56755 56777
intro 56778
* 6 208
+ 236 208
= 56780 56781
imp 61 56782
all 56783
+ 35550 0
= 54714 56785
ind 61
= 54718 1
+ 2601 0
= 1 56789
add0 35550
law 56791
refl 56785
law 56793
subst 56790 56785 35550 56792 56794
subst 12478 35550 56785 56795 44974
subst 56788 0 56785 56796 54722
mp 56786 56787 56797
* 183 6
= 56799 1
+ 2670 183
= 56801 1
+ 60 6
+ 69 5
+ 56804 183
= 56805 1
+ 60 5
s 56807
+ 56804 17
s 56809
= 56810 1
+ 45008 1
s 56812
+ 45009 5
s 56814
= 56815 1
+ 45008 208
+ 45009 6
= 56818 55842
refl 56817
law 56820
subst 56819 45008 236 56611 56821
= 1 56818
addS 45008 1
law 56824
subst 56823 56817 56813 56825 56821
subst 56816 56817 56781 56822 56826
= 56810 208
+ 56804 1
+ 1056 5
= 56829 56830
+ 532 1
+ 2123 5
= 56832 56833
all 56834
spec 29 59 6009
spec 56835 1 56836
spec 56831 5 56837
refl 56808
law 56839
subst 56828 56807 56812 56838 56840
subst 56811 56813 56781 56827 56841
addS 60 5
law 56843
subst 56806 56808 56781 56842 56844
= 56801 55846
subst 56846 58 60 6009 54834
subst 56802 56803 56781 56845 56847
mulS 6 1
law 56849
subst 56800 54832 56781 56848 56850
intro 56851
gen 56852
mp 56784 56798 56853
gen 56854
mp 63 56779 56855
intro 56856
* 51 208
= 56858 208
imp 56 56859
all 56860
= 35412 0
ind 56
mp 56862 56863 35494
* 51 6
= 56865 1
+ 55 51
+ 248 51
= 56868 1
+ 55 0
s 56870
+ 248 0
s 56872
= 56873 1
subst 41640 55 1 6009 41642
= 56873 208
add0 55
law 56877
refl 56871
law 56879
subst 56876 56870 55 56878 56880
subst 56874 41633 208 56875 56881
addS 55 0
law 56883
subst 56869 56871 208 56882 56884
mulS 51 1
law 56886
subst 56866 56867 208 56885 56887
intro 56888
gen 56889
mp 56861 56864 56890
mp 57 56857 56891
intro 56892
= 14547 1
+ 35550 1
+ 2601 5
= 56896 1
= 56896 13
refl 56895
law 56899
subst 56898 35550 0 35599 56900
subst 56897 2 1 39363 56901
mulS 1 0
law 56903
subst 56894 56895 1 56902 56904
gen 56905
mp 54 56893 56906
intro 56907
* 0 208
= 56909 0
imp 49 56910
all 56911
= 1826 0
ind 49
mp 56913 56914 42365
* 0 6
= 56916 1
+ 48 0
+ 39366 0
= 56919 1
add0 48
law 56921
subst 56920 48 0 6009 56922
mulS 0 1
law 56924
subst 56917 56918 0 56923 56925
intro 56926
gen 56927
mp 56912 56915 56928
mp 50 56908 56929
intro 56930
= 128 25
imp 56932 11154
= 143 8
imp 56934 39434
all 56935
spec 40 17 6009
spec 56936 5 56937
spec 56933 1 56938
= 150 1
= 14315 1
spec 14 5 8845
subst 56941 13 8 56942 6009
subst 56940 42 8 56943 47581
mp 36 56939 56944
intro 56945
gen 56946
gen 56947
gen 56948
mp 47 56931 56949
intro 56950
+ 17 208
= 56952 55627
imp 56953 37
imp 38 56954
all 56955
= 8328 8848
imp 56957 119
ind 38
subst 56526 8848 1 8852 6009
subst 2170 8328 1 56960 36326
intro 56961
mp 56958 56959 56962
= 55883 9
inj 25 8
law 56965
= 14311 1
subst 56967 55627 9 55644 6009
= 1 14311
addS 17 1
law 56970
refl 56952
law 56972
subst 56969 56952 55883 56971 56973
subst 55885 56952 9 56968 56974
mp 56964 56966 56975
mp 36 6009 56976
intro 56977
intro 56978
gen 56979
mp 56956 56963 56980
gen 56981
gen 56982
mp 41 56951 56983
intro 56984
+ 127 18
= 56986 1
+ 1731 5
= 56988 1
+ 21226 1
+ 2516 1
= 56991 51611
spec 14343 17 14344
spec 56992 1 56993
= 56988 13
spec 8880 5 8881
refl 19
law 56997
subst 56995 18 21226 56996 56998
subst 56989 56990 31 56994 56999
= 1 56988
= 12615 51610
spec 14508 5 14509
spec 57002 1 57003
subst 57001 19 20 57004 56998
subst 56987 19 31 57000 57005
gen 57006
gen 57007
gen 57008
mp 35 56985 57009
intro 57010
+ 17 13
+ 150 17
= 1 57013
spec 14508 1 14509
spec 14342 5 57015
refl 26
law 57017
subst 57014 26 57012 57016 57018
= 56986 128
refl 20
law 57021
subst 57020 8 13 21261 57022
subst 56987 57012 26 57019 57023
subst 56989 20 26 57024 57004
gen 57025
gen 57026
gen 57027
mp 30 57011 57028
intro 57029
+ 18 208
+ 17 55627
= 57031 57032
imp 21 57033
all 57034
+ 8 0
+ 5 8848
= 57036 57037
ind 21
+ 18 0
= 57040 1
= 18 25
= 1 8328
refl 8848
law 57044
subst 57043 8848 1 8852 57045
subst 57042 1 8848 57046 16448
add0 8
law 57048
subst 57041 8 57037 57047 57049
mp 57038 57039 57050
+ 1731 6
= 57052 1
s 19
s 56988
= 57055 1
s 20
s 56986
= 57058 1
+ 17 9
+ 127 2875
= 57061 128
refl 57060
law 57063
subst 57062 9 55627 55647 57064
= 1 57061
addS 17 8
law 57067
subst 57066 57060 57057 57068 57064
subst 57059 57060 57032 57065 57069
= 57055 208
refl 57054
law 57072
subst 57071 19 20 6009 57073
subst 57056 57057 57032 57070 57074
addS 18 1
law 57076
subst 57053 57054 57032 57075 57077
intro 57078
gen 57079
mp 57035 57051 57080
gen 57081
gen 57082
mp 24 57030 57083
intro 57084
= 55627 53247
imp 14 57086
all 57087
= 8848 2
ind 14
= 1 24968
subst 57091 2 1 39363 25020
subst 43442 1 2 57092 8852
mp 57089 57090 57093
s 13
= 1 53250
spec 11 1 6009
spec 10 5 57097
subst 57096 53247 57095 57098 53277
= 2875 208
refl 9
law 57101
subst 57100 8 13 6009 57102
subst 55640 57095 53247 57099 57103
subst 55854 9 53247 57104 55644
intro 57105
gen 57106
mp 57088 57094 57107
gen 57108
mp 16 57085 57109
intro 57110
+ 6 208
s 55627
= 57112 57113
imp 10 57114
all 57115
+ 208 0
= 57117 8849
ind 10
+ 6 0
= 57120 1
subst 55798 1 8848 57046 8864
add0 208
law 57123
subst 57121 208 8849 57122 57124
mp 57118 57119 57125
+ 183 6
= 57127 1
s 7
s 53253
= 57130 1
s 9
s 2875
= 57133 208
refl 57132
law 57135
subst 57134 9 55627 55647 57136
= 57130 208
refl 57129
law 57139
subst 57138 7 9 6009 57140
subst 57131 57132 57113 57137 57141
addS 6 1
law 57143
subst 57128 57129 57113 57142 57144
intro 57145
gen 57146
mp 57116 57126 57147
gen 57148
mp 12 57111 57149
intro 57150
+ 0 208
= 57152 208
imp 3 57153
all 57154
= 35486 0
ind 3
mp 57156 57157 28664
+ 0 6
= 57159 1
s 2
s 24968
= 57162 208
refl 57161
law 57164
subst 57163 2 1 6009 57165
addS 0 1
law 57167
subst 57160 57161 208 57166 57168
intro 57169
gen 57170
mp 57155 57158 57171
mp 4 57151 57172"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 8
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 14
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 8
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 8
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 10
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 5
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 8
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 7
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 1
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 1
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 6
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 5
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 3
theorem result26 : part26.passed := by decide +kernel
noncomputable def part27 := take Peanis.Theory.pa part26.rest 2
theorem result27 : part27.passed := by decide +kernel
noncomputable def part28 := take Peanis.Theory.pa part27.rest 7
theorem result28 : part28.passed := by decide +kernel
noncomputable def part29 := take Peanis.Theory.pa part28.rest 8
theorem result29 : part29.passed := by decide +kernel
noncomputable def part30 := take Peanis.Theory.pa part29.rest 5
theorem result30 : part30.passed := by decide +kernel
noncomputable def part31 := take Peanis.Theory.pa part30.rest 1
theorem result31 : part31.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part31.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 8 result13
    (link Peanis.Theory.pa target part13.rest 14 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 8 result16
    (link Peanis.Theory.pa target part16.rest 8 result17
    (link Peanis.Theory.pa target part17.rest 10 result18
    (link Peanis.Theory.pa target part18.rest 5 result19
    (link Peanis.Theory.pa target part19.rest 8 result20
    (link Peanis.Theory.pa target part20.rest 7 result21
    (link Peanis.Theory.pa target part21.rest 1 result22
    (link Peanis.Theory.pa target part22.rest 1 result23
    (link Peanis.Theory.pa target part23.rest 6 result24
    (link Peanis.Theory.pa target part24.rest 5 result25
    (link Peanis.Theory.pa target part25.rest 3 result26
    (link Peanis.Theory.pa target part26.rest 2 result27
    (link Peanis.Theory.pa target part27.rest 7 result28
    (link Peanis.Theory.pa target part28.rest 8 result29
    (link Peanis.Theory.pa target part29.rest 5 result30
    (link Peanis.Theory.pa target part30.rest 1 result31 bodyOk))))))))))))))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n2)))) → False)) → False) → (((n2 = (Nat.succ (Nat.succ 0))) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n2 * n6) = (n4 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((n2 = ((n6 * n5) + (Nat.succ 0))) → False)) → False))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n2)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n2))))) → (((n2 = (Nat.succ (Nat.succ 0))) → False) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → ((∃ n6 : Nat, ((n2 * n6) = (n4 + (Nat.succ 0)))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n5)))))))) → (∃ n6 : Nat, (n2 = ((n6 * n5) + (Nat.succ 0))))))))))))))))) :=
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
