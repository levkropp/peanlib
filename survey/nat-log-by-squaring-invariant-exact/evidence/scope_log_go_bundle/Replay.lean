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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
+ 83 2
= 84 40
imp 85 10
all 86
imp 87 10
+ 6 2
= 89 40
imp 90 10
all 91
imp 92 10
v n9
* 5 94
s 95
= 3 96
imp 97 10
all 98
imp 99 10
v n10
* 2 96
+ 102 0
= 101 103
imp 104 10
all 105
imp 106 10
imp 107 10
imp 100 108
imp 109 10
* 5 33
s 111
= 25 112
imp 113 10
all 114
imp 115 10
* 2 112
+ 117 14
= 40 118
imp 119 10
all 120
imp 121 10
imp 122 10
imp 116 123
imp 124 10
v n5
* 5 126
s 127
= 32 128
imp 129 10
all 130
imp 131 10
* 2 128
+ 133 6
= 26 134
imp 135 10
all 136
imp 137 10
imp 138 10
imp 132 139
imp 140 10
imp 141 10
imp 125 142
imp 143 10
imp 144 10
imp 110 145
imp 146 10
imp 147 10
all 148
imp 149 10
imp 150 10
all 151
imp 152 10
imp 153 10
all 154
imp 155 10
imp 93 156
all 157
s 33
+ 159 2
v n14
= 160 161
imp 162 10
all 163
imp 164 10
s 26
+ 166 2
v n12
* 159 168
s 169
= 167 170
imp 171 10
all 172
imp 173 10
v n13
* 2 170
+ 176 26
= 175 177
imp 178 10
all 179
imp 180 10
imp 181 10
imp 174 182
imp 183 10
s 126
+ 185 2
* 159 101
s 187
= 186 188
imp 189 10
all 190
imp 191 10
v n11
* 2 188
+ 194 126
= 193 195
imp 196 10
all 197
imp 198 10
imp 199 10
imp 192 200
imp 201 10
+ 5 2
* 159 40
s 204
= 203 205
imp 206 10
all 207
imp 208 10
* 2 205
+ 210 4
= 94 211
imp 212 10
all 213
imp 214 10
imp 215 10
imp 209 216
imp 217 10
imp 218 10
imp 202 219
imp 220 10
imp 221 10
imp 184 222
imp 223 10
s 159
* 225 168
s 226
= 3 227
imp 228 10
all 229
imp 230 10
* 2 227
+ 232 0
= 175 233
imp 234 10
all 235
imp 236 10
imp 237 10
imp 231 238
imp 239 10
* 225 101
s 241
= 25 242
imp 243 10
all 244
imp 245 10
* 2 242
+ 247 14
= 193 248
imp 249 10
all 250
imp 251 10
imp 252 10
imp 246 253
imp 254 10
* 225 40
s 256
= 32 257
imp 258 10
all 259
imp 260 10
* 2 257
+ 262 6
= 94 263
imp 264 10
all 265
imp 266 10
imp 267 10
imp 261 268
imp 269 10
imp 270 10
imp 255 271
imp 272 10
imp 273 10
imp 240 274
imp 275 10
* 14 14
= 126 277
v n15
s 279
+ 280 2
= 281 0
imp 282 10
all 283
imp 284 10
= 6 161
= 2 82
imp 287 10
imp 286 288
imp 289 10
imp 285 290
+ 0 2
= 292 279
imp 293 10
all 294
imp 295 10
= 186 0
imp 297 10
all 298
imp 299 10
= 6 4
s 83
* 302 0
= 2 303
imp 304 10
imp 301 305
imp 306 10
imp 300 307
= 292 126
imp 309 10
all 310
imp 311 10
= 14 82
= 6 82
imp 313 314
= 84 0
imp 316 10
all 317
imp 318 10
= 32 4
imp 320 10
all 321
imp 322 10
* 0 14
+ 324 2
= 325 126
imp 326 10
imp 323 327
imp 328 10
imp 329 10
all 330
imp 331 10
imp 319 332
imp 333 10
imp 315 334
imp 335 10
s 303
= 2 337
imp 338 10
imp 336 339
imp 340 10
imp 312 341
imp 342 10
imp 308 343
imp 344 10
imp 296 345
imp 346 10
imp 291 347
imp 348 10
imp 349 10
imp 278 350
imp 351 10
imp 276 352
imp 224 353
imp 165 354
all 355
all 356
all 357
all 358
all 359
all 360
all 361
+ 302 2
= 363 0
imp 364 10
all 365
imp 366 10
* 83 6
s 368
= 363 369
imp 370 10
all 371
imp 372 10
* 2 369
+ 374 83
= 14 375
imp 376 10
all 377
imp 378 10
imp 379 10
imp 373 380
imp 381 10
= 25 94
imp 383 10
all 384
imp 385 10
* 6 40
s 387
+ 388 2
s 24
* 390 0
s 391
= 389 392
imp 393 10
all 394
imp 395 10
* 2 392
+ 397 387
= 4 398
imp 399 10
all 400
imp 401 10
imp 402 10
imp 396 403
imp 404 10
imp 64 405
imp 386 406
all 407
all 408
* 159 6
s 410
= 3 411
imp 412 10
all 413
imp 414 10
* 2 411
+ 416 0
= 14 417
imp 418 10
all 419
imp 420 10
imp 421 10
imp 415 422
imp 423 10
imp 424 10
imp 409 425
imp 426 10
imp 427 10
imp 382 428
imp 429 10
imp 430 10
all 431
imp 432 10
imp 433 10
all 434
imp 435 10
s 175
+ 437 2
= 438 6
imp 439 10
all 440
imp 441 10
imp 436 442
all 443
= 25 33
imp 445 10
all 446
imp 447 10
* 6 94
s 449
+ 450 2
= 451 392
imp 452 10
all 453
imp 454 10
+ 397 449
= 4 456
imp 457 10
all 458
imp 459 10
imp 460 10
imp 455 461
imp 462 10
imp 64 463
imp 448 464
all 465
all 466
* 185 6
s 468
= 203 469
imp 470 10
all 471
imp 472 10
* 2 469
+ 474 4
= 14 475
imp 476 10
all 477
imp 478 10
imp 479 10
imp 473 480
imp 481 10
imp 482 10
imp 467 483
imp 484 10
imp 485 10
imp 382 486
imp 487 10
imp 488 10
all 489
imp 490 10
imp 491 10
all 492
imp 493 10
= 25 159
imp 495 10
all 496
imp 497 10
imp 498 464
all 499
all 500
s 185
* 502 6
s 503
= 3 504
imp 505 10
all 506
imp 507 10
* 2 504
+ 509 0
= 14 510
imp 511 10
all 512
imp 513 10
imp 514 10
imp 508 515
imp 516 10
imp 517 10
imp 501 518
imp 519 10
imp 520 10
imp 382 521
imp 522 10
imp 523 10
all 524
imp 525 10
imp 526 10
all 527
imp 528 10
= 0 82
imp 314 530
= 84 14
imp 532 10
all 533
imp 534 10
= 32 0
imp 536 10
all 537
imp 538 10
* 14 4
+ 540 2
= 541 161
imp 542 10
imp 539 543
imp 544 10
imp 545 10
all 546
imp 547 10
imp 535 548
imp 549 10
imp 531 550
imp 551 10
+ 14 2
= 553 161
imp 554 10
all 555
imp 556 10
s 161
+ 558 2
= 559 6
imp 560 10
all 561
imp 562 10
imp 563 10
imp 557 564
imp 565 10
imp 566 10
imp 552 567
imp 568 10
imp 529 569
imp 494 570
all 571
all 572
imp 444 573
imp 367 574
imp 147 575
all 576
all 577
all 578
imp 93 579
all 580
imp 362 581
imp 158 582
imp 88 583
all 584
all 585
all 586
all 587
all 588
all 589
all 590
all 591
= 363 40
imp 593 10
all 594
imp 595 10
+ 279 2
= 597 0
imp 598 10
all 599
imp 600 10
= 161 82
imp 602 314
= 84 279
imp 604 10
all 605
imp 606 10
v n16
= 32 608
imp 609 10
all 610
imp 611 10
* 279 14
+ 613 2
= 614 0
imp 615 10
imp 612 616
imp 617 10
imp 618 10
all 619
imp 620 10
imp 607 621
imp 622 10
imp 603 623
imp 624 10
imp 625 288
imp 626 10
imp 601 627
= 3 279
imp 629 10
all 630
imp 631 10
imp 301 339
imp 633 10
imp 300 634
imp 336 305
imp 636 10
imp 312 637
imp 638 10
imp 635 639
imp 640 10
imp 632 641
imp 642 10
imp 628 643
imp 644 10
imp 645 10
imp 278 646
imp 647 10
imp 276 648
imp 224 649
imp 165 650
all 651
all 652
all 653
all 654
all 655
all 656
all 657
= 175 82
imp 659 530
= 84 161
imp 661 10
all 662
imp 663 10
= 32 279
imp 665 10
all 666
imp 667 10
* 161 4
+ 669 2
= 670 6
imp 671 10
imp 668 672
imp 673 10
imp 674 10
all 675
imp 676 10
imp 664 677
imp 678 10
imp 660 679
imp 680 10
= 25 161
imp 682 10
all 683
imp 684 10
+ 161 2
= 686 6
imp 687 10
all 688
imp 689 10
imp 690 10
imp 685 691
imp 692 10
imp 693 10
imp 681 694
imp 695 10
imp 529 696
imp 494 697
all 698
all 699
imp 444 700
imp 367 701
imp 147 702
all 703
all 704
all 705
imp 93 706
all 707
imp 658 708
imp 158 709
imp 596 710
all 711
all 712
all 713
all 714
all 715
all 716
all 717
all 718
imp 719 10
imp 592 720
imp 721 10
imp 722 10
imp 81 723
imp 724 10"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
s 51
+ 717 1
* 51 5
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
= 169 0
imp 734 89
all 735
imp 736 89
* 5 364
s 738
+ 739 1
s 168
* 741 112
s 742
= 740 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 738
= 127 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
imp 325 756
imp 737 757
all 758
all 759
imp 733 89
imp 760 761
imp 762 89
imp 763 89
imp 733 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
all 772
imp 186 89
imp 774 204
all 775
all 776
= 562 112
imp 778 89
all 779
imp 780 89
s 146
+ 782 1
= 783 148
imp 784 89
all 785
imp 786 89
imp 108 787
imp 225 788
imp 781 789
all 790
all 791
all 792
all 793
* 168 690
s 795
= 7 796
imp 797 89
all 798
imp 799 89
v n9
* 1 796
+ 802 5
= 801 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 800 808
imp 809 89
imp 810 528
imp 511 811
all 812
all 813
= 169 112
imp 815 89
all 816
imp 817 89
= 364 643
imp 819 89
all 820
imp 821 89
imp 822 89
imp 641 823
imp 824 89
imp 825 528
imp 818 826
imp 814 827
all 828
all 829
all 830
all 831
all 832
all 833
all 834
* 5 519
s 836
+ 837 1
= 838 743
imp 839 89
all 840
imp 841 89
+ 748 836
= 127 843
imp 844 89
all 845
imp 846 89
imp 847 89
imp 842 848
imp 849 89
imp 325 850
imp 683 851
all 852
all 853
imp 679 89
imp 854 855
imp 856 89
imp 857 89
imp 733 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 863 89
all 864
imp 865 89
s 512
= 169 867
imp 868 89
all 869
imp 870 89
imp 871 851
all 872
all 873
* 112 364
s 875
+ 876 1
s 561
* 878 5
s 879
= 877 880
imp 881 89
all 882
imp 883 89
* 1 880
+ 885 875
= 17 886
imp 887 89
all 888
imp 889 89
imp 890 89
imp 884 891
imp 892 89
imp 893 89
imp 874 894
imp 895 89
imp 896 89
imp 733 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 866 905
all 906
all 907
all 908
imp 866 89
all 910
imp 911 89
all 912
all 913
= 70 5
imp 915 89
all 916
imp 917 89
imp 192 108
imp 918 919
all 920
all 921
* 5 512
s 923
+ 924 1
= 925 743
imp 926 89
all 927
imp 928 89
+ 748 923
= 127 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 929 935
imp 936 89
imp 325 937
imp 737 938
all 939
all 940
= 665 720
imp 942 89
all 943
imp 944 89
+ 725 112
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 953 89
imp 941 954
imp 955 89
imp 956 89
imp 733 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 1 51
imp 965 966
all 967
all 968
= 665 880
imp 970 89
all 971
imp 972 89
+ 885 112
= 17 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 973 979
imp 980 89
imp 981 89
imp 874 982
imp 983 89
imp 984 89
imp 733 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
= 169 519
imp 994 89
all 995
imp 996 89
* 5 690
s 998
+ 999 1
= 1000 743
imp 1001 89
all 1002
imp 1003 89
+ 748 998
= 127 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1004 1010
imp 1011 89
imp 325 1012
imp 997 1013
all 1014
all 1015
* 563 5
s 1017
= 665 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 112
= 17 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
imp 1031 89
imp 1016 1032
imp 1033 89
imp 1034 89
imp 733 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
* 1 112
= 5 1044
imp 1045 89
imp 1043 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 993 1051
all 1052
all 1053
all 1054
= 562 1018
imp 1056 89
all 1057
imp 1058 89
+ 1023 127
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1059 1065
imp 1066 89
imp 1067 89
imp 1016 1068
imp 1069 89
imp 1070 89
imp 733 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1043 104
imp 1079 1080
all 1081
all 1082
all 1083
all 1084
* 5 801
s 1086
+ 1087 1
= 1088 743
imp 1089 89
all 1090
imp 1091 89
+ 748 1086
= 127 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1092 1098
imp 1099 89
imp 325 1100
imp 683 1101
all 1102
all 1103
imp 1104 855
imp 1105 89
imp 1106 89
imp 733 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
+ 690 512
= 169 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 1101
all 1121
all 1122
* 364 112
s 1124
+ 1125 1
+ 512 127
s 1127
* 1128 5
s 1129
= 1126 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 1124
= 17 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
imp 1143 89
imp 1123 1144
imp 1145 89
imp 1146 89
imp 733 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1115 1155
all 1156
all 1157
imp 866 1158
all 1159
all 1160
all 1161
= 169 690
imp 1163 89
all 1164
imp 1165 89
imp 1166 1101
all 1167
all 1168
* 867 5
s 1170
= 562 1171
imp 1172 89
all 1173
imp 1174 89
* 1 1171
+ 1176 127
= 17 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
imp 1184 89
imp 1169 1185
imp 1186 89
imp 1187 89
imp 733 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 997 1101
all 1197
all 1198
imp 1199 1032
imp 1200 89
imp 1201 89
imp 733 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 918
imp 1196 1211
imp 132 1212
all 1213
all 1214
all 1215
all 1216
all 1217
imp 866 229
all 1219
all 1220
imp 229 1221
all 1222
= 216 364
imp 1224 89
all 1225
imp 1226 89
imp 1210 108
imp 1196 1228
imp 132 1229
imp 1227 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 169 51
imp 1237 89
all 1238
imp 1239 89
imp 1240 757
all 1241
all 1242
* 717 5
s 1244
= 665 1245
imp 1246 89
all 1247
imp 1248 89
* 1 1245
+ 1250 112
= 17 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1249 1256
imp 1257 89
imp 1258 89
imp 1243 1259
imp 1260 89
imp 1261 89
imp 733 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
all 1270
* 690 512
= 169 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 1101
all 1277
all 1278
* 512 127
s 1280
* 1281 5
s 1282
= 665 1283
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
imp 1279 1297
imp 1298 89
imp 1299 89
imp 733 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 866 1308
all 1309
all 1310
imp 866 1311
all 1312
all 1313
all 1314
= 169 717
imp 1316 89
all 1317
imp 1318 89
imp 1319 757
all 1320
all 1321
* 112 112
s 1323
+ 1324 1
s 717
* 1326 5
s 1327
= 1325 1328
imp 1329 89
all 1330
imp 1331 89
* 1 1328
+ 1333 1323
= 17 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1332 1339
imp 1340 89
imp 1341 89
imp 1322 1342
imp 1343 89
imp 1344 89
imp 733 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
all 1353
= 718 17
imp 1355 89
all 1356
imp 1357 89
+ 512 51
= 169 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 851
all 1364
all 1365
+ 127 51
s 1367
* 1368 5
s 1369
= 665 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 112
= 17 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
imp 1383 89
imp 1366 1384
imp 1385 89
imp 1386 89
imp 733 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
= 562 5
imp 1396 89
all 1397
imp 1398 89
imp 1395 1399
all 1400
* 519 519
* 5 1402
s 1403
+ 1404 1
= 1405 743
imp 1406 89
all 1407
imp 1408 89
+ 748 1403
= 127 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1409 1415
imp 1416 89
imp 325 1417
imp 683 1418
all 1419
all 1420
imp 1421 855
imp 1422 89
imp 1423 89
imp 733 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 1399
all 1433
imp 375 1434
imp 1401 1435
imp 1358 1436
all 1437
all 1438
all 1439
+ 69 1
= 1441 112
imp 1442 89
imp 423 1443
imp 1444 89
= 17 0
= 5 0
imp 1446 1447
= 7 127
imp 1449 89
all 1450
imp 1451 89
+ 348 1
= 1453 127
imp 1454 89
imp 1452 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 493 1460
imp 1461 89
imp 1448 1462
imp 1463 89
imp 1445 1464
all 1465
all 1466
all 1467
all 1468
s 133
+ 1470 1
= 1471 135
imp 1472 89
all 1473
imp 1474 89
imp 108 1475
imp 781 1476
all 1477
all 1478
all 1479
all 1480
= 112 0
imp 1482 1447
= 7 364
imp 1484 89
all 1485
imp 1486 89
= 147 364
imp 1488 89
imp 1487 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 359 1494
imp 1495 89
imp 1483 1496
imp 1497 89
imp 1446 191
+ 148 1
= 1500 17
imp 1501 89
imp 1452 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 493 1507
imp 1508 89
imp 1499 1509
imp 1510 89
= 348 0
imp 1512 191
* 127 112
= 216 1514
imp 1515 89
all 1516
imp 1517 89
* 364 127
= 7 1519
imp 1520 89
all 1521
imp 1522 89
* 1514 5
+ 1524 1
= 1525 364
imp 1526 89
imp 1523 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1518 1532
imp 1533 89
imp 1513 1534
imp 1535 89
imp 1511 1536
imp 1498 1537
imp 493 1538
imp 359 1539
all 1540
all 1541
all 1542
all 1543
all 1544
imp 1445 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 229 1551
all 1552
all 1553
= 1 112
imp 1446 1555
+ 238 5
= 1557 127
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 423 1562
imp 1563 89
imp 493 1564
imp 1565 89
imp 1556 1566
imp 1567 89
imp 1445 1568
all 1569
all 1570
all 1571
all 1572
= 1 17
imp 1447 1574
+ 70 5
= 1576 112
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 379 1581
imp 1582 89
imp 225 1583
imp 1584 89
imp 1575 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
all 1590
all 1591
= 665 364
imp 1593 89
all 1594
imp 1595 89
+ 1514 17
= 1597 364
imp 1598 89
imp 1596 1599
imp 1600 89
* 127 5
+ 1602 1
= 1603 364
imp 1604 89
imp 1487 1605
imp 1606 89
= 112 5
= 17 1
imp 1609 89
imp 1608 1610
imp 1611 89
imp 1607 1612
imp 1601 1613
all 1614
all 1615
all 1616
all 1617
all 1618
all 1619
imp 1568 1445
imp 1464 1621
imp 493 1622
all 1623
all 1624
all 1625
all 1626
imp 1568 1442
imp 1464 1628
all 1629
all 1630
all 1631
all 1632
imp 1447 191
imp 225 1548
imp 1635 89
imp 1634 1636
imp 1637 89
all 1443
imp 1639 89
imp 1638 1640
all 1641
all 1642
all 1643
* 17 6
= 665 1645
imp 1646 89
all 1647
imp 1648 89
imp 1638 1649
imp 225 1650
all 1651
all 1652
all 1653
= 1500 127
imp 1655 89
all 1656
imp 1657 89
imp 204 1658
imp 1658 204
imp 1660 89
imp 1659 1661
imp 1662 89
imp 1464 1663
imp 493 1664
all 1665
all 1666
all 1667
all 1668
= 718 127
imp 1670 89
all 1671
imp 1672 89
v n10
* 1674 1674
* 5 1675
s 1676
+ 1677 1
= 1678 743
imp 1679 89
all 1680
imp 1681 89
+ 748 1676
= 127 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1682 1688
imp 1689 89
imp 325 1690
imp 1166 1691
all 1692
all 1693
imp 1694 1185
imp 1695 89
imp 1696 89
imp 733 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
s 690
= 169 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 1691
all 1711
all 1712
s 867
* 1714 5
s 1715
= 665 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 112
= 17 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
imp 1729 89
imp 1713 1730
imp 1731 89
imp 1732 89
imp 733 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
= 127 0
imp 1447 1742
* 17 364
+ 1744 1
= 1745 519
imp 1746 89
imp 423 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 225 1752
imp 1753 89
imp 1743 1754
imp 1755 89
= 25 519
imp 1757 89
all 1758
imp 1759 89
s 519
+ 1761 1
= 1762 5
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 1760 1767
imp 1768 89
imp 1769 89
imp 1756 1770
imp 1771 89
imp 1741 1772
imp 1705 1773
all 1774
all 1775
imp 1482 191
= 1603 112
imp 1778 89
imp 1487 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 359 1784
imp 1785 89
imp 1777 1786
imp 1787 89
* 717 690
s 1789
= 169 1790
imp 1791 89
all 1792
imp 1793 89
* 5 1674
s 1795
+ 1796 1
= 1797 743
imp 1798 89
all 1799
imp 1800 89
+ 748 1795
= 127 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1801 1807
imp 1808 89
imp 325 1809
imp 1794 1810
all 1811
all 1812
* 717 512
s 1814
s 1815
* 1816 5
s 1817
= 562 1818
imp 1819 89
all 1820
imp 1821 89
* 1 1818
+ 1823 127
= 17 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1822 1829
imp 1830 89
imp 1831 89
imp 1813 1832
imp 1833 89
imp 1834 89
imp 733 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
s 1790
= 169 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 1810
all 1849
all 1850
s 1816
* 1852 5
s 1853
= 665 1854
imp 1855 89
all 1856
imp 1857 89
* 1 1854
+ 1859 112
= 17 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1858 1865
imp 1866 89
imp 1867 89
imp 1851 1868
imp 1869 89
imp 1870 89
imp 733 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1447 1446
* 17 112
+ 1881 1
= 1882 519
imp 1883 89
imp 423 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 225 1889
imp 1890 89
imp 1880 1891
imp 1892 89
imp 1893 1770
imp 1894 89
imp 1879 1895
imp 1843 1896
all 1897
all 1898
imp 1788 1899
imp 132 1900
imp 1776 1901
imp 1673 1902
all 1903
all 1904
all 1905
all 1906
all 1907
= 718 112
imp 1909 89
all 1910
imp 1911 89
* 801 801
* 5 1913
s 1914
+ 1915 1
= 1916 743
imp 1917 89
all 1918
imp 1919 89
+ 748 1914
= 127 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1920 1926
imp 1927 89
imp 325 1928
imp 997 1929
all 1930
all 1931
imp 1932 1068
imp 1933 89
imp 1934 89
imp 733 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
= 169 1761
imp 1944 89
all 1945
imp 1946 89
imp 1947 1929
all 1948
all 1949
s 563
* 1951 5
s 1952
= 665 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 112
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
imp 733 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1447 1482
* 17 127
+ 1980 1
= 1981 512
imp 1982 89
imp 423 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 225 1988
imp 1989 89
imp 1979 1990
imp 1991 89
= 25 512
imp 1993 89
all 1994
imp 1995 89
+ 867 1
= 1997 5
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1996 2002
imp 2003 89
imp 2004 89
imp 1992 2005
imp 2006 89
imp 1978 2007
imp 1943 2008
all 2009
all 2010
* 717 519
= 169 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 1101
all 2017
all 2018
* 717 364
s 2020
* 2021 5
s 2022
= 562 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 127
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 89
imp 2019 2037
imp 2038 89
imp 2039 89
imp 733 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
s 2012
= 169 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 1101
all 2054
all 2055
s 2021
* 2057 5
s 2058
= 665 2059
imp 2060 89
all 2061
imp 2062 89
* 1 2059
+ 2064 112
= 17 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2063 2070
imp 2071 89
imp 2072 89
imp 2056 2073
imp 2074 89
imp 2075 89
imp 733 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 2007
imp 2048 2085
all 2086
all 2087
imp 818 2088
imp 2011 2089
imp 1912 2090
all 2091
all 2092
all 2093
all 2094
imp 737 851
all 2096
all 2097
= 562 720
imp 2099 89
all 2100
imp 2101 89
+ 725 127
= 17 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2102 2108
imp 2109 89
imp 2110 89
imp 2098 2111
imp 2112 89
imp 2113 89
imp 733 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 1240 851
all 2123
all 2124
imp 2125 1259
imp 2126 89
imp 2127 89
imp 733 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
= 1981 127
imp 2137 89
imp 423 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 225 2143
imp 2144 89
imp 1979 2145
imp 2146 89
= 25 127
imp 2148 89
all 2149
imp 2150 89
imp 1399 89
imp 2151 2152
imp 2153 89
imp 2154 89
imp 2147 2155
imp 2156 89
imp 2136 2157
imp 2122 2158
all 2159
all 2160
imp 186 2161
imp 225 2162
all 2163
all 2164
= 216 690
imp 2166 89
all 2167
imp 2168 89
= 8 690
imp 2170 89
all 2171
imp 2172 89
* 561 801
s 2174
= 665 2175
imp 2176 89
all 2177
imp 2178 89
* 1 2175
+ 2180 112
= 1674 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2179 2186
imp 2187 89
* 561 519
s 2189
= 169 2190
imp 2191 89
all 2192
imp 2193 89
* 1 2190
+ 2195 17
= 690 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2194 2201
imp 2202 89
* 561 364
s 2204
= 7 2205
imp 2206 89
all 2207
imp 2208 89
* 1 2205
+ 2210 5
= 512 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2209 2216
imp 2217 89
imp 2218 89
imp 2203 2219
imp 2220 89
imp 2221 89
imp 2188 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2173 2233
all 2234
v n14
= 1762 2236
imp 2237 89
all 2238
imp 2239 89
v n12
* 1761 2241
s 2242
= 1997 2243
imp 2244 89
all 2245
imp 2246 89
v n13
* 1 2243
+ 2249 512
= 2248 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2247 2255
imp 2256 89
+ 563 1
* 1761 1674
s 2259
= 2258 2260
imp 2261 89
all 2262
imp 2263 89
v n11
* 1 2260
+ 2266 364
= 2265 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2264 2272
imp 2273 89
* 1761 690
s 2275
= 562 2276
imp 2277 89
all 2278
imp 2279 89
* 1 2276
+ 2281 127
= 801 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2280 2287
imp 2288 89
imp 2289 89
imp 2274 2290
imp 2291 89
imp 2292 89
imp 2257 2293
imp 2294 89
s 1761
* 2296 2241
s 2297
= 665 2298
imp 2299 89
all 2300
imp 2301 89
* 1 2298
+ 2303 112
= 2248 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2302 2309
imp 2310 89
* 2296 1674
s 2312
= 169 2313
imp 2314 89
all 2315
imp 2316 89
* 1 2313
+ 2318 17
= 2265 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2317 2324
imp 2325 89
* 2296 690
s 2327
= 7 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 5
= 801 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
imp 2341 89
imp 2326 2342
imp 2343 89
imp 2344 89
imp 2311 2345
imp 2346 89
* 17 17
= 364 2348
v n15
s 2350
+ 2351 1
= 2352 112
imp 2353 89
all 2354
imp 2355 89
= 5 2236
imp 2357 192
imp 2358 89
imp 2356 2359
= 113 2350
imp 2361 89
all 2362
imp 2363 89
= 2258 112
imp 2365 89
all 2366
imp 2367 89
= 5 127
* 717 112
= 1 2370
imp 2371 89
imp 2369 2372
imp 2373 89
imp 2368 2374
= 113 364
imp 2376 89
all 2377
imp 2378 89
= 1453 364
imp 2380 89
imp 1452 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 493 2386
imp 2387 89
imp 1448 2388
imp 2389 89
s 2370
= 1 2391
imp 2392 89
imp 2390 2393
imp 2394 89
imp 2379 2395
imp 2396 89
imp 2375 2397
imp 2398 89
imp 2364 2399
imp 2400 89
imp 2360 2401
imp 2402 89
imp 2403 89
imp 2349 2404
imp 2405 89
imp 2347 2406
imp 2295 2407
imp 2240 2408
all 2409
all 2410
all 2411
all 2412
all 2413
all 2414
all 2415
= 169 801
imp 2417 89
all 2418
imp 2419 89
imp 2420 1013
all 2421
all 2422
* 1761 5
s 2424
= 665 2425
imp 2426 89
all 2427
imp 2428 89
* 1 2425
+ 2430 112
= 17 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2429 2436
imp 2437 89
imp 2438 89
imp 2423 2439
imp 2440 89
imp 2441 89
imp 733 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
s 2248
+ 2451 1
= 2452 5
imp 2453 89
all 2454
imp 2455 89
imp 2450 2456
all 2457
imp 1199 1068
imp 2459 89
imp 2460 89
imp 733 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 1947 1101
all 2470
all 2471
imp 2472 1967
imp 2473 89
imp 2474 89
imp 733 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
= 1981 2236
imp 2484 89
imp 423 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 225 2490
imp 2491 89
imp 1979 2492
imp 2493 89
= 25 2236
imp 2495 89
all 2496
imp 2497 89
s 2236
+ 2499 1
= 2500 5
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
imp 2507 89
imp 2494 2508
imp 2509 89
imp 2483 2510
imp 2469 2511
all 2512
all 2513
imp 2458 2514
imp 1912 2515
imp 2224 2516
all 2517
all 2518
all 2519
imp 2173 2520
all 2521
imp 2416 2522
imp 2235 2523
imp 2169 2524
all 2525
all 2526
all 2527
all 2528
all 2529
all 2530
all 2531
all 2532
imp 1638 89
all 2534
imp 2535 89
all 2536
all 2537
imp 1452 1656
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 493 2543
imp 2544 89
imp 1499 2545
imp 2546 89
imp 2547 104
imp 1464 2548
all 2549
all 2550
all 2551
all 2552
= 69 0
imp 2554 191
= 216 348
imp 2556 89
all 2557
imp 2558 89
= 7 1514
imp 2560 89
all 2561
imp 2562 89
* 348 5
+ 2564 1
= 2565 146
imp 2566 89
imp 2563 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2559 2572
imp 2573 89
imp 2555 2574
imp 2575 89
imp 2547 2576
imp 225 2577
imp 493 2578
all 2579
all 2580
all 2581
all 2582
= 718 364
imp 2584 89
all 2585
imp 2586 89
= 512 0
imp 2588 1742
= 216 519
imp 2590 89
all 2591
imp 2592 89
= 7 690
imp 2594 89
all 2595
imp 2596 89
* 519 364
+ 2598 1
= 2599 5
imp 2600 89
imp 2597 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2593 2606
imp 2607 89
imp 2589 2608
imp 2609 89
+ 519 1
= 2611 5
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 997 2616
imp 2617 89
imp 2618 89
imp 2610 2619
imp 2620 89
imp 1741 2621
imp 1705 2622
all 2623
all 2624
= 169 1789
imp 2626 89
all 2627
imp 2628 89
imp 2629 1810
all 2630
all 2631
* 1815 5
s 2633
= 562 2634
imp 2635 89
all 2636
imp 2637 89
* 1 2634
+ 2639 127
= 17 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2638 2645
imp 2646 89
imp 2647 89
imp 2632 2648
imp 2649 89
imp 2650 89
imp 733 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
= 665 1818
imp 2660 89
all 2661
imp 2662 89
+ 1823 112
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2663 2669
imp 2670 89
imp 2671 89
imp 1813 2672
imp 2673 89
imp 2674 89
imp 733 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2588 1446
* 519 112
+ 2685 1
= 2686 5
imp 2687 89
imp 2597 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2593 2693
imp 2694 89
imp 2684 2695
imp 2696 89
imp 2697 2619
imp 2698 89
imp 2683 2699
imp 2659 2700
all 2701
all 2702
imp 1788 2703
imp 132 2704
imp 2625 2705
imp 1673 2706
imp 2587 2707
all 2708
all 2709
all 2710
all 2711
all 2712
s 148
+ 2714 1
= 2715 69
imp 2716 89
all 2717
imp 2718 89
= 665 17
imp 2720 89
all 2721
imp 2722 89
imp 2719 2723
all 2724
all 2725
all 2726
= 364 0
imp 2728 1482
= 216 512
imp 2730 89
all 2731
imp 2732 89
= 7 519
imp 2734 89
all 2735
imp 2736 89
+ 1280 1
= 2738 5
imp 2739 89
imp 2737 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2733 2745
imp 2746 89
imp 2729 2747
imp 2748 89
+ 512 1
= 2750 5
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 683 2755
imp 2756 89
imp 2757 89
imp 2749 2758
imp 2759 89
imp 1978 2760
imp 1943 2761
all 2762
all 2763
= 562 2059
imp 2765 89
all 2766
imp 2767 89
+ 2064 127
= 17 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
imp 2776 89
imp 2056 2777
imp 2778 89
imp 2779 89
imp 733 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
s 2049
= 169 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 1101
all 2794
all 2795
s 2057
* 2797 5
s 2798
= 665 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 112
= 17 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
imp 2812 89
imp 2796 2813
imp 2814 89
imp 2815 89
imp 733 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 2760
imp 2788 2825
all 2826
all 2827
imp 818 2828
imp 2764 2829
imp 1912 2830
imp 1673 2831
all 2832
all 2833
all 2834
all 2835
imp 737 1013
all 2837
all 2838
imp 2839 2111
imp 2840 89
imp 2841 89
imp 733 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 1240 1013
all 2851
all 2852
imp 2853 1259
imp 2854 89
imp 2855 89
imp 733 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 1742 1446
= 7 512
imp 2866 89
all 2867
imp 2868 89
+ 1124 1
= 2870 5
imp 2871 89
imp 2869 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 1227 2877
imp 2878 89
imp 2865 2879
imp 2880 89
+ 364 1
= 2882 5
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 511 2887
imp 2888 89
imp 2889 89
imp 2881 2890
imp 2891 89
imp 2864 2892
imp 2850 2893
all 2894
all 2895
imp 1511 2896
imp 117 2897
imp 1912 2898
all 2899
all 2900
all 2901
= 718 690
imp 2903 89
all 2904
imp 2905 89
+ 2350 1
= 2907 112
imp 2908 89
all 2909
imp 2910 89
= 2236 0
imp 2912 1447
= 216 2350
imp 2914 89
all 2915
imp 2916 89
v n16
= 7 2918
imp 2919 89
all 2920
imp 2921 89
* 2350 17
+ 2923 1
= 2924 112
imp 2925 89
imp 2922 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2917 2931
imp 2932 89
imp 2913 2933
imp 2934 89
imp 2935 192
imp 2936 89
imp 2911 2937
= 665 2350
imp 2939 89
all 2940
imp 2941 89
imp 2369 2393
imp 2943 89
imp 2368 2944
imp 2390 2372
imp 2946 89
imp 2379 2947
imp 2948 89
imp 2945 2949
imp 2950 89
imp 2942 2951
imp 2952 89
imp 2938 2953
imp 2954 89
imp 2955 89
imp 2349 2956
imp 2957 89
imp 2347 2958
imp 2295 2959
imp 2240 2960
all 2961
all 2962
all 2963
all 2964
all 2965
all 2966
all 2967
= 2248 0
imp 2969 1482
= 216 2236
imp 2971 89
all 2972
imp 2973 89
= 7 2350
imp 2975 89
all 2976
imp 2977 89
* 2236 127
+ 2979 1
= 2980 5
imp 2981 89
imp 2978 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2974 2987
imp 2988 89
imp 2970 2989
imp 2990 89
= 169 2236
imp 2992 89
all 2993
imp 2994 89
+ 2236 1
= 2996 5
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2995 3001
imp 3002 89
imp 3003 89
imp 2991 3004
imp 3005 89
imp 2483 3006
imp 2469 3007
all 3008
all 3009
imp 2458 3010
imp 1912 3011
imp 2224 3012
all 3013
all 3014
all 3015
imp 2173 3016
all 3017
imp 2968 3018
imp 2235 3019
imp 2906 3020
all 3021
all 3022
all 3023
all 3024
all 3025
all 3026
all 3027
all 3028
imp 3029 89
imp 2533 3030
imp 3031 89
hyp
mp 716 3033 3033
mp 2533 3033 3033
mp 3029 3035 3033
intro 3036
mp 3032 3034 3037
intro 3038
intro 3039
* 878 801
s 3041
= 665 3042
imp 3043 89
all 3044
imp 3045 89
* 1 3042
+ 3047 112
= 1674 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3046 3053
imp 3054 89
* 878 519
s 3056
= 169 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 17
= 690 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
* 878 364
s 3071
= 7 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 5
= 512 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
imp 3085 89
imp 3070 3086
imp 3087 89
imp 3088 89
imp 3055 3089
imp 3090 89
s 801
= 169 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 1013
all 3097
all 3098
* 2296 5
s 3100
= 665 3101
imp 3102 89
all 3103
imp 3104 89
* 1 3101
+ 3106 112
= 17 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3105 3112
imp 3113 89
imp 3114 89
imp 3099 3115
imp 3116 89
imp 3117 89
imp 733 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 2456
all 3127
imp 3128 3010
imp 1912 3129
imp 3091 3130
all 3131
all 3132
all 3133
imp 2597 3134
imp 3017 3135
all 3136
= 2 519
imp 3138 89
all 3139
imp 3140 89
* 51 690
s 3142
= 665 3143
imp 3144 89
all 3145
imp 3146 89
* 1 3143
+ 3148 112
= 801 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3147 3154
imp 3155 89
* 51 512
s 3157
= 169 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 17
= 519 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3162 3169
imp 3170 89
* 51 127
s 3172
= 7 3173
imp 3174 89
all 3175
imp 3176 89
* 1 3173
+ 3178 5
= 364 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3177 3184
imp 3185 89
imp 3186 89
imp 3171 3187
imp 3188 89
imp 3189 89
imp 3156 3190
imp 3191 89
imp 2839 954
imp 3193 89
imp 3194 89
imp 733 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
s 2241
+ 3204 1
= 3205 5
imp 3206 89
all 3207
imp 3208 89
imp 3203 3209
all 3210
= 2241 0
imp 3212 1482
= 216 2248
imp 3214 89
all 3215
imp 3216 89
= 7 2236
imp 3218 89
all 3219
imp 3220 89
* 2248 127
+ 3222 1
= 3223 5
imp 3224 89
imp 3221 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3217 3230
imp 3231 89
imp 3213 3232
imp 3233 89
= 169 2248
imp 3235 89
all 3236
imp 3237 89
+ 2248 1
= 3239 5
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3238 3244
imp 3245 89
imp 3246 89
imp 3234 3247
imp 3248 89
imp 2483 3249
imp 2469 3250
all 3251
all 3252
imp 3211 3253
imp 1912 3254
imp 3192 3255
all 3256
all 3257
all 3258
imp 3141 3259
ind 3017
s 2265
+ 3262 1
= 3263 2265
imp 3264 89
all 3265
imp 3266 89
spec 181 1674 3033
= 216 2265
imp 3269 89
all 3270
imp 3271 89
= 3263 51
imp 3273 89
all 3274
imp 3275 89
= 3205 51
imp 3277 89
all 3278
imp 3279 89
imp 229 3209
imp 3280 3281
= 2452 17
imp 3283 89
all 3284
imp 3285 89
imp 108 2456
imp 3286 3287
all 3288
s 1674
spec 125 3290 3033
spec 3289 51 3291
spec 3282 1674 3292
imp 2098 761
imp 3294 89
imp 3295 89
imp 733 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
spec 3210 51 3033
spec 772 17 3033
mp 3304 3305 3306
mp 3276 3293 3307
= 718 2265
imp 3309 89
all 3310
imp 3311 89
= 216 717
imp 3313 89
all 3314
imp 3315 89
= 718 5
imp 3317 89
all 3318
imp 3319 89
imp 3320 229
imp 3316 3321
imp 108 229
imp 225 3323
all 3324
spec 125 51 3033
spec 3325 717 3326
spec 3322 1674 3327
spec 220 51 3033
mp 3316 3328 3329
mp 3312 3330 3033
mp 3272 3308 3331
mp 3267 3268 3332
intro 3333
dne 3334
intro 3335
intro 3336
intro 3337
gen 3338
gen 3339
gen 3340
intro 3341
mp 3260 3261 3342
= 665 2243
imp 3344 89
all 3345
imp 3346 89
+ 2249 112
= 2248 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3347 3353
imp 3354 89
= 169 2260
imp 3356 89
all 3357
imp 3358 89
+ 2266 17
= 2265 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3359 3365
imp 3366 89
= 7 2276
imp 3368 89
all 3369
imp 3370 89
+ 2281 5
= 801 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3371 3377
imp 3378 89
imp 3379 89
imp 3367 3380
imp 3381 89
imp 3382 89
imp 3355 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
= 128 2265
imp 3394 89
all 3395
imp 3396 89
= 8 2241
imp 3398 89
all 3399
imp 3400 89
* 561 2248
s 3402
= 665 3403
imp 3404 89
all 3405
imp 3406 89
* 1 3403
+ 3408 112
= 2236 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3407 3414
imp 3415 89
* 561 2265
s 3417
= 169 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 17
= 2241 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
= 7 2175
imp 3432 89
all 3433
imp 3434 89
+ 2180 5
= 1674 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3435 3441
imp 3442 89
imp 3443 89
imp 3431 3444
imp 3445 89
imp 3446 89
imp 3416 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3401 3458
spec 3459 112 3033
= 562 2265
imp 3461 89
all 3462
imp 3463 89
= 128 561
imp 3465 89
all 3466
imp 3467 89
= 2882 563
imp 3469 89
all 3470
imp 3471 89
= 2258 5
imp 3473 89
all 3474
imp 3475 89
imp 3476 2886
imp 3472 3477
= 2750 17
imp 3479 89
all 3480
imp 3481 89
imp 108 2754
imp 3482 3483
all 3484
spec 125 112 3033
spec 3485 283 3486
spec 3478 1674 3487
spec 102 112 3033
mp 3468 3488 3489
mp 3464 3490 3033
mp 3397 3460 3491
imp 1166 1810
all 3493
all 3494
imp 3495 1185
imp 3496 89
imp 3497 89
imp 733 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 1710 1810
all 3507
all 3508
imp 3509 1730
imp 3510 89
imp 3511 89
imp 733 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 2912 1742
* 2350 364
+ 3522 1
= 3523 5
imp 3524 89
imp 2922 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 2917 3530
imp 3531 89
imp 3521 3532
imp 3533 89
= 169 2350
imp 3535 89
all 3536
imp 3537 89
= 2907 5
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3538 3543
imp 3544 89
imp 3545 89
imp 3534 3546
imp 3547 89
imp 3520 3548
imp 3506 3549
all 3550
all 3551
* 5 2265
s 3553
+ 3554 1
= 3555 743
imp 3556 89
all 3557
imp 3558 89
+ 748 3553
= 127 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3559 3565
imp 3566 89
imp 325 3567
imp 2420 3568
all 3569
all 3570
= 562 2425
imp 3572 89
all 3573
imp 3574 89
+ 2430 127
= 17 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 3575 3581
imp 3582 89
imp 3583 89
imp 3571 3584
imp 3585 89
imp 3586 89
imp 733 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3096 3568
all 3596
all 3597
imp 3598 3115
imp 3599 89
imp 3600 89
imp 733 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
= 2350 0
imp 3610 2728
= 216 2918
imp 3612 89
all 3613
imp 3614 89
v n17
= 7 3616
imp 3617 89
all 3618
imp 3619 89
* 2918 512
+ 3621 1
= 3622 5
imp 3623 89
imp 3620 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3615 3629
imp 3630 89
imp 3611 3631
imp 3632 89
= 169 2918
imp 3634 89
all 3635
imp 3636 89
+ 2918 1
= 3638 5
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3637 3643
imp 3644 89
imp 3645 89
imp 3633 3646
imp 3647 89
imp 3609 3648
imp 3595 3649
all 3650
all 3651
= 169 1674
imp 3653 89
all 3654
imp 3655 89
* 5 2241
s 3657
+ 3658 1
= 3659 743
imp 3660 89
all 3661
imp 3662 89
+ 748 3657
= 127 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3663 3669
imp 3670 89
imp 325 3671
imp 3656 3672
all 3673
all 3674
* 1706 5
s 3676
= 562 3677
imp 3678 89
all 3679
imp 3680 89
* 1 3677
+ 3682 127
= 17 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3681 3688
imp 3689 89
imp 3690 89
imp 3675 3691
imp 3692 89
imp 3693 89
imp 733 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
= 169 3290
imp 3703 89
all 3704
imp 3705 89
imp 3706 3672
all 3707
all 3708
s 1706
* 3710 5
s 3711
= 665 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 112
= 17 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
imp 3725 89
imp 3709 3726
imp 3727 89
imp 3728 89
imp 733 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
= 2918 0
imp 3738 2588
= 216 3616
imp 3740 89
all 3741
imp 3742 89
v n18
= 7 3744
imp 3745 89
all 3746
imp 3747 89
* 3616 519
+ 3749 1
= 3750 5
imp 3751 89
imp 3748 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3743 3757
imp 3758 89
imp 3739 3759
imp 3760 89
= 169 3616
imp 3762 89
all 3763
imp 3764 89
+ 3616 1
= 3766 5
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3765 3771
imp 3772 89
imp 3773 89
imp 3761 3774
imp 3775 89
imp 3737 3776
imp 3702 3777
all 3778
all 3779
* 364 364
= 17 3781
= 2907 512
imp 3783 89
all 3784
imp 3785 89
= 3523 512
imp 3787 89
imp 2922 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 2917 3793
imp 3794 89
imp 3521 3795
imp 3796 89
imp 1482 89
imp 3797 3798
imp 3799 89
imp 3786 3800
= 1997 2350
imp 3802 89
all 3803
imp 3804 89
= 127 5
* 717 1
s 3807
= 112 3808
imp 3809 89
imp 3806 3810
imp 3811 89
imp 683 3812
imp 2728 1742
* 512 364
+ 3815 1
= 3816 17
imp 3817 89
imp 2737 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 2733 3823
imp 3824 89
imp 3814 3825
imp 3826 89
= 112 3807
imp 3828 89
imp 3827 3829
imp 3830 89
imp 3482 3831
imp 3832 89
imp 3813 3833
imp 3834 89
imp 3805 3835
imp 3836 89
imp 3801 3837
imp 3838 89
imp 3839 89
imp 3782 3840
imp 3841 89
imp 3786 89
* 2241 2241
* 5 3844
s 3845
+ 3846 1
= 3847 743
imp 3848 89
all 3849
imp 3850 89
+ 748 3845
= 127 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
imp 325 3859
imp 997 3860
all 3861
all 3862
imp 3863 1068
imp 3864 89
imp 3865 89
imp 733 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 1947 3860
all 3875
all 3876
imp 3877 1967
imp 3878 89
imp 3879 89
imp 733 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3738 1482
* 3616 127
+ 3890 1
= 3891 5
imp 3892 89
imp 3748 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3743 3898
imp 3899 89
imp 3889 3900
imp 3901 89
imp 3902 3774
imp 3903 89
imp 3888 3904
imp 3874 3905
all 3906
all 3907
imp 683 89
* 5 2248
s 3910
+ 3911 1
= 3912 743
imp 3913 89
all 3914
imp 3915 89
+ 748 3910
= 127 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3916 3922
imp 3923 89
imp 325 3924
imp 997 3925
all 3926
all 3927
imp 3928 1068
imp 3929 89
imp 3930 89
imp 733 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 1947 3925
all 3940
all 3941
imp 3942 1967
imp 3943 89
imp 3944 89
imp 733 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
= 3616 0
= 519 0
imp 3954 3955
= 216 3744
imp 3957 89
all 3958
imp 3959 89
v n19
= 7 3961
imp 3962 89
all 3963
imp 3964 89
* 3744 690
+ 3966 1
= 3967 5
imp 3968 89
imp 3965 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3960 3974
imp 3975 89
imp 3956 3976
imp 3977 89
= 169 3744
imp 3979 89
all 3980
imp 3981 89
+ 3744 1
= 3983 5
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3982 3988
imp 3989 89
imp 3990 89
imp 3978 3991
imp 3992 89
imp 3953 3993
imp 3939 3994
all 3995
all 3996
= 1 127
refl 112
law 3999
subst 3998 112 3807 3033 4000
= 718 512
imp 4002 89
all 4003
imp 4004 89
= 718 2350
imp 4006 89
all 4007
imp 4008 89
= 718 2918
imp 4010 89
all 4011
imp 4012 89
= 718 519
imp 4014 89
all 4015
imp 4016 89
* 2248 2248
* 5 4018
s 4019
+ 4020 1
= 4021 743
imp 4022 89
all 4023
imp 4024 89
+ 748 4019
= 127 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4025 4031
imp 4032 89
imp 325 4033
imp 1166 4034
all 4035
all 4036
imp 4037 1185
imp 4038 89
imp 4039 89
imp 733 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 1710 4034
all 4049
all 4050
imp 4051 1730
imp 4052 89
imp 4053 89
imp 733 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 3954 1742
* 3744 364
+ 4064 1
= 4065 5
imp 4066 89
imp 3965 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 3960 4072
imp 4073 89
imp 4063 4074
imp 4075 89
imp 4076 3991
imp 4077 89
imp 4062 4078
imp 4048 4079
all 4080
all 4081
= 2611 112
imp 4083 89
all 4084
imp 4085 89
imp 2588 191
* 519 5
+ 4088 1
= 4089 112
imp 4090 89
imp 2597 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 2593 4096
imp 4097 89
imp 4087 4098
imp 4099 89
imp 2629 3925
all 4101
all 4102
imp 4103 2648
imp 4104 89
imp 4105 89
imp 733 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 1794 3925
all 4115
all 4116
imp 4117 2672
imp 4118 89
imp 4119 89
imp 733 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 3954 1446
* 3744 112
+ 4130 1
= 4131 5
imp 4132 89
imp 3965 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 3960 4138
imp 4139 89
imp 4129 4140
imp 4141 89
imp 4142 3991
imp 4143 89
imp 4128 4144
imp 4114 4145
all 4146
all 4147
imp 4100 4148
imp 4086 4149
imp 4082 4150
imp 4017 4151
imp 4013 4152
= 718 3616
imp 4154 89
all 4155
imp 4156 89
* 2236 2236
* 5 4158
s 4159
+ 4160 1
= 4161 743
imp 4162 89
all 4163
imp 4164 89
+ 748 4159
= 127 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4165 4171
imp 4172 89
imp 325 4173
imp 1166 4174
all 4175
all 4176
imp 4177 1185
imp 4178 89
imp 4179 89
imp 733 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 1710 4174
all 4189
all 4190
imp 4191 1730
imp 4192 89
imp 4193 89
imp 733 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
= 3744 0
imp 4203 2728
= 216 3961
imp 4205 89
all 4206
imp 4207 89
v n20
= 7 4209
imp 4210 89
all 4211
imp 4212 89
* 3961 512
+ 4214 1
= 4215 5
imp 4216 89
imp 4213 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4208 4222
imp 4223 89
imp 4204 4224
imp 4225 89
= 169 3961
imp 4227 89
all 4228
imp 4229 89
+ 3961 1
= 4231 5
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4230 4236
imp 4237 89
imp 4238 89
imp 4226 4239
imp 4240 89
imp 4202 4241
imp 4188 4242
all 4243
all 4244
+ 690 1
= 4246 127
imp 4247 89
all 4248
imp 4249 89
imp 3955 191
= 7 801
imp 4252 89
all 4253
imp 4254 89
* 690 5
+ 4256 1
= 4257 127
imp 4258 89
imp 4255 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 2169 4264
imp 4265 89
imp 4251 4266
imp 4267 89
* 5 2236
s 4269
+ 4270 1
= 4271 743
imp 4272 89
all 4273
imp 4274 89
+ 748 4269
= 127 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4275 4281
imp 4282 89
imp 325 4283
imp 2629 4284
all 4285
all 4286
imp 4287 2648
imp 4288 89
imp 4289 89
imp 733 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 1794 4284
all 4299
all 4300
imp 4301 2672
imp 4302 89
imp 4303 89
imp 733 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4203 1446
* 3961 112
+ 4314 1
= 4315 5
imp 4316 89
imp 4213 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4208 4322
imp 4323 89
imp 4313 4324
imp 4325 89
imp 4326 4239
imp 4327 89
imp 4312 4328
imp 4298 4329
all 4330
all 4331
imp 4268 4332
imp 4250 4333
imp 4245 4334
imp 2906 4335
imp 4157 4336
all 4337
= 718 3744
imp 4339 89
all 4340
imp 4341 89
= 718 801
imp 4343 89
all 4344
imp 4345 89
* 2350 2350
* 5 4347
s 4348
+ 4349 1
= 4350 743
imp 4351 89
all 4352
imp 4353 89
+ 748 4348
= 127 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 325 4362
imp 1166 4363
all 4364
all 4365
imp 4366 1185
imp 4367 89
imp 4368 89
imp 733 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 1710 4363
all 4378
all 4379
imp 4380 1730
imp 4381 89
imp 4382 89
imp 733 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
= 3961 0
imp 4392 1742
= 216 4209
imp 4394 89
all 4395
imp 4396 89
v n21
= 7 4398
imp 4399 89
all 4400
imp 4401 89
* 4209 364
+ 4403 1
= 4404 5
imp 4405 89
imp 4402 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4397 4411
imp 4412 89
imp 4393 4413
imp 4414 89
= 169 4209
imp 4416 89
all 4417
imp 4418 89
+ 4209 1
= 4420 5
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4419 4425
imp 4426 89
imp 4427 89
imp 4415 4428
imp 4429 89
imp 4391 4430
imp 4377 4431
all 4432
all 4433
+ 801 1
= 4435 112
imp 4436 89
all 4437
imp 4438 89
= 690 0
imp 4440 191
= 216 801
imp 4442 89
all 4443
imp 4444 89
= 7 1674
imp 4446 89
all 4447
imp 4448 89
* 801 5
+ 4450 1
= 4451 112
imp 4452 89
imp 4449 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4445 4458
imp 4459 89
imp 4441 4460
imp 4461 89
* 5 2350
s 4463
+ 4464 1
= 4465 743
imp 4466 89
all 4467
imp 4468 89
+ 748 4463
= 127 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4469 4475
imp 4476 89
imp 325 4477
imp 2629 4478
all 4479
all 4480
imp 4481 2648
imp 4482 89
imp 4483 89
imp 733 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 1794 4478
all 4493
all 4494
imp 4495 2672
imp 4496 89
imp 4497 89
imp 733 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4392 1446
* 4209 112
+ 4508 1
= 4509 5
imp 4510 89
imp 4402 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4397 4516
imp 4517 89
imp 4507 4518
imp 4519 89
imp 4520 4428
imp 4521 89
imp 4506 4522
imp 4492 4523
all 4524
all 4525
imp 4462 4526
imp 4439 4527
imp 4434 4528
imp 4346 4529
imp 4342 4530
all 4531
all 4532
= 718 3961
imp 4534 89
all 4535
imp 4536 89
= 4209 0
imp 4538 1742
= 216 4398
imp 4540 89
all 4541
imp 4542 89
v n22
= 7 4544
imp 4545 89
all 4546
imp 4547 89
* 4398 364
+ 4549 1
= 4550 5
imp 4551 89
imp 4548 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4543 4557
imp 4558 89
imp 4539 4559
imp 4560 89
= 169 4398
imp 4562 89
all 4563
imp 4564 89
+ 4398 1
= 4566 5
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4565 4571
imp 4572 89
imp 4573 89
imp 4561 4574
imp 4575 89
imp 1741 4576
imp 1705 4577
all 4578
all 4579
imp 4538 1446
* 4398 112
+ 4582 1
= 4583 5
imp 4584 89
imp 4548 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4543 4590
imp 4591 89
imp 4581 4592
imp 4593 89
imp 4594 4574
imp 4595 89
imp 2683 4596
imp 2659 4597
all 4598
all 4599
imp 1788 4600
imp 132 4601
imp 4580 4602
imp 1673 4603
imp 4537 4604
all 4605
all 4606
all 4607
spec 2712 2236 3033
spec 4608 364 4609
spec 4533 5 4610
spec 4338 1 4611
spec 4153 127 4612
mp 4009 4613 3033
mp 4005 4614 3033
mp 3908 4615 3033
mp 3482 4616 3033
mp 3827 4617 3033
subst 3997 3807 112 4001 4618
intro 4619
mp 3828 3033 3033
intro 4621
intro 4622
mp 3830 3033 4623
intro 4624
dne 4625
mp 3828 4620 4626
intro 4627
mp 3827 3033 3033
intro 4629
intro 4630
mp 3830 3033 4631
intro 4632
dne 4633
mp 3827 4628 4634
intro 4635
mp 3482 3033 3033
mp 3831 4636 4637
intro 4638
= 665 5
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4644 264
spec 776 5 3033
spec 4645 364 4646
mp 3909 4647 3033
mp 3482 4639 4648
mp 3780 3033 4649
intro 4650
subst 3998 112 3808 3033 4000
imp 4117 1832
imp 4653 89
imp 4654 89
imp 733 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 1848 3925
all 4664
all 4665
imp 4666 1868
imp 4667 89
imp 4668 89
imp 733 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 4144
imp 4663 4678
all 4679
all 4680
= 1 364
refl 127
law 4683
subst 4682 127 5 3033 4684
imp 997 4034
all 4686
all 4687
imp 4688 1068
imp 4689 89
imp 4690 89
imp 733 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 1947 4034
all 4700
all 4701
imp 4702 1967
imp 4703 89
imp 4704 89
imp 733 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 4078
imp 4699 4714
all 4715
all 4716
= 665 519
imp 4718 89
all 4719
imp 4720 89
imp 2053 3925
all 4722
all 4723
imp 4724 2777
imp 4725 89
imp 4726 89
imp 733 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 2793 3925
all 4736
all 4737
imp 4738 2813
imp 4739 89
imp 4740 89
imp 733 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 4078
imp 4735 4750
all 4751
all 4752
imp 4721 4753
imp 4717 4754
imp 4017 4755
imp 4013 4756
imp 997 4174
all 4758
all 4759
imp 4760 1068
imp 4761 89
imp 4762 89
imp 733 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 1947 4174
all 4772
all 4773
imp 4774 1967
imp 4775 89
imp 4776 89
imp 733 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4203 1482
* 3961 127
+ 4787 1
= 4788 5
imp 4789 89
imp 4213 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4208 4795
imp 4796 89
imp 4786 4797
imp 4798 89
imp 4799 4239
imp 4800 89
imp 4785 4801
imp 4771 4802
all 4803
all 4804
imp 2053 4284
all 4806
all 4807
imp 4808 2777
imp 4809 89
imp 4810 89
imp 733 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 2793 4284
all 4820
all 4821
imp 4822 2813
imp 4823 89
imp 4824 89
imp 733 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 4801
imp 4819 4834
all 4835
all 4836
imp 1166 4837
imp 4805 4838
imp 2906 4839
imp 4157 4840
all 4841
imp 4392 1482
* 4209 127
+ 4844 1
= 4845 5
imp 4846 89
imp 4402 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4397 4852
imp 4853 89
imp 4843 4854
imp 4855 89
imp 4856 4428
imp 4857 89
imp 1978 4858
imp 1943 4859
all 4860
all 4861
imp 2824 4858
imp 2788 4863
all 4864
all 4865
imp 818 4866
imp 4862 4867
imp 1912 4868
imp 4342 4869
all 4870
all 4871
spec 2835 2236 3033
spec 4872 364 4873
spec 4842 5 4874
spec 4757 1 4875
mp 4009 4876 3033
mp 4005 4877 3033
mp 3908 4878 3033
mp 683 4879 3033
subst 4681 5 127 4685 4880
subst 3997 3808 112 4652 4881
intro 4882
mp 3809 3033 3033
intro 4884
intro 4885
mp 3811 3033 4886
intro 4887
dne 4888
mp 3809 4883 4889
intro 4890
mp 3806 3033 3033
intro 4892
intro 4893
mp 3811 3033 4894
intro 4895
dne 4896
mp 3806 4891 4897
intro 4898
mp 683 3033 3033
mp 3812 4899 4900
mp 3780 3033 4901
intro 4902
mp 3909 4651 4903
intro 4904
dne 4905
intro 4906
mp 3832 3033 3033
intro 4908
intro 4909
mp 3834 3033 4910
intro 4911
dne 4912
mp 3832 4907 4913
intro 4914
mp 3813 3033 3033
intro 4916
intro 4917
mp 3834 3033 4918
intro 4919
dne 4920
mp 3813 4915 4921
intro 4922
mp 3805 3033 3033
mp 3835 4923 4924
intro 4925
imp 1166 851
all 4927
all 4928
imp 4929 1185
imp 4930 89
imp 4931 89
imp 733 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 1710 851
all 4941
all 4942
imp 4943 1730
imp 4944 89
imp 4945 89
imp 733 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 4078
imp 4940 4955
all 4956
all 4957
= 169 2241
imp 4959 89
all 4960
imp 4961 89
imp 4962 1013
all 4963
all 4964
* 3290 5
s 4966
= 665 4967
imp 4968 89
all 4969
imp 4970 89
* 1 4967
+ 4972 112
= 17 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4971 4978
imp 4979 89
imp 4980 89
imp 4965 4981
imp 4982 89
imp 4983 89
imp 733 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
s 2918
+ 4993 1
= 4994 5
imp 4995 89
all 4996
imp 4997 89
imp 4992 4998
all 4999
* 1706 2248
s 5001
= 562 5002
imp 5003 89
all 5004
imp 5005 89
* 1 5002
+ 5007 127
= 2236 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5006 5013
imp 5014 89
* 1706 2265
s 5016
= 665 5017
imp 5018 89
all 5019
imp 5020 89
* 1 5017
+ 5022 112
= 2241 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5021 5028
imp 5029 89
* 1706 801
s 5031
= 7 5032
imp 5033 89
all 5034
imp 5035 89
* 1 5032
+ 5037 5
= 1674 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 5036 5043
imp 5044 89
imp 5045 89
imp 5030 5046
imp 5047 89
imp 5048 89
imp 5015 5049
imp 5050 89
imp 3238 1101
all 5052
all 5053
* 3262 5
s 5055
= 665 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 112
= 17 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
imp 5069 89
imp 5054 5070
imp 5071 89
imp 5072 89
imp 733 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
s 3616
+ 5082 1
= 5083 5
imp 5084 89
all 5085
imp 5086 89
imp 5081 5087
all 5088
imp 997 1810
all 5090
all 5091
imp 5092 1068
imp 5093 89
imp 5094 89
imp 733 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 1947 1810
all 5104
all 5105
imp 5106 1967
imp 5107 89
imp 5108 89
imp 733 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 4078
imp 5103 5118
all 5119
all 5120
imp 5089 5121
imp 1673 5122
imp 5051 5123
* 3092 2236
s 5125
= 2258 5126
imp 5127 89
all 5128
imp 5129 89
* 1 5126
+ 5131 364
= 2350 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
* 3092 2241
s 5140
= 169 5141
imp 5142 89
all 5143
imp 5144 89
* 1 5141
+ 5146 17
= 2248 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5145 5152
imp 5153 89
* 3092 1674
s 5155
= 7 5156
imp 5157 89
all 5158
imp 5159 89
* 1 5156
+ 5161 5
= 2265 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5160 5167
imp 5168 89
imp 5169 89
imp 5154 5170
imp 5171 89
imp 5172 89
imp 5139 5173
imp 5174 89
imp 2995 1810
all 5176
all 5177
* 3204 5
s 5179
= 665 5180
imp 5181 89
all 5182
imp 5183 89
* 1 5180
+ 5185 112
= 17 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5184 5191
imp 5192 89
imp 5193 89
imp 5178 5194
imp 5195 89
imp 5196 89
imp 733 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
s 3744
+ 5206 1
= 5207 5
imp 5208 89
all 5209
imp 5210 89
imp 5205 5211
all 5212
imp 997 3568
all 5214
all 5215
imp 5216 1068
imp 5217 89
imp 5218 89
imp 733 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 1947 3568
all 5228
all 5229
imp 5230 1967
imp 5231 89
imp 5232 89
imp 733 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 4801
imp 5227 5242
all 5243
all 5244
imp 5213 5245
imp 2587 5246
imp 5175 5247
all 5248
* 3290 2350
s 5250
= 665 5251
imp 5252 89
all 5253
imp 5254 89
* 1 5251
+ 5256 112
= 2918 5257
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 5255 5262
imp 5263 89
* 3290 2248
s 5265
= 169 5266
imp 5267 89
all 5268
imp 5269 89
* 1 5266
+ 5271 17
= 2236 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5270 5277
imp 5278 89
* 3290 2265
s 5280
= 7 5281
imp 5282 89
all 5283
imp 5284 89
* 1 5281
+ 5286 5
= 2241 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5285 5292
imp 5293 89
imp 5294 89
imp 5279 5295
imp 5296 89
imp 5297 89
imp 5264 5298
imp 5299 89
imp 3538 1013
all 5301
all 5302
* 2451 5
s 5304
= 665 5305
imp 5306 89
all 5307
imp 5308 89
* 1 5305
+ 5310 112
= 17 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5309 5316
imp 5317 89
imp 5318 89
imp 5303 5319
imp 5320 89
imp 5321 89
imp 733 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
s 3961
+ 5331 1
= 5332 5
imp 5333 89
all 5334
imp 5335 89
imp 5330 5336
all 5337
imp 2483 4858
imp 2469 5339
all 5340
all 5341
imp 5338 5342
imp 1912 5343
imp 5300 5344
all 5345
all 5346
= 2611 2236
imp 5348 89
all 5349
imp 5350 89
= 2611 1761
imp 5352 89
all 5353
imp 5354 89
= 4246 1706
imp 5356 89
all 5357
imp 5358 89
+ 1706 1
= 5360 5
imp 5361 89
all 5362
imp 5363 89
= 4246 5
imp 5365 89
all 5366
imp 5367 89
imp 5364 5368
imp 5359 5369
= 4435 17
imp 5371 89
all 5372
imp 5373 89
= 4435 5
imp 5375 89
all 5376
imp 5377 89
imp 108 5378
imp 5374 5379
all 5380
spec 125 512 3033
spec 5381 867 5382
spec 5370 2248 5383
spec 102 512 3033
mp 5355 5384 5385
mp 2240 5386 3033
mp 5351 3033 5387
spec 5347 17 5388
spec 5249 5 5389
spec 5124 1 5390
mp 3385 5391 3033
refl 17
law 5393
subst 1555 17 3781 3033 5394
= 7 1402
imp 5396 89
all 5397
imp 5398 89
* 51 51
spec 56 51 3033
= 216 51
imp 5402 89
all 5403
imp 5404 89
s 5400
+ 5406 1
= 5407 4088
imp 5408 89
all 5409
imp 5410 89
imp 229 5411
imp 5405 5412
imp 4017 5413
* 51 17
s 5415
+ 5416 1
= 5417 4256
imp 5418 89
all 5419
imp 5420 89
imp 108 5421
imp 225 5422
imp 2906 5423
all 5424
= 5417 148
imp 5426 89
all 5427
imp 5428 89
imp 108 5429
imp 225 5430
imp 1912 5431
all 5432
all 5433
spec 793 51 3033
spec 5434 364 5435
spec 5425 51 5436
spec 5414 364 5437
mp 4005 5438 3033
spec 220 0 3033
mp 5405 5439 5440
spec 3322 364 3327
spec 102 51 3033
mp 3316 5442 5443
mp 4005 5444 3033
mp 2733 5441 5445
subst 5399 5400 51 5401 5446
subst 3320 3781 17 5395 5447
mp 1912 5392 5448
imp 3238 938
all 5450
all 5451
imp 5452 5070
imp 5453 89
imp 5454 89
imp 733 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 5087
all 5464
= 2750 2350
imp 5466 89
all 5467
imp 5468 89
+ 2241 51
= 169 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 3568
all 5475
all 5476
+ 1674 51
s 5478
* 5479 5
s 5480
= 665 5481
imp 5482 89
all 5483
imp 5484 89
* 1 5481
+ 5486 112
= 17 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5485 5492
imp 5493 89
imp 5494 89
imp 5477 5495
imp 5496 89
imp 5497 89
imp 733 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 4998
all 5507
imp 1363 3672
all 5509
all 5510
imp 5511 1384
imp 5512 89
imp 5513 89
imp 733 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 5087
all 5523
= 2611 2918
imp 5525 89
all 5526
imp 5527 89
imp 683 3860
all 5529
all 5530
imp 5531 855
imp 5532 89
imp 5533 89
imp 733 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 5087
all 5543
imp 5528 5544
imp 5524 5545
imp 4017 5546
imp 1395 5211
all 5548
= 25 3616
imp 5550 89
all 5551
imp 5552 89
imp 1432 5211
all 5554
imp 5553 5555
imp 5549 5556
imp 1358 5557
all 5558
spec 1439 2236 3033
spec 5559 364 5560
spec 5547 512 5561
mp 4005 5562 3033
= 169 3204
imp 5564 89
all 5565
imp 5566 89
imp 5567 3568
all 5568
all 5569
s 3290
* 5571 5
s 5572
= 665 5573
imp 5574 89
all 5575
imp 5576 89
* 1 5573
+ 5578 112
= 17 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5577 5584
imp 5585 89
imp 5586 89
imp 5570 5587
imp 5588 89
imp 5589 89
imp 733 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
= 169 2451
imp 5599 89
all 5600
imp 5601 89
imp 5602 3672
all 5603
all 5604
s 3262
* 5606 5
s 5607
= 665 5608
imp 5609 89
all 5610
imp 5611 89
* 1 5608
+ 5613 112
= 17 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5612 5619
imp 5620 89
imp 5621 89
imp 5605 5622
imp 5623 89
imp 5624 89
imp 733 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 5087
spec 5634 1 3033
imp 511 3672
all 5636
all 5637
* 283 5
s 5639
= 562 5640
imp 5641 89
all 5642
imp 5643 89
* 1 5640
+ 5645 127
= 17 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5644 5651
imp 5652 89
imp 5653 89
imp 5638 5654
imp 5655 89
imp 5656 89
imp 733 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
+ 519 51
+ 690 51
= 5667 1
+ 51 519
= 1 1706
= 1706 1
+ 1 690
= 4246 5672
spec 15 519 3033
spec 5673 51 5674
= 1 5667
+ 519 0
s 5677
+ 690 0
s 5679
= 5680 193
add0 519
law 5682
refl 5678
law 5684
subst 5681 5677 519 5683 5685
addS 519 0
law 5687
subst 5668 5678 1761 5686 5688
refl 5666
law 5690
subst 5676 5666 1761 5689 5691
subst 5671 5666 5669 5675 5692
refl 1761
law 5694
subst 5670 1761 5669 5693 5695
subst 5668 5669 1761 5696 5675
subst 5665 5666 1761 5697 3033
mp 5598 5635 5698
intro 5699
gen 5700
mp 5508 5563 5701
= 2750 867
imp 5703 89
all 5704
imp 5705 89
imp 1766 2615
imp 5355 5707
= 4246 17
imp 5709 89
all 5710
imp 5711 89
imp 108 5368
imp 5712 5713
all 5714
spec 125 364 3033
spec 5715 563 5716
spec 5708 2236 5717
spec 102 364 3033
mp 5706 5718 5719
mp 3805 5720 3033
mp 5469 5702 5721
subst 5465 3781 17 5395 5722
mp 5000 5449 5723
subst 4958 17 3781 3033 5724
mp 3908 4926 5725
intro 5726
imp 3643 2922
spec 559 2236 3033
spec 5728 364 5729
mp 3843 5730 3033
mp 3805 5727 5731
mp 3780 3033 5732
intro 5733
subst 3998 112 0 3033 4000
= 3638 519
imp 5736 89
all 5737
imp 5738 89
imp 3610 191
* 2918 5
+ 5741 1
= 5742 519
imp 5743 89
imp 3620 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 3615 5749
imp 5750 89
imp 5740 5751
imp 5752 89
imp 737 3925
all 5754
all 5755
imp 5756 2111
imp 5757 89
imp 5758 89
imp 733 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 1240 3925
all 5768
all 5769
imp 5770 1259
imp 5771 89
imp 5772 89
imp 733 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 4144
imp 5767 5782
all 5783
all 5784
imp 5753 5785
imp 5739 5786
imp 4013 5787
= 3766 17
imp 5789 89
all 5790
imp 5791 89
imp 3738 191
* 3616 5
+ 5794 1
= 5795 17
imp 5796 89
imp 3748 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 3743 5802
imp 5803 89
imp 5793 5804
imp 5805 89
imp 2864 4328
imp 2850 5807
all 5808
all 5809
imp 5806 5810
imp 5792 5811
imp 4157 5812
all 5813
spec 2901 2236 3033
spec 5814 364 5815
spec 5788 127 5816
mp 4009 5817 3033
mp 3786 5818 3033
mp 3797 5819 3033
subst 3997 0 112 5735 5820
intro 5821
mp 1482 3033 3033
intro 5823
intro 5824
mp 3799 3033 5825
intro 5826
dne 5827
mp 1482 5822 5828
intro 5829
mp 3797 3033 3033
intro 5831
intro 5832
mp 3799 3033 5833
intro 5834
dne 5835
mp 3797 5830 5836
intro 5837
mp 3786 3033 3033
mp 3800 5838 5839
mp 3780 3033 5840
intro 5841
mp 3843 5734 5842
intro 5843
dne 5844
intro 5845
mp 3836 3033 3033
intro 5847
intro 5848
mp 3838 3033 5849
intro 5850
dne 5851
mp 3836 5846 5852
intro 5853
mp 3801 3033 3033
intro 5855
intro 5856
mp 3838 3033 5857
intro 5858
dne 5859
mp 3801 5854 5860
intro 5861
mp 3839 3033 3033
intro 5863
intro 5864
mp 3841 3033 5865
intro 5866
dne 5867
mp 3839 5862 5868
intro 5869
mp 3782 3033 3033
intro 5871
intro 5872
mp 3841 3033 5873
intro 5874
dne 5875
mp 3782 5870 5876
intro 5877
= 1997 2298
imp 5879 89
all 5880
imp 5881 89
+ 2303 512
= 2248 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5882 5888
imp 5889 89
= 2258 2313
imp 5891 89
all 5892
imp 5893 89
+ 2318 364
= 2265 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5894 5900
imp 5901 89
= 562 2328
imp 5903 89
all 5904
imp 5905 89
+ 2333 127
= 801 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5906 5912
imp 5913 89
imp 5914 89
imp 5902 5915
imp 5916 89
imp 5917 89
imp 5890 5918
imp 5919 89
= 5360 2350
imp 5921 89
all 5922
imp 5923 89
= 169 5032
imp 5925 89
all 5926
imp 5927 89
+ 5037 17
= 1674 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5928 5934
imp 5935 89
imp 5936 89
imp 5030 5937
imp 5938 89
imp 5939 89
imp 5015 5940
imp 5941 89
* 3710 2248
s 5943
= 1762 5944
imp 5945 89
all 5946
imp 5947 89
* 1 5944
+ 5949 519
= 2236 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 5948 5955
imp 5956 89
* 3710 2265
s 5958
= 1997 5959
imp 5960 89
all 5961
imp 5962 89
* 1 5959
+ 5964 512
= 2241 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5963 5970
imp 5971 89
* 3710 801
s 5973
= 7 5974
imp 5975 89
all 5976
imp 5977 89
* 1 5974
+ 5979 5
= 1674 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5978 5985
imp 5986 89
imp 5987 89
imp 5972 5988
imp 5989 89
imp 5990 89
imp 5957 5991
imp 5992 89
* 512 512
= 112 5994
= 3622 519
imp 5996 89
imp 3620 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 3615 6002
imp 6003 89
imp 3611 6004
imp 6005 89
imp 6006 192
imp 6007 89
imp 5739 6008
= 1762 2918
imp 6010 89
all 6011
imp 6012 89
= 364 17
= 1 1245
imp 6015 89
imp 6014 6016
imp 6017 89
imp 4721 6018
imp 2588 2728
* 519 512
+ 6021 1
= 6022 112
imp 6023 89
imp 2597 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 2593 6029
imp 6030 89
imp 6020 6031
imp 6032 89
= 1 1244
imp 6034 89
imp 6033 6035
imp 6036 89
imp 4086 6037
imp 6038 89
imp 6019 6039
imp 6040 89
imp 6013 6041
imp 6042 89
imp 6009 6043
imp 6044 89
imp 6045 89
imp 5995 6046
imp 6047 89
imp 5993 6048
imp 5942 6049
imp 5924 6050
+ 3092 1
= 6052 2918
imp 6053 89
all 6054
imp 6055 89
= 562 5141
imp 6057 89
all 6058
imp 6059 89
+ 5146 127
= 2248 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6060 6066
imp 6067 89
= 665 5156
imp 6069 89
all 6070
imp 6071 89
+ 5161 112
= 2265 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6072 6078
imp 6079 89
imp 6080 89
imp 6068 6081
imp 6082 89
imp 6083 89
imp 5139 6084
imp 6085 89
s 3092
* 6087 2236
s 6088
= 5360 6089
imp 6090 89
all 6091
imp 6092 89
* 1 6089
+ 6094 690
= 2350 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6093 6100
imp 6101 89
* 6087 2241
s 6103
= 169 6104
imp 6105 89
all 6106
imp 6107 89
* 1 6104
+ 6109 17
= 2248 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6108 6115
imp 6116 89
* 6087 1674
s 6118
= 7 6119
imp 6120 89
all 6121
imp 6122 89
* 1 6119
+ 6124 5
= 2265 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6123 6130
imp 6131 89
imp 6132 89
imp 6117 6133
imp 6134 89
imp 6135 89
imp 6102 6136
imp 6137 89
= 127 1402
= 3766 690
imp 6140 89
all 6141
imp 6142 89
imp 3738 1447
* 3616 17
+ 6145 1
= 6146 690
imp 6147 89
imp 3748 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 3743 6153
imp 6154 89
imp 6144 6155
imp 6156 89
imp 6157 192
imp 6158 89
imp 6143 6159
= 5360 3616
imp 6161 89
all 6162
imp 6163 89
= 562 690
imp 6165 89
all 6166
imp 6167 89
= 5 112
* 717 17
s 6170
= 1 6171
imp 6172 89
imp 6169 6173
imp 6174 89
imp 6168 6175
imp 3955 1447
* 690 17
+ 6178 1
= 6179 127
imp 6180 89
imp 4255 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 2169 6186
imp 6187 89
imp 6177 6188
imp 6189 89
= 1 6170
imp 6191 89
imp 6190 6192
imp 6193 89
imp 4250 6194
imp 6195 89
imp 6176 6196
imp 6197 89
imp 6164 6198
imp 6199 89
imp 6160 6200
imp 6201 89
imp 6202 89
imp 6139 6203
imp 6204 89
imp 6138 6205
imp 6086 6206
imp 6056 6207
all 6208
+ 3290 1
= 6210 3616
imp 6211 89
all 6212
imp 6213 89
= 1997 5251
imp 6215 89
all 6216
imp 6217 89
+ 5256 512
= 2918 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6218 6224
imp 6225 89
= 2258 5266
imp 6227 89
all 6228
imp 6229 89
+ 5271 364
= 2236 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6230 6236
imp 6237 89
= 562 5281
imp 6239 89
all 6240
imp 6241 89
+ 5286 127
= 2241 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6242 6248
imp 6249 89
imp 6250 89
imp 6238 6251
imp 6252 89
imp 6253 89
imp 6226 6254
imp 6255 89
* 5571 2350
s 6257
= 665 6258
imp 6259 89
all 6260
imp 6261 89
* 1 6258
+ 6263 112
= 2918 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6262 6269
imp 6270 89
* 5571 2248
s 6272
= 169 6273
imp 6274 89
all 6275
imp 6276 89
* 1 6273
+ 6278 17
= 2236 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6277 6284
imp 6285 89
* 5571 2265
s 6287
= 7 6288
imp 6289 89
all 6290
imp 6291 89
* 1 6288
+ 6293 5
= 2241 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6292 6299
imp 6300 89
imp 6301 89
imp 6286 6302
imp 6303 89
imp 6304 89
imp 6271 6305
imp 6306 89
= 3983 112
imp 6308 89
all 6309
imp 6310 89
imp 3954 1447
* 3744 17
+ 6313 1
= 6314 112
imp 6315 89
imp 3965 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 3960 6321
imp 6322 89
imp 6312 6323
imp 6324 89
imp 6325 192
imp 6326 89
imp 6311 6327
= 665 3744
imp 6329 89
all 6330
imp 6331 89
imp 6332 2951
imp 6333 89
imp 6328 6334
imp 6335 89
imp 6336 89
imp 2349 6337
imp 6338 89
imp 6307 6339
imp 6256 6340
imp 6214 6341
all 6342
all 6343
= 3263 3744
imp 6345 89
all 6346
imp 6347 89
* 3262 2918
s 6349
= 1762 6350
imp 6351 89
all 6352
imp 6353 89
* 1 6350
+ 6355 519
= 3616 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6354 6361
imp 6362 89
* 3262 2236
s 6364
= 1997 6365
imp 6366 89
all 6367
imp 6368 89
* 1 6365
+ 6370 512
= 2350 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6369 6376
imp 6377 89
* 3262 2241
s 6379
= 562 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 127
= 2248 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
imp 6393 89
imp 6378 6394
imp 6395 89
imp 6396 89
imp 6363 6397
imp 6398 89
* 5606 2918
s 6400
= 665 6401
imp 6402 89
all 6403
imp 6404 89
* 1 6401
+ 6406 112
= 3616 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6405 6412
imp 6413 89
* 5606 2236
s 6415
= 169 6416
imp 6417 89
all 6418
imp 6419 89
* 1 6416
+ 6421 17
= 2350 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6420 6427
imp 6428 89
* 5606 2241
s 6430
= 7 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 5
= 2248 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
imp 6444 89
imp 6429 6445
imp 6446 89
imp 6447 89
imp 6414 6448
imp 6449 89
= 512 2348
= 4231 112
imp 6452 89
all 6453
imp 6454 89
imp 4203 1447
* 3961 17
+ 6457 1
= 6458 112
imp 6459 89
imp 4213 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 4208 6465
imp 6466 89
imp 6456 6467
imp 6468 89
imp 6469 192
imp 6470 89
imp 6455 6471
= 665 3961
imp 6473 89
all 6474
imp 6475 89
= 1997 112
imp 6477 89
all 6478
imp 6479 89
= 5 364
imp 6481 2393
imp 6482 89
imp 6480 6483
= 113 512
imp 6485 89
all 6486
imp 6487 89
= 1453 512
imp 6489 89
imp 1452 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 493 6495
imp 6496 89
imp 1448 6497
imp 6498 89
imp 6499 2372
imp 6500 89
imp 6488 6501
imp 6502 89
imp 6484 6503
imp 6504 89
imp 6476 6505
imp 6506 89
imp 6472 6507
imp 6508 89
imp 6509 89
imp 6451 6510
imp 6511 89
imp 6450 6512
imp 6399 6513
imp 6348 6514
all 6515
all 6516
all 6517
= 3205 3961
imp 6519 89
all 6520
imp 6521 89
* 3204 3616
s 6523
= 5360 6524
imp 6525 89
all 6526
imp 6527 89
* 1 6524
+ 6529 690
= 3744 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6528 6535
imp 6536 89
* 3204 2350
s 6538
= 2258 6539
imp 6540 89
all 6541
imp 6542 89
* 1 6539
+ 6544 364
= 2918 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6543 6550
imp 6551 89
* 3204 2248
s 6553
= 562 6554
imp 6555 89
all 6556
imp 6557 89
* 1 6554
+ 6559 127
= 2236 6560
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 6558 6565
imp 6566 89
imp 6567 89
imp 6552 6568
imp 6569 89
imp 6570 89
imp 6537 6571
imp 6572 89
s 3204
* 6574 3616
s 6575
= 665 6576
imp 6577 89
all 6578
imp 6579 89
* 1 6576
+ 6581 112
= 3744 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6580 6587
imp 6588 89
* 6574 2350
s 6590
= 169 6591
imp 6592 89
all 6593
imp 6594 89
* 1 6591
+ 6596 17
= 2918 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6595 6602
imp 6603 89
* 6574 2248
s 6605
= 7 6606
imp 6607 89
all 6608
imp 6609 89
* 1 6606
+ 6611 5
= 2236 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6610 6617
imp 6618 89
imp 6619 89
imp 6604 6620
imp 6621 89
imp 6622 89
imp 6589 6623
imp 6624 89
= 519 2348
= 4420 112
imp 6627 89
all 6628
imp 6629 89
imp 4392 1447
* 4209 17
+ 6632 1
= 6633 112
imp 6634 89
imp 4402 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 4397 6640
imp 6641 89
imp 6631 6642
imp 6643 89
imp 6644 192
imp 6645 89
imp 6630 6646
= 665 4209
imp 6648 89
all 6649
imp 6650 89
imp 6651 2951
imp 6652 89
imp 6647 6653
imp 6654 89
imp 6655 89
imp 6626 6656
imp 6657 89
imp 6625 6658
imp 6573 6659
imp 6522 6660
all 6661
all 6662
all 6663
all 6664
= 2452 4209
imp 6666 89
all 6667
imp 6668 89
* 2451 3744
s 6670
= 1997 6671
imp 6672 89
all 6673
imp 6674 89
* 1 6671
+ 6676 512
= 3961 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6675 6682
imp 6683 89
* 2451 2918
s 6685
= 2258 6686
imp 6687 89
all 6688
imp 6689 89
* 1 6686
+ 6691 364
= 3616 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 6690 6697
imp 6698 89
* 2451 2236
s 6700
= 562 6701
imp 6702 89
all 6703
imp 6704 89
* 1 6701
+ 6706 127
= 2350 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6705 6712
imp 6713 89
imp 6714 89
imp 6699 6715
imp 6716 89
imp 6717 89
imp 6684 6718
imp 6719 89
s 2451
* 6721 3744
s 6722
= 665 6723
imp 6724 89
all 6725
imp 6726 89
* 1 6723
+ 6728 112
= 3961 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6727 6734
imp 6735 89
* 6721 2918
s 6737
= 169 6738
imp 6739 89
all 6740
imp 6741 89
* 1 6738
+ 6743 17
= 3616 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6742 6749
imp 6750 89
* 6721 2236
s 6752
= 7 6753
imp 6754 89
all 6755
imp 6756 89
* 1 6753
+ 6758 5
= 2350 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6757 6764
imp 6765 89
imp 6766 89
imp 6751 6767
imp 6768 89
imp 6769 89
imp 6736 6770
imp 6771 89
= 4566 112
imp 6773 89
all 6774
imp 6775 89
imp 4538 1447
* 4398 17
+ 6778 1
= 6779 112
imp 6780 89
imp 4548 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 4543 6786
imp 6787 89
imp 6777 6788
imp 6789 89
imp 6790 192
imp 6791 89
imp 6776 6792
= 665 4398
imp 6794 89
all 6795
imp 6796 89
imp 6797 2951
imp 6798 89
imp 6793 6799
imp 6800 89
imp 6801 89
imp 2349 6802
imp 6803 89
imp 6772 6804
imp 6720 6805
imp 6669 6806
all 6807
all 6808
all 6809
all 6810
all 6811
= 1762 4398
imp 6813 89
all 6814
imp 6815 89
* 1761 3961
s 6817
= 1997 6818
imp 6819 89
all 6820
imp 6821 89
* 1 6818
+ 6823 512
= 4209 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 6822 6829
imp 6830 89
* 1761 3616
s 6832
= 2258 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 364
= 3744 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
* 1761 2350
s 6847
= 562 6848
imp 6849 89
all 6850
imp 6851 89
* 1 6848
+ 6853 127
= 2918 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 6852 6859
imp 6860 89
imp 6861 89
imp 6846 6862
imp 6863 89
imp 6864 89
imp 6831 6865
imp 6866 89
* 2296 3961
s 6868
= 665 6869
imp 6870 89
all 6871
imp 6872 89
* 1 6869
+ 6874 112
= 4209 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6873 6880
imp 6881 89
* 2296 3616
s 6883
= 169 6884
imp 6885 89
all 6886
imp 6887 89
* 1 6884
+ 6889 17
= 3744 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6888 6895
imp 6896 89
* 2296 2350
s 6898
= 7 6899
imp 6900 89
all 6901
imp 6902 89
* 1 6899
+ 6904 5
= 2918 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6903 6910
imp 6911 89
imp 6912 89
imp 6897 6913
imp 6914 89
imp 6915 89
imp 6882 6916
imp 6917 89
+ 4544 1
= 6919 112
imp 6920 89
all 6921
imp 6922 89
= 4398 0
imp 6924 1447
= 216 4544
imp 6926 89
all 6927
imp 6928 89
v n23
= 7 6930
imp 6931 89
all 6932
imp 6933 89
* 4544 17
+ 6935 1
= 6936 112
imp 6937 89
imp 6934 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6929 6943
imp 6944 89
imp 6925 6945
imp 6946 89
imp 6947 192
imp 6948 89
imp 6923 6949
= 665 4544
imp 6951 89
all 6952
imp 6953 89
imp 6954 2951
imp 6955 89
imp 6950 6956
imp 6957 89
imp 6958 89
imp 2349 6959
imp 6960 89
imp 6918 6961
imp 6867 6962
imp 6816 6963
all 6964
all 6965
all 6966
all 6967
all 6968
all 6969
spec 6970 512 3033
spec 6812 17 6971
spec 6665 5 6972
spec 6518 1 6973
spec 6344 364 6974
spec 6209 127 6975
spec 6051 112 6976
mp 2240 6977 3033
mp 3385 6978 3033
mp 5920 6979 3033
mp 3842 5878 6980
mp 3780 3033 6981
intro 6982
gen 6983
mp 3387 3033 6984
intro 6985
dne 6986
mp 3652 3033 6987
intro 6988
gen 6989
mp 3390 3033 6990
intro 6991
dne 6992
mp 3552 3033 6993
intro 6994
gen 6995
mp 3393 3492 6996
intro 6997
dne 6998
intro 6999
intro 7000
intro 7001
gen 7002
gen 7003
gen 7004
intro 7005
intro 7006
gen 7007
mp 3137 3343 7008
intro 7009
intro 7010
intro 7011
gen 7012
gen 7013
gen 7014
gen 7015
gen 7016
gen 7017
gen 7018
gen 7019
mp 3029 3040 7020
intro 7021
= 2738 17
imp 7023 89
imp 2737 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 2733 7029
imp 7030 89
imp 2729 7031
imp 7032 89
imp 3482 89
imp 2869 7034
imp 7035 89
imp 7036 89
imp 7033 7037
imp 7038 89
imp 2839 761
imp 7040 89
imp 7041 89
imp 733 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 737 1101
all 7051
all 7052
imp 7053 761
imp 7054 89
imp 7055 89
imp 733 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7053 954
imp 7065 89
imp 7066 89
imp 733 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
= 51 1
imp 7075 7076
imp 7064 7077
imp 737 1810
all 7079
all 7080
imp 7081 2111
imp 7082 89
imp 7083 89
imp 733 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7081 954
imp 7093 89
imp 7094 89
imp 733 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 104
imp 7092 7104
all 7105
imp 5216 1032
imp 7107 89
imp 7108 89
imp 733 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 104
imp 5227 7118
all 7119
all 7120
spec 1084 112 3033
spec 7121 0 7122
spec 7106 51 7123
spec 7078 5 7124
spec 772 112 3033
mp 7050 7125 7126
mp 2850 7127 3033
imp 4005 2755
imp 7129 89
imp 7130 89
imp 2749 7131
imp 7132 89
= 1997 1245
imp 7134 89
all 7135
imp 7136 89
+ 1250 512
= 17 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7137 7143
imp 7144 89
imp 7145 89
imp 2853 7146
imp 7147 89
imp 7148 89
imp 733 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 1240 1101
all 7158
all 7159
= 1762 1245
imp 7161 89
all 7162
imp 7163 89
+ 1250 519
= 17 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7164 7170
imp 7171 89
imp 7172 89
imp 7160 7173
imp 7174 89
imp 7175 89
imp 733 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7160 1259
imp 7185 89
imp 7186 89
imp 733 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
= 127 1
imp 7195 7196
imp 7184 7197
imp 1240 1810
all 7199
all 7200
= 562 1245
imp 7202 89
all 7203
imp 7204 89
+ 1250 127
= 17 7206
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 7205 7211
imp 7212 89
imp 7213 89
imp 7201 7214
imp 7215 89
imp 7216 89
imp 733 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7201 1259
imp 7226 89
imp 7227 89
imp 733 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 104
imp 7225 7237
all 7238
spec 7121 51 7122
spec 7239 112 7240
spec 7198 1 7241
spec 1270 112 3033
mp 7157 7242 7243
mp 2864 7244 3033
= 2882 127
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 2587 7250
imp 7251 89
= 2870 127
imp 7253 89
imp 2869 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 1227 7259
imp 7260 89
imp 2865 7261
imp 7262 89
mp 7263 3033 3033
mp 2587 3033 3033
mp 7249 7265 3033
intro 7266
mp 7252 7264 7267
intro 7268
subst 7133 112 1 7245 7269
subst 7039 51 5 7128 7270
intro 7271
intro 7272
gen 7273
gen 7274
intro 7275
intro 7276
intro 7277
gen 7278
gen 7279
gen 7280
mp 2902 7022 7281
intro 7282
* 690 690
* 5 7284
s 7285
+ 7286 1
= 7287 743
imp 7288 89
all 7289
imp 7290 89
+ 748 7285
= 127 7292
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 7291 7297
imp 7298 89
imp 325 7299
imp 683 7300
all 7301
all 7302
imp 7303 855
imp 7304 89
imp 7305 89
imp 733 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 683 1929
all 7317
all 7318
imp 7319 855
imp 7320 89
imp 7321 89
imp 733 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
spec 913 2348 3033
spec 7333 1 7334
imp 1879 2621
imp 1843 7336
all 7337
all 7338
imp 1978 89
all 7340
imp 683 1691
all 7342
all 7343
imp 7344 855
imp 7345 89
imp 7346 89
imp 733 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
spec 913 1323 3033
spec 7358 6 7359
* 717 801
s 7361
= 169 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 3568
all 7367
all 7368
* 2789 5
s 7370
= 562 7371
imp 7372 89
all 7373
imp 7374 89
* 1 7371
+ 7376 127
= 17 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7375 7382
imp 7383 89
imp 7384 89
imp 7369 7385
imp 7386 89
imp 7387 89
imp 733 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
s 7362
= 169 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 3568
all 7402
all 7403
s 2789
* 7405 5
s 7406
= 665 7407
imp 7408 89
all 7409
imp 7410 89
* 1 7407
+ 7412 112
= 17 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7411 7418
imp 7419 89
imp 7420 89
imp 7404 7421
imp 7422 89
imp 7423 89
imp 733 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 3955 2728
+ 1272 1
= 7434 5
imp 7435 89
imp 4255 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 2169 7441
imp 7442 89
imp 7433 7443
imp 7444 89
imp 5368 89
imp 1166 7446
imp 7447 89
imp 7448 89
imp 7445 7449
imp 7450 89
imp 7432 7451
imp 7396 7452
all 7453
all 7454
imp 4440 2588
* 801 519
+ 7457 1
= 7458 17
imp 7459 89
imp 4449 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 4445 7465
imp 7466 89
imp 7456 7467
imp 7468 89
imp 5374 89
imp 4255 7470
imp 7471 89
imp 7472 89
imp 7469 7473
imp 7474 89
* 112 512
* 512 801
s 7477
+ 7478 1
= 7479 7371
imp 7480 89
all 7481
imp 7482 89
+ 7376 7477
= 17 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 7483 7489
imp 7490 89
imp 7491 89
imp 7369 7492
imp 7493 89
imp 7494 89
imp 733 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
* 717 1674
s 7504
= 169 7505
imp 7506 89
all 7507
imp 7508 89
imp 7509 3672
all 7510
all 7511
* 519 1674
s 7513
+ 7514 1
* 1844 5
s 7516
= 7515 7517
imp 7518 89
all 7519
imp 7520 89
* 1 7517
+ 7522 7513
= 17 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7521 7528
imp 7529 89
imp 7530 89
imp 7512 7531
imp 7532 89
imp 7533 89
imp 733 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
= 665 7517
imp 7543 89
all 7544
imp 7545 89
+ 7522 112
= 17 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7546 7552
imp 7553 89
imp 7554 89
imp 7512 7555
imp 7556 89
imp 7557 89
imp 733 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
* 127 519
= 7567 1
imp 7566 7568
imp 7542 7569
* 717 2265
s 7571
= 169 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 3925
all 7577
all 7578
* 7397 5
s 7580
= 562 7581
imp 7582 89
all 7583
imp 7584 89
* 1 7581
+ 7586 127
= 17 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7585 7592
imp 7593 89
imp 7594 89
imp 7579 7595
imp 7596 89
imp 7597 89
imp 733 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
= 665 7581
imp 7607 89
all 7608
imp 7609 89
+ 7586 112
= 17 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7610 7616
imp 7617 89
imp 7618 89
imp 7579 7619
imp 7620 89
imp 7621 89
imp 733 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 104
imp 7606 7631
all 7632
imp 997 4284
all 7634
all 7635
imp 7636 1068
imp 7637 89
imp 7638 89
imp 733 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7636 1032
imp 7648 89
imp 7649 89
imp 733 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 104
imp 7647 7659
all 7660
all 7661
* 717 127
s 7663
spec 1084 512 3033
spec 7662 7664 7665
spec 7633 7476 7666
spec 7570 5 7667
= 169 7361
imp 7669 89
all 7670
imp 7671 89
imp 7672 3568
all 7673
all 7674
* 2049 5
s 7676
= 1997 7677
imp 7678 89
all 7679
imp 7680 89
* 1 7677
+ 7682 512
= 17 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7681 7688
imp 7689 89
imp 7690 89
imp 7675 7691
imp 7692 89
imp 7693 89
imp 733 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
= 169 7504
imp 7703 89
all 7704
imp 7705 89
imp 7706 3672
all 7707
all 7708
* 1790 5
s 7710
= 665 7711
imp 7712 89
all 7713
imp 7714 89
* 1 7711
+ 7716 112
= 17 7717
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 7715 7722
imp 7723 89
imp 7724 89
imp 7709 7725
imp 7726 89
imp 7727 89
imp 733 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
* 112 1674
s 7737
+ 7738 1
= 7739 7517
imp 7740 89
all 7741
imp 7742 89
+ 7522 7737
= 17 7744
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 7743 7749
imp 7750 89
imp 7751 89
imp 7512 7752
imp 7753 89
imp 7754 89
imp 733 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7736 7763
imp 683 3925
all 7765
all 7766
imp 7767 855
imp 7768 89
imp 7769 89
imp 733 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 871 3925
all 7779
all 7780
* 112 2265
s 7782
+ 7783 1
= 7784 880
imp 7785 89
all 7786
imp 7787 89
+ 885 7782
= 17 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7788 7794
imp 7795 89
imp 7796 89
imp 7781 7797
imp 7798 89
imp 7799 89
imp 733 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7778 7808
all 7809
spec 908 512 3033
spec 7810 7663 7811
spec 7764 112 7812
* 2265 2265
* 5 7814
s 7815
+ 7816 1
= 7817 743
imp 7818 89
all 7819
imp 7820 89
+ 748 7815
= 127 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 7821 7827
imp 7828 89
imp 325 7829
imp 2420 7830
all 7831
all 7832
= 1997 2425
imp 7834 89
all 7835
imp 7836 89
+ 2430 512
= 17 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 7837 7843
imp 7844 89
imp 7845 89
imp 7833 7846
imp 7847 89
imp 7848 89
imp 733 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 3656 3860
all 7858
all 7859
= 665 3677
imp 7861 89
all 7862
imp 7863 89
+ 3682 112
= 17 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7864 7870
imp 7871 89
imp 7872 89
imp 7860 7873
imp 7874 89
imp 7875 89
imp 733 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 7736
imp 683 4034
all 7886
all 7887
imp 7888 855
imp 7889 89
imp 7890 89
imp 733 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
= 169 1814
imp 7900 89
all 7901
imp 7902 89
imp 7903 3925
all 7904
all 7905
* 7664 5
s 7907
= 665 7908
imp 7909 89
all 7910
imp 7911 89
* 1 7908
+ 7913 112
= 17 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7912 7919
imp 7920 89
imp 7921 89
imp 7906 7922
imp 7923 89
imp 7924 89
imp 733 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7899 7933
all 7934
imp 1319 3568
all 7936
all 7937
s 1913
+ 7939 1
= 7940 1328
imp 7941 89
all 7942
imp 7943 89
+ 1333 1913
= 17 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7944 7950
imp 7951 89
imp 7952 89
imp 7938 7953
imp 7954 89
imp 7955 89
imp 733 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 1319 3672
all 7965
all 7966
= 665 1328
imp 7968 89
all 7969
imp 7970 89
+ 1333 112
= 17 7972
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 7971 7977
imp 7978 89
imp 7979 89
imp 7967 7980
imp 7981 89
imp 7982 89
imp 733 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7903 4284
all 7992
all 7993
imp 7994 7922
imp 7995 89
imp 7996 89
imp 733 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 866 8005
all 8006
all 8007
imp 7991 8008
imp 1276 4478
all 8010
all 8011
imp 8012 1297
imp 8013 89
imp 8014 89
imp 733 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 866 8023
all 8024
all 8025
imp 7778 8026
all 8027
spec 1314 512 3033
spec 8028 717 8029
spec 8009 5994 8030
spec 1353 512 3033
mp 7964 8031 8032
spec 7935 127 8033
spec 7885 112 8034
mp 7857 8035 3033
mp 7702 7813 8036
mp 7503 7668 8037
mp 7396 8038 3033
= 7458 5
imp 8040 89
imp 4449 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 4445 8046
imp 8047 89
imp 7456 8048
imp 8049 89
* 364 690
s 8051
+ 8052 1
= 8053 801
imp 8054 89
all 8055
imp 8056 89
imp 5378 89
imp 8057 8058
imp 8059 89
imp 8060 89
imp 8050 8061
imp 8062 89
= 2258 7407
imp 8064 89
all 8065
imp 8066 89
+ 7412 364
= 17 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8067 8073
imp 8074 89
imp 8075 89
imp 7404 8076
imp 8077 89
imp 8078 89
imp 733 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
s 7505
= 169 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 3672
all 8093
all 8094
s 1844
* 8096 5
s 8097
= 1997 8098
imp 8099 89
all 8100
imp 8101 89
* 1 8098
+ 8103 512
= 17 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8102 8109
imp 8110 89
imp 8111 89
imp 8095 8112
imp 8113 89
imp 8114 89
imp 733 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
= 665 8098
imp 8124 89
all 8125
imp 8126 89
+ 8103 112
= 17 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8127 8133
imp 8134 89
imp 8135 89
imp 8095 8136
imp 8137 89
imp 8138 89
imp 733 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
= 112 1
imp 8147 8148
imp 8123 8149
s 7572
= 169 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 3925
all 8156
all 8157
s 7397
* 8159 5
s 8160
= 562 8161
imp 8162 89
all 8163
imp 8164 89
* 1 8161
+ 8166 127
= 17 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8165 8172
imp 8173 89
imp 8174 89
imp 8158 8175
imp 8176 89
imp 8177 89
imp 733 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
= 665 8161
imp 8187 89
all 8188
imp 8189 89
+ 8166 112
= 17 8191
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8190 8196
imp 8197 89
imp 8198 89
imp 8158 8199
imp 8200 89
imp 8201 89
imp 733 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 104
imp 8186 8211
all 8212
s 7664
spec 7662 8214 7665
spec 8213 17 8215
spec 8150 1 8216
= 1997 5640
imp 8218 89
all 8219
imp 8220 89
+ 5645 512
= 17 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8221 8227
imp 8228 89
imp 8229 89
imp 5638 8230
imp 8231 89
imp 8232 89
imp 733 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
* 717 561
* 717 563
= 8243 1
+ 127 127
+ 51 8245
+ 51 8246
= 1 2057
= 2057 1
+ 8246 51
+ 364 364
+ 51 8251
+ 8252 51
= 8253 1
+ 8245 51
+ 51 8255
+ 8251 51
+ 51 8257
= 8258 216
= 8257 1
+ 51 127
+ 127 8261
+ 364 216
+ 51 2882
= 8263 8264
+ 512 8
+ 5 2750
= 8266 8267
all 8268
spec 34 127 3033
spec 8269 51 8270
spec 8265 127 8271
+ 127 1367
+ 364 51
+ 364 8274
= 8275 2882
+ 1 364
= 2882 8277
spec 15 127 3033
spec 8278 51 8279
refl 8273
law 8281
subst 8276 1367 8261 8280 8282
+ 8251 1
+ 364 2882
= 8284 8285
+ 512 5
+ 8287 1
= 8288 8266
all 8289
spec 23 127 3033
spec 8290 127 8291
spec 8286 51 8292
subst 8260 8273 8262 8283 8293
subst 8260 8262 8246 8272 8294
refl 8256
law 8296
subst 8259 8255 8246 8295 8297
+ 8252 1
+ 51 8284
= 8299 8300
+ 51 5
+ 8302 1
+ 51 8
= 8303 8304
all 8305
spec 23 51 3033
spec 8306 8245 8307
spec 8301 51 8308
subst 8254 8256 8247 8298 8309
s 8246
= 1 8253
+ 8246 0
s 8313
+ 8252 0
s 8315
= 8316 193
add0 8246
law 8318
refl 8314
law 8320
subst 8317 8313 8246 8319 8321
addS 8246 0
law 8323
subst 8254 8314 8311 8322 8324
refl 8250
law 8326
subst 8312 8250 8311 8325 8327
= 2057 193
= 2021 1
s 8245
= 1 8257
+ 8245 0
s 8333
+ 8251 0
s 8335
= 8336 193
add0 8245
law 8338
refl 8334
law 8340
subst 8337 8333 8245 8339 8341
addS 8245 0
law 8343
subst 8260 8334 8331 8342 8344
refl 8255
law 8346
subst 8332 8255 8331 8345 8347
= 2021 193
= 2020 1
+ 51 51
* 8351 127
* 8351 364
= 8353 1
+ 3172 3172
* 51 364
+ 8356 8356
= 8357 1
+ 127 3172
+ 364 8356
= 8360 2882
spec 56 127 3033
refl 8359
law 8363
subst 8361 3172 127 8362 8364
+ 1 8356
= 8357 8366
refl 8355
law 8368
subst 8367 3172 127 8362 8369
subst 8358 8359 8245 8365 8370
* 8351 1
+ 55 55
= 8372 8373
* 8302 1
+ 55 59
= 8375 8376
all 8377
spec 80 51 3033
spec 8378 51 8379
spec 8374 127 8380
subst 8354 8355 8245 8371 8381
* 1 364
= 2020 8383
= 1 8351
= 8351 1
+ 51 0
s 8387
= 8388 193
add0 51
law 8390
refl 8388
law 8392
subst 8389 8387 51 8391 8393
addS 51 0
law 8395
subst 8386 8388 717 8394 8396
refl 8351
law 8398
subst 8385 8351 717 8397 8399
refl 7663
law 8401
subst 8384 717 8351 8400 8402
subst 8350 8352 8245 8382 8403
refl 7664
law 8405
subst 8349 7663 8245 8404 8406
subst 8330 8331 8255 8348 8407
subst 8330 8255 8246 8295 8408
refl 8214
law 8410
subst 8329 7664 8246 8409 8411
subst 8249 8311 8250 8328 8412
subst 8249 8250 8247 8310 8413
subst 8248 8214 8247 8414 8411
* 8351 8261
+ 51 364
* 8351 8417
= 8418 1
+ 8261 8261
+ 8417 8417
= 8421 1
+ 51 8262
+ 364 8417
+ 51 8424
= 8425 216
refl 8423
law 8427
subst 8426 8262 8246 8272 8428
+ 8417 1
= 8430 8264
spec 8306 127 8307
spec 8431 8261 8432
subst 8422 8423 8247 8429 8433
* 51 8261
+ 8435 8435
* 51 8417
+ 8437 8437
= 8438 1
+ 8261 8435
+ 8417 8437
= 8441 8430
= 8437 1
+ 5400 3172
+ 5400 8356
= 8445 1
+ 51 3172
+ 51 8356
= 8448 216
refl 8447
law 8450
subst 8449 3172 127 8362 8451
= 8445 8366
refl 8444
law 8454
subst 8453 5400 51 5401 8455
subst 8446 8447 8261 8452 8456
* 51 216
+ 5400 55
= 8458 8459
* 51 8
+ 719 55
= 8461 8462
all 8463
spec 74 51 3033
spec 8464 51 8465
spec 8460 127 8466
subst 8443 8444 8261 8457 8467
refl 8440
law 8469
subst 8442 8435 8261 8468 8470
+ 1 8437
= 8438 8472
refl 8436
law 8474
subst 8473 8435 8261 8468 8475
subst 8439 8440 8420 8471 8476
spec 8374 8261 8380
subst 8419 8436 8420 8477 8478
subst 8419 8420 8247 8434 8479
* 8351 561
* 8351 563
= 8482 8372
= 563 1
= 1 8274
= 8274 1
+ 127 0
s 8487
+ 364 0
s 8489
= 8490 193
add0 127
law 8492
refl 8488
law 8494
subst 8491 8487 127 8493 8495
addS 127 0
law 8497
subst 8486 8488 561 8496 8498
refl 1367
law 8500
subst 8485 1367 561 8499 8501
subst 8484 1367 8261 8280 8502
refl 8481
law 8504
subst 8483 561 8261 8503 8505
* 1 563
= 8243 8507
refl 8242
law 8509
subst 8508 717 8351 8400 8510
subst 8244 8481 8416 8506 8511
subst 8244 8416 8247 8480 8512
subst 8244 8247 8214 8415 8513
imp 3096 7830
all 8515
all 8516
= 2258 3101
imp 8518 89
all 8519
imp 8520 89
+ 3106 364
= 17 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8521 8527
imp 8528 89
imp 8529 89
imp 8517 8530
imp 8531 89
imp 8532 89
imp 733 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 3706 3860
all 8542
all 8543
imp 8544 3726
imp 8545 89
imp 8546 89
imp 733 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
* 717 3290
= 169 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 3672
all 8561
all 8562
* 717 1706
s 8564
* 8565 5
s 8566
= 665 8567
imp 8568 89
all 8569
imp 8570 89
* 1 8567
+ 8572 112
= 17 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 8571 8578
imp 8579 89
imp 8580 89
imp 8563 8581
imp 8582 89
imp 8583 89
imp 733 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8555 8592
spec 7935 561 8033
spec 8593 17 8594
mp 8541 8595 3033
subst 8241 8242 8214 8514 8596
mp 8087 8217 8597
mp 7432 8598 3033
s 7567
+ 8600 1
= 8601 690
imp 8602 89
all 8603
imp 8604 89
= 4246 112
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8605 8610
imp 8611 89
= 7434 112
imp 8613 89
imp 4255 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 2169 8619
imp 8620 89
imp 7433 8621
imp 8622 89
mp 8623 3033 3033
* 7567 519
s 8625
+ 8626 1
* 690 519
= 8627 8628
imp 8629 89
all 8630
imp 8631 89
* 8051 5
s 8633
+ 8634 1
= 8635 4450
imp 8636 89
all 8637
imp 8638 89
imp 8639 8057
* 7477 5
s 8641
+ 8642 1
= 8643 69
imp 8644 89
all 8645
imp 8646 89
= 7479 17
imp 8648 89
all 8649
imp 8650 89
imp 8647 8651
all 8652
spec 2726 7476 3033
spec 8653 519 8654
spec 8640 512 8655
* 801 690
= 7 8657
imp 8658 89
all 8659
imp 8660 89
* 7476 512
* 7477 801
s 8663
+ 8664 1
= 8665 7407
imp 8666 89
all 8667
imp 8668 89
+ 7412 8663
= 17 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 8669 8675
imp 8676 89
imp 8677 89
imp 7404 8678
imp 8679 89
imp 8680 89
imp 733 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
spec 8150 8662 8216
mp 8087 8690 8597
= 7739 8098
imp 8692 89
all 8693
imp 8694 89
+ 8103 7737
= 17 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
imp 8695 8701
imp 8702 89
imp 8703 89
imp 8095 8704
imp 8705 89
imp 8706 89
imp 733 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 7566 8715
spec 7810 7664 7811
spec 8716 7476 8717
mp 7503 8718 8037
mp 8689 8691 8719
* 690 867
+ 8721 1
= 8722 8628
imp 8723 89
all 8724
imp 8725 89
= 665 8721
imp 8727 89
all 8728
imp 8729 89
* 801 1761
= 562 8731
imp 8732 89
all 8733
imp 8734 89
+ 8731 1
= 8736 5
imp 8737 89
all 8738
imp 8739 89
imp 8740 1399
imp 8735 8741
= 2258 17
imp 8743 89
all 8744
imp 8745 89
imp 108 3476
imp 8746 8747
all 8748
* 519 563
spec 125 168 3033
spec 8749 8750 8751
spec 8742 6021 8752
= 4451 127
imp 8754 89
imp 4449 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 4445 8760
imp 8761 89
imp 4441 8762
imp 8763 89
* 801 6
= 562 8765
imp 8766 89
all 8767
imp 8768 89
imp 8764 8769
imp 4445 8770
= 1441 364
imp 8772 89
imp 423 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 225 8778
imp 8779 89
imp 1634 8780
imp 8781 89
= 2258 1645
imp 8783 89
all 8784
imp 8785 89
imp 8782 8786
imp 225 8787
all 8788
spec 1653 17 3033
spec 8789 519 8790
spec 8771 364 8791
spec 3322 519 3327
mp 3316 8793 5443
mp 2906 8794 3033
mp 2169 8792 8795
mp 8623 8796 3033
mp 8730 8753 8797
= 1997 519
imp 8799 89
all 8800
imp 8801 89
= 4246 690
imp 8803 89
all 8804
imp 8805 89
= 4435 801
imp 8807 89
all 8808
imp 8809 89
= 8736 4450
imp 8811 89
all 8812
imp 8813 89
imp 1766 8814
imp 8810 8815
+ 1674 1
= 8817 1674
imp 8818 89
all 8819
imp 8820 89
* 1674 17
+ 8822 1
* 1674 5
= 8823 8824
imp 8825 89
all 8826
imp 8827 89
imp 108 8828
imp 8821 8829
all 8830
+ 2265 1
= 8832 112
imp 8833 89
all 8834
imp 8835 89
* 2265 17
+ 8837 1
= 8838 148
imp 8839 89
all 8840
imp 8841 89
imp 108 8842
imp 8836 8843
all 8844
all 8845
spec 157 519 3033
spec 8846 519 8847
spec 8831 563 8848
spec 8816 512 8849
spec 92 519 3033
mp 8806 8850 8851
mp 8802 8852 3033
mp 8726 8798 8853
subst 8661 17 8662 8720 8854
mp 8632 8656 8855
mp 8605 3033 8856
mp 8609 8857 3033
intro 8858
mp 8612 8624 8859
intro 8860
subst 8063 17 1 8599 8861
subst 7475 7476 5 8039 8862
intro 8863
intro 8864
gen 8865
gen 8866
intro 8867
mp 2754 3033 3033
intro 8869
intro 8870
mp 2756 3033 8871
intro 8872
dne 8873
mp 2754 8868 8874
intro 8875
intro 4900
intro 8877
mp 2756 3033 8878
intro 8879
dne 8880
mp 683 8876 8881
intro 8882
mp 2757 3033 3033
intro 8884
intro 8885
mp 2759 3033 8886
intro 8887
dne 8888
mp 2757 8883 8889
intro 8890
mp 2749 3033 3033
intro 8892
intro 8893
mp 2759 3033 8894
intro 8895
dne 8896
mp 2749 8891 8897
intro 8898
= 2258 1171
imp 8900 89
all 8901
imp 8902 89
+ 1176 364
= 17 8904
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 8903 8909
imp 8910 89
imp 8911 89
imp 1694 8912
imp 8913 89
imp 8914 89
imp 733 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 4721 2616
imp 8924 89
imp 8925 89
imp 2610 8926
imp 8927 89
imp 1741 8928
imp 8923 8929
imp 7833 3584
imp 8931 89
imp 8932 89
imp 733 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8517 3115
imp 8942 89
imp 8943 89
imp 733 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 7451
imp 8941 8953
all 8954
spec 8955 5 3033
spec 8930 1 8956
mp 1943 8957 3033
mp 1978 8958 3033
mp 2760 8899 8959
mp 7455 3033 8960
intro 8961
gen 8962
mp 7341 7360 8963
intro 8964
dne 8965
mp 7339 3033 8966
intro 8967
gen 8968
mp 7316 7335 8969
intro 8970
dne 8971
intro 8972
intro 8973
intro 8974
intro 8975
gen 8976
gen 8977
gen 8978
gen 8979
mp 2836 7283 8980
intro 8981
imp 375 89
imp 272 423
spec 559 5 3033
spec 8984 17 8985
= 2715 148
imp 8987 89
all 8988
imp 8989 89
spec 181 70 3033
= 1441 148
imp 8992 89
all 8993
imp 8994 89
= 783 348
imp 8996 89
all 8997
imp 8998 89
= 1453 5
imp 9000 89
all 9001
imp 9002 89
= 783 5
imp 9004 89
all 9005
imp 9006 89
imp 9003 9007
imp 8999 9008
= 1126 17
imp 9010 89
all 9011
imp 9012 89
= 1126 5
imp 9014 89
all 9015
imp 9016 89
imp 108 9017
imp 9013 9018
all 9019
spec 125 402 3033
spec 9020 59 9021
spec 9009 70 9022
mp 2719 9023 3033
= 113 127
imp 9025 89
all 9026
imp 9027 89
= 1453 1602
imp 9029 89
all 9030
imp 9031 89
imp 108 9032
imp 9028 9033
= 128 364
imp 9035 89
all 9036
imp 9037 89
* 364 5
= 147 9039
imp 9040 89
all 9041
imp 9042 89
imp 108 9043
imp 9038 9044
all 9045
= 2882 112
imp 9047 89
all 9048
imp 9049 89
* 364 17
+ 9051 1
= 9052 148
imp 9053 89
all 9054
imp 9055 89
imp 108 9056
imp 9050 9057
all 9058
all 9059
spec 157 5 3033
spec 9060 17 9061
spec 9046 1 9062
spec 9034 1 9063
mp 375 9064 3033
spec 92 1 3033
mp 92 9065 9066
mp 8995 9024 9067
mp 8990 8991 9068
intro 9069
mp 8983 8986 9070
intro 9071
gen 9072
gen 9073
gen 9074
mp 2727 8982 9075
intro 9076
imp 1932 1032
imp 9078 89
imp 9079 89
imp 733 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
spec 7358 5 7359
= 562 7677
imp 9092 89
all 9093
imp 9094 89
+ 7682 127
= 17 9096
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
imp 9095 9101
imp 9102 89
imp 9103 89
imp 7675 9104
imp 9105 89
imp 9106 89
imp 733 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
= 665 7371
imp 9116 89
all 9117
imp 9118 89
+ 7376 112
= 17 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 9119 9125
imp 9126 89
imp 9127 89
imp 7369 9128
imp 9129 89
imp 9130 89
imp 733 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 3955 1482
* 690 127
+ 9141 1
= 9142 5
imp 9143 89
imp 4255 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 2169 9149
imp 9150 89
imp 9140 9151
imp 9152 89
imp 9153 7449
imp 9154 89
imp 9139 9155
imp 9115 9156
all 9157
all 9158
imp 1741 89
all 9160
imp 683 7830
all 9162
all 9163
imp 9164 855
imp 9165 89
imp 9166 89
imp 733 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
* 127 127
spec 913 9179 3033
spec 9178 168 9180
= 562 7711
imp 9182 89
all 9183
imp 9184 89
+ 7716 127
= 17 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 9185 9191
imp 9192 89
imp 9193 89
imp 7709 9194
imp 9195 89
imp 9196 89
imp 733 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 4440 1742
* 801 364
+ 9207 1
= 9208 5
imp 9209 89
imp 4449 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 4445 9215
imp 9216 89
imp 9206 9217
imp 9218 89
imp 2420 8058
imp 9220 89
imp 9221 89
imp 9219 9222
imp 9223 89
imp 7566 9224
imp 9205 9225
all 9226
all 9227
= 801 0
imp 9229 2728
= 216 1674
imp 9231 89
all 9232
imp 9233 89
= 7 2265
imp 9235 89
all 9236
imp 9237 89
* 1674 512
+ 9239 1
= 9240 17
imp 9241 89
imp 9238 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9234 9247
imp 9248 89
imp 9230 9249
imp 9250 89
= 8817 17
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 4449 9256
imp 9257 89
imp 9258 89
imp 9251 9259
imp 9260 89
= 1997 7711
imp 9262 89
all 9263
imp 9264 89
+ 7716 512
= 17 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 9265 9271
imp 9272 89
imp 9273 89
imp 7709 9274
imp 9275 89
imp 9276 89
imp 733 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
= 169 7571
imp 9286 89
all 9287
imp 9288 89
imp 9289 3925
all 9290
all 9291
* 7362 5
s 9293
= 1762 9294
imp 9295 89
all 9296
imp 9297 89
* 1 9294
+ 9299 519
= 17 9300
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 9298 9305
imp 9306 89
imp 9307 89
imp 9292 9308
imp 9309 89
imp 9310 89
imp 733 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
= 665 9294
imp 9320 89
all 9321
imp 9322 89
+ 9299 112
= 17 9324
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 9323 9329
imp 9330 89
imp 9331 89
imp 9292 9332
imp 9333 89
imp 9334 89
imp 733 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 7196
imp 9319 9344
* 717 2241
= 169 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 4284
all 9351
all 9352
* 7505 5
s 9354
= 562 9355
imp 9356 89
all 9357
imp 9358 89
* 1 9355
+ 9360 127
= 17 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 9359 9366
imp 9367 89
imp 9368 89
imp 9353 9369
imp 9370 89
imp 9371 89
imp 733 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
= 665 9355
imp 9381 89
all 9382
imp 9383 89
+ 9360 112
= 17 9385
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
imp 9384 9390
imp 9391 89
imp 9392 89
imp 9353 9393
imp 9394 89
imp 9395 89
imp 733 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 104
imp 9380 9405
all 9406
imp 997 4478
all 9408
all 9409
imp 9410 1068
imp 9411 89
imp 9412 89
imp 733 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9410 1032
imp 9422 89
imp 9423 89
imp 733 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 104
imp 9421 9433
all 9434
all 9435
spec 1084 519 3033
spec 9436 2020 9437
spec 9407 112 9438
spec 9345 5 9439
= 1997 3677
imp 9441 89
all 9442
imp 9443 89
+ 3682 512
= 17 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 9444 9450
imp 9451 89
imp 9452 89
imp 7860 9453
imp 9454 89
imp 9455 89
imp 733 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
= 169 2265
imp 9465 89
all 9466
imp 9467 89
imp 9468 4034
all 9469
all 9470
* 3092 5
s 9472
= 665 9473
imp 9474 89
all 9475
imp 9476 89
* 1 9473
+ 9478 112
= 17 9479
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 9477 9484
imp 9485 89
imp 9486 89
imp 9471 9487
imp 9488 89
imp 9489 89
imp 733 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 9343
imp 683 4174
all 9500
all 9501
imp 9502 855
imp 9503 89
imp 9504 89
imp 733 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 8005
all 9514
s 1675
+ 9516 1
= 9517 1328
imp 9518 89
all 9519
imp 9520 89
+ 1333 1675
= 17 9522
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 9521 9527
imp 9528 89
imp 9529 89
imp 7967 9530
imp 9531 89
imp 9532 89
imp 733 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 1319 3925
all 9542
all 9543
imp 9544 7980
imp 9545 89
imp 9546 89
imp 733 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 7903 4478
all 9556
all 9557
imp 9558 7922
imp 9559 89
imp 9560 89
imp 733 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 866 9569
all 9570
all 9571
imp 9555 9572
imp 683 4284
all 9574
all 9575
imp 9576 855
imp 9577 89
imp 9578 89
imp 733 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
* 5 2918
s 9588
+ 9589 1
= 9590 743
imp 9591 89
all 9592
imp 9593 89
+ 748 9588
= 127 9595
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
imp 9594 9600
imp 9601 89
imp 325 9602
imp 1276 9603
all 9604
all 9605
imp 9606 1297
imp 9607 89
imp 9608 89
imp 733 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 866 9617
all 9618
all 9619
imp 9587 9620
all 9621
spec 1314 519 3033
spec 9622 717 9623
spec 9573 1402 9624
spec 1353 519 3033
mp 9541 9625 9626
spec 9515 364 9627
spec 9499 112 9628
mp 9464 9629 3033
mp 9285 9440 9630
mp 9205 9631 3033
= 9240 5
imp 9633 89
imp 9238 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9234 9639
imp 9640 89
imp 9230 9641
imp 9642 89
= 2258 1674
imp 9644 89
all 9645
imp 9646 89
= 8817 5
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
imp 9647 9652
imp 9653 89
imp 9654 89
imp 9643 9655
imp 9656 89
* 112 519
* 512 1674
s 9659
+ 9660 1
= 9661 7517
imp 9662 89
all 9663
imp 9664 89
+ 7522 9659
= 17 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9665 9671
imp 9672 89
imp 9673 89
imp 7512 9674
imp 9675 89
imp 9676 89
imp 733 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
* 519 2265
s 9686
+ 9687 1
= 9688 7581
imp 9689 89
all 9690
imp 9691 89
+ 7586 9686
= 17 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9692 9698
imp 9699 89
imp 9700 89
imp 7579 9701
imp 9702 89
imp 9703 89
imp 733 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
* 127 690
= 9713 1
imp 7630 9714
imp 9712 9715
s 9346
= 169 9717
imp 9718 89
all 9719
imp 9720 89
imp 9721 4284
all 9722
all 9723
* 8088 5
s 9725
= 562 9726
imp 9727 89
all 9728
imp 9729 89
* 1 9726
+ 9731 127
= 17 9732
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 9730 9737
imp 9738 89
imp 9739 89
imp 9724 9740
imp 9741 89
imp 9742 89
imp 733 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
= 665 9726
imp 9752 89
all 9753
imp 9754 89
+ 9731 112
= 17 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 9755 9761
imp 9762 89
imp 9763 89
imp 9724 9764
imp 9765 89
imp 9766 89
imp 733 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9775 104
imp 9751 9776
all 9777
spec 9436 2021 9437
spec 9778 9658 9779
spec 9716 1 9780
= 7784 7581
imp 9782 89
all 9783
imp 9784 89
+ 7586 7782
= 17 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9785 9791
imp 9792 89
imp 9793 89
imp 7579 9794
imp 9795 89
imp 9796 89
imp 733 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9343 9805
imp 871 4284
all 9807
all 9808
* 112 2241
s 9810
+ 9811 1
= 9812 880
imp 9813 89
all 9814
imp 9815 89
+ 885 9810
= 17 9817
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 9816 9822
imp 9823 89
imp 9824 89
imp 9809 9825
imp 9826 89
imp 9827 89
imp 733 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9587 9836
all 9837
spec 908 519 3033
spec 9838 2020 9839
spec 9806 112 9840
mp 9285 9841 9630
mp 9685 9781 9842
mp 7566 9843 3033
= 562 801
imp 9845 89
all 9846
imp 9847 89
= 4435 9713
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 9848 9853
imp 9854 89
= 9208 9713
imp 9856 89
imp 4449 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 4445 9862
imp 9863 89
imp 9206 9864
imp 9865 89
imp 9229 191
+ 8824 1
* 364 801
= 9868 9869
imp 9870 89
imp 9238 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9234 9876
imp 9877 89
imp 9867 9878
imp 9879 89
imp 9880 89
all 9881
= 1441 9659
imp 9883 89
imp 423 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 225 9889
imp 9890 89
imp 1634 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
spec 2537 9658 3033
spec 9896 690 9897
= 9240 9869
imp 9899 89
imp 9238 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9234 9905
imp 9906 89
imp 9230 9907
imp 9908 89
= 1674 0
imp 9910 191
= 7 2241
imp 9912 89
all 9913
imp 9914 89
* 2265 5
+ 9916 1
= 9917 9659
imp 9918 89
imp 9915 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 3272 9924
imp 9925 89
imp 9911 9926
imp 9927 89
= 8657 0
imp 9929 2728
* 1674 801
= 216 9931
imp 9932 89
all 9933
imp 9934 89
* 2265 1674
= 7 9936
imp 9937 89
all 9938
imp 9939 89
* 9931 512
+ 9941 1
= 9942 127
imp 9943 89
imp 9940 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9935 9949
imp 9950 89
imp 9930 9951
imp 9952 89
imp 9929 191
* 9931 5
+ 9955 1
= 9956 127
imp 9957 89
imp 9940 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9935 9963
imp 9964 89
imp 9954 9965
imp 9966 89
= 9931 0
imp 9968 1447
= 216 9936
imp 9970 89
all 9971
imp 9972 89
* 2241 2265
= 7 9974
imp 9975 89
all 9976
imp 9977 89
* 9936 17
+ 9979 1
= 9980 364
imp 9981 89
imp 9978 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9973 9987
imp 9988 89
imp 9969 9989
imp 9990 89
imp 9968 191
* 9936 5
+ 9993 1
= 9994 364
imp 9995 89
imp 9978 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 9973 10001
imp 10002 89
imp 9992 10003
imp 10004 89
imp 10005 104
imp 9991 10006
= 9936 0
imp 10008 1447
= 216 9974
imp 10010 89
all 10011
imp 10012 89
* 2248 2241
= 7 10014
imp 10015 89
all 10016
imp 10017 89
* 9974 17
+ 10019 1
= 10020 512
imp 10021 89
imp 10018 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10013 10027
imp 10028 89
imp 10009 10029
imp 10030 89
imp 10008 191
* 9974 5
+ 10033 1
= 10034 512
imp 10035 89
imp 10018 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 10013 10041
imp 10042 89
imp 10032 10043
imp 10044 89
imp 10045 104
imp 10031 10046
all 10047
= 1453 519
imp 10049 89
imp 1452 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 493 10055
imp 10056 89
imp 1448 10057
imp 10058 89
= 1500 519
imp 10060 89
imp 1452 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 493 10066
imp 10067 89
imp 1499 10068
imp 10069 89
imp 10070 104
imp 10059 10071
all 10072
all 10073
spec 2552 112 3033
spec 10074 8657 10075
spec 10048 1 10076
spec 10007 364 10077
= 9980 5
imp 10079 89
imp 9978 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 9973 10085
imp 10086 89
imp 9969 10087
imp 10088 89
* 9713 690
* 9686 2265
s 10091
+ 10092 1
= 10093 8161
imp 10094 89
all 10095
imp 10096 89
+ 8166 10091
= 17 10098
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 10097 10103
imp 10104 89
imp 10105 89
imp 8158 10106
imp 10107 89
imp 10108 89
imp 733 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
= 1997 8161
imp 10118 89
all 10119
imp 10120 89
+ 8166 512
= 17 10122
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
imp 10121 10127
imp 10128 89
imp 10129 89
imp 8158 10130
imp 10131 89
imp 10132 89
imp 733 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
s 9717
= 169 10142
imp 10143 89
all 10144
imp 10145 89
imp 10146 4284
all 10147
all 10148
s 8088
* 10150 5
s 10151
= 1762 10152
imp 10153 89
all 10154
imp 10155 89
* 1 10152
+ 10157 519
= 17 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 10156 10163
imp 10164 89
imp 10165 89
imp 10149 10166
imp 10167 89
imp 10168 89
imp 733 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
= 665 10152
imp 10178 89
all 10179
imp 10180 89
+ 10157 112
= 17 10182
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 10181 10187
imp 10188 89
imp 10189 89
imp 10149 10190
imp 10191 89
imp 10192 89
imp 733 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 7196
imp 10177 10202
* 717 2248
s 10204
s 10205
= 169 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 4478
all 10211
all 10212
s 8151
* 10214 5
s 10215
= 562 10216
imp 10217 89
all 10218
imp 10219 89
* 1 10216
+ 10221 127
= 17 10222
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 10220 10227
imp 10228 89
imp 10229 89
imp 10213 10230
imp 10231 89
imp 10232 89
imp 733 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
= 665 10216
imp 10242 89
all 10243
imp 10244 89
+ 10221 112
= 17 10246
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
imp 10245 10251
imp 10252 89
imp 10253 89
imp 10213 10254
imp 10255 89
imp 10256 89
imp 733 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 104
imp 10241 10266
all 10267
imp 997 9603
all 10269
all 10270
imp 10271 1068
imp 10272 89
imp 10273 89
imp 733 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10271 1032
imp 10283 89
imp 10284 89
imp 733 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 104
imp 10282 10294
all 10295
all 10296
spec 1084 690 3033
spec 10297 1816 10298
spec 10268 112 10299
spec 10203 10090 10300
imp 511 4284
all 10302
all 10303
= 1762 5640
imp 10305 89
all 10306
imp 10307 89
+ 5645 519
= 17 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10308 10314
imp 10315 89
imp 10316 89
imp 10304 10317
imp 10318 89
imp 10319 89
imp 733 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
* 717 867
* 717 1761
= 10330 1
+ 512 512
+ 51 10332
+ 51 10333
= 1 2789
= 2789 1
+ 10333 51
+ 519 519
+ 51 10338
+ 10339 51
= 10340 1
+ 10332 51
+ 51 10342
+ 10338 51
+ 51 10344
= 10345 216
= 10344 1
+ 51 512
+ 512 10348
+ 519 216
+ 51 2611
= 10350 10351
+ 690 8
+ 5 4246
= 10353 10354
all 10355
spec 34 512 3033
spec 10356 51 10357
spec 10352 512 10358
+ 512 1359
+ 519 5666
= 10361 2611
+ 1 519
= 2611 10363
spec 15 512 3033
spec 10364 51 10365
refl 10360
law 10367
subst 10362 1359 10348 10366 10368
+ 10338 1
+ 519 2611
= 10370 10371
+ 690 5
+ 10373 1
= 10374 10353
all 10375
spec 23 512 3033
spec 10376 512 10377
spec 10372 51 10378
subst 10347 10360 10349 10369 10379
subst 10347 10349 10333 10359 10380
refl 10343
law 10382
subst 10346 10342 10333 10381 10383
+ 10339 1
+ 51 10370
= 10385 10386
spec 8306 10332 8307
spec 10387 51 10388
subst 10341 10343 10334 10384 10389
s 10333
= 1 10340
+ 10333 0
s 10393
+ 10339 0
s 10395
= 10396 193
add0 10333
law 10398
refl 10394
law 10400
subst 10397 10393 10333 10399 10401
addS 10333 0
law 10403
subst 10341 10394 10391 10402 10404
refl 10337
law 10406
subst 10392 10337 10391 10405 10407
= 2789 193
= 2049 1
s 10332
= 1 10344
+ 10332 0
s 10413
+ 10338 0
s 10415
= 10416 193
add0 10332
law 10418
refl 10414
law 10420
subst 10417 10413 10332 10419 10421
addS 10332 0
law 10423
subst 10347 10414 10411 10422 10424
refl 10342
law 10426
subst 10412 10342 10411 10425 10427
= 2049 193
= 2012 1
* 8351 512
* 8351 519
= 10432 1
+ 3157 3157
* 51 519
+ 10435 10435
= 10436 1
+ 512 3157
+ 519 10435
= 10439 2611
spec 56 512 3033
refl 10438
law 10442
subst 10440 3157 512 10441 10443
+ 1 10435
= 10436 10445
refl 10434
law 10447
subst 10446 3157 512 10441 10448
subst 10437 10438 10332 10444 10449
spec 8374 512 8380
subst 10433 10434 10332 10450 10451
* 1 519
= 2012 10453
refl 1814
law 10455
subst 10454 717 8351 8400 10456
subst 10430 10431 10332 10452 10457
refl 1815
law 10459
subst 10429 1814 10332 10458 10460
subst 10410 10411 10342 10428 10461
subst 10410 10342 10333 10381 10462
refl 1816
law 10464
subst 10409 1815 10333 10463 10465
subst 10336 10391 10337 10408 10466
subst 10336 10337 10334 10390 10467
subst 10335 1816 10334 10468 10465
* 8351 10348
* 8351 5669
= 10471 1
+ 10348 10348
+ 5669 5669
= 10474 1
+ 51 10349
+ 519 5669
+ 51 10477
= 10478 216
refl 10476
law 10480
subst 10479 10349 10333 10359 10481
+ 5669 1
= 10483 10351
spec 8306 512 8307
spec 10484 10348 10485
subst 10475 10476 10334 10482 10486
* 51 10348
+ 10488 10488
* 51 5669
+ 10490 10490
= 10491 1
+ 10348 10488
+ 5669 10490
= 10494 10483
= 10490 1
+ 5400 3157
+ 5400 10435
= 10498 1
+ 51 3157
+ 51 10435
= 10501 216
refl 10500
law 10503
subst 10502 3157 512 10441 10504
= 10498 10445
refl 10497
law 10507
subst 10506 5400 51 5401 10508
subst 10499 10500 10348 10505 10509
spec 8460 512 8466
subst 10496 10497 10348 10510 10511
refl 10493
law 10513
subst 10495 10488 10348 10512 10514
+ 1 10490
= 10491 10516
refl 10489
law 10518
subst 10517 10488 10348 10512 10519
subst 10492 10493 10473 10515 10520
spec 8374 10348 8380
subst 10472 10489 10473 10521 10522
subst 10472 10473 10334 10487 10523
* 8351 867
* 8351 1761
= 10526 8372
= 1761 1
= 1 5666
= 5666 1
+ 512 0
s 10531
= 5678 193
add0 512
law 10534
refl 10532
law 10536
subst 10533 10531 512 10535 10537
addS 512 0
law 10539
subst 10530 10532 867 10538 10540
refl 1359
law 10542
subst 10529 1359 867 10541 10543
subst 10528 1359 10348 10366 10544
refl 10525
law 10546
subst 10527 867 10348 10545 10547
* 1 1761
= 10330 10549
refl 10329
law 10551
subst 10550 717 8351 8400 10552
subst 10331 10525 10470 10548 10553
subst 10331 10470 10334 10524 10554
subst 10331 10334 1816 10469 10555
= 169 3262
imp 10557 89
all 10558
imp 10559 89
imp 10560 4034
all 10561
all 10562
* 6087 5
s 10564
= 1997 10565
imp 10566 89
all 10567
imp 10568 89
* 1 10565
+ 10570 512
= 17 10571
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
imp 10569 10576
imp 10577 89
imp 10578 89
imp 10563 10579
imp 10580 89
imp 10581 89
imp 733 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 5567 4174
all 10591
all 10592
imp 10593 5587
imp 10594 89
imp 10595 89
imp 733 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
* 717 3204
= 169 10605
imp 10606 89
all 10607
imp 10608 89
imp 10609 4284
all 10610
all 10611
s 8556
* 10613 5
s 10614
= 665 10615
imp 10616 89
all 10617
imp 10618 89
* 1 10615
+ 10620 112
= 17 10621
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
imp 10619 10626
imp 10627 89
imp 10628 89
imp 10612 10629
imp 10630 89
imp 10631 89
imp 733 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10604 10640
imp 683 4363
all 10642
all 10643
imp 10644 855
imp 10645 89
imp 10646 89
imp 733 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 9569
all 10656
s 7814
+ 10658 1
= 10659 1328
imp 10660 89
all 10661
imp 10662 89
+ 1333 7814
= 17 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 10663 10669
imp 10670 89
imp 10671 89
imp 9544 10672
imp 10673 89
imp 10674 89
imp 733 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 1319 4284
all 10684
all 10685
imp 10686 7980
imp 10687 89
imp 10688 89
imp 733 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 7903 9603
all 10698
all 10699
imp 10700 7922
imp 10701 89
imp 10702 89
imp 733 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 866 10711
all 10712
all 10713
imp 10697 10714
imp 683 4478
all 10716
all 10717
imp 10718 855
imp 10719 89
imp 10720 89
imp 733 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
* 5 3616
s 10730
+ 10731 1
= 10732 743
imp 10733 89
all 10734
imp 10735 89
+ 748 10730
= 127 10737
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 10736 10742
imp 10743 89
imp 325 10744
imp 1276 10745
all 10746
all 10747
imp 10748 1297
imp 10749 89
imp 10750 89
imp 733 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 866 10759
all 10760
all 10761
imp 10729 10762
all 10763
spec 1314 690 3033
spec 10764 717 10765
spec 10715 7284 10766
spec 1353 690 3033
mp 10683 10767 10768
spec 10657 867 10769
spec 10641 112 10770
mp 10590 10771 3033
subst 10328 10329 1816 10556 10772
mp 10141 10301 10773
= 9812 10152
imp 10775 89
all 10776
imp 10777 89
+ 10157 9810
= 17 10779
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 10778 10784
imp 10785 89
imp 10786 89
imp 10149 10787
imp 10788 89
imp 10789 89
imp 733 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 9775 10798
imp 871 4478
all 10800
all 10801
* 112 2248
s 10803
+ 10804 1
= 10805 880
imp 10806 89
all 10807
imp 10808 89
+ 885 10803
= 17 10810
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 10809 10815
imp 10816 89
imp 10817 89
imp 10802 10818
imp 10819 89
imp 10820 89
imp 733 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 10729 10829
all 10830
spec 908 690 3033
spec 10831 1815 10832
spec 10799 9713 10833
= 9812 9726
imp 10835 89
all 10836
imp 10837 89
+ 9731 9810
= 17 10839
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 10838 10844
imp 10845 89
imp 10846 89
imp 9724 10847
imp 10848 89
imp 10849 89
imp 733 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 9404 10858
spec 10831 1814 10832
spec 10859 127 10860
= 1762 9473
imp 10862 89
all 10863
imp 10864 89
+ 9478 519
= 17 10866
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 10865 10871
imp 10872 89
imp 10873 89
imp 9471 10874
imp 10875 89
imp 10876 89
imp 733 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 4962 4174
all 10886
all 10887
imp 10888 4981
imp 10889 89
imp 10890 89
imp 733 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 10899 9404
spec 10657 512 10769
spec 10900 127 10901
mp 10885 10902 3033
mp 9319 10861 10903
mp 9712 10834 10904
mp 10117 10774 10905
subst 3998 112 10090 10906 4000
* 9659 1674
= 9994 10908
imp 10909 89
imp 9978 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 9973 10915
imp 10916 89
imp 9992 10917
imp 10918 89
imp 9928 10919
imp 9234 10920
imp 3272 10921
= 216 2241
imp 10923 89
all 10924
imp 10925 89
= 2265 0
imp 10927 191
= 7 2248
imp 10929 89
all 10930
imp 10931 89
* 2241 5
+ 10933 1
= 10934 9686
imp 10935 89
imp 10932 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 10926 10941
imp 10942 89
imp 10928 10943
imp 10944 89
= 9916 0
imp 10946 191
* 2241 17
= 216 10948
imp 10949 89
all 10950
imp 10951 89
* 2248 112
= 7 10953
imp 10954 89
all 10955
imp 10956 89
* 10948 5
+ 10958 1
* 9686 17
= 10959 10960
imp 10961 89
imp 10957 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 10952 10967
imp 10968 89
imp 10947 10969
imp 10970 89
imp 10945 10971
imp 225 10972
imp 10926 10973
all 10974
* 690 2241
= 1500 10976
imp 10977 89
imp 1452 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 493 10983
imp 10984 89
imp 1499 10985
imp 10986 89
* 10976 17
= 2565 10988
imp 10989 89
imp 2563 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 2559 10995
imp 10996 89
imp 2555 10997
imp 10998 89
imp 10987 10999
imp 225 11000
imp 493 11001
all 11002
all 11003
spec 2582 9713 3033
spec 11004 801 11005
spec 10975 690 11006
spec 10922 1 11007
= 718 1674
imp 11009 89
all 11010
imp 11011 89
spec 3322 801 3327
mp 3316 11013 5443
mp 11012 11014 3033
mp 9234 11008 11015
spec 3322 690 3327
mp 3316 11017 5443
mp 4346 11018 3033
mp 4445 11016 11019
mp 9880 11020 3033
subst 10089 10090 112 10907 11021
mp 9967 10078 11022
imp 4440 2728
* 801 512
+ 11025 1
= 11026 690
imp 11027 89
imp 4449 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 4445 11033
imp 11034 89
imp 11024 11035
imp 11036 89
imp 9229 3955
* 1674 690
+ 11039 1
= 11040 127
imp 11041 89
imp 9238 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 9234 11047
imp 11048 89
imp 11038 11049
imp 11050 89
imp 9910 4440
* 2265 801
+ 11053 1
= 11054 364
imp 11055 89
imp 9915 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 3272 11061
imp 11062 89
imp 11052 11063
imp 11064 89
= 9868 801
imp 11066 89
imp 9238 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 9234 11072
imp 11073 89
imp 9867 11074
imp 11075 89
imp 11076 10005
imp 11065 11077
imp 9234 11078
imp 3272 11079
imp 10927 1447
+ 10948 1
= 11082 512
imp 11083 89
imp 10932 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 10926 11089
imp 11090 89
imp 11081 11091
imp 11092 89
= 9917 17
imp 11094 89
imp 9915 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 3272 11100
imp 11101 89
imp 9911 11102
imp 11103 89
imp 11104 10045
imp 11093 11105
imp 3272 11106
imp 10926 11107
all 11108
imp 3212 1447
* 2248 17
+ 11111 1
= 11112 519
imp 11113 89
imp 3221 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 3217 11119
imp 11120 89
imp 11110 11121
imp 11122 89
= 10948 0
imp 11124 191
= 216 10953
imp 11126 89
all 11127
imp 11128 89
= 7 2979
imp 11130 89
all 11131
imp 11132 89
* 10953 5
+ 11134 1
= 11135 519
imp 11136 89
imp 11133 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11129 11142
imp 11143 89
imp 11125 11144
imp 11145 89
imp 1511 11146
imp 11123 11147
imp 493 11148
imp 3217 11149
all 11150
all 11151
= 147 690
imp 11153 89
imp 1487 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 359 11159
imp 11160 89
imp 1483 11161
imp 11162 89
= 1525 690
imp 11164 89
imp 1523 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 1518 11170
imp 11171 89
imp 1513 11172
imp 11173 89
imp 1511 11174
imp 11163 11175
imp 493 11176
imp 359 11177
all 11178
all 11179
all 11180
spec 1544 112 3033
spec 11181 801 11182
spec 11152 690 11183
spec 11109 519 11184
spec 11080 364 11185
mp 9234 11186 11015
mp 4445 11187 11019
mp 11051 11188 3033
mp 11037 11189 3033
mp 9953 11023 11190
subst 9928 1 364 11191 3033
mp 9909 3033 11192
intro 11193
gen 11194
mp 9882 9898 11195
intro 11196
dne 11197
mp 9866 3033 11198
mp 9848 3033 3033
s 9713
+ 11201 1
= 11202 801
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
s 9869
+ 11208 1
= 11209 5
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
= 8 9869
imp 11215 89
all 11216
imp 11217 89
imp 11214 11218
spec 776 9658 3033
spec 11219 690 11220
s 10090
+ 11222 1
= 11223 10090
imp 11224 89
all 11225
imp 11226 89
* 9658 519
spec 181 11228 3033
+ 8657 1
= 11230 10090
imp 11231 89
all 11232
imp 11233 89
= 11223 8657
imp 11235 89
all 11236
imp 11237 89
* 9869 801
s 11239
+ 11240 1
= 11241 9931
imp 11242 89
all 11243
imp 11244 89
+ 9931 1
= 11246 5
imp 11247 89
all 11248
imp 11249 89
= 11241 5
imp 11251 89
all 11252
imp 11253 89
imp 11250 11254
imp 11245 11255
s 10908
+ 11257 1
= 11258 17
imp 11259 89
all 11260
imp 11261 89
= 11258 5
imp 11263 89
all 11264
imp 11265 89
imp 108 11266
imp 11262 11267
all 11268
s 11228
spec 125 11270 3033
spec 11269 8628 11271
spec 11256 11228 11272
= 11209 1674
imp 11274 89
all 11275
imp 11276 89
= 11241 8824
imp 11278 89
all 11279
imp 11280 89
imp 5378 11281
imp 4445 11282
imp 11277 11283
= 9661 2265
imp 11285 89
all 11286
imp 11287 89
* 9659 17
s 11289
+ 11290 1
= 11291 9916
imp 11292 89
all 11293
imp 11294 89
imp 108 11295
imp 225 11296
imp 11288 11297
all 11298
= 9688 112
imp 11300 89
all 11301
imp 11302 89
s 10960
+ 11304 1
= 11305 148
imp 11306 89
all 11307
imp 11308 89
imp 108 11309
imp 225 11310
imp 11303 11311
all 11312
all 11313
spec 793 9658 3033
spec 11314 690 11315
spec 11299 519 11316
spec 11284 519 11317
mp 11206 11318 3033
mp 2169 11319 8795
mp 8806 11320 8851
mp 11238 11273 11321
= 11258 8098
imp 11323 89
all 11324
imp 11325 89
+ 8103 10908
= 17 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11326 11332
imp 11333 89
imp 11334 89
imp 8095 11335
imp 11336 89
imp 11337 89
imp 733 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
= 2258 8098
imp 11347 89
all 11348
imp 11349 89
+ 8103 364
= 17 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 11350 11356
imp 11357 89
imp 11358 89
imp 8095 11359
imp 11360 89
imp 11361 89
imp 733 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 8210 8148
imp 10141 11371
= 562 10152
imp 11373 89
all 11374
imp 11375 89
+ 10157 127
= 17 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 11376 11382
imp 11383 89
imp 11384 89
imp 10149 11385
imp 11386 89
imp 11387 89
imp 733 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 10201 104
imp 11396 11397
all 11398
spec 9436 2057 9437
spec 11399 17 11400
spec 11372 11228 11401
imp 511 3925
all 11403
all 11404
imp 11405 8230
imp 11406 89
imp 11407 89
imp 733 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
= 10329 1
+ 51 8252
= 1 1816
= 1816 1
= 10337 1
= 10343 216
= 10342 1
+ 512 216
+ 51 2750
= 11424 11425
+ 519 8
+ 5 2611
= 11427 11428
all 11429
spec 34 364 3033
spec 11430 51 11431
spec 11426 364 11432
= 10360 2750
+ 1 512
= 2750 11435
spec 15 364 3033
spec 11436 51 11437
refl 8275
law 11439
subst 11434 8274 8417 11438 11440
+ 10332 1
+ 512 2750
= 11442 11443
+ 519 5
+ 11445 1
= 11446 11427
all 11447
spec 23 364 3033
spec 11448 364 11449
spec 11444 51 11450
subst 11423 8275 8424 11441 11451
subst 11423 8424 8252 11433 11452
refl 8258
law 11454
subst 11422 8257 8252 11453 11455
+ 10333 1
+ 51 11442
= 11457 11458
spec 8306 8251 8307
spec 11459 51 11460
subst 11421 8258 11418 11456 11461
s 8252
= 1 10337
= 10394 193
add0 8252
law 11466
refl 8316
law 11468
subst 11465 8315 8252 11467 11469
addS 8252 0
law 11471
subst 11421 8316 11463 11470 11472
refl 8253
law 11474
subst 11464 8253 11463 11473 11475
= 1816 193
= 1815 1
s 8251
= 1 10342
= 10414 193
add0 8251
law 11482
refl 8336
law 11484
subst 11481 8335 8251 11483 11485
addS 8251 0
law 11487
subst 11423 8336 11479 11486 11488
refl 8257
law 11490
subst 11480 8257 11479 11489 11491
= 1815 193
= 1814 1
= 10431 1
= 10434 1
= 10438 2750
spec 56 364 3033
refl 8360
law 11499
subst 11497 8356 364 11498 11500
+ 1 3157
= 10434 11502
refl 8357
law 11504
subst 11503 8356 364 11498 11505
subst 11496 8360 8251 11501 11506
spec 8374 364 8380
subst 11495 8357 8251 11507 11508
* 1 512
= 1814 11510
refl 2020
law 11512
subst 11511 717 8351 8400 11513
subst 11494 8353 8251 11509 11514
refl 2021
law 11516
subst 11493 2020 8251 11515 11517
subst 11478 11479 8257 11492 11518
subst 11478 8257 8252 11453 11519
refl 2057
law 11521
subst 11477 2021 8252 11520 11522
subst 11420 11463 8253 11476 11523
subst 11420 8253 11418 11462 11524
subst 11419 2057 11418 11525 11522
= 10470 1
= 10473 1
= 10476 216
refl 8425
law 11530
subst 11529 8424 8252 11433 11531
+ 10348 1
= 11533 11425
spec 8306 364 8307
spec 11534 8417 11535
subst 11528 8425 11418 11532 11536
= 10489 1
= 10493 11533
= 10488 1
= 10497 1
= 10500 216
refl 8448
law 11543
subst 11542 8356 364 11498 11544
= 10497 11502
refl 8445
law 11547
subst 11546 5400 51 5401 11548
subst 11541 8448 8417 11545 11549
spec 8460 364 8466
subst 11540 8445 8417 11550 11551
refl 8441
law 11553
subst 11539 8437 8417 11552 11554
+ 1 10488
= 10489 11556
refl 8438
law 11558
subst 11557 8437 8417 11552 11559
subst 11538 8441 8421 11555 11560
spec 8374 8417 8380
subst 11527 8438 8421 11561 11562
subst 11527 8421 11418 11537 11563
= 10525 8372
= 867 1
= 1 1359
= 1359 1
= 10532 193
add0 364
law 11570
refl 8490
law 11572
subst 11569 8489 364 11571 11573
addS 364 0
law 11575
subst 11568 8490 563 11574 11576
refl 8274
law 11578
subst 11567 8274 563 11577 11579
subst 11566 8274 8417 11438 11580
refl 8482
law 11582
subst 11565 563 8417 11581 11583
* 1 867
= 10329 11585
refl 8243
law 11587
subst 11586 717 8351 8400 11588
subst 11417 8482 8418 11584 11589
subst 11417 8418 11418 11564 11590
subst 11417 11418 2057 11526 11591
= 2258 3712
imp 11593 89
all 11594
imp 11595 89
+ 3717 364
= 17 11597
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
imp 11596 11602
imp 11603 89
imp 11604 89
imp 8544 11605
imp 11606 89
imp 11607 89
imp 733 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
= 665 10565
imp 11617 89
all 11618
imp 11619 89
+ 10570 112
= 17 11621
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
imp 11620 11626
imp 11627 89
imp 11628 89
imp 10563 11629
imp 11630 89
imp 11631 89
imp 733 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
* 717 3262
= 169 11641
imp 11642 89
all 11643
imp 11644 89
imp 11645 3925
all 11646
all 11647
* 717 3092
s 11649
* 11650 5
s 11651
= 665 11652
imp 11653 89
all 11654
imp 11655 89
* 1 11652
+ 11657 112
= 17 11658
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 11656 11663
imp 11664 89
imp 11665 89
imp 11648 11666
imp 11667 89
imp 11668 89
imp 733 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11640 11677
spec 9515 563 9627
spec 11678 17 11679
mp 11616 11680 3033
subst 11416 8243 2057 11592 11681
mp 11370 11402 11682
= 7784 8161
imp 11684 89
all 11685
imp 11686 89
+ 8166 7782
= 17 11688
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
imp 11687 11693
imp 11694 89
imp 11695 89
imp 8158 11696
imp 11697 89
imp 11698 89
imp 733 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 7630 11707
spec 9838 2021 9839
spec 11708 9658 11709
mp 9685 11710 9842
mp 11346 11683 11711
= 4246 519
imp 11713 89
all 11714
imp 11715 89
= 11230 112
imp 11717 89
all 11718
imp 11719 89
imp 11716 11720
imp 11720 11716
imp 11722 89
imp 11721 11723
= 7458 112
imp 11725 89
imp 4449 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 4445 11731
imp 11732 89
imp 7456 11733
imp 11734 89
= 9868 127
imp 11736 89
all 11737
imp 11738 89
imp 2173 11739
imp 11739 2173
imp 11741 89
imp 11740 11742
imp 11743 89
imp 11051 11744
imp 9234 11745
imp 9910 1447
= 8838 364
imp 11748 89
imp 9915 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 3272 11754
imp 11755 89
imp 11747 11756
imp 11757 89
= 9917 364
imp 11759 89
all 11760
imp 11761 89
imp 204 11762
imp 11762 204
imp 11764 89
imp 11763 11765
imp 11766 89
imp 11758 11767
imp 3272 11768
all 11769
= 1500 512
imp 11771 89
all 11772
imp 11773 89
imp 204 11774
imp 11774 204
imp 11776 89
imp 11775 11777
imp 11778 89
imp 6499 11779
imp 493 11780
all 11781
all 11782
spec 1668 17 3033
spec 11783 690 11784
spec 11770 512 11785
spec 11746 519 11786
mp 4445 11787 11019
mp 11735 11788 3033
mp 11721 3033 3033
intro 11790
intro 11791
mp 11724 11789 11792
intro 11793
dne 11794
mp 11716 11795 3033
subst 11250 17 11228 11712 11796
mp 11234 11322 11797
mp 11227 11229 11798
intro 11799
mp 11207 11221 11800
mp 9852 11200 11801
intro 11802
mp 9855 11199 11803
intro 11804
subst 9657 9658 1 9844 11805
subst 9261 112 5 9632 11806
intro 11807
intro 11808
gen 11809
gen 11810
intro 11811
mp 2615 3033 3033
intro 11813
intro 11814
mp 2617 3033 11815
intro 11816
dne 11817
mp 2615 11812 11818
intro 11819
mp 997 3033 3033
intro 11821
intro 11822
mp 2617 3033 11823
intro 11824
dne 11825
mp 997 11820 11826
intro 11827
mp 2618 3033 3033
intro 11829
intro 11830
mp 2620 3033 11831
intro 11832
dne 11833
mp 2618 11828 11834
intro 11835
mp 2610 3033 3033
intro 11837
intro 11838
mp 2620 3033 11839
intro 11840
dne 11841
mp 2610 11836 11842
intro 11843
= 2258 2425
imp 11845 89
all 11846
imp 11847 89
+ 2430 364
= 17 11849
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 11848 11854
imp 11855 89
imp 11856 89
imp 7833 11857
imp 11858 89
imp 11859 89
imp 733 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
= 665 690
imp 11869 89
all 11870
imp 11871 89
imp 11872 7446
imp 11873 89
imp 11874 89
imp 7445 11875
imp 11876 89
imp 8952 11877
imp 11868 11878
imp 7860 3691
imp 11880 89
imp 11881 89
imp 733 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 8050 9222
imp 11891 89
imp 8555 11892
imp 11890 11893
all 11894
spec 11895 5 3033
spec 11879 1 11896
mp 1705 11897 3033
mp 1741 11898 3033
mp 2621 11844 11899
mp 9228 3033 11900
intro 11901
gen 11902
mp 9161 9181 11903
intro 11904
dne 11905
mp 9159 3033 11906
intro 11907
gen 11908
mp 9090 9091 11909
intro 11910
dne 11911
intro 11912
intro 11913
intro 11914
intro 11915
intro 11916
gen 11917
gen 11918
gen 11919
gen 11920
gen 11921
mp 2713 9077 11922
intro 11923
mp 2544 3033 3033
intro 11925
intro 11926
mp 2546 3033 11927
intro 11928
dne 11929
mp 493 11930 3033
imp 1512 1447
* 1514 17
+ 11933 1
= 11934 1124
imp 11935 89
imp 1523 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 1518 11941
imp 11942 89
imp 11932 11943
imp 11944 89
* 5 112
s 11946
+ 11947 1
= 11948 1514
imp 11949 89
all 11950
imp 11951 89
* 1 17
+ 2564 11953
= 11954 146
imp 11955 89
imp 11952 11956
imp 11957 89
= 1514 0
imp 11959 1446
= 216 1519
imp 11961 89
all 11962
imp 11963 89
= 7 3815
imp 11965 89
all 11966
imp 11967 89
* 1519 112
+ 11969 1
= 11970 1280
imp 11971 89
imp 11968 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11964 11977
imp 11978 89
imp 11960 11979
imp 11980 89
imp 11938 11981
* 1519 5
+ 11983 1
= 11984 1280
imp 11985 89
imp 11968 11986
imp 11987 89
= 1519 0
imp 11989 1447
= 216 3815
imp 11991 89
all 11992
imp 11993 89
= 7 6021
imp 11995 89
all 11996
imp 11997 89
* 3815 17
+ 11999 1
= 12000 2598
imp 12001 89
imp 11998 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 11994 12007
imp 12008 89
imp 11990 12009
imp 12010 89
imp 11988 12011
all 12012
= 1441 2598
imp 12014 89
imp 423 12015
imp 12016 89
= 1453 1272
imp 12018 89
imp 1452 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 493 12024
imp 12025 89
imp 1448 12026
imp 12027 89
imp 12017 12028
all 12029
all 12030
spec 1468 146 3033
spec 12031 348 12032
spec 12013 5 12033
spec 11982 11953 12034
= 113 112
imp 12036 89
all 12037
imp 12038 89
s 1980
+ 12040 1
= 12041 9039
imp 12042 89
all 12043
imp 12044 89
imp 635 12045
imp 359 12046
imp 511 12047
= 665 512
imp 12049 89
all 12050
imp 12051 89
s 348
+ 12053 1
* 512 5
= 12054 12055
imp 12056 89
all 12057
imp 12058 89
imp 108 12059
imp 225 12060
imp 12052 12061
all 12062
spec 793 1 3033
spec 792 112 12064
spec 12063 17 12065
spec 12048 17 12066
mp 1452 12067 3033
mp 493 12068 3033
spec 92 17 3033
mp 12039 12069 12070
mp 11952 3033 12071
+ 11933 11946
= 12073 1
* 1500 17
+ 146 5
* 12076 112
= 12077 1044
refl 12075
law 12079
subst 12078 1500 127 3033 12080
* 5 1881
+ 11953 12082
= 1 12077
= 12077 1
+ 1 11946
* 12086 17
+ 5 1980
* 12088 112
= 12089 1
* 11946 17
+ 11953 12091
* 1980 112
+ 11946 12093
+ 11946 1
= 12094 12095
= 12093 1
* 5 348
* 17 1514
= 12099 70
* 127 1
* 1 127
= 12101 12102
spec 66 112 3033
spec 12103 17 12104
refl 12098
law 12106
subst 12100 348 1881 12105 12107
* 1980 1
* 17 12101
= 12109 12110
* 148 1
* 112 59
= 12112 12113
all 12114
spec 86 5 3033
spec 12115 112 12116
spec 12111 17 12117
subst 12097 12098 12082 12108 12118
refl 12092
law 12120
subst 12096 12091 12082 12119 12121
* 12088 1
+ 59 12109
= 12123 12124
spec 80 1 3033
spec 79 11946 12126
spec 12125 17 12127
subst 12090 12092 12083 12122 12128
= 12076 1
+ 1 1980
= 1981 12131
spec 15 11946 3033
spec 12132 1 12133
= 12076 13
spec 12103 5 12104
refl 1500
law 12137
subst 12135 148 11946 12136 12138
subst 12130 12095 12086 12134 12139
subst 12078 1500 12086 12140 12080
subst 12085 12087 12083 12129 12141
subst 12084 12075 12083 12142 12080
+ 12082 11953
* 112 127
* 17 12145
+ 12146 1
+ 1 12146
= 12147 12148
spec 15 12082 3033
spec 12149 11953 12150
= 12073 12086
= 11933 1
* 1881 5
* 12145 17
= 12155 1
* 17 11946
* 112 1980
= 12158 1
* 5 17
* 12160 112
* 1881 1
* 17 238
= 12162 12163
spec 12115 17 12116
spec 12164 112 12165
* 69 112
* 348 127
= 12168 12102
= 238 1044
spec 66 17 3033
spec 12170 5 12171
refl 12167
law 12173
subst 12169 69 12160 12172 12174
= 1 12168
* 348 1
* 112 70
= 12177 12178
* 1602 1
* 127 59
= 12180 12181
all 12182
spec 86 17 3033
spec 12183 5 12184
spec 12179 112 12185
subst 12176 12167 12157 12186 12174
subst 12159 12167 12161 12175 12187
subst 12159 12161 12082 12166 12188
* 17 148
* 112 146
= 12191 238
refl 12190
law 12193
subst 12192 148 11946 12136 12194
* 12145 1
* 112 12101
= 12196 12197
spec 12183 112 12184
spec 12198 5 12199
subst 12156 12190 12157 12195 12200
subst 12156 12157 12082 12189 12201
= 11933 11953
refl 2564
law 12204
subst 12203 348 1881 12105 12205
subst 12153 12154 12082 12202 12206
refl 11954
law 12208
subst 12152 2564 12082 12207 12209
subst 12074 12144 12083 12151 12210
subst 12074 12083 12075 12143 12211
subst 12074 12075 146 12081 12212
mp 11955 12072 12213
intro 12214
mp 11958 12035 12215
intro 12216
mp 1655 3033 3033
intro 12218
intro 12219
mp 2539 3033 12220
intro 12221
dne 12222
mp 1655 12217 12223
intro 12224
mp 1452 3033 3033
intro 12226
intro 12227
mp 2539 3033 12228
intro 12229
dne 12230
mp 1452 12225 12231
intro 12232
mp 2540 12233 3033
mp 11945 3033 12234
intro 12235
gen 12236
mp 2542 11931 12237
intro 12238
dne 12239
intro 12240
intro 12241
intro 12242
gen 12243
gen 12244
gen 12245
gen 12246
mp 2583 11924 12247
intro 12248
imp 1446 89
mp 1461 3033 3033
intro 12251
intro 12252
mp 1463 3033 12253
intro 12254
dne 12255
= 0 17
imp 12257 89
= 2 112
imp 12259 89
all 12260
imp 12261 89
= 0 1
imp 12263 89
imp 12264 229
imp 97 12265
spec 210 0 3033
spec 12266 17 12267
spec 97 17 3033
mp 12262 12268 12269
refl 0
law 12271
subst 191 0 17 3033 12272
mp 1446 3033 12273
intro 12274
mp 12258 12270 12275
mp 493 12256 12276
mp 1495 3033 3033
intro 12278
intro 12279
mp 1497 3033 12280
intro 12281
dne 12282
= 0 112
imp 12284 89
= 2 127
imp 12286 89
all 12287
imp 12288 89
spec 12266 112 12267
spec 97 112 3033
mp 12289 12290 12291
subst 191 0 112 3033 12272
mp 1482 3033 12293
intro 12294
mp 12285 12292 12295
mp 359 12283 12296
= 112 17
imp 12298 187
+ 1514 5
= 12300 364
imp 12301 89
imp 511 12302
imp 12303 89
+ 1519 17
= 12305 512
imp 12306 89
imp 12052 12307
imp 12308 89
= 2870 512
imp 12310 89
imp 2869 12311
imp 12312 89
= 127 112
imp 12314 1610
imp 12315 89
imp 12313 12316
imp 12309 12317
= 562 519
imp 12319 89
all 12320
imp 12321 89
+ 3815 112
= 12323 519
imp 12324 89
imp 12322 12325
imp 12326 89
+ 12055 1
= 12328 519
imp 12329 89
imp 2737 12330
imp 12331 89
= 364 5
imp 8148 89
imp 12333 12334
imp 12335 89
imp 12332 12336
imp 12327 12337
all 12338
+ 6021 17
= 12340 690
imp 12341 89
imp 11872 12342
imp 12343 89
= 4089 690
imp 12345 89
imp 2597 12346
imp 12347 89
= 512 5
imp 12349 1610
imp 12350 89
imp 12348 12351
imp 12344 12352
all 12353
all 12354
= 665 801
imp 12356 89
all 12357
imp 12358 89
* 690 112
+ 12360 17
= 12361 801
imp 12362 89
imp 12359 12363
imp 12364 89
= 4257 801
imp 12366 89
imp 4255 12367
imp 12368 89
imp 12369 1612
imp 12365 12370
all 12371
all 12372
all 12373
= 1597 1674
imp 12375 89
imp 1596 12376
imp 12377 89
= 1603 1674
imp 12379 89
imp 1487 12380
imp 12381 89
imp 12382 1612
imp 12378 12383
all 12384
all 12385
all 12386
all 12387
spec 1619 364 3033
spec 12388 127 12389
spec 12374 112 12390
spec 12355 5 12391
spec 12339 17 12392
spec 12318 1 12393
mp 12304 12394 3033
mp 1491 12395 3033
mp 12298 3033 3033
intro 12397
intro 12398
mp 12299 12396 12399
intro 12400
dne 12401
intro 12402
mp 1488 3033 3033
intro 12404
intro 12405
mp 1490 3033 12406
intro 12407
dne 12408
mp 1488 12403 12409
intro 12410
mp 1487 3033 3033
intro 12412
intro 12413
mp 1490 3033 12414
intro 12415
dne 12416
mp 1487 12411 12417
intro 12418
mp 1491 12419 3033
mp 12298 3033 12420
intro 12421
gen 12422
mp 1493 12297 12423
intro 12424
dne 12425
intro 12426
mp 1454 3033 3033
intro 12428
intro 12429
mp 1456 3033 12430
intro 12431
dne 12432
mp 1454 12427 12433
intro 12434
mp 1456 3033 12228
intro 12436
dne 12437
mp 1452 12435 12438
intro 12439
mp 1457 12440 3033
mp 37 3033 12441
intro 12442
gen 12443
mp 1459 12277 12444
intro 12445
dne 12446
mp 104 3033 12447
intro 12448
= 1 5
mp 1499 3033 3033
intro 12451
intro 12452
mp 2546 3033 12453
intro 12454
dne 12455
mp 1446 12456 3033
refl 1
law 12458
subst 12450 1 0 12457 12459
mp 1448 3033 3033
intro 12461
intro 12462
mp 1463 3033 12463
intro 12464
dne 12465
mp 1446 12466 3033
subst 1609 0 1 12460 12467
mp 104 3033 12468
intro 12469
mp 12250 12449 12470
intro 12471
dne 12472
intro 12473
intro 12474
gen 12475
gen 12476
gen 12477
gen 12478
mp 2553 12249 12479
intro 12480
= 1441 127
imp 12482 89
imp 423 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 229 12491
spec 1553 5 3033
spec 12492 1 12493
spec 12266 1 12267
spec 97 1 3033
mp 97 12495 12496
subst 191 0 1 3033 12272
mp 191 3033 12498
intro 12499
mp 12264 12497 12500
mp 229 12494 12501
imp 2547 89
all 12503
imp 12504 89
imp 1607 89
all 12506
imp 12507 89
imp 359 12508
imp 12509 89
imp 1777 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
spec 12513 5 3033
imp 1482 1446
+ 1514 1
= 12518 364
imp 12519 89
imp 1487 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 359 12525
imp 12526 89
imp 12517 12527
imp 12528 89
imp 1457 12529
imp 1742 1447
= 9052 512
imp 12532 89
imp 2869 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 1227 12538
imp 12539 89
imp 12531 12540
imp 12541 89
imp 1607 12542
all 12543
= 1441 512
imp 12545 89
imp 423 12546
imp 12547 89
imp 12548 10059
all 12549
all 12550
spec 1468 112 3033
spec 12551 17 12552
spec 12544 5 12553
spec 12530 1 12554
mp 1445 12555 3033
mp 1464 12516 12556
intro 12557
mp 12515 3033 12558
intro 12559
gen 12560
mp 1547 3033 12561
intro 12562
dne 12563
mp 12505 3033 12564
intro 12565
gen 12566
mp 1550 12502 12567
intro 12568
dne 12569
mp 2536 3033 12570
intro 12571
= 0 0
imp 191 12573
* 5 0
+ 12575 1
= 12576 17
imp 12577 89
imp 379 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 229 12583
imp 12584 89
imp 12574 12585
imp 12586 89
spec 2534 0 3033
intro 12272
mp 12574 3033 12589
imp 229 12264
spec 189 0 3033
spec 12591 1 12592
mp 229 12593 3033
subst 12450 1 0 3033 12459
mp 12263 12594 12595
intro 12596
dne 12597
intro 12598
mp 12584 12590 12599
intro 12600
mp 12587 12588 12601
intro 12602
mp 2536 3033 12603
intro 12604
mp 192 12572 12605
intro 12606
dne 12607
gen 12608
gen 12609
mp 2538 12481 12610
intro 12611
imp 3128 2514
imp 1912 12613
imp 3091 12614
all 12615
all 12616
all 12617
imp 2597 12618
imp 2521 12619
all 12620
= 1981 2248
imp 12622 89
imp 423 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 225 12628
imp 12629 89
imp 1979 12630
imp 12631 89
= 25 2248
imp 12633 89
all 12634
imp 12635 89
imp 2456 89
imp 12636 12637
imp 12638 89
imp 12639 89
imp 12632 12640
imp 12641 89
imp 2483 12642
imp 2469 12643
all 12644
all 12645
imp 3211 12646
imp 1912 12647
imp 3192 12648
all 12649
all 12650
all 12651
imp 3141 12652
ind 2521
mp 3272 3308 3033
mp 3267 3268 12655
intro 12656
dne 12657
intro 12658
intro 12659
intro 12660
gen 12661
gen 12662
gen 12663
intro 12664
mp 12653 12654 12665
= 1745 2350
imp 12667 89
imp 423 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 225 12673
imp 12674 89
imp 1743 12675
imp 12676 89
= 25 2350
imp 12678 89
all 12679
imp 12680 89
= 2352 5
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 12681 12686
imp 12687 89
imp 12688 89
imp 12677 12689
imp 12690 89
imp 3520 12691
imp 3506 12692
all 12693
all 12694
imp 1447 2728
* 17 512
+ 12697 1
= 12698 2918
imp 12699 89
imp 423 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 225 12705
imp 12706 89
imp 12696 12707
imp 12708 89
= 25 2918
imp 12710 89
all 12711
imp 12712 89
imp 4998 89
imp 12713 12714
imp 12715 89
imp 12716 89
imp 12709 12717
imp 12718 89
imp 3609 12719
imp 3595 12720
all 12721
all 12722
imp 1447 2588
* 17 519
+ 12725 1
= 12726 3616
imp 12727 89
imp 423 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 225 12733
imp 12734 89
imp 12724 12735
imp 12736 89
imp 5087 89
imp 5553 12738
imp 12739 89
imp 12740 89
imp 12737 12741
imp 12742 89
imp 3737 12743
imp 3702 12744
all 12745
all 12746
= 2352 512
imp 12748 89
all 12749
imp 12750 89
= 127 2236
imp 12752 3798
imp 12753 89
imp 12751 12754
imp 3806 3829
imp 12756 89
imp 683 12757
imp 3827 3810
imp 12759 89
imp 3482 12760
imp 12761 89
imp 12758 12762
imp 12763 89
imp 5469 12764
imp 12765 89
imp 12755 12766
imp 12767 89
imp 12768 89
imp 3782 12769
imp 12770 89
imp 12751 89
= 1981 3616
imp 12773 89
imp 423 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 225 12779
imp 12780 89
imp 1979 12781
imp 12782 89
imp 12783 12741
imp 12784 89
imp 3888 12785
imp 3874 12786
all 12787
all 12788
imp 1447 3955
* 17 690
+ 12791 1
= 12792 3744
imp 12793 89
imp 423 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 225 12799
imp 12800 89
imp 12790 12801
imp 12802 89
= 25 3744
imp 12804 89
all 12805
imp 12806 89
imp 5211 89
imp 12807 12808
imp 12809 89
imp 12810 89
imp 12803 12811
imp 12812 89
imp 3953 12813
imp 3939 12814
all 12815
all 12816
= 1745 3744
imp 12818 89
imp 423 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 225 12824
imp 12825 89
imp 1743 12826
imp 12827 89
imp 12828 12811
imp 12829 89
imp 4062 12830
imp 4048 12831
all 12832
all 12833
= 1882 3744
imp 12835 89
imp 423 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 225 12841
imp 12842 89
imp 1880 12843
imp 12844 89
imp 12845 12811
imp 12846 89
imp 4677 12847
imp 4663 12848
all 12849
all 12850
imp 4100 12851
imp 4086 12852
imp 12834 12853
imp 4017 12854
= 12698 3961
imp 12856 89
imp 423 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 225 12862
imp 12863 89
imp 12696 12864
imp 12865 89
= 25 3961
imp 12867 89
all 12868
imp 12869 89
imp 5336 89
imp 12870 12871
imp 12872 89
imp 12873 89
imp 12866 12874
imp 12875 89
imp 4202 12876
imp 4188 12877
all 12878
all 12879
imp 4301 1832
imp 12881 89
imp 12882 89
imp 733 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 1848 4284
all 12892
all 12893
imp 12894 1868
imp 12895 89
imp 12896 89
imp 733 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
all 12903
imp 12904 89
= 1882 3961
imp 12906 89
imp 423 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 225 12912
imp 12913 89
imp 1880 12914
imp 12915 89
imp 12916 12874
imp 12917 89
imp 12905 12918
imp 12891 12919
all 12920
all 12921
imp 4268 12922
imp 4250 12923
imp 12880 12924
imp 2906 12925
all 12926
= 1745 4209
imp 12928 89
imp 423 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 225 12934
imp 12935 89
imp 1743 12936
imp 12937 89
= 25 4209
imp 12939 89
all 12940
imp 12941 89
s 4209
+ 12943 1
= 12944 5
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
imp 12942 12949
imp 12950 89
imp 12951 89
imp 12938 12952
imp 12953 89
imp 4391 12954
imp 4377 12955
all 12956
all 12957
imp 4495 1832
imp 12959 89
imp 12960 89
imp 733 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 1848 4478
all 12970
all 12971
imp 12972 1868
imp 12973 89
imp 12974 89
imp 733 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
= 1882 4209
imp 12984 89
imp 423 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 225 12990
imp 12991 89
imp 1880 12992
imp 12993 89
imp 12994 12952
imp 12995 89
imp 12983 12996
imp 12969 12997
all 12998
all 12999
imp 4462 13000
imp 4439 13001
imp 12958 13002
imp 4346 13003
all 13004
all 13005
= 1745 4398
imp 13007 89
imp 423 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 225 13013
imp 13014 89
imp 1743 13015
imp 13016 89
= 25 4398
imp 13018 89
all 13019
imp 13020 89
s 4398
+ 13022 1
= 13023 5
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
imp 13021 13028
imp 13029 89
imp 13030 89
imp 13017 13031
imp 13032 89
imp 1741 13033
imp 1705 13034
all 13035
all 13036
= 1882 4398
imp 13038 89
imp 423 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 225 13044
imp 13045 89
imp 1880 13046
imp 13047 89
imp 13048 13031
imp 13049 89
imp 1879 13050
imp 1843 13051
all 13052
all 13053
imp 1788 13054
imp 132 13055
imp 13037 13056
imp 1673 13057
all 13058
all 13059
all 13060
spec 1907 2236 3033
spec 13061 364 13062
spec 13006 5 13063
spec 12927 1 13064
spec 12855 127 13065
mp 4005 13066 3033
mp 12789 13067 3033
mp 3482 13068 3033
mp 3827 13069 3033
subst 12817 3808 112 4652 13070
intro 13071
mp 12759 3033 4886
intro 13073
dne 13074
mp 3809 13072 13075
intro 13076
mp 12759 3033 4631
intro 13078
dne 13079
mp 3827 13077 13080
intro 13081
mp 12760 13082 4637
intro 13083
mp 3482 13084 4648
mp 12747 3033 13085
intro 13086
imp 4128 12847
imp 4114 13088
all 13089
all 13090
imp 4713 12830
imp 4699 13092
all 13093
all 13094
imp 2016 3925
all 13096
all 13097
imp 13098 2037
imp 13099 89
imp 13100 89
imp 733 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 4724 2073
imp 13110 89
imp 13111 89
imp 733 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 13120 12830
imp 13109 13121
all 13122
all 13123
imp 4721 13124
imp 13095 13125
imp 4017 13126
= 1981 3961
imp 13128 89
imp 423 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 225 13134
imp 13135 89
imp 1979 13136
imp 13137 89
imp 13138 12874
imp 13139 89
imp 4785 13140
imp 4771 13141
all 13142
all 13143
imp 2016 4284
all 13145
all 13146
imp 13147 2037
imp 13148 89
imp 13149 89
imp 733 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 4808 2073
imp 13159 89
imp 13160 89
imp 733 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 13140
imp 13158 13170
all 13171
all 13172
imp 1166 13173
imp 13144 13174
imp 2906 13175
all 13176
= 1981 4209
imp 13178 89
imp 423 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 225 13184
imp 13185 89
imp 1979 13186
imp 13187 89
imp 13188 12952
imp 13189 89
imp 1978 13190
imp 1943 13191
all 13192
all 13193
imp 2084 13190
imp 2048 13195
all 13196
all 13197
imp 818 13198
imp 13194 13199
imp 1912 13200
all 13201
all 13202
spec 2094 2236 3033
spec 13203 364 13204
spec 13177 5 13205
spec 13127 1 13206
mp 4005 13207 3033
mp 12789 13208 3033
mp 683 13209 3033
subst 13091 5 127 4685 13210
subst 12817 3807 112 4001 13211
intro 13212
mp 12756 3033 4623
intro 13214
dne 13215
mp 3828 13213 13216
intro 13217
mp 12756 3033 4894
intro 13219
dne 13220
mp 3806 13218 13221
intro 13222
mp 12757 13223 4900
mp 12747 3033 13224
intro 13225
mp 3909 13087 13226
intro 13227
dne 13228
intro 13229
mp 12761 3033 3033
intro 13231
intro 13232
mp 12763 3033 13233
intro 13234
dne 13235
mp 12761 13230 13236
intro 13237
mp 12758 3033 3033
intro 13239
intro 13240
mp 12763 3033 13241
intro 13242
dne 13243
mp 12758 13238 13244
intro 13245
mp 5469 3033 3033
mp 12764 13246 13247
intro 13248
imp 4954 12830
imp 4940 13250
all 13251
all 13252
imp 5117 12830
imp 5103 13254
all 13255
all 13256
imp 5089 13257
imp 1673 13258
imp 5051 13259
imp 5241 13140
imp 5227 13261
all 13262
all 13263
imp 5213 13264
imp 2587 13265
imp 5175 13266
all 13267
imp 2483 13190
imp 2469 13269
all 13270
all 13271
imp 5338 13272
imp 1912 13273
imp 5300 13274
all 13275
all 13276
spec 13277 17 5388
spec 13268 5 13278
spec 13260 1 13279
mp 3385 13280 3033
mp 1912 13281 5448
mp 5469 5702 3033
subst 5465 3781 17 5395 13283
mp 5000 13282 13284
subst 13253 17 3781 3033 13285
mp 12789 13249 13286
intro 13287
= 8 2918
imp 13289 89
all 13290
imp 13291 89
imp 12714 13292
spec 776 2236 3033
spec 13293 364 13294
mp 12772 13295 3033
mp 5469 13288 13296
mp 12747 3033 13297
intro 13298
imp 5781 12847
imp 5767 13300
all 13301
all 13302
subst 4682 127 2236 3033 4684
imp 1447 3954
* 17 3744
+ 13306 1
= 13307 3744
imp 13308 89
imp 423 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 225 13314
imp 13315 89
imp 13305 13316
imp 13317 89
imp 13318 12811
imp 13319 89
imp 2136 13320
imp 2122 13321
all 13322
all 13323
imp 4998 13324
imp 3615 13325
spec 2164 2236 3033
spec 13326 364 13327
mp 2917 13328 3033
mp 12751 13329 3033
subst 13303 2236 127 13304 13330
subst 12817 0 112 5735 13331
intro 13332
mp 12753 3033 5825
intro 13334
dne 13335
mp 1482 13333 13336
intro 13337
mp 12752 3033 3033
intro 13339
intro 13340
mp 12753 3033 13341
intro 13342
dne 13343
mp 12752 13338 13344
intro 13345
mp 12751 3033 3033
mp 12754 13346 13347
mp 12747 3033 13348
intro 13349
mp 12772 13299 13350
intro 13351
dne 13352
intro 13353
mp 12765 3033 3033
intro 13355
intro 13356
mp 12767 3033 13357
intro 13358
dne 13359
mp 12765 13354 13360
intro 13361
mp 12755 3033 3033
intro 13363
intro 13364
mp 12767 3033 13365
intro 13366
dne 13367
mp 12755 13362 13368
intro 13369
mp 12768 3033 3033
intro 13371
intro 13372
mp 12770 3033 13373
intro 13374
dne 13375
mp 12768 13370 13376
intro 13377
mp 12770 3033 5873
intro 13379
dne 13380
mp 3782 13378 13381
intro 13382
= 4994 519
imp 13384 89
all 13385
imp 13386 89
= 364 2350
imp 13388 192
imp 13389 89
imp 13387 13390
imp 6014 6035
imp 13392 89
imp 4721 13393
imp 6033 6016
imp 13395 89
imp 4086 13396
imp 13397 89
imp 13394 13398
imp 13399 89
imp 5528 13400
imp 13401 89
imp 13391 13402
imp 13403 89
imp 13404 89
imp 5995 13405
imp 13406 89
imp 5993 13407
imp 5942 13408
imp 5924 13409
= 5083 690
imp 13411 89
all 13412
imp 13413 89
= 5 2918
imp 13415 192
imp 13416 89
imp 13414 13417
= 4246 3616
imp 13419 89
all 13420
imp 13421 89
imp 6169 6192
imp 13423 89
imp 6168 13424
imp 6190 6173
imp 13426 89
imp 4250 13427
imp 13428 89
imp 13425 13429
imp 13430 89
imp 13422 13431
imp 13432 89
imp 13418 13433
imp 13434 89
imp 13435 89
imp 6139 13436
imp 13437 89
imp 6138 13438
imp 6086 13439
imp 6056 13440
all 13441
= 5207 112
imp 13443 89
all 13444
imp 13445 89
= 5 3616
imp 13447 192
imp 13448 89
imp 13446 13449
= 113 3744
imp 13451 89
all 13452
imp 13453 89
imp 13454 2399
imp 13455 89
imp 13450 13456
imp 13457 89
imp 13458 89
imp 2349 13459
imp 13460 89
imp 6307 13461
imp 6256 13462
imp 6214 13463
all 13464
all 13465
= 5332 112
imp 13467 89
all 13468
imp 13469 89
= 5 3744
imp 13471 192
imp 13472 89
imp 13470 13473
= 113 3961
imp 13475 89
all 13476
imp 13477 89
imp 6481 2372
imp 13479 89
imp 6480 13480
imp 6499 2393
imp 13482 89
imp 6488 13483
imp 13484 89
imp 13481 13485
imp 13486 89
imp 13478 13487
imp 13488 89
imp 13474 13489
imp 13490 89
imp 13491 89
imp 6451 13492
imp 13493 89
imp 6450 13494
imp 6399 13495
imp 6348 13496
all 13497
all 13498
all 13499
= 12944 112
imp 13501 89
all 13502
imp 13503 89
= 5 3961
imp 13505 192
imp 13506 89
imp 13504 13507
= 113 4209
imp 13509 89
all 13510
imp 13511 89
imp 13512 2399
imp 13513 89
imp 13508 13514
imp 13515 89
imp 13516 89
imp 6626 13517
imp 13518 89
imp 6625 13519
imp 6573 13520
imp 6522 13521
all 13522
all 13523
all 13524
all 13525
= 13023 112
imp 13527 89
all 13528
imp 13529 89
= 5 4209
imp 13531 192
imp 13532 89
imp 13530 13533
= 113 4398
imp 13535 89
all 13536
imp 13537 89
imp 13538 2399
imp 13539 89
imp 13534 13540
imp 13541 89
imp 13542 89
imp 2349 13543
imp 13544 89
imp 6772 13545
imp 6720 13546
imp 6669 13547
all 13548
all 13549
all 13550
all 13551
all 13552
s 4544
+ 13554 1
= 13555 112
imp 13556 89
all 13557
imp 13558 89
= 5 4398
imp 13560 192
imp 13561 89
imp 13559 13562
= 113 4544
imp 13564 89
all 13565
imp 13566 89
imp 13567 2399
imp 13568 89
imp 13563 13569
imp 13570 89
imp 13571 89
imp 2349 13572
imp 13573 89
imp 6918 13574
imp 6867 13575
imp 6816 13576
all 13577
all 13578
all 13579
all 13580
all 13581
all 13582
spec 13583 512 3033
spec 13553 17 13584
spec 13526 5 13585
spec 13500 1 13586
spec 13466 364 13587
spec 13442 127 13588
spec 13410 112 13589
mp 2240 13590 3033
mp 3385 13591 3033
mp 5920 13592 3033
mp 12771 13383 13593
mp 12747 3033 13594
intro 13595
gen 13596
mp 3387 3033 13597
intro 13598
dne 13599
mp 12723 3033 13600
intro 13601
gen 13602
mp 3390 3033 13603
intro 13604
dne 13605
mp 12695 3033 13606
intro 13607
gen 13608
mp 3393 3492 13609
intro 13610
dne 13611
intro 13612
intro 13613
intro 13614
gen 13615
gen 13616
gen 13617
intro 13618
intro 13619
gen 13620
mp 12621 12666 13621
intro 13622
intro 13623
intro 13624
gen 13625
gen 13626
gen 13627
gen 13628
gen 13629
gen 13630
gen 13631
gen 13632
mp 2533 12612 13633
intro 13634
imp 191 1742
+ 738 1
= 13637 364
imp 13638 89
imp 379 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 229 13644
imp 13645 89
imp 13636 13646
imp 13647 89
= 8 364
imp 13649 89
all 13650
imp 13651 89
imp 8746 89
imp 13652 13653
imp 13654 89
imp 13655 89
imp 13648 13656
imp 13657 89
imp 3203 7076
imp 7050 13659
imp 7053 2111
imp 13661 89
imp 13662 89
imp 733 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
imp 7075 104
imp 13671 13672
all 13673
imp 5092 1032
imp 13675 89
imp 13676 89
imp 733 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13685 104
imp 5103 13686
all 13687
all 13688
spec 1084 17 3033
spec 13689 0 13690
spec 13674 51 13691
spec 13660 5 13692
mp 3304 13693 3306
mp 2122 13694 3033
= 51 0
imp 13696 1742
= 7 51
imp 13698 89
all 13699
imp 13700 89
+ 8356 1
= 13702 364
imp 13703 89
imp 13701 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 5405 13709
imp 13710 89
imp 13697 13711
imp 13712 89
imp 3476 89
imp 1227 13714
imp 13715 89
imp 13716 89
imp 13713 13717
imp 13718 89
= 2258 1245
imp 13720 89
all 13721
imp 13722 89
+ 1250 364
= 17 13724
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 13723 13729
imp 13730 89
imp 13731 89
imp 2125 13732
imp 13733 89
imp 13734 89
imp 733 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 2864 8148
imp 7157 13744
imp 7160 7214
imp 13746 89
imp 13747 89
imp 733 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 7195 104
imp 13756 13757
all 13758
spec 13689 51 13690
spec 13759 17 13760
spec 13745 1 13761
spec 1270 17 3033
mp 13743 13762 13763
mp 2136 13764 3033
imp 781 89
imp 359 13766
imp 13767 89
imp 13696 1482
+ 3172 1
= 13770 127
imp 13771 89
imp 13701 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 5405 13777
imp 13778 89
imp 13769 13779
imp 13780 89
* 51 112
+ 13782 0
= 13783 112
imp 13784 89
imp 5405 13785
imp 13786 89
imp 13774 13713
+ 719 1
= 13789 364
imp 13790 89
imp 13701 13791
imp 13792 89
imp 13696 1447
+ 5415 1
= 13795 512
imp 13796 89
imp 13701 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 5405 13802
imp 13803 89
imp 13794 13804
imp 13805 89
imp 13793 13806
all 13807
spec 12551 51 12552
spec 13808 112 13809
spec 13788 0 13810
mp 5405 3033 5440
+ 3172 0
= 13813 1
+ 112 0
add0 112
law 13816
+ 1 0
= 13813 13818
spec 56 112 3033
refl 13783
law 13821
subst 13819 13782 112 13820 13822
subst 13814 13815 112 13817 13823
mp 13784 13812 13824
intro 13825
mp 13787 13811 13826
mp 13781 3033 13827
mp 359 3033 3033
mp 781 13829 3033
intro 13830
mp 13768 13828 13831
intro 13832
subst 13719 17 1 13765 13833
subst 13658 51 5 13695 13834
intro 13835
intro 13836
gen 13837
gen 13838
intro 13839
intro 13840
gen 13841
gen 13842
mp 2165 13635 13843
intro 13844
imp 2683 1772
imp 2659 13846
all 13847
all 13848
= 12698 690
imp 13850 89
imp 423 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 225 13856
imp 13857 89
imp 12696 13858
imp 13859 89
= 25 690
imp 13861 89
all 13862
imp 13863 89
imp 5364 89
imp 13864 13865
imp 13866 89
imp 13867 89
imp 13860 13868
imp 13869 89
imp 9139 13870
imp 9115 13871
all 13872
all 13873
imp 191 2588
+ 836 1
= 13876 801
imp 13877 89
imp 379 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
imp 229 13883
imp 13884 89
imp 13875 13885
imp 13886 89
= 8 801
imp 13888 89
all 13889
imp 13890 89
= 6052 17
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 13891 13896
imp 13897 89
imp 13898 89
imp 13887 13899
imp 13900 89
= 1762 7711
imp 13902 89
all 13903
imp 13904 89
+ 7716 519
= 17 13906
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 13905 13911
imp 13912 89
imp 13913 89
imp 7709 13914
imp 13915 89
imp 13916 89
imp 733 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 7736 7196
imp 13925 13926
= 562 9294
imp 13928 89
all 13929
imp 13930 89
+ 9299 127
= 17 13932
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
imp 13931 13937
imp 13938 89
imp 13939 89
imp 9292 13940
imp 13941 89
imp 13942 89
imp 733 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 9343 104
imp 13951 13952
all 13953
spec 7662 7663 7665
spec 13954 112 13955
spec 13927 5 13956
mp 7702 13957 8036
mp 9115 13958 3033
imp 1742 2588
* 364 519
+ 13961 1
= 13962 801
imp 13963 89
imp 2869 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
imp 1227 13969
imp 13970 89
imp 13960 13971
imp 13972 89
= 2882 801
imp 13974 89
all 13975
imp 13976 89
= 6052 5
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 13977 13982
imp 13983 89
imp 13984 89
imp 13973 13985
imp 13986 89
spec 7570 1 7667
mp 7503 13988 8037
mp 9139 13989 3033
= 128 690
imp 13991 89
all 13992
imp 13993 89
= 5360 7567
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 13994 13999
imp 14000 89
imp 1482 2728
* 127 512
+ 14003 1
= 14004 690
imp 14005 89
imp 1487 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
imp 359 14011
imp 14012 89
imp 14002 14013
imp 14014 89
mp 14015 3033 3033
mp 13994 3033 3033
* 127 867
+ 14018 1
= 14019 7567
imp 14020 89
all 14021
imp 14022 89
= 5360 14018
imp 14024 89
all 14025
imp 14026 89
* 364 1761
= 6052 14028
imp 14029 89
all 14030
imp 14031 89
+ 14028 1
= 14033 5
imp 14034 89
all 14035
imp 14036 89
imp 14037 13981
imp 14032 14038
= 6210 17
imp 14040 89
all 14041
imp 14042 89
= 6210 5
imp 14044 89
all 14045
imp 14046 89
imp 108 14047
imp 14043 14048
all 14049
* 112 563
spec 125 1761 3033
spec 14050 14051 14052
spec 14039 7476 14053
imp 1742 191
+ 9039 1
= 14056 801
imp 14057 89
imp 2869 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 1227 14063
imp 14064 89
imp 14055 14065
imp 14066 89
* 364 6
= 6052 14068
imp 14069 89
all 14070
imp 14071 89
imp 14067 14072
imp 1227 14073
= 1441 1674
imp 14075 89
imp 423 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 225 14081
imp 14082 89
imp 1634 14083
imp 14084 89
= 6210 1645
imp 14086 89
all 14087
imp 14088 89
imp 14085 14089
imp 225 14090
all 14091
spec 1653 519 3033
spec 14092 112 14093
spec 14074 364 14094
imp 7884 229
imp 7899 229
all 14097
= 216 1402
imp 14099 89
all 14100
imp 14101 89
spec 1222 5994 3033
= 216 4256
imp 14104 89
all 14105
imp 14106 89
imp 229 14107
imp 2169 14108
spec 236 512 3033
spec 14109 512 14110
spec 3322 512 3327
mp 3316 14112 5443
mp 4017 14113 3033
mp 2593 14111 14114
mp 2593 14115 14114
mp 14102 14103 14116
spec 14098 127 14117
spec 14096 112 14118
mp 7857 14119 3033
mp 359 14095 14120
mp 14015 14121 3033
mp 14027 14054 14122
= 128 127
imp 14124 89
all 14125
imp 14126 89
= 2882 364
imp 14128 89
all 14129
imp 14130 89
= 14033 9039
imp 14132 89
all 14133
imp 14134 89
imp 1766 14135
imp 14131 14136
= 2750 512
imp 14138 89
all 14139
imp 14140 89
* 512 17
+ 14142 1
= 14143 12055
imp 14144 89
all 14145
imp 14146 89
imp 108 14147
imp 14141 14148
all 14149
* 519 17
+ 14151 1
= 14152 148
imp 14153 89
all 14154
imp 14155 89
imp 108 14156
imp 4086 14157
all 14158
all 14159
spec 157 112 3033
spec 14160 112 14161
spec 14150 563 14162
spec 14137 512 14163
spec 92 112 3033
mp 14127 14164 14165
mp 8802 14166 3033
mp 14023 14123 14167
mp 13998 14017 14168
intro 14169
mp 14001 14016 14170
intro 14171
subst 13987 7476 1 13990 14172
subst 13901 112 5 13959 14173
intro 14174
intro 14175
gen 14176
gen 14177
intro 14178
mp 2001 3033 3033
intro 14180
intro 14181
mp 2003 3033 14182
intro 14183
dne 14184
mp 2001 14179 14185
intro 14186
mp 1996 3033 3033
intro 14188
intro 14189
mp 2003 3033 14190
intro 14191
dne 14192
mp 1996 14187 14193
intro 14194
mp 2004 3033 3033
intro 14196
intro 14197
mp 2006 3033 14198
intro 14199
dne 14200
mp 2004 14195 14201
intro 14202
mp 1992 3033 3033
intro 14204
intro 14205
mp 2006 3033 14206
intro 14207
dne 14208
mp 1992 14203 14209
intro 14210
imp 1446 1742
+ 875 1
= 14213 519
imp 14214 89
imp 1452 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
imp 493 14220
imp 14221 89
imp 14212 14222
imp 14223 89
= 113 519
imp 14225 89
all 14226
imp 14227 89
imp 14228 1767
imp 14229 89
imp 14230 89
imp 14224 14231
imp 14232 89
imp 1741 14233
imp 8923 14234
imp 8952 13870
imp 8941 14236
all 14237
spec 14238 5 3033
spec 14235 1 14239
mp 1943 14240 3033
mp 1978 14241 3033
mp 2007 14211 14242
mp 13874 3033 14243
intro 14244
gen 14245
mp 7341 7360 14246
intro 14247
dne 14248
mp 13849 3033 14249
intro 14250
gen 14251
mp 7316 7335 14252
intro 14253
dne 14254
intro 14255
intro 14256
intro 14257
gen 14258
gen 14259
gen 14260
gen 14261
mp 2095 13845 14262
intro 14263
= 1981 690
imp 14265 89
imp 423 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 225 14271
imp 14272 89
imp 1979 14273
imp 14274 89
imp 14275 13868
imp 14276 89
imp 7432 14277
imp 7396 14278
all 14279
all 14280
= 562 7517
imp 14282 89
all 14283
imp 14284 89
+ 7522 127
= 17 14286
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
imp 14285 14291
imp 14292 89
imp 14293 89
imp 7512 14294
imp 14295 89
imp 14296 89
imp 733 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
= 1745 801
imp 14306 89
imp 423 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 225 14312
imp 14313 89
imp 1743 14314
imp 14315 89
= 25 801
imp 14317 89
all 14318
imp 14319 89
imp 14320 13982
imp 14321 89
imp 14322 89
imp 14316 14323
imp 14324 89
imp 8147 14325
imp 14305 14326
all 14327
all 14328
imp 191 2728
+ 923 1
= 14331 1674
imp 14332 89
imp 379 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 229 14338
imp 14339 89
imp 14330 14340
imp 14341 89
= 8 1674
imp 14343 89
all 14344
imp 14345 89
imp 14043 89
imp 14346 14347
imp 14348 89
imp 14349 89
imp 14342 14350
imp 14351 89
spec 9716 5 9780
mp 9685 14353 9842
mp 14305 14354 3033
= 9713 0
imp 14356 2728
= 216 9869
imp 14358 89
all 14359
imp 14360 89
= 7 9659
imp 14362 89
all 14363
imp 14364 89
* 9869 512
+ 14366 1
= 14367 1674
imp 14368 89
imp 14365 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14361 14374
imp 14375 89
imp 14357 14376
imp 14377 89
+ 9869 1
= 14379 1674
imp 14380 89
all 14381
imp 14382 89
imp 14047 89
imp 14383 14384
imp 14385 89
imp 14386 89
imp 14378 14387
imp 14388 89
spec 11372 1 11401
mp 11370 14390 11682
mp 8147 14391 3033
+ 9713 1
= 14393 801
imp 14394 89
all 14395
imp 14396 89
= 6052 112
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 14397 14402
imp 14403 89
= 9658 0
imp 14405 1742
= 216 9713
imp 14407 89
all 14408
imp 14409 89
= 7 9869
imp 14411 89
all 14412
imp 14413 89
* 9713 364
+ 14415 1
= 14416 801
imp 14417 89
imp 14414 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14410 14423
imp 14424 89
imp 14406 14425
imp 14426 89
imp 3955 1742
* 690 364
+ 14429 1
= 14430 519
imp 14431 89
imp 4255 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 2169 14437
imp 14438 89
imp 14428 14439
imp 14440 89
imp 1482 2588
+ 7567 1
= 14443 801
imp 14444 89
imp 1487 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 359 14450
imp 14451 89
imp 14442 14452
imp 14453 89
imp 1742 3955
+ 8051 1
= 14456 1674
imp 14457 89
imp 2869 14458
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
imp 1227 14463
imp 14464 89
imp 14455 14465
imp 14466 89
= 4451 690
imp 14468 89
imp 4449 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 4445 14474
imp 14475 89
imp 4441 14476
imp 14477 89
imp 14356 191
* 9869 5
+ 14480 1
= 14481 1674
imp 14482 89
imp 14365 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14361 14488
imp 14489 89
imp 14479 14490
imp 14491 89
imp 14478 14492
imp 14467 14493
imp 4445 14494
imp 1227 14495
imp 2728 1447
= 14143 2265
imp 14498 89
imp 2737 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 2733 14504
imp 14505 89
imp 14497 14506
imp 14507 89
= 9868 17
imp 14509 89
imp 9238 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 9234 14515
imp 14516 89
imp 9867 14517
imp 14518 89
= 9869 0
imp 14520 191
= 216 9659
imp 14522 89
all 14523
imp 14524 89
= 7 9686
imp 14526 89
all 14527
imp 14528 89
* 9659 5
+ 14530 1
= 14531 2265
imp 14532 89
imp 14529 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14525 14538
imp 14539 89
imp 14521 14540
imp 14541 89
imp 14519 14542
imp 14508 14543
imp 9234 14544
imp 2733 14545
all 14546
imp 2588 1447
= 14152 2241
imp 14549 89
imp 2597 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
imp 2593 14555
imp 14556 89
imp 14548 14557
imp 14558 89
= 14142 0
imp 14560 191
= 216 2685
imp 14562 89
all 14563
imp 14564 89
= 7 9141
imp 14566 89
all 14567
imp 14568 89
* 2685 5
+ 14570 1
= 14571 2241
imp 14572 89
imp 14569 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14565 14578
imp 14579 89
imp 14561 14580
imp 14581 89
imp 1511 14582
imp 14559 14583
imp 493 14584
imp 2593 14585
all 14586
all 14587
= 147 2248
imp 14589 89
imp 1487 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 359 14595
imp 14596 89
imp 1483 14597
imp 14598 89
= 1525 2248
imp 14600 89
imp 1523 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 1518 14606
imp 14607 89
imp 1513 14608
imp 14609 89
imp 1511 14610
imp 14599 14611
imp 493 14612
imp 359 14613
all 14614
all 14615
all 14616
spec 1544 690 3033
spec 14617 112 14618
spec 14588 519 14619
spec 14547 512 14620
spec 14496 127 14621
imp 9498 229
imp 9513 229
all 14624
= 216 7284
imp 14626 89
all 14627
imp 14628 89
spec 1222 1402 3033
= 216 4450
imp 14631 89
all 14632
imp 14633 89
imp 229 14634
imp 4445 14635
spec 236 519 3033
spec 14636 519 14637
mp 2169 14638 8795
mp 2169 14639 8795
mp 14629 14630 14640
spec 14625 364 14641
spec 14623 112 14642
mp 9464 14643 3033
mp 359 14622 14644
mp 2169 14645 8795
mp 14454 14646 3033
mp 14441 14647 3033
mp 14427 3033 14648
imp 11716 14397
imp 14397 11716
imp 14651 89
imp 14650 14652
= 14056 1674
imp 14654 89
all 14655
imp 14656 89
imp 2173 14657
imp 14657 2173
imp 14659 89
imp 14658 14660
imp 14661 89
imp 14467 14662
imp 1227 14663
= 12328 2265
imp 14665 89
all 14666
imp 14667 89
imp 204 14668
imp 14668 204
imp 14670 89
imp 14669 14671
imp 14672 89
imp 14508 14673
imp 2733 14674
all 14675
= 1453 2241
imp 14677 89
imp 1452 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 493 14683
imp 14684 89
imp 1448 14685
imp 14686 89
= 1500 2241
imp 14688 89
all 14689
imp 14690 89
imp 204 14691
imp 14691 204
imp 14693 89
imp 14692 14694
imp 14695 89
imp 14687 14696
imp 493 14697
all 14698
all 14699
spec 1668 690 3033
spec 14700 112 14701
spec 14676 512 14702
spec 14664 519 14703
mp 359 14704 14644
mp 14454 14705 3033
mp 14650 3033 3033
intro 14707
intro 14708
mp 14653 14706 14709
intro 14710
dne 14711
mp 11716 14712 3033
mp 14397 3033 14713
mp 14401 14714 3033
intro 14715
mp 14404 14649 14716
intro 14717
subst 14389 17 1 14392 14718
subst 14352 9658 5 14355 14719
intro 14720
intro 14721
gen 14722
gen 14723
intro 14724
mp 1766 3033 3033
intro 14726
intro 14727
mp 1768 3033 14728
intro 14729
dne 14730
mp 1766 14725 14731
intro 14732
mp 1760 3033 3033
intro 14734
intro 14735
mp 1768 3033 14736
intro 14737
dne 14738
mp 1760 14733 14739
intro 14740
mp 1769 3033 3033
intro 14742
intro 14743
mp 1771 3033 14744
intro 14745
dne 14746
mp 1769 14741 14747
intro 14748
mp 1756 3033 3033
intro 14750
intro 14751
mp 1771 3033 14752
intro 14753
dne 14754
mp 1756 14749 14755
intro 14756
imp 1446 2728
+ 7476 1
= 14759 690
imp 14760 89
imp 1452 14761
imp 14762 89
imp 14763 89
all 14764
imp 14765 89
imp 493 14766
imp 14767 89
imp 14758 14768
imp 14769 89
= 113 690
imp 14771 89
all 14772
imp 14773 89
imp 14774 13865
imp 14775 89
imp 14776 89
imp 14770 14777
imp 14778 89
imp 8952 14779
imp 11868 14780
= 12726 801
imp 14782 89
imp 423 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 225 14788
imp 14789 89
imp 12724 14790
imp 14791 89
imp 14792 14323
imp 14793 89
imp 8555 14794
imp 11890 14795
all 14796
spec 14797 5 3033
spec 14781 1 14798
mp 1705 14799 3033
mp 1741 14800 3033
mp 1772 14757 14801
mp 14329 3033 14802
intro 14803
gen 14804
mp 9161 9181 14805
intro 14806
dne 14807
mp 14281 3033 14808
intro 14809
gen 14810
mp 9090 9091 14811
intro 14812
dne 14813
intro 14814
intro 14815
intro 14816
intro 14817
gen 14818
gen 14819
gen 14820
gen 14821
gen 14822
mp 1908 14264 14823
intro 14824
all 1455
imp 14826 89
= 1500 348
imp 14828 89
all 14829
imp 14830 89
= 147 1514
imp 14832 89
all 14833
imp 14834 89
= 12518 5
imp 14836 89
all 14837
imp 14838 89
= 147 5
imp 14840 89
all 14841
imp 14842 89
imp 14839 14843
imp 14835 14844
= 2870 17
imp 14846 89
all 14847
imp 14848 89
all 2872
imp 14850 89
imp 108 14851
imp 14849 14852
all 14853
spec 125 70 3033
spec 14854 69 14855
spec 14845 112 14856
= 147 1602
imp 14858 89
all 14859
imp 14860 89
imp 108 14861
imp 14127 14862
= 9052 9039
imp 14864 89
all 14865
imp 14866 89
imp 108 14867
imp 14131 14868
all 14869
= 2750 112
imp 14871 89
all 14872
imp 14873 89
= 14143 148
imp 14875 89
all 14876
imp 14877 89
imp 108 14878
imp 14874 14879
all 14880
all 14881
spec 157 17 3033
spec 14882 17 14883
spec 14870 1 14884
spec 14863 5 14885
mp 12039 14886 12070
mp 204 14887 3033
mp 14831 14857 14888
all 1605
imp 14890 89
imp 12512 14891
imp 12548 89
all 14893
imp 14894 89
imp 225 14895
imp 14896 89
imp 1634 14897
imp 14898 89
all 12546
imp 14900 89
imp 14899 14901
all 14902
spec 1643 112 3033
spec 14903 17 14904
spec 14892 5 14905
mp 1464 14906 3033
mp 14827 14889 14907
intro 14908
mp 1659 3033 14909
= 562 127
imp 14911 89
all 14912
imp 14913 89
spec 181 112 3033
= 562 148
imp 14916 89
all 14917
imp 14918 89
= 2258 146
imp 14920 89
all 14921
imp 14922 89
imp 14843 3476
imp 14923 14924
= 1997 17
imp 14926 89
all 14927
imp 14928 89
imp 108 2001
imp 14929 14930
all 14931
spec 125 283 3033
spec 14932 70 14933
spec 14925 112 14934
* 112 168
+ 14936 1
= 14937 148
imp 14938 89
all 14939
imp 14940 89
= 562 14936
imp 14942 89
all 14943
imp 14944 89
* 127 283
= 2258 14946
imp 14947 89
all 14948
imp 14949 89
+ 14946 1
= 14951 5
imp 14952 89
all 14953
imp 14954 89
imp 14955 3476
imp 14950 14956
spec 14932 1645 14933
spec 14957 70 14958
* 127 6
= 2258 14960
imp 14961 89
all 14962
imp 14963 89
imp 12512 14964
imp 359 14965
= 1997 1645
imp 14967 89
all 14968
imp 14969 89
imp 14899 14970
imp 225 14971
all 14972
spec 1653 112 3033
spec 14973 17 14974
spec 14966 5 14975
mp 493 14976 3033
mp 1464 14977 3033
mp 14945 14959 14978
= 14951 1602
imp 14980 89
all 14981
imp 14982 89
imp 4643 14983
imp 14127 14984
spec 14870 6 14884
spec 14985 1 14986
mp 12039 14987 12070
imp 204 89
spec 559 1 3033
spec 558 5 14990
mp 14989 14991 3033
mp 186 14988 14992
mp 14941 14979 14993
mp 14919 14935 14994
mp 1658 14995 3033
mp 14914 14915 14996
intro 14997
dne 14998
intro 14999
mp 1660 14910 15000
intro 15001
intro 15002
intro 15003
gen 15004
gen 15005
gen 15006
gen 15007
mp 1669 14825 15008
intro 15009
mp 1635 3033 3033
intro 15011
intro 15012
mp 1637 3033 15013
intro 15014
dne 15015
mp 225 15016 3033
+ 5 348
s 15018
+ 15019 1
= 15020 14936
imp 15021 89
all 15022
imp 15023 89
= 562 15019
imp 15025 89
all 15026
imp 15027 89
+ 17 1514
s 15029
= 2258 15030
imp 15031 89
all 15032
imp 15033 89
+ 15030 1
= 15035 5
imp 15036 89
all 15037
imp 15038 89
imp 15039 3476
imp 15034 15040
+ 1 69
s 15042
spec 14932 15043 14933
spec 15041 1645 15044
= 283 15043
= 561 1
imp 15047 3476
spec 110 283 3033
spec 15048 15043 15049
= 561 193
= 445 1
+ 1 12160
= 1 15018
= 15018 8
refl 15042
law 15056
subst 15055 69 12160 12172 15057
subst 15054 15042 15053 15058 15057
+ 12160 1
+ 1 1881
= 1882 15061
spec 15 12160 3033
spec 15062 1 15063
= 445 13
refl 1441
law 15066
subst 15065 69 12160 12172 15067
subst 15052 15060 15053 15064 15068
subst 15052 15053 15042 15059 15069
= 1 445
subst 15071 1441 112 3033 15067
subst 7196 1441 15042 15070 15072
refl 283
law 15074
subst 15051 112 15042 15073 15075
mp 15046 15050 15076
mp 15028 15045 15077
+ 112 348
+ 15079 1
= 15080 14936
imp 15081 89
all 15082
imp 15083 89
= 15020 15079
imp 15085 89
all 15086
imp 15087 89
+ 127 1514
= 15035 15089
imp 15090 89
all 15091
imp 15092 89
+ 15089 1
= 15094 5
imp 15095 89
all 15096
imp 15097 89
imp 15098 15039
imp 15093 15099
+ 112 1519
s 15101
+ 15102 1
= 15103 17
imp 15104 89
all 15105
imp 15106 89
= 15103 5
imp 15108 89
all 15109
imp 15110 89
imp 108 15111
imp 15107 15112
all 15113
+ 17 69
spec 125 15043 3033
spec 15114 15115 15116
spec 15100 1645 15117
= 1453 348
imp 15119 89
all 15120
imp 15121 89
= 169 127
imp 15123 89
all 15124
imp 15125 89
+ 127 5
= 15035 15127
imp 15128 89
all 15129
imp 15130 89
imp 14839 15131
imp 15126 15132
+ 112 17
s 15134
+ 15135 1
= 15136 475
imp 15137 89
all 15138
imp 15139 89
imp 108 15140
imp 1596 15141
all 15142
spec 1480 1 3033
spec 1479 17 15144
spec 15143 69 15145
spec 15133 69 15146
mp 423 15147 3033
spec 92 69 3033
mp 15122 15148 15149
mp 15088 15118 15150
= 15115 1645
= 15079 1
imp 15153 15098
spec 110 15115 3033
spec 15154 1645 15155
+ 12160 17
= 1 14936
= 14936 1
* 17 8302
+ 51 17
* 112 15161
= 15162 1
+ 17 12160
+ 1 112
= 113 15165
spec 15 17 3033
spec 15166 12160 15167
* 17 51
+ 15169 69
* 112 51
+ 15171 348
= 15172 1
= 15079 113
refl 15115
law 15175
subst 15174 69 12160 12172 15176
+ 1 348
= 15172 15178
spec 53 17 3033
refl 15170
law 15181
subst 15179 15169 17 15180 15182
subst 15173 15115 15164 15177 15183
* 112 216
+ 15171 238
= 15185 15186
* 127 8
+ 1602 12101
= 15188 15189
all 15190
spec 74 17 3033
spec 15191 51 15192
spec 15187 5 15193
subst 15163 15170 15164 15184 15194
subst 15163 15164 15157 15168 15195
= 14936 238
= 168 1
+ 5 51
= 25 42
spec 15 5 3033
spec 15200 51 15201
+ 17 51
= 1 15203
= 15203 1
+ 5 0
s 15206
+ 17 0
s 15208
= 15209 193
add0 5
law 15211
refl 15207
law 15213
subst 15210 15206 5 15212 15214
addS 5 0
law 15216
subst 15205 15207 6 15215 15217
refl 15199
law 15219
subst 15204 15199 6 15218 15220
subst 15198 15199 8302 15202 15221
refl 1645
law 15223
subst 15197 6 8302 15222 15224
subst 15159 15160 15157 15196 15225
subst 15158 1645 15157 15226 15224
subst 15153 15164 15157 15168 15177
subst 15153 15157 1645 15227 15228
mp 15152 15156 15229
mp 15084 15151 15230
mp 15024 15078 15231
intro 15232
mp 1442 3033 3033
intro 15234
intro 15235
mp 1444 3033 15236
intro 15237
dne 15238
mp 1442 15233 15239
intro 15240
mp 423 3033 3033
intro 15242
intro 15243
mp 1444 3033 15244
intro 15245
dne 15246
mp 423 15241 15247
intro 15248
mp 1445 15249 3033
mp 14945 3033 15250
intro 15251
gen 15252
mp 1547 15017 15253
intro 15254
dne 15255
intro 15256
intro 15257
gen 15258
gen 15259
gen 15260
mp 1654 15010 15261
intro 15262
imp 1568 89
all 15264
imp 1447 3998
= 1576 364
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
imp 379 15271
imp 15272 89
imp 225 15273
imp 15274 89
imp 15266 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
spec 1591 17 3033
spec 15280 5 15281
spec 1455 1 3033
imp 1482 3998
+ 12101 5
= 15285 364
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
imp 1452 15290
imp 15291 89
imp 359 15292
imp 15293 89
imp 15284 15294
imp 15295 89
imp 15296 1454
imp 12529 15297
imp 1742 4682
* 364 1
+ 15300 5
= 15301 512
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
imp 1487 15306
imp 15307 89
imp 1227 15308
imp 15309 89
imp 15299 15310
imp 15311 89
imp 15312 1604
imp 12542 15313
all 15314
= 1 512
imp 1446 15316
= 1557 519
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
imp 423 15322
imp 15323 89
imp 493 15324
imp 15325 89
imp 15317 15326
imp 15327 89
imp 15328 12545
imp 10059 15329
all 15330
all 15331
spec 1632 112 3033
spec 15332 17 15333
spec 15315 5 15334
spec 15298 1 15335
mp 1464 15336 3033
mp 1568 15337 3033
mp 1442 15283 15338
intro 15339
mp 14827 3033 15340
intro 15341
gen 15342
mp 15265 15282 15343
intro 15344
dne 15345
intro 15346
gen 15347
gen 15348
gen 15349
mp 1644 15263 15350
intro 15351
imp 15296 1457
imp 12529 15353
imp 359 15354
imp 15312 1607
imp 12542 15356
imp 1227 15357
all 15358
imp 15328 12548
imp 10059 15360
imp 493 15361
all 15362
all 15363
spec 1626 112 3033
spec 15364 17 15365
spec 15359 5 15366
spec 15355 1 15367
mp 493 15368 12276
mp 1464 15369 3033
mp 1568 15370 3033
mp 1444 15371 15236
intro 15372
dne 15373
mp 1442 3033 15374
intro 15375
mp 1556 3033 3033
intro 15377
intro 15378
mp 1567 3033 15379
intro 15380
dne 15381
mp 1446 15382 3033
spec 3 1 3033
= 348 1
* 0 5
spec 49 5 3033
= 348 11953
refl 69
law 15389
subst 15388 17 0 3033 15390
subst 15385 15386 0 15387 15391
subst 15065 69 0 15392 15067
subst 15052 2 1 15384 15393
subst 15052 1 112 15383 15394
mp 1442 3033 15395
intro 15396
mp 12250 15376 15397
intro 15398
dne 15399
intro 15400
intro 15401
gen 15402
gen 15403
gen 15404
gen 15405
mp 1633 15352 15406
intro 15407
mp 493 12256 3033
= 445 127
imp 15410 89
imp 15126 15411
imp 15412 89
+ 12101 17
= 15414 364
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 15126 15419
imp 15420 89
imp 1596 15416
imp 15422 89
+ 1519 1
= 15424 512
imp 15425 89
imp 2869 15426
imp 15427 89
= 5 17
imp 15429 89
imp 8148 15430
= 14056 512
imp 15432 89
imp 2869 15433
imp 15434 89
imp 3806 1610
imp 15436 89
imp 15435 15437
imp 12309 15438
spec 12339 1 12392
spec 15439 17 15440
mp 12304 15441 3033
mp 15423 15442 3033
mp 15429 3033 3033
intro 15444
intro 15445
mp 15431 15443 15446
intro 15447
dne 15448
subst 15428 5 17 15449 3033
intro 15450
mp 1596 3033 3033
mp 15415 15452 3033
intro 15453
mp 15423 15451 15454
mp 1601 3033 15455
intro 15456
gen 15457
mp 15417 3033 15458
intro 15459
dne 15460
intro 15461
mp 15418 3033 3033
intro 15463
intro 15464
mp 15420 3033 15465
intro 15466
dne 15467
mp 15418 15462 15468
intro 15469
mp 15126 3033 3033
intro 15471
intro 15472
mp 15420 3033 15473
intro 15474
dne 15475
mp 15126 15470 15476
intro 15477
imp 1482 2369
imp 359 15421
imp 15480 89
imp 15479 15481
mp 15480 3033 3033
intro 15483
intro 15484
mp 15482 3033 15485
intro 15486
dne 15487
mp 359 15488 3033
mp 15421 15478 15489
intro 15490
mp 1454 15491 12433
intro 15492
mp 1452 15493 12438
intro 15494
mp 1457 15495 3033
mp 15413 3033 15496
intro 15497
gen 15498
mp 1459 15409 15499
intro 15500
dne 15501
intro 15502
intro 15503
intro 15504
gen 15505
gen 15506
gen 15507
gen 15508
mp 1627 15408 15509
intro 15510
= 364 193
imp 15512 89
all 15513
spec 337 127 3033
= 216 283
imp 15516 89
all 15517
imp 15518 89
= 216 561
imp 15520 89
all 15521
imp 15522 89
imp 1399 229
imp 15523 15524
spec 3325 168 3326
spec 15525 127 15526
imp 97 220
spec 175 0 3033
spec 15528 17 15529
mp 12262 15530 12269
mp 15519 15527 15531
intro 15452
intro 15533
mp 1600 3033 15534
intro 15535
dne 15536
mp 1596 15532 15537
mp 1227 15515 15538
= 127 17
imp 1608 89
imp 15540 15541
imp 15542 89
= 562 6
imp 15544 89
all 15545
imp 15546 89
* 193 127
+ 15548 112
= 15549 512
imp 15550 89
imp 15547 15551
imp 15552 89
* 193 17
+ 15554 5
= 15555 512
imp 15556 89
imp 173 15557
imp 15558 89
= 8 512
imp 15560 89
all 15561
imp 15562 89
= 364 1
imp 15563 15564
imp 2754 15565
spec 214 127 3033
spec 15566 17 15567
= 665 168
imp 15569 89
all 15570
imp 15571 89
* 6 112
+ 15573 17
= 15574 519
+ 58 127
= 15576 519
imp 15577 363
imp 15575 15578
imp 15572 15579
= 562 283
imp 15581 89
all 15582
imp 15583 89
* 168 5
+ 15585 112
= 15586 690
* 168 1
+ 15588 364
= 15589 690
imp 15590 204
imp 15587 15591
imp 15584 15592
all 15593
= 2258 561
imp 15595 89
all 15596
imp 15597 89
+ 5639 127
= 15599 801
= 587 801
imp 15601 204
imp 15600 15602
imp 15598 15603
all 15604
all 15605
= 569 1674
= 572 1674
imp 15608 204
imp 15607 15609
imp 567 15610
all 15611
all 15612
all 15613
= 569 2265
= 572 2265
imp 15616 204
imp 15615 15617
imp 567 15618
all 15619
all 15620
all 15621
all 15622
spec 581 512 3033
spec 15623 1 15624
spec 15614 5 15625
spec 15606 112 15626
spec 15594 17 15627
spec 15580 127 15628
mp 173 15629 3033
mp 15556 15630 3033
mp 15550 15631 3033
mp 9050 15568 15632
= 2258 168
imp 15634 89
all 15635
imp 15636 89
* 6 364
+ 15638 127
= 15639 519
+ 58 17
= 15641 519
imp 15642 15563
imp 15640 15643
imp 15637 15644
= 1997 283
imp 15646 89
all 15647
imp 15648 89
+ 15585 364
= 15650 690
+ 15588 112
= 15652 690
imp 15653 204
imp 15651 15654
imp 15649 15655
all 15656
= 1762 561
imp 15658 89
all 15659
imp 15660 89
+ 5639 512
= 15662 801
imp 15663 15602
imp 15661 15664
all 15665
all 15666
spec 15614 112 15625
spec 15667 5 15668
spec 15657 127 15669
spec 15645 17 15670
mp 15547 15671 3033
mp 15550 15672 3033
mp 15556 15673 3033
mp 2379 15633 15674
mp 15540 3033 15675
+ 15548 5
= 15549 15677
+ 1 127
= 15679 42
imp 15680 15540
= 8277 13
imp 15682 12333
all 15683
spec 46 112 3033
spec 15684 5 15685
spec 15681 15548 15686
= 15639 1
= 519 1
= 15574 15641
subst 4682 127 17 15675 4684
refl 15555
law 15692
subst 15690 17 127 15691 15693
= 1 15574
subst 15695 15555 512 3033 15693
subst 15689 15555 15677 15694 15696
subst 15688 512 15677 15697 3033
mp 15678 15687 15698
mp 1608 15676 15699
intro 15700
intro 15701
mp 15556 3033 3033
intro 15703
intro 15704
mp 15558 3033 15705
intro 15706
dne 15707
mp 15556 15702 15708
intro 15709
mp 173 3033 3033
intro 15711
intro 15712
mp 15558 3033 15713
intro 15714
dne 15715
mp 173 15710 15716
intro 15717
+ 1044 17
= 15719 519
imp 15720 89
imp 4643 15721
imp 15722 89
subst 15723 364 193 3033 3033
mp 15559 15718 15724
intro 15725
mp 15550 3033 3033
intro 15727
intro 15728
mp 15552 3033 15729
intro 15730
dne 15731
mp 15550 15726 15732
intro 15733
mp 15547 3033 3033
intro 15735
intro 15736
mp 15552 3033 15737
intro 15738
dne 15739
mp 15547 15734 15740
intro 15741
+ 8383 127
= 15743 519
imp 15744 89
imp 3476 15745
imp 15746 89
subst 15747 364 193 3033 3033
mp 15553 15742 15748
mp 15543 3033 15749
intro 15750
gen 15751
mp 15514 15539 15752
intro 15753
dne 15754
intro 15755
intro 15756
gen 15757
gen 15758
gen 15759
gen 15760
gen 15761
gen 15762
mp 1620 15511 15763
intro 15764
imp 15265 89
imp 15296 89
all 15767
imp 15768 89
spec 15767 1 3033
imp 1457 15296
imp 1607 15312
all 15772
imp 12548 15328
all 15774
all 15775
spec 1572 112 3033
spec 15776 17 15777
spec 15773 5 15778
spec 15771 1 15779
mp 1445 15780 3033
mp 1568 15770 15781
intro 15782
mp 15769 3033 15783
intro 15784
gen 15785
mp 1547 3033 15786
intro 15787
dne 15788
mp 15766 3033 15789
intro 15790
gen 15791
mp 1550 12502 15792
intro 15793
dne 15794
mp 1590 3033 15795
intro 15796
= 5 5
imp 191 15798
+ 59 17
= 15800 17
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
imp 186 15805
imp 15806 89
imp 229 15807
imp 15808 89
imp 15799 15809
imp 15810 89
spec 1588 5 3033
refl 5
law 15813
intro 15814
mp 15799 3033 15815
mp 15808 15816 12599
intro 15817
mp 15811 15812 15818
intro 15819
mp 1590 3033 15820
intro 15821
mp 192 15797 15822
intro 15823
dne 15824
gen 15825
gen 15826
mp 1592 15765 15827
intro 15828
spec 12591 17 12592
= 216 168
imp 15831 89
all 15832
imp 15833 89
imp 186 229
imp 15834 15835
spec 3325 193 3326
spec 15836 17 15837
spec 15528 1 15529
mp 97 15839 12496
mp 220 15838 15840
mp 423 15841 15247
mp 493 15830 15842
subst 1555 17 0 3033 5394
mp 12257 15843 15844
intro 15845
dne 15846
intro 15847
mp 1556 3033 15848
mp 423 3033 15247
spec 1559 5 3033
mp 1442 15851 15239
intro 15852
mp 1561 15850 15853
intro 15854
intro 15855
mp 1565 15849 15856
intro 15857
intro 15858
gen 15859
gen 15860
gen 15861
gen 15862
mp 1573 15829 15863
intro 15864
spec 337 1 3033
mp 229 15866 3033
imp 2543 89
all 15868
imp 15869 89
imp 8778 89
all 15871
imp 15872 89
subst 1574 5 193 3033 15814
= 7 168
imp 15875 89
all 15876
imp 15877 89
+ 15588 5
= 15879 127
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
imp 15878 15884
imp 15885 89
imp 15886 89
all 15887
spec 300 1 3033
spec 299 17 15889
= 7 561
imp 15891 89
all 15892
imp 15893 89
+ 5639 1
= 15895 364
imp 15896 89
imp 15894 15897
imp 15898 89
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
= 7 563
imp 15906 89
all 15907
imp 15908 89
+ 568 1
= 15910 512
imp 15911 89
imp 15909 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
all 15918
imp 15919 89
spec 15918 1 3033
imp 586 15881
imp 15922 89
spec 15900 5 3033
mp 586 3033 3033
mp 15880 15925 3033
intro 15926
mp 15923 15924 15927
intro 15928
mp 15902 15921 15929
intro 15930
mp 15920 3033 15931
intro 15932
gen 15933
mp 15882 3033 15934
intro 15935
dne 15936
intro 15937
mp 15883 3033 3033
intro 15939
intro 15940
mp 15885 3033 15941
intro 15942
dne 15943
mp 15883 15938 15944
intro 15945
mp 15878 3033 3033
intro 15947
intro 15948
mp 15885 3033 15949
intro 15950
dne 15951
mp 15878 15946 15952
intro 15953
mp 15886 15954 3033
mp 15905 3033 15955
intro 15956
gen 15957
mp 15888 15890 15958
intro 15959
dne 15960
subst 15873 193 5 15874 15961
mp 15870 3033 15962
intro 15963
gen 15964
mp 196 15867 15965
intro 15966
dne 15967
intro 15968
gen 15969
gen 15970
mp 1554 15865 15971
intro 15972
mp 359 12283 3033
imp 11959 1447
* 1519 17
+ 15976 1
= 15977 512
imp 15978 89
imp 11968 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
imp 11964 15984
imp 15985 89
imp 15975 15986
imp 15987 89
= 147 112
imp 15989 89
imp 1487 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
imp 359 15995
imp 15996 89
imp 1483 15997
mp 15996 3033 3033
intro 15999
intro 16000
mp 15998 3033 16001
intro 16002
dne 16003
mp 359 16004 3033
imp 11989 1446
* 3815 112
+ 16007 1
= 16008 519
imp 16009 89
imp 11998 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
imp 11994 16015
imp 16016 89
imp 16006 16017
imp 16018 89
+ 12055 17
s 16020
+ 16021 1
= 16022 3815
imp 16023 89
all 16024
imp 16025 89
+ 15976 15301
= 16027 512
imp 16028 89
imp 16026 16029
imp 16030 89
= 3815 0
imp 16032 1482
= 216 6021
imp 16034 89
all 16035
imp 16036 89
= 7 8628
imp 16038 89
all 16039
imp 16040 89
* 6021 127
+ 16042 1
= 16043 690
imp 16044 89
imp 16041 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
imp 16037 16050
imp 16051 89
imp 16033 16052
imp 16053 89
imp 16012 16054
* 6021 5
+ 16056 1
= 16057 690
imp 16058 89
imp 16041 16059
imp 16060 89
= 6021 0
imp 16062 1447
= 216 8628
imp 16064 89
all 16065
imp 16066 89
* 8628 17
+ 16068 1
= 16069 801
imp 16070 89
imp 8661 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 16067 16076
imp 16077 89
imp 16063 16078
imp 16079 89
imp 16061 16080
all 16081
= 1441 801
imp 16083 89
imp 423 16084
imp 16085 89
= 1453 1674
imp 16087 89
imp 1452 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 493 16093
imp 16094 89
imp 1448 16095
imp 16096 89
imp 16086 16097
all 16098
all 16099
spec 1468 512 3033
spec 16100 1519 16101
spec 16082 17 16102
spec 16055 15301 16103
* 512 6
+ 16105 1
= 16106 3815
imp 16107 89
all 16108
imp 16109 89
= 16022 16105
imp 16111 89
all 16112
imp 16113 89
+ 14151 112
s 16115
+ 16116 1
* 519 168
= 16117 16118
imp 16119 89
all 16120
imp 16121 89
+ 16118 1
= 16123 5
imp 16124 89
all 16125
imp 16126 89
= 16117 5
imp 16128 89
all 16129
imp 16130 89
imp 16127 16131
imp 16122 16132
+ 12360 127
s 16134
+ 16135 1
= 16136 17
imp 16137 89
all 16138
imp 16139 89
= 16136 5
imp 16141 89
all 16142
imp 16143 89
imp 108 16144
imp 16140 16145
all 16146
* 364 193
s 15301
spec 125 16149 3033
spec 16147 16148 16150
spec 16133 1519 16151
+ 17 12055
s 16153
+ 16154 1
= 16155 16105
imp 16156 89
all 16157
imp 16158 89
= 16022 16154
imp 16160 89
all 16161
imp 16162 89
+ 112 14151
s 16164
= 16117 16165
imp 16166 89
all 16167
imp 16168 89
+ 16165 1
= 16170 5
imp 16171 89
all 16172
imp 16173 89
imp 16174 16131
imp 16169 16175
+ 5 15300
s 16177
spec 16147 16178 16150
spec 16176 16148 16179
= 16149 16178
= 16021 1
imp 16182 16131
spec 110 16149 3033
spec 16183 16178 16184
+ 8383 5
+ 51 16186
= 1 16154
= 16154 1
+ 16186 51
+ 923 17
+ 16191 51
= 16192 1
+ 8383 8302
+ 923 216
+ 51 14331
= 16195 16196
+ 12725 8
+ 5 12726
= 16198 16199
all 16200
spec 34 8383 3033
spec 16201 51 16202
spec 16197 5 16203
+ 8383 15199
+ 923 15203
= 16206 14331
refl 16205
law 16208
subst 16207 15199 8302 15202 16209
+ 16191 1
+ 923 25
= 16211 16212
+ 12725 5
+ 16214 1
= 16215 16198
all 16216
spec 23 8383 3033
spec 16217 5 16218
spec 16213 51 16219
subst 16193 16205 16194 16210 16220
subst 16193 16194 16187 16204 16221
s 16186
= 1 16192
+ 16186 0
s 16225
+ 16191 0
s 16227
= 16228 193
add0 16186
law 16230
refl 16226
law 16232
subst 16229 16225 16186 16231 16233
addS 16186 0
law 16235
subst 16193 16226 16223 16234 16236
refl 16190
law 16238
subst 16224 16190 16223 16237 16239
= 16154 193
= 16153 1
+ 5 8383
spec 15200 8383 15201
= 16153 25
* 512 1
= 16246 11510
spec 66 364 3033
spec 16247 1 16248
refl 16177
law 16250
subst 16245 15300 8383 16249 16251
subst 16242 16243 16186 16244 16252
refl 16178
law 16254
subst 16241 16177 16186 16253 16255
subst 16189 16223 16190 16240 16256
subst 16189 16190 16187 16222 16257
subst 16188 16178 16187 16258 16255
= 16021 193
= 16020 42
refl 15301
law 16262
subst 16261 15300 8383 16249 16263
refl 16149
law 16265
subst 16260 15301 16186 16264 16266
subst 16182 16223 16190 16240 16267
subst 16182 16190 16187 16222 16268
subst 16182 16187 16178 16259 16269
mp 16181 16185 16270
mp 16163 16180 16271
+ 512 12055
+ 16273 1
= 16274 16105
imp 16275 89
all 16276
imp 16277 89
= 16155 16273
imp 16279 89
all 16280
imp 16281 89
+ 519 14151
= 16170 16283
imp 16284 89
all 16285
imp 16286 89
+ 16283 1
= 16288 5
imp 16289 89
all 16290
imp 16291 89
imp 16292 16174
imp 16287 16293
+ 127 12360
s 16295
+ 16296 1
= 16297 17
imp 16298 89
all 16299
imp 16300 89
= 16297 5
imp 16302 89
all 16303
imp 16304 89
imp 108 16305
imp 16301 16306
all 16307
+ 364 15300
spec 125 16178 3033
spec 16308 16309 16310
spec 16294 16148 16311
= 12328 12055
imp 16313 89
all 16314
imp 16315 89
= 14152 5
imp 16317 89
all 16318
imp 16319 89
= 16170 11445
imp 16321 89
all 16322
imp 16323 89
imp 16320 16324
imp 4721 16325
= 1471 10373
imp 16327 89
all 16328
imp 16329 89
imp 108 16330
imp 6168 16331
all 16332
+ 364 17
s 16334
+ 16335 1
= 16336 135
imp 16337 89
all 16338
imp 16339 89
imp 108 16340
imp 2368 16341
all 16342
all 16343
spec 1480 5 3033
spec 16344 364 16345
spec 16333 15300 16346
spec 16326 15300 16347
mp 683 16348 3033
spec 92 15300 3033
mp 16316 16349 16350
mp 16282 16312 16351
= 16309 16148
= 16273 1
imp 16354 16292
spec 110 16309 3033
spec 16355 16148 16356
+ 8383 364
= 1 16105
= 16105 1
* 364 216
* 512 8302
= 16362 1
+ 364 8383
spec 11436 8383 11437
* 364 51
+ 16366 15300
* 512 51
+ 16368 12055
= 16369 1
= 16273 2750
refl 16309
law 16372
subst 16371 15300 8383 16249 16373
+ 1 12055
= 16369 16375
spec 53 364 3033
refl 16367
law 16378
subst 16376 16366 364 16377 16379
subst 16370 16309 16364 16374 16380
* 512 216
+ 16368 16246
= 16382 16383
* 519 8
* 519 1
+ 4088 16386
= 16385 16387
all 16388
spec 74 364 3033
spec 16389 51 16390
spec 16384 1 16391
subst 16363 16367 16364 16381 16392
subst 16363 16364 16358 16365 16393
= 16105 16246
= 6 1
+ 1 51
spec 15 1 3033
spec 14 51 16398
= 1 15199
= 15199 1
s 13818
= 15207 193
add0 1
law 16404
refl 16402
law 16406
subst 16403 13818 1 16405 16407
addS 1 0
law 16409
subst 16401 16402 193 16408 16410
refl 16397
law 16412
subst 16400 16397 193 16411 16413
subst 16396 16397 216 16399 16414
refl 16148
law 16416
subst 16395 193 216 16415 16417
subst 16360 16361 16358 16394 16418
subst 16359 16148 16358 16419 16417
subst 16354 16364 16358 16365 16374
subst 16354 16358 16148 16420 16421
mp 16353 16357 16422
mp 16278 16352 16423
mp 16159 16272 16424
mp 16114 16152 16425
= 2611 519
imp 16427 89
all 16428
imp 16429 89
= 16123 4088
imp 16431 89
all 16432
imp 16433 89
imp 186 16434
imp 16430 16435
= 6179 4256
imp 16437 89
all 16438
imp 16439 89
imp 108 16440
imp 8806 16441
all 16442
* 801 17
+ 16444 1
= 16445 148
imp 16446 89
all 16447
imp 16448 89
imp 108 16449
imp 4439 16450
all 16451
all 16452
spec 157 364 3033
spec 16453 364 16454
spec 16443 193 16455
spec 16436 127 16456
spec 92 364 3033
mp 14141 16457 16458
mp 1487 16459 3033
mp 16110 16426 16460
mp 16026 3033 16461
+ 16007 16020
= 16463 1
* 364 147
+ 16465 5
+ 1124 5
* 512 16467
+ 16468 17
= 16469 1
+ 16246 17
= 16469 16471
refl 16466
law 16473
subst 16472 147 112 3033 16474
subst 16470 16467 512 3033 16475
* 127 364
* 17 16477
+ 5 16478
+ 8383 16479
= 1 16469
+ 8383 16478
+ 16482 5
* 364 512
* 112 16484
+ 923 16485
+ 16486 17
= 16487 1
+ 16478 5
+ 8383 16489
+ 16485 17
+ 923 16491
= 16492 14331
+ 16485 1
+ 1 16485
= 16494 16495
spec 15 16478 3033
spec 16496 5 16497
refl 16490
law 16499
subst 16493 16489 16479 16498 16500
+ 16486 1
+ 923 16494
= 16502 16503
spec 16217 16478 16218
spec 16504 5 16505
subst 16488 16490 16480 16501 16506
= 16469 42
= 16468 1
* 364 12131
+ 5 875
* 512 16511
= 16512 1
* 364 1980
+ 15300 16514
* 512 875
+ 12055 16516
= 16517 1
+ 8383 16514
+ 923 16516
= 16520 14331
= 16516 1
* 17 1519
* 112 3815
= 16524 238
spec 16247 127 16248
refl 16523
law 16527
subst 16525 1519 16477 16526 16528
* 1744 127
* 7476 1
* 112 16246
= 16531 16532
spec 12183 364 12184
spec 16533 127 16534
* 9051 127
* 512 112
* 16537 364
= 16538 8383
spec 16247 17 16248
refl 16536
law 16541
subst 16539 9051 1744 16540 16542
= 1 16538
* 16537 1
* 512 238
= 16545 16546
* 4088 1
* 519 59
= 16548 16549
all 16550
spec 86 364 3033
spec 16551 17 16552
spec 16547 127 16553
subst 16544 16536 16514 16554 16542
subst 16522 16536 16530 16543 16555
subst 16522 16530 16523 16535 16556
subst 16522 16523 16478 16529 16557
refl 16519
law 16559
subst 16521 16514 16478 16558 16560
+ 1 16516
= 16517 16562
refl 16515
law 16564
subst 16563 15300 8383 16249 16565
subst 16518 16519 16482 16561 16566
* 512 8
+ 12055 16246
= 16568 16569
spec 16389 1 16390
spec 16570 1980 16571
subst 16513 16515 16482 16567 16572
= 16468 16246
= 16467 1
+ 1 875
= 14213 16576
spec 15 1980 3033
spec 16577 1 16578
= 16467 13
= 15300 8383
spec 66 127 3033
spec 16581 17 16582
refl 147
law 16584
subst 16580 146 1980 16583 16585
subst 16575 1981 12131 16579 16586
refl 16465
law 16588
subst 16574 147 12131 16587 16589
subst 16509 16510 16482 16573 16590
subst 16508 16465 16482 16591 16474
subst 16470 16483 16480 16507 16592
subst 16481 16466 16480 16593 16474
+ 16478 16186
+ 16485 16191
= 16596 1
+ 16485 14331
= 16598 16503
* 512 519
* 127 16600
+ 16601 8
+ 16601 1
+ 5 16603
= 16602 16604
all 16605
spec 34 16478 3033
spec 16606 8383 16607
spec 16599 5 16608
subst 16597 16490 16480 16501 16609
+ 16478 15301
+ 16485 16020
= 16612 16494
refl 16611
law 16614
subst 16613 15301 16186 16264 16615
+ 1 16020
= 16463 16617
= 16007 1
* 16477 17
* 16484 112
= 16621 1
* 127 1744
* 364 7476
= 16624 1
* 1980 364
* 875 1
* 112 15300
= 16627 16628
spec 12183 127 12184
spec 16629 364 16630
* 146 364
* 1124 512
= 16633 11510
refl 16632
law 16635
subst 16634 146 1980 16583 16636
= 1 16633
* 1124 1
* 364 238
= 16639 16640
* 12055 1
* 512 59
= 16642 16643
all 16644
spec 86 127 3033
spec 16645 17 16646
spec 16641 364 16647
subst 16638 16632 16623 16648 16636
subst 16625 16632 16626 16637 16649
subst 16625 16626 16478 16631 16650
* 127 9051
* 364 16537
= 16653 15300
refl 16652
law 16655
subst 16654 9051 1744 16540 16656
* 16484 1
* 364 16246
= 16658 16659
spec 16645 364 16646
spec 16660 17 16661
subst 16622 16652 16623 16657 16662
subst 16622 16623 16478 16651 16663
= 16007 1044
refl 15976
law 16666
subst 16665 1519 16477 16526 16667
subst 16619 16620 16478 16664 16668
refl 16027
law 16670
subst 16618 15976 16478 16669 16671
subst 16464 16611 16595 16616 16672
subst 16464 16595 16480 16610 16673
subst 16464 16480 16466 16594 16674
subst 16464 16466 512 16476 16675
mp 16028 16462 16676
intro 16677
mp 16031 16104 16678
intro 16679
mp 15989 3033 3033
intro 16681
intro 16682
mp 15991 3033 16683
intro 16684
dne 16685
mp 15989 16680 16686
intro 16687
mp 15991 3033 12414
intro 16689
dne 16690
mp 1487 16688 16691
intro 16692
mp 15992 16693 3033
mp 16019 3033 16694
intro 16695
gen 16696
mp 15994 16005 16697
intro 16698
dne 16699
intro 16700
mp 1488 16701 12409
intro 16702
mp 1487 16703 12417
intro 16704
mp 1491 16705 3033
mp 15988 3033 16706
intro 16707
gen 16708
mp 1493 15974 16709
intro 16710
dne 16711
intro 16712
intro 16713
intro 16714
intro 16715
gen 16716
gen 16717
gen 16718
gen 16719
gen 16720
mp 1545 15973 16721
intro 16722
+ 561 17
+ 16724 1
= 16725 135
imp 16726 89
all 16727
imp 16728 89
= 1471 16724
imp 16730 89
all 16731
imp 16732 89
+ 364 112
s 16734
+ 16735 1
+ 563 112
= 16736 16737
imp 16738 89
all 16739
imp 16740 89
+ 16737 1
= 16742 5
imp 16743 89
all 16744
imp 16745 89
= 16736 5
imp 16747 89
all 16748
imp 16749 89
imp 16746 16750
imp 16741 16751
+ 1128 1
= 16753 17
imp 16754 89
all 16755
imp 16756 89
= 16753 5
imp 16758 89
all 16759
imp 16760 89
imp 108 16761
imp 16757 16762
all 16763
+ 283 5
s 135
spec 125 16766 3033
spec 16764 16765 16767
spec 16752 25 16768
= 16766 16765
= 1470 1
imp 16771 16750
spec 110 16766 3033
spec 16772 16765 16773
= 1 16724
s 128
= 562 16776
spec 11 112 3033
spec 16777 5 16778
refl 16765
law 16780
subst 16775 16765 16766 16779 16781
mp 16770 16774 16782
mp 16733 16769 16783
= 2258 127
imp 16785 89
all 16786
imp 16787 89
= 16742 15127
imp 16789 89
all 16790
imp 16791 89
imp 121 16792
imp 16788 16793
= 1997 364
imp 16795 89
all 16796
imp 16797 89
+ 867 17
+ 16799 1
= 16800 475
imp 16801 89
all 16802
imp 16803 89
imp 108 16804
imp 16798 16805
all 16806
= 1762 112
imp 16808 89
all 16809
imp 16810 89
+ 1761 17
+ 16812 1
= 16813 135
imp 16814 89
all 16815
imp 16816 89
imp 108 16817
imp 16811 16818
all 16819
all 16820
spec 144 283 3033
spec 16821 17 16822
spec 16807 5 16823
spec 16794 1 16824
mp 781 16825 3033
mp 108 16826 3033
mp 16729 16784 16827
intro 16828
intro 16829
gen 16830
gen 16831
gen 16832
gen 16833
mp 1481 16723 16834
intro 16835
mp 1448 3033 15848
spec 1458 1 3033
mp 1445 16838 3033
intro 16839
intro 16840
mp 1461 16837 16841
intro 16842
intro 16843
gen 16844
gen 16845
gen 16846
gen 16847
mp 1469 16836 16848
intro 16849
= 169 5666
imp 16851 89
all 16852
imp 16853 89
imp 16854 1013
all 16855
all 16856
s 8274
* 16858 5
s 16859
= 665 16860
imp 16861 89
all 16862
imp 16863 89
* 1 16860
+ 16865 112
= 17 16866
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
imp 16864 16871
imp 16872 89
imp 16873 89
imp 16857 16874
imp 16875 89
imp 16876 89
imp 733 16877
imp 16878 89
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
all 16886
imp 1115 89
all 16888
imp 16889 89
spec 913 17 3033
spec 16890 15199 16891
= 1762 17
imp 16893 89
all 16894
imp 16895 89
imp 108 1766
imp 16896 16897
all 16898
spec 125 561 3033
spec 16899 1 16900
spec 14931 5 16901
= 169 5667
imp 16903 89
all 16904
imp 16905 89
imp 16906 1101
all 16907
all 16908
s 1359
* 16910 5
s 16911
= 665 16912
imp 16913 89
all 16914
imp 16915 89
* 1 16912
+ 16917 112
= 17 16918
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
imp 16916 16923
imp 16924 89
imp 16925 89
imp 16909 16926
imp 16927 89
imp 16928 89
imp 733 16929
imp 16930 89
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
all 16935
imp 16936 89
imp 16937 2001
spec 16938 1 3033
mp 16885 16939 3033
mp 3476 16902 16940
imp 2016 1013
all 16942
all 16943
imp 16944 2037
imp 16945 89
imp 16946 89
imp 733 16947
imp 16948 89
imp 16949 89
all 16950
imp 16951 89
imp 16952 89
all 16953
imp 16954 89
+ 112 51
+ 16956 1
= 16957 2370
imp 16958 89
all 16959
imp 16960 89
+ 1367 1
= 16962 7663
imp 16963 89
all 16964
imp 16965 89
= 562 16912
imp 16967 89
all 16968
imp 16969 89
+ 16917 127
= 17 16971
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
imp 16970 16976
imp 16977 89
imp 16978 89
imp 16909 16979
imp 16980 89
imp 16981 89
imp 733 16982
imp 16983 89
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
all 16988
imp 16989 89
imp 2629 1101
all 16991
all 16992
= 665 2634
imp 16994 89
all 16995
imp 16996 89
+ 2639 112
= 17 16998
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 16997 17003
imp 17004 89
imp 17005 89
imp 16993 17006
imp 17007 89
imp 17008 89
imp 733 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 17017 108
imp 16990 17018
imp 16966 17019
imp 1227 17020
+ 8274 1
= 17022 2020
imp 17023 89
all 17024
imp 17025 89
+ 801 51
= 169 17027
imp 17028 89
all 17029
imp 17030 89
imp 17031 1810
all 17032
all 17033
s 5666
* 17035 5
s 17036
= 562 17037
imp 17038 89
all 17039
imp 17040 89
* 1 17037
+ 17042 127
= 17 17043
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 17041 17048
imp 17049 89
imp 17050 89
imp 17034 17051
imp 17052 89
imp 17053 89
imp 733 17054
imp 17055 89
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
all 17060
imp 17061 89
imp 7672 1810
all 17063
all 17064
= 665 7677
imp 17066 89
all 17067
imp 17068 89
+ 7682 112
= 17 17070
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
imp 17069 17075
imp 17076 89
imp 17077 89
imp 17065 17078
imp 17079 89
imp 17080 89
imp 733 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 17089 108
imp 17062 17090
imp 17026 17091
imp 2733 17092
all 17093
+ 1359 1
= 17095 112
imp 17096 89
all 17097
imp 17098 89
= 169 5478
imp 17100 89
all 17101
imp 17102 89
imp 17103 3568
all 17104
all 17105
s 5667
* 17107 5
s 17108
= 562 17109
imp 17110 89
all 17111
imp 17112 89
* 1 17109
+ 17114 127
= 17 17115
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
imp 17113 17120
imp 17121 89
imp 17122 89
imp 17106 17123
imp 17124 89
imp 17125 89
imp 733 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 7117 108
imp 17134 17135
imp 17099 17136
imp 2593 17137
all 17138
all 17139
imp 1166 3672
all 17141
all 17142
imp 17143 1185
imp 17144 89
imp 17145 89
imp 733 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 997 3672
all 17155
all 17156
imp 17157 1032
imp 17158 89
imp 17159 89
imp 733 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 17168 108
imp 17154 17169
imp 132 17170
imp 2169 17171
all 17172
all 17173
all 17174
spec 1235 112 3033
spec 17175 15203 17176
spec 17140 6170 17177
spec 17094 1 17178
spec 17021 5 17179
spec 3322 112 3327
mp 3316 17181 5443
mp 1673 17182 3033
mp 359 17180 17183
= 16957 16956
imp 17185 89
all 17186
imp 17187 89
= 16962 1367
imp 17189 89
all 17190
imp 17191 89
= 16962 5
imp 17193 89
all 17194
imp 17195 89
imp 17196 17196
imp 17192 17197
= 17022 17
imp 17199 89
all 17200
imp 17201 89
= 17022 5
imp 17203 89
all 17204
imp 17205 89
imp 108 17206
imp 17202 17207
all 17208
spec 125 15203 3033
spec 17209 15203 17210
spec 17198 6170 17211
= 15203 15203
= 16956 1
imp 17214 17196
spec 110 15203 3033
spec 17215 15203 17216
refl 15203
law 17218
mp 17213 17217 17219
mp 17188 17212 17220
+ 112 112
+ 17222 1
= 17223 2370
imp 17224 89
all 17225
imp 17226 89
= 16957 17222
imp 17228 89
all 17229
imp 17230 89
= 16962 8245
imp 17232 89
all 17233
imp 17234 89
+ 8245 1
= 17236 5
imp 17237 89
all 17238
imp 17239 89
imp 17240 17196
imp 17235 17241
+ 17 17
spec 17209 17243 17210
spec 17242 6170 17244
= 16962 15127
imp 17246 89
all 17247
imp 17248 89
imp 229 17249
imp 14127 17250
+ 16334 1
= 17252 475
imp 17253 89
all 17254
imp 17255 89
imp 108 17256
imp 14131 17257
all 17258
+ 512 17
+ 17260 1
= 17261 135
imp 17262 89
all 17263
imp 17264 89
imp 108 17265
imp 14874 17266
all 17267
all 17268
spec 144 17 3033
spec 17269 17 17270
spec 17259 51 17271
spec 17251 17 17272
mp 12039 17273 12070
= 2258 364
imp 17275 89
all 17276
imp 17277 89
spec 181 127 3033
imp 2886 2001
imp 16798 17280
spec 16899 112 16900
spec 17281 127 17282
= 1997 16860
imp 17284 89
all 17285
imp 17286 89
+ 16865 512
= 17 17288
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
imp 17287 17293
imp 17294 89
imp 17295 89
imp 16857 17296
imp 17297 89
imp 17298 89
imp 733 17299
imp 17300 89
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
all 17305
imp 17306 89
spec 16938 112 3033
imp 511 1101
all 17309
all 17310
imp 17311 10317
imp 17312 89
imp 17313 89
imp 733 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
= 1 16956
= 16397 51
spec 3 51 3033
subst 17324 0 17 15844 17325
subst 17323 15203 51 17326 17219
subst 17322 51 15203 17327 7243
mp 17307 17308 17328
mp 16788 17283 17329
mp 9038 17330 3033
mp 17278 17279 17331
intro 17332
mp 1446 17333 12273
intro 17334
mp 12258 12270 17335
mp 493 17274 17336
mp 17231 17245 17337
= 17243 6170
= 17222 1
imp 17340 17240
spec 110 17243 3033
spec 17341 6170 17342
= 2370 1
* 8351 17
* 8351 112
= 17346 1
+ 5415 5415
+ 13782 13782
= 17349 1
+ 17 5415
+ 112 13782
= 17352 113
spec 56 17 3033
refl 17351
law 17355
subst 17353 5415 17 17354 17356
+ 1 13782
= 17349 17358
refl 17348
law 17360
subst 17359 5415 17 17354 17361
subst 17350 17351 17243 17357 17362
spec 8374 17 8380
subst 17347 17348 17243 17363 17364
= 2370 1044
refl 6170
law 17367
subst 17366 717 8351 8400 17368
subst 17344 17345 17243 17365 17369
subst 2371 6170 17243 17370 17368
mp 17339 17343 17371
mp 17227 17338 17372
mp 16961 17221 17373
mp 16961 17184 17374
mp 16885 17375 3033
imp 997 7300
all 17377
all 17378
imp 17379 1068
imp 17380 89
imp 17381 89
imp 733 17382
imp 17383 89
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
all 17388
imp 17389 89
imp 1166 1929
all 17391
all 17392
= 665 1171
imp 17394 89
all 17395
imp 17396 89
+ 1176 112
= 17 17398
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
imp 17397 17403
imp 17404 89
imp 17405 89
imp 17393 17406
imp 17407 89
imp 17408 89
imp 733 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
all 17415
imp 17416 89
imp 17417 17017
imp 7903 1810
all 17419
all 17420
imp 17421 7922
imp 17422 89
imp 17423 89
imp 733 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 7355 17432
all 17433
imp 1319 1013
all 17435
all 17436
s 5994
+ 17438 1
= 17439 1328
imp 17440 89
all 17441
imp 17442 89
+ 1333 5994
= 17 17444
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
imp 17443 17449
imp 17450 89
imp 17451 89
imp 17437 17452
imp 17453 89
imp 17454 89
imp 733 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 1319 1101
all 17464
all 17465
imp 17466 7980
imp 17467 89
imp 17468 89
imp 733 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
all 17475
imp 17476 89
imp 7903 3568
all 17478
all 17479
imp 17480 7922
imp 17481 89
imp 17482 89
imp 733 17483
imp 17484 89
imp 17485 89
all 17486
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 866 17491
all 17492
all 17493
imp 17477 17494
imp 683 1810
all 17496
all 17497
imp 17498 855
imp 17499 89
imp 17500 89
imp 733 17501
imp 17502 89
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
imp 1276 3672
all 17510
all 17511
imp 17512 1297
imp 17513 89
imp 17514 89
imp 733 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
imp 17520 89
all 17521
imp 17522 89
imp 866 17523
all 17524
all 17525
imp 17509 17526
all 17527
spec 1314 112 3033
spec 17528 717 17529
spec 17495 1323 17530
spec 1353 112 3033
mp 17463 17531 17532
spec 17434 17 17533
spec 17418 5 17534
mp 17390 17535 3033
mp 16955 17376 17536
mp 204 16941 17537
mp 8746 3033 17538
intro 17539
gen 17540
mp 16887 16892 17541
intro 17542
dne 17543
intro 17544
gen 17545
intro 17546
intro 17547
intro 17548
gen 17549
gen 17550
gen 17551
mp 1440 16850 17552
intro 17553
imp 1240 938
all 17555
all 17556
imp 17557 1259
imp 17558 89
imp 17559 89
imp 733 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 1319 938
all 17569
all 17570
s 12145
+ 17572 1
= 17573 1328
imp 17574 89
all 17575
imp 17576 89
+ 1333 12145
= 17 17578
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
imp 17577 17583
imp 17584 89
imp 17585 89
imp 17571 17586
imp 17587 89
imp 17588 89
imp 733 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17568 17597
spec 908 1 3033
spec 907 51 17599
spec 17598 1 17600
spec 1270 1 3033
mp 1270 17601 17602
gen 17603
mp 1354 17554 17604
intro 17605
= 169 8721
imp 17607 89
all 17608
imp 17609 89
imp 17610 1101
all 17611
all 17612
* 512 561
s 17614
* 17615 5
s 17616
= 665 17617
imp 17618 89
all 17619
imp 17620 89
* 1 17617
+ 17622 112
= 17 17623
imp 17624 89
all 17625
imp 17626 89
imp 17627 89
imp 17621 17628
imp 17629 89
imp 17630 89
imp 17613 17631
imp 17632 89
imp 17633 89
imp 733 17634
imp 17635 89
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
all 17640
imp 17641 89
imp 993 17642
all 17643
imp 1310 17644
all 17645
* 519 0
= 169 17647
imp 17648 89
all 17649
imp 17650 89
imp 17651 1013
all 17652
all 17653
* 364 0
s 17655
* 17656 5
s 17657
= 665 17658
imp 17659 89
all 17660
imp 17661 89
* 1 17658
+ 17663 112
= 17 17664
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
imp 17662 17669
imp 17670 89
imp 17671 89
imp 17654 17672
imp 17673 89
imp 17674 89
imp 733 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 965 17683
all 17684
ind 1310
* 690 0
= 169 17687
imp 17688 89
all 17689
imp 17690 89
imp 17691 1101
all 17692
all 17693
* 512 0
s 17695
* 17696 5
s 17697
= 665 17698
imp 17699 89
all 17700
imp 17701 89
* 1 17698
+ 17703 112
= 17 17704
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
imp 17702 17709
imp 17710 89
imp 17711 89
imp 17694 17712
imp 17713 89
imp 17714 89
imp 733 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 2098 954
imp 17724 89
imp 17725 89
imp 733 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17734 966
spec 968 5 3033
spec 17735 1 17736
mp 965 17737 3033
subst 12450 1 51 17738 12459
= 718 5640
imp 17740 89
all 17741
imp 17742 89
+ 5645 51
= 17 17744
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
imp 17743 17749
imp 17750 89
imp 17751 89
imp 17311 17752
imp 17753 89
imp 17754 89
imp 733 17755
imp 17756 89
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
all 17761
imp 17762 89
* 17 0
* 112 0
= 1 17765
mul0 17
law 17767
refl 17764
law 17769
subst 17766 17764 0 17768 17770
subst 17763 0 17764 17771 7126
subst 17723 51 1 17739 17772
intro 17773
gen 17774
mp 17685 17686 17775
imp 1947 1013
all 17777
all 17778
imp 17779 1967
imp 17780 89
imp 17781 89
imp 733 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
all 17788
imp 17789 89
imp 1169 17406
imp 17791 89
imp 17792 89
imp 733 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
= 5 12102
imp 17802 89
imp 17801 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
imp 17790 17808
imp 871 1101
all 17810
all 17811
imp 17812 982
imp 17813 89
imp 17814 89
imp 733 17815
imp 17816 89
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
= 5 8383
imp 17824 89
imp 13685 17825
imp 17826 89
imp 17827 89
all 17828
imp 17829 89
imp 17823 17830
all 17831
spec 1054 17 3033
spec 17832 5 17833
spec 17809 1 17834
mp 993 17835 3033
= 169 8731
imp 17837 89
all 17838
imp 17839 89
imp 17840 1810
all 17841
all 17842
s 8750
* 17844 5
s 17845
= 562 17846
imp 17847 89
all 17848
imp 17849 89
* 1 17846
+ 17851 127
= 17 17852
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
imp 17850 17857
imp 17858 89
imp 17859 89
imp 17843 17860
imp 17861 89
imp 17862 89
imp 733 17863
imp 17864 89
imp 17865 89
all 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
* 1674 1706
= 169 17872
imp 17873 89
all 17874
imp 17875 89
imp 17876 3568
all 17877
all 17878
s 8721
* 17880 5
s 17881
= 665 17882
imp 17883 89
all 17884
imp 17885 89
* 1 17882
+ 17887 112
= 17 17888
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17886 17893
imp 17894 89
imp 17895 89
imp 17879 17896
imp 17897 89
imp 17898 89
imp 733 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
subst 1574 5 1044 3033 15814
imp 511 3568
all 17909
all 17910
= 8601 5640
imp 17912 89
all 17913
imp 17914 89
+ 5645 7567
= 17 17916
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
imp 17915 17921
imp 17922 89
imp 17923 89
imp 17911 17924
imp 17925 89
imp 17926 89
imp 733 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 17932 89
all 17933
imp 17934 89
+ 146 127
* 127 168
+ 1124 364
= 17938 1
+ 1980 127
* 364 283
= 1 17941
= 17941 1
* 127 15161
+ 51 112
* 364 17945
= 17946 1
+ 127 1980
spec 8278 1980 8279
* 127 51
+ 17950 146
+ 16366 1124
= 17952 1
+ 127 146
+ 364 1124
= 17955 2882
refl 17954
law 17957
subst 17956 146 1980 16583 17958
+ 1 1124
= 17952 17960
spec 53 127 3033
refl 17951
law 17963
subst 17961 17950 127 17962 17964
subst 17953 17954 17948 17959 17965
= 16361 16367
all 16570
spec 74 127 3033
spec 17968 51 17969
spec 17967 17 17970
subst 17947 17951 17948 17966 17971
subst 17947 17948 17940 17949 17972
= 17941 15300
= 283 1
spec 15166 51 15167
s 13815
= 17977 193
add0 17
law 17979
refl 15209
law 17981
subst 17978 15208 17 17980 17982
addS 17 0
law 17984
subst 17214 15209 168 17983 17985
subst 17323 15203 168 17986 17219
subst 17975 15203 15161 17976 17987
refl 17937
law 17989
subst 17974 168 15161 17988 17990
subst 17943 17944 17940 17973 17991
subst 17942 17937 17940 17992 17990
= 17938 8277
refl 17936
law 17995
subst 17994 146 1980 16583 17996
subst 17939 17940 17937 17993 17997
imp 2420 1810
all 17999
all 18000
imp 18001 7846
imp 18002 89
imp 18003 89
imp 733 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 3656 3568
all 18013
all 18014
imp 18015 7873
imp 18016 89
imp 18017 89
imp 733 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
+ 11039 1674
= 169 18027
imp 18028 89
all 18029
imp 18030 89
imp 18031 3568
all 18032
all 18033
s 1514
+ 18035 1
+ 1272 690
s 18037
* 18038 5
s 18039
= 18036 18040
imp 18041 89
all 18042
imp 18043 89
* 1 18040
+ 18045 1514
= 17 18046
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
imp 18044 18051
imp 18052 89
imp 18053 89
imp 18034 18054
imp 18055 89
imp 18056 89
imp 733 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
all 18063
imp 18064 89
imp 18026 18065
imp 683 3672
all 18067
all 18068
imp 18069 855
imp 18070 89
imp 18071 89
imp 733 18072
imp 18073 89
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
all 18078
imp 18079 89
+ 11053 512
= 169 18081
imp 18082 89
all 18083
imp 18084 89
imp 18085 3672
all 18086
all 18087
+ 7457 127
s 18089
* 18090 5
s 18091
= 1126 18092
imp 18093 89
all 18094
imp 18095 89
* 1 18092
+ 18097 1124
= 17 18098
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
imp 18096 18103
imp 18104 89
imp 18105 89
imp 18088 18106
imp 18107 89
imp 18108 89
imp 733 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 18080 18117
all 18118
= 169 7457
imp 18120 89
all 18121
imp 18122 89
imp 18123 1810
all 18124
all 18125
s 2598
* 18127 5
s 18128
= 665 18129
imp 18130 89
all 18131
imp 18132 89
* 1 18129
+ 18134 112
= 17 18135
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
imp 18133 18140
imp 18141 89
imp 18142 89
imp 18126 18143
imp 18144 89
imp 18145 89
imp 733 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
= 169 11039
imp 18155 89
all 18156
imp 18157 89
imp 18158 3568
all 18159
all 18160
s 1272
* 18162 5
s 18163
= 665 18164
imp 18165 89
all 18166
imp 18167 89
* 1 18164
+ 18169 112
= 17 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
imp 18168 18175
imp 18176 89
imp 18177 89
imp 18161 18178
imp 18179 89
imp 18180 89
imp 733 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
all 18187
imp 18188 89
* 2241 1674
+ 18190 512
= 169 18191
imp 18192 89
all 18193
imp 18194 89
imp 18195 3925
all 18196
all 18197
+ 11039 127
s 18199
* 18200 5
s 18201
= 1126 18202
imp 18203 89
all 18204
imp 18205 89
* 1 18202
+ 18207 1124
= 17 18208
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
imp 18206 18213
imp 18214 89
imp 18215 89
imp 18198 18216
imp 18217 89
imp 18218 89
imp 733 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
imp 7778 18227
all 18228
all 18229
imp 18189 18230
imp 1120 4284
all 18232
all 18233
imp 18234 1144
imp 18235 89
imp 18236 89
imp 733 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 9587 18245
all 18246
all 18247
imp 18080 18248
all 18249
spec 1161 364 3033
spec 18250 146 18251
spec 18231 1 18252
imp 17801 18189
spec 18254 1 3033
mp 1043 18255 3033
mp 18154 18253 18256
spec 18119 127 18257
spec 18066 112 18258
mp 18012 18259 3033
subst 17935 17936 17937 17998 18260
subst 17907 1044 5 17908 18261
intro 18262
mp 1045 3033 3033
intro 18264
intro 18265
mp 1047 3033 18266
intro 18267
dne 18268
mp 1045 18263 18269
intro 18270
mp 1043 3033 3033
intro 18272
intro 18273
mp 1047 3033 18274
intro 18275
dne 18276
mp 1043 18271 18277
intro 18278
mp 1048 18279 3033
mp 17871 3033 18280
intro 18281
gen 18282
mp 1050 17836 18283
intro 18284
dne 18285
intro 18286
gen 18287
intro 18288
gen 18289
mp 17646 17776 18290
intro 18291
gen 18292
gen 18293
gen 18294
mp 1315 17606 18295
intro 18296
spec 56 1 3033
= 17573 1245
imp 18299 89
all 18300
imp 18301 89
+ 1250 12145
= 17 18303
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
imp 18302 18308
imp 18309 89
imp 18310 89
imp 17557 18311
imp 18312 89
imp 18313 89
imp 733 18314
imp 18315 89
imp 18316 89
all 18317
imp 18318 89
imp 18319 89
all 18320
imp 18321 89
imp 965 18322
spec 907 0 17599
spec 18323 51 18324
spec 772 1 3033
mp 772 18325 18326
subst 17568 55 1 18298 18327
gen 18328
mp 1271 18297 18329
intro 18330
= 238 5
imp 18332 89
all 18333
imp 18334 89
imp 192 121
imp 18335 18336
spec 921 5 3033
spec 18337 1 18338
imp 18001 11857
imp 18340 89
imp 18341 89
imp 733 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
imp 3495 17406
imp 18351 89
imp 18352 89
imp 733 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 18335
imp 18350 18362
imp 7249 18363
= 2750 364
imp 18365 89
all 18366
imp 18367 89
imp 18015 3691
imp 18369 89
imp 18370 89
imp 733 18371
imp 18372 89
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 3571 2439
imp 18380 89
imp 18381 89
imp 733 18382
imp 18383 89
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
all 18388
imp 18389 89
imp 18390 918
imp 18379 18391
imp 18368 18392
all 18393
imp 9468 3672
all 18395
all 18396
= 562 9473
imp 18398 89
all 18399
imp 18400 89
+ 9478 127
= 17 18402
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
imp 18401 18407
imp 18408 89
imp 18409 89
imp 18397 18410
imp 18411 89
imp 18412 89
imp 733 18413
imp 18414 89
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
imp 17168 918
imp 18421 18422
imp 4086 18423
all 18424
all 18425
imp 1166 3925
all 18427
all 18428
imp 18429 1185
imp 18430 89
imp 18431 89
imp 733 18432
imp 18433 89
imp 18434 89
all 18435
imp 18436 89
imp 18437 89
all 18438
imp 18439 89
imp 3928 1032
imp 18441 89
imp 18442 89
imp 733 18443
imp 18444 89
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
all 18449
imp 18450 89
imp 18451 918
imp 18440 18452
imp 132 18453
all 18454
all 18455
all 18456
spec 1217 127 3033
spec 18457 112 18458
spec 18426 17 18459
spec 18394 5 18460
spec 18364 1 18461
mp 132 18462 3033
mp 1196 18463 3033
mp 1210 18464 3033
mp 918 18339 18465
imp 18361 229
imp 683 3568
all 18468
all 18469
imp 18470 855
imp 18471 89
imp 18472 89
imp 733 18473
imp 18474 89
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 18481 229
all 18482
spec 1222 127 3033
mp 1227 18484 3033
spec 18483 17 18485
spec 18467 1 18486
mp 1210 18487 3033
mp 229 12593 18488
mp 12263 18489 12595
intro 18490
mp 192 18466 18491
intro 18492
intro 18493
intro 18494
intro 18495
gen 18496
gen 18497
gen 18498
gen 18499
gen 18500
mp 1236 18331 18501
intro 18502
imp 993 229
all 18504
imp 1220 18505
all 18506
imp 965 229
all 18508
ind 1220
spec 92 51 3033
subst 229 51 1 17739 18511
intro 18512
gen 18513
mp 18509 18510 18514
subst 1574 5 1044 18269 15814
spec 236 1 3033
spec 235 112 18517
imp 17801 229
spec 18519 1 3033
mp 1043 18520 18277
mp 229 18518 18521
mp 359 18522 3033
subst 229 1044 5 18516 18523
mp 225 3033 18524
intro 18525
gen 18526
mp 1050 17836 18527
intro 18528
dne 18529
intro 18530
gen 18531
intro 18532
gen 18533
mp 18507 18515 18534
intro 18535
gen 18536
mp 1223 18503 18537
intro 18538
imp 18481 89
all 18540
imp 18080 89
all 18542
imp 18543 89
spec 913 364 3033
spec 18544 1 18545
= 12101 112
imp 18547 89
all 18548
imp 18549 89
= 15300 5
imp 18551 89
all 18552
imp 18553 89
imp 3571 11857
imp 18555 89
imp 18556 89
imp 733 18557
imp 18558 89
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
s 16537
+ 18566 1
= 18567 2425
imp 18568 89
all 18569
imp 18570 89
+ 2430 16537
= 17 18572
imp 18573 89
all 18574
imp 18575 89
imp 18576 89
imp 18571 18577
imp 18578 89
imp 18579 89
imp 3571 18580
imp 18581 89
imp 18582 89
imp 733 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
* 519 127
s 18592
+ 18593 1
= 18594 3677
imp 18595 89
all 18596
imp 18597 89
+ 3682 18592
= 17 18599
imp 18600 89
all 18601
imp 18602 89
imp 18603 89
imp 18598 18604
imp 18605 89
imp 18606 89
imp 3675 18607
imp 18608 89
imp 18609 89
imp 733 18610
imp 18611 89
imp 18612 89
all 18613
imp 18614 89
imp 18615 89
all 18616
imp 18617 89
imp 3675 7873
imp 18619 89
imp 18620 89
imp 733 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
= 1602 1
imp 18629 18630
imp 18618 18631
imp 9468 3925
all 18633
all 18634
imp 18635 18410
imp 18636 89
imp 18637 89
imp 733 18638
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 18635 9487
imp 18647 89
imp 18648 89
imp 733 18649
imp 18650 89
imp 18651 89
all 18652
imp 18653 89
imp 18654 89
all 18655
imp 18656 89
imp 18657 104
imp 18646 18658
all 18659
spec 7662 127 7665
spec 18660 238 18661
spec 18632 17 18662
= 18594 5640
imp 18664 89
all 18665
imp 18666 89
+ 5645 18592
= 17 18668
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
imp 18667 18673
imp 18674 89
imp 18675 89
imp 5638 18676
imp 18677 89
imp 18678 89
imp 733 18679
imp 18680 89
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
+ 2265 519
= 169 18688
imp 18689 89
all 18690
imp 18691 89
imp 18692 3672
all 18693
all 18694
s 2685
+ 18696 1
+ 801 364
s 18698
* 18699 5
s 18700
= 18697 18701
imp 18702 89
all 18703
imp 18704 89
* 1 18701
+ 18706 2685
= 17 18707
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
imp 18705 18712
imp 18713 89
imp 18714 89
imp 18695 18715
imp 18716 89
imp 18717 89
imp 733 18718
imp 18719 89
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
imp 17168 18726
+ 2241 512
= 169 18728
imp 18729 89
all 18730
imp 18731 89
imp 18732 3925
all 18733
all 18734
s 12360
+ 18736 1
+ 1674 127
s 18738
* 18739 5
s 18740
= 18737 18741
imp 18742 89
all 18743
imp 18744 89
* 1 18741
+ 18746 12360
= 17 18747
imp 18748 89
all 18749
imp 18750 89
imp 18751 89
imp 18745 18752
imp 18753 89
imp 18754 89
imp 18735 18755
imp 18756 89
imp 18757 89
imp 733 18758
imp 18759 89
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
imp 7778 18766
all 18767
imp 18015 9453
imp 18769 89
imp 18770 89
imp 733 18771
imp 18772 89
imp 18773 89
all 18774
imp 18775 89
imp 18776 89
all 18777
imp 18778 89
imp 18397 9487
imp 18780 89
imp 18781 89
imp 733 18782
imp 18783 89
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
all 18788
imp 18789 89
+ 2248 512
= 169 18791
imp 18792 89
all 18793
imp 18794 89
imp 18795 4284
all 18796
all 18797
+ 2265 127
s 18799
* 18800 5
s 18801
= 1126 18802
imp 18803 89
all 18804
imp 18805 89
* 1 18802
+ 18807 1124
= 17 18808
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
imp 18806 18813
imp 18814 89
imp 18815 89
imp 18798 18816
imp 18817 89
imp 18818 89
imp 733 18819
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
all 18825
imp 18826 89
imp 9587 18827
all 18828
all 18829
imp 18790 18830
imp 1120 4478
all 18832
all 18833
imp 18834 1144
imp 18835 89
imp 18836 89
imp 733 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 10729 18845
all 18846
all 18847
imp 7778 18848
all 18849
spec 1161 512 3033
spec 18850 364 18851
spec 18831 112 18852
mp 18779 18853 3033
spec 18768 5 18854
spec 18727 1 18855
mp 18481 18856 3033
subst 18687 475 127 3033 18857
mp 18591 18663 18858
mp 18565 18859 3033
= 238 238
= 12101 1602
imp 18862 89
spec 18863 1 3033
refl 238
law 18865
mp 18861 18864 18866
intro 18867
subst 18554 238 17 18860 18868
mp 18550 3033 18869
intro 18870
gen 18871
mp 18541 18546 18872
intro 18873
dne 18874
mp 242 3033 18875
intro 18876
gen 18877
mp 131 3033 18878
intro 18879
dne 18880
intro 18881
intro 18882
intro 18883
gen 18884
gen 18885
gen 18886
gen 18887
gen 18888
mp 1218 18539 18889
intro 18890
+ 690 867
= 169 18892
imp 18893 89
all 18894
imp 18895 89
imp 18896 1101
all 18897
all 18898
+ 512 561
s 18900
* 18901 5
s 18902
= 1126 18903
imp 18904 89
all 18905
imp 18906 89
* 1 18903
+ 18908 1124
= 17 18909
imp 18910 89
all 18911
imp 18912 89
imp 18913 89
imp 18907 18914
imp 18915 89
imp 18916 89
imp 18899 18917
imp 18918 89
imp 18919 89
imp 733 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 17823 18928
all 18929
imp 1157 18930
all 18931
= 169 5677
imp 18933 89
all 18934
imp 18935 89
imp 18936 1013
all 18937
all 18938
* 8490 5
s 18940
= 18036 18941
imp 18942 89
all 18943
imp 18944 89
* 1 18941
+ 18946 1514
= 17 18947
imp 18948 89
all 18949
imp 18950 89
imp 18951 89
imp 18945 18952
imp 18953 89
imp 18954 89
imp 18939 18955
imp 18956 89
imp 18957 89
imp 733 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
all 18964
imp 18965 89
imp 3203 18966
all 18967
ind 1157
= 169 5679
imp 18970 89
all 18971
imp 18972 89
imp 18973 1101
all 18974
all 18975
* 10532 5
s 18977
= 665 18978
imp 18979 89
all 18980
imp 18981 89
* 1 18978
+ 18983 112
= 17 18984
imp 18985 89
all 18986
imp 18987 89
imp 18988 89
imp 18982 18989
imp 18990 89
imp 18991 89
imp 18976 18992
imp 18993 89
imp 18994 89
imp 733 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
= 1 69
= 70 17
imp 7075 966
spec 968 112 3033
spec 19006 1 19007
mp 3203 19008 3033
subst 12450 1 51 19009 12459
spec 53 5 3033
subst 19005 51 1 19010 19011
refl 59
law 19013
subst 19004 59 5 19012 19014
= 2258 5640
imp 19016 89
all 19017
imp 19018 89
+ 5645 364
= 17 19020
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
imp 19019 19025
imp 19026 89
imp 19027 89
imp 17311 19028
imp 19029 89
imp 19030 89
imp 733 19031
imp 19032 89
imp 19033 89
all 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
= 1 13815
refl 15208
law 19041
subst 19040 15208 17 17980 19042
subst 19039 17 15208 19043 3033
subst 19003 5 59 19015 19044
intro 19045
gen 19046
mp 18968 18969 19047
imp 1166 3568
all 19049
all 19050
imp 19051 17406
imp 19052 89
imp 19053 89
imp 733 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
= 5 11510
imp 19063 89
imp 19062 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
imp 5117 19069
imp 871 3568
all 19071
all 19072
imp 19073 982
imp 19074 89
imp 19075 89
imp 733 19076
imp 19077 89
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
= 5 10453
imp 19085 89
imp 17168 19086
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
imp 19084 19091
all 19092
spec 1054 127 3033
spec 19093 5 19094
spec 19070 1 19095
mp 17823 19096 3033
+ 801 1761
= 169 19098
imp 19099 89
all 19100
imp 19101 89
imp 19102 1810
all 19103
all 19104
+ 1281 1
+ 519 563
s 19107
* 19108 5
s 19109
= 19106 19110
imp 19111 89
all 19112
imp 19113 89
* 1 19110
+ 19115 1280
= 17 19116
imp 19117 89
all 19118
imp 19119 89
imp 19120 89
imp 19114 19121
imp 19122 89
imp 19123 89
imp 19105 19124
imp 19125 89
imp 19126 89
imp 733 19127
imp 19128 89
imp 19129 89
all 19130
imp 19131 89
imp 19132 89
all 19133
imp 19134 89
+ 1674 1706
= 169 19136
imp 19137 89
all 19138
imp 19139 89
imp 19140 3568
all 19141
all 19142
s 18892
* 19144 5
s 19145
= 665 19146
imp 19147 89
all 19148
imp 19149 89
* 1 19146
+ 19151 112
= 17 19152
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
imp 19150 19157
imp 19158 89
imp 19159 89
imp 19143 19160
imp 19161 89
imp 19162 89
imp 733 19163
imp 19164 89
imp 19165 89
all 19166
imp 19167 89
imp 19168 89
all 19169
imp 19170 89
* 238 364
* 1602 512
= 19173 1
* 112 8383
* 127 923
= 19176 12101
subst 1574 5 8383 3033 15814
refl 19175
law 19179
subst 19177 8383 5 19178 19180
* 1 875
= 1 19176
= 19176 1
* 1044 364
* 5 127
* 19186 1
* 5 12101
= 19187 19188
spec 86 1 3033
spec 85 112 19190
spec 19189 364 19191
= 19173 11510
spec 12103 1 12104
refl 19172
law 19195
subst 19193 238 1044 19194 19196
= 1 19173
* 9039 1
* 364 59
= 19199 19200
all 19201
spec 86 112 3033
spec 19202 1 19203
spec 12182 364 19204
subst 19198 19172 19175 19205 19196
subst 19184 19172 19185 19197 19206
subst 19184 19185 19182 19192 19207
subst 19183 19175 19182 19208 19180
subst 19174 19185 19182 19192 19197
subst 19174 19182 19175 19209 19210
subst 19174 19175 148 19181 19211
* 18592 801
s 19213
+ 19214 1
= 19215 5640
imp 19216 89
all 19217
imp 19218 89
+ 5645 19213
= 17 19220
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
imp 19219 19225
imp 19226 89
imp 19227 89
imp 17911 19228
imp 19229 89
imp 19230 89
imp 733 19231
imp 19232 89
imp 19233 89
all 19234
imp 19235 89
imp 19236 89
all 19237
imp 19238 89
+ 127 168
= 16735 1
+ 17 127
+ 51 19242
+ 364 283
= 1 19244
= 19244 1
+ 127 15161
+ 364 17945
= 19248 1
+ 51 133
+ 51 16734
= 19251 216
spec 8278 17 8279
refl 19250
law 19254
subst 19252 133 19242 19253 19255
spec 8265 17 8271
subst 19249 19250 19243 19256 19257
= 19244 2882
refl 19240
law 19260
subst 19259 168 15161 17988 19261
subst 19246 19247 19243 19258 19262
subst 19245 19240 19243 19263 19261
+ 19242 51
+ 112 364
+ 19266 51
= 19267 1
+ 17 8261
+ 112 216
+ 51 113
= 19270 19271
+ 127 8
+ 5 128
= 19273 19274
all 19275
spec 34 17 3033
spec 19276 51 19277
spec 19272 127 19278
+ 17 1367
+ 112 8274
= 19281 113
refl 19280
law 19283
subst 19282 1367 8261 8280 19284
+ 19266 1
+ 112 2882
= 19286 19287
+ 15127 1
= 19289 19273
all 19290
spec 23 17 3033
spec 19291 127 19292
spec 19288 51 19293
subst 19268 19280 19269 19285 19294
subst 19268 19269 19243 19279 19295
s 19242
= 1 19267
+ 19242 0
s 19299
+ 19266 0
s 19301
= 19302 193
add0 19242
law 19304
refl 19300
law 19306
subst 19303 19299 19242 19305 19307
addS 19242 0
law 19309
subst 19268 19300 19297 19308 19310
refl 19265
law 19312
subst 19298 19265 19297 19311 19313
= 16735 193
refl 1470
law 19316
subst 19315 133 19242 19253 19317
subst 19241 19297 19265 19314 19318
subst 19241 19265 19243 19296 19319
subst 19241 19243 19240 19264 19320
+ 801 519
= 169 19322
imp 19323 89
all 19324
imp 19325 89
imp 19326 1810
all 19327
all 19328
+ 519 364
s 19330
* 19331 5
s 19332
= 18567 19333
imp 19334 89
all 19335
imp 19336 89
* 1 19333
+ 19338 16537
= 17 19339
imp 19340 89
all 19341
imp 19342 89
imp 19343 89
imp 19337 19344
imp 19345 89
imp 19346 89
imp 19329 19347
imp 19348 89
imp 19349 89
imp 733 19350
imp 19351 89
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
all 19356
imp 19357 89
+ 1674 690
= 169 19359
imp 19360 89
all 19361
imp 19362 89
imp 19363 3568
all 19364
all 19365
s 1116
* 19367 5
s 19368
= 665 19369
imp 19370 89
all 19371
imp 19372 89
* 1 19369
+ 19374 112
= 17 19375
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
imp 19373 19380
imp 19381 89
imp 19382 89
imp 19366 19383
imp 19384 89
imp 19385 89
imp 733 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
all 19392
imp 19393 89
s 19359
= 169 19395
imp 19396 89
all 19397
imp 19398 89
imp 19399 3568
all 19400
all 19401
* 112 801
s 19403
+ 19404 1
s 19367
* 19406 5
s 19407
= 19405 19408
imp 19409 89
all 19410
imp 19411 89
* 1 19408
+ 19413 19403
= 17 19414
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
imp 19412 19419
imp 19420 89
imp 19421 89
imp 19402 19422
imp 19423 89
imp 19424 89
imp 733 19425
imp 19426 89
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 19394 19433
imp 871 3672
all 19435
all 19436
= 7739 880
imp 19438 89
all 19439
imp 19440 89
+ 885 7737
= 17 19442
imp 19443 89
all 19444
imp 19445 89
imp 19446 89
imp 19441 19447
imp 19448 89
imp 19449 89
imp 19437 19450
imp 19451 89
imp 19452 89
imp 733 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 18080 19461
all 19462
spec 908 364 3033
spec 19463 133 19464
spec 19434 238 19465
= 18697 19369
imp 19467 89
all 19468
imp 19469 89
+ 19374 2685
= 17 19471
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
imp 19470 19476
imp 19477 89
imp 19478 89
imp 19366 19479
imp 19480 89
imp 19481 89
imp 733 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
imp 19062 19490
spec 19491 1 3033
mp 13685 19492 3033
mp 19358 19466 19493
subst 19239 1470 19240 19321 19494
subst 19171 19172 148 19212 19495
intro 19496
mp 17824 3033 3033
intro 19498
intro 19499
mp 17826 3033 19500
intro 19501
dne 19502
mp 17824 19497 19503
intro 19504
mp 13685 3033 3033
intro 19506
intro 19507
mp 17826 3033 19508
intro 19509
dne 19510
mp 13685 19505 19511
intro 19512
mp 17827 19513 3033
mp 19135 3033 19514
intro 19515
gen 19516
mp 17829 19097 19517
intro 19518
dne 19519
intro 19520
gen 19521
intro 19522
gen 19523
mp 18932 19048 19524
intro 19525
gen 19526
gen 19527
gen 19528
mp 1162 18891 19529
intro 19530
= 562 1953
imp 19532 89
all 19533
imp 19534 89
+ 1958 127
= 17 19536
imp 19537 89
all 19538
imp 19539 89
imp 19540 89
imp 19535 19541
imp 19542 89
imp 19543 89
imp 17779 19544
imp 19545 89
imp 19546 89
imp 733 19547
imp 19548 89
imp 19549 89
all 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 17790 104
imp 19555 19556
all 19557
all 19558
imp 1083 19559
all 19560
imp 17734 104
imp 2122 19562
all 19563
all 19564
ind 1083
imp 3203 966
spec 968 17 3033
spec 19567 1 19568
mp 17734 19569 3033
subst 12450 1 51 19570 12459
spec 19567 5 19568
mp 2122 19572 3033
subst 1609 51 1 19571 19573
intro 19574
intro 19575
gen 19576
gen 19577
mp 19565 19566 19578
= 17 12102
imp 19580 89
imp 17801 19581
imp 19582 89
imp 19583 89
all 19584
imp 1710 1101
all 19586
all 19587
imp 19588 1730
imp 19589 89
imp 19590 89
imp 733 19591
imp 19592 89
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
all 19597
imp 19598 89
imp 18001 2439
imp 19600 89
imp 19601 89
imp 733 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
imp 19610 17825
imp 19611 89
imp 19612 89
all 19613
imp 19614 89
imp 19599 19615
imp 871 1810
all 19617
all 19618
imp 19619 982
imp 19620 89
imp 19621 89
imp 733 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
imp 7117 19064
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
imp 19630 19635
all 19636
spec 1054 112 3033
spec 19637 17 19638
spec 19616 5 19639
mp 19555 19640 3033
= 17 8383
imp 19642 89
imp 19610 19643
imp 19644 89
imp 19645 89
all 19646
= 562 1716
imp 19648 89
all 19649
imp 19650 89
+ 1721 127
= 17 19652
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
imp 19651 19657
imp 19658 89
imp 19659 89
imp 19588 19660
imp 19661 89
imp 19662 89
imp 733 19663
imp 19664 89
imp 19665 89
all 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 3096 1810
all 19672
all 19673
imp 19674 3115
imp 19675 89
imp 19676 89
imp 733 19677
imp 19678 89
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
all 19683
imp 19684 89
imp 18026 19064
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
imp 19685 19690
spec 19093 112 19094
spec 19691 5 19692
mp 19671 19693 3033
= 12697 1
mp 19642 3033 3033
intro 19696
intro 19697
mp 19644 3033 19698
intro 19699
dne 19700
subst 1555 17 8383 19701 5394
= 12697 11510
imp 18001 3584
imp 19704 89
imp 19705 89
imp 733 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
= 2258 3677
imp 19715 89
all 19716
imp 19717 89
+ 3682 364
= 17 19719
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
imp 19718 19724
imp 19725 89
imp 19726 89
imp 18015 19727
imp 19728 89
imp 19729 89
imp 733 19730
imp 19731 89
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
all 19736
imp 19737 89
imp 18026 1609
imp 19738 19739
imp 18790 104
imp 18421 19741
all 19742
spec 19743 5 3033
spec 19740 1 19744
= 112 738
imp 19746 89
imp 19714 19747
mp 19714 3033 3033
intro 19749
intro 19750
mp 19748 3033 19751
intro 19752
dne 19753
mp 19714 19745 19754
mp 19610 3033 3033
intro 19756
intro 19757
mp 19644 3033 19758
intro 19759
dne 19760
mp 19610 19755 19761
refl 738
law 19763
subst 19703 5 1 19762 19764
subst 19695 8383 17 19702 19765
mp 19746 3033 3033
intro 19767
intro 19768
mp 19748 3033 19769
intro 19770
dne 19771
subst 7196 738 17 19766 19772
mp 12298 3033 19773
intro 19774
gen 19775
mp 19647 19694 19776
intro 19777
dne 19778
mp 37 3033 19779
intro 19780
gen 19781
mp 19585 19641 19782
intro 19783
dne 19784
intro 19785
intro 19786
gen 19787
gen 19788
intro 19789
gen 19790
mp 19561 19579 19791
gen 19792
mp 1085 19531 19793
intro 19794
imp 19585 89
= 112 8383
imp 19797 89
imp 19610 19798
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
* 563 17
s 19804
= 7 19805
imp 19806 89
all 19807
imp 19808 89
* 1 19805
+ 19810 5
= 112 19811
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
imp 19809 19816
imp 19817 89
imp 19818 89
all 19819
= 364 318
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
imp 307 19825
imp 19826 89
imp 19827 89
all 19828
imp 19829 89
all 19830
spec 335 5 3033
spec 19831 1 19832
spec 333 112 19833
= 127 11510
imp 19835 89
imp 18026 19836
imp 19837 89
imp 19838 89
all 19839
imp 19840 89
spec 19839 1 3033
= 127 726
imp 19843 89
all 19844
imp 19845 89
imp 19846 89
imp 724 19847
imp 19848 89
= 512 318
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
imp 307 19854
imp 19855 89
= 512 1093
imp 19857 89
all 19858
imp 19859 89
imp 19860 89
imp 1092 19861
imp 19862 89
imp 19856 19863
imp 1166 19864
all 19865
all 19866
= 169 1171
imp 19868 89
all 19869
imp 19870 89
+ 1176 17
= 127 19872
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
imp 19871 19877
imp 19878 89
imp 19879 89
imp 19867 19880
imp 19881 89
imp 19882 89
imp 19849 19883
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
spec 19608 17 3033
= 718 5416
imp 19890 89
all 19891
imp 19892 89
* 1 5416
+ 19894 51
= 112 19895
imp 19896 89
all 19897
imp 19898 89
imp 19899 89
imp 19893 19900
imp 19901 89
* 741 127
s 19903
= 1000 19904
imp 19905 89
all 19906
imp 19907 89
* 1 19904
+ 19909 998
= 364 19910
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
imp 19908 19915
imp 19916 89
imp 825 19917
imp 997 19918
all 19919
all 19920
imp 19921 19819
imp 19922 89
imp 19923 89
imp 19902 19924
imp 19925 89
spec 19886 5 3033
mp 19902 3033 3033
= 665 1706
imp 19929 89
all 19930
imp 19931 89
= 7 384
imp 19933 89
all 19934
imp 19935 89
* 1 384
+ 19937 5
= 512 19938
imp 19939 89
all 19940
imp 19941 89
imp 19942 89
imp 19936 19943
imp 19944 89
s 283
* 19946 364
s 19947
= 1088 19948
imp 19949 89
all 19950
imp 19951 89
* 1 19948
+ 19953 1086
= 512 19954
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
imp 19952 19959
imp 19960 89
imp 19945 19961
imp 19932 19962
* 741 512
s 19964
= 1797 19965
imp 19966 89
all 19967
imp 19968 89
* 1 19965
+ 19970 1795
= 519 19971
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
imp 19969 19976
imp 19977 89
imp 528 19978
imp 3096 19979
all 19980
spec 19981 5 3033
spec 19963 1 19982
imp 5368 4643
imp 11872 19984
= 562 17
imp 19986 89
all 19987
imp 19988 89
imp 108 1399
imp 19989 19990
all 19991
spec 125 6 3033
spec 19992 512 19993
spec 19985 867 19994
mp 997 19995 3033
mp 5355 19996 5385
mp 1947 19983 19997
mp 825 19998 3033
intro 19999
intro 20000
gen 20001
gen 20002
mp 19921 3033 20003
mp 19818 20004 3033
intro 20005
mp 19923 19928 20006
intro 20007
mp 19926 19927 20008
intro 20009
mp 19888 19889 20010
intro 20011
mp 19610 3033 20012
* 1951 17
s 20014
= 925 20015
imp 20016 89
all 20017
imp 20018 89
* 1 20015
+ 20020 923
= 112 20021
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 20019 20026
imp 20027 89
= 562 20015
imp 20029 89
all 20030
imp 20031 89
+ 20020 127
= 112 20033
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
imp 20032 20038
imp 20039 89
* 1714 112
s 20041
= 2258 20042
imp 20043 89
all 20044
imp 20045 89
* 1 20042
+ 20047 364
= 127 20048
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
imp 20046 20053
imp 20054 89
= 7 20042
imp 20056 89
all 20057
imp 20058 89
+ 20047 5
= 127 20060
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
imp 20059 20065
imp 20066 89
imp 20067 7196
imp 20055 20068
* 2296 127
s 20070
= 169 20071
imp 20072 89
all 20073
imp 20074 89
* 1 20071
+ 20076 17
= 364 20077
imp 20078 89
all 20079
imp 20080 89
imp 20081 89
imp 20075 20082
imp 20083 89
= 7 20071
imp 20085 89
all 20086
imp 20087 89
+ 20076 5
= 364 20089
imp 20090 89
all 20091
imp 20092 89
imp 20093 89
imp 20088 20094
imp 20095 89
imp 20096 104
imp 20084 20097
all 20098
= 169 384
imp 20100 89
all 20101
imp 20102 89
+ 19937 17
= 512 20104
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
imp 20103 20109
imp 20110 89
imp 19945 104
imp 20111 20112
all 20113
all 20114
= 519 462
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
imp 460 20120
imp 20121 89
= 519 617
imp 20123 89
all 20124
imp 20125 89
imp 20126 89
imp 616 20127
imp 20128 89
imp 20129 104
imp 20122 20130
all 20131
all 20132
all 20133
spec 630 17 3033
spec 20134 5 20135
spec 20115 561 20136
spec 20099 112 20137
spec 20069 8383 20138
mp 20040 20139 3033
= 2258 563
imp 20141 89
all 20142
imp 20143 89
= 1997 867
imp 20145 89
all 20146
imp 20147 89
* 867 112
s 20149
= 7 20150
imp 20151 89
all 20152
imp 20153 89
* 1 20150
+ 20155 5
= 127 20156
imp 20157 89
all 20158
imp 20159 89
imp 20160 89
imp 20154 20161
imp 20162 89
= 838 20042
imp 20164 89
all 20165
imp 20166 89
+ 20047 836
= 127 20168
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
imp 20167 20173
imp 20174 89
imp 20163 20175
imp 20148 20176
imp 1947 19918
all 20178
spec 20179 127 3033
spec 20177 1 20180
spec 92 561 3033
mp 20144 20181 20182
mp 19818 20183 3033
mp 20028 20140 20184
mp 19797 20013 20185
intro 20186
mp 19800 19842 20187
intro 20188
mp 19841 3033 20189
intro 20190
gen 20191
mp 19820 19834 20192
intro 20193
dne 20194
intro 20195
mp 981 3033 3033
intro 20197
intro 20198
mp 983 3033 20199
intro 20200
dne 20201
mp 981 20196 20202
intro 20203
mp 874 3033 3033
intro 20205
intro 20206
mp 983 3033 20207
intro 20208
dne 20209
mp 874 20204 20210
intro 20211
mp 984 3033 3033
intro 20213
intro 20214
mp 986 3033 20215
intro 20216
dne 20217
mp 984 20212 20218
intro 20219
mp 733 3033 3033
intro 20221
intro 20222
mp 986 3033 20223
intro 20224
dne 20225
mp 733 20220 20226
intro 20227
mp 987 20228 3033
mp 19803 3033 20229
intro 20230
gen 20231
mp 989 3033 20232
intro 20233
dne 20234
mp 19796 3033 20235
intro 20236
gen 20237
mp 992 3033 20238
intro 20239
dne 20240
intro 20241
gen 20242
gen 20243
gen 20244
mp 1055 19795 20245
intro 20246
= 5 51
= 17 51
= 562 5416
imp 20250 89
all 20251
imp 20252 89
+ 19894 127
= 112 20254
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
imp 20253 20259
imp 20260 89
= 7 5416
imp 20262 89
all 20263
imp 20264 89
+ 19894 5
= 112 20266
imp 20267 89
all 20268
imp 20269 89
imp 20270 89
imp 20265 20271
imp 20272 89
imp 20273 8148
imp 20261 20274
s 13782
= 169 20276
imp 20277 89
all 20278
imp 20279 89
* 1 20276
+ 20281 17
= 127 20282
imp 20283 89
all 20284
imp 20285 89
imp 20286 89
imp 20280 20287
imp 20288 89
= 7 20276
imp 20290 89
all 20291
imp 20292 89
+ 20281 5
= 127 20294
imp 20295 89
all 20296
imp 20297 89
imp 20298 89
imp 20293 20299
imp 20300 89
imp 20301 104
imp 20289 20302
all 20303
= 512 462
imp 20305 89
all 20306
imp 20307 89
imp 20308 89
imp 460 20309
imp 20310 89
= 512 617
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 616 20316
imp 20317 89
imp 20318 104
imp 20311 20319
all 20320
all 20321
all 20322
spec 630 5 3033
spec 20323 1 20324
spec 628 0 20325
spec 20304 17 20326
spec 20275 51 20327
mp 953 20328 3033
mp 733 20329 3033
intro 20330
mp 953 3033 3033
intro 20332
intro 20333
mp 955 3033 20334
intro 20335
dne 20336
mp 953 20331 20337
intro 20338
mp 941 3033 3033
intro 20340
intro 20341
mp 955 3033 20342
intro 20343
dne 20344
mp 941 20339 20345
intro 20346
mp 956 3033 3033
intro 20348
intro 20349
mp 958 3033 20350
intro 20351
dne 20352
mp 956 20347 20353
intro 20354
mp 958 3033 20223
intro 20356
dne 20357
mp 733 20355 20358
intro 20359
mp 959 20360 3033
mp 20249 3033 20361
intro 20362
gen 20363
mp 961 3033 20364
intro 20365
dne 20366
mp 20248 3033 20367
intro 20368
gen 20369
mp 964 3033 20370
intro 20371
dne 20372
intro 20373
gen 20374
gen 20375
mp 969 20247 20376
intro 20377
all 1502
imp 20379 89
= 113 148
imp 20381 89
all 20382
imp 20383 89
= 128 146
imp 20385 89
all 20386
imp 20387 89
imp 14843 635
imp 20388 20389
= 2882 17
imp 20391 89
all 20392
imp 20393 89
imp 108 2886
imp 20394 20395
all 20396
spec 125 17 3033
spec 20397 70 20398
spec 20390 5 20399
= 128 1602
imp 20401 89
all 20402
imp 20403 89
imp 229 20404
spec 259 17 3033
spec 20405 1 20406
mp 229 20407 12501
mp 20384 20400 20408
= 148 1
imp 20410 14843
spec 110 70 3033
spec 20411 5 20412
mp 915 20413 3033
mp 20380 20409 20414
intro 20415
= 148 238
refl 70
law 20418
subst 20417 1 0 3033 20419
subst 20410 17764 0 17768 20420
= 1 148
subst 20422 70 5 3033 20419
subst 1609 70 0 20421 20423
mp 1447 3033 20424
intro 20425
mp 192 20416 20426
mp 117 3033 20427
intro 20428
gen 20429
mp 917 3033 20430
intro 20431
dne 20432
intro 20433
intro 20434
gen 20435
gen 20436
mp 922 20378 20437
intro 20438
imp 993 89
all 20440
imp 20441 89
imp 912 20442
all 20443
imp 965 89
all 20445
imp 20446 89
ind 912
spec 20445 51 3033
mp 772 20449 18326
intro 20450
mp 20447 20448 20451
imp 17790 89
all 20453
imp 20454 89
spec 20453 11953 3033
s 7476
+ 20457 1
= 20458 1953
imp 20459 89
all 20460
imp 20461 89
+ 1958 7476
= 17 20463
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
imp 20462 20468
imp 20469 89
imp 20470 89
imp 17779 20471
imp 20472 89
imp 20473 89
imp 733 20474
imp 20475 89
imp 20476 89
all 20477
imp 20478 89
imp 20479 89
all 20480
imp 20481 89
imp 1043 20482
s 9658
+ 20484 1
= 20485 880
imp 20486 89
all 20487
imp 20488 89
+ 885 9658
= 17 20490
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
imp 20489 20495
imp 20496 89
imp 20497 89
imp 17812 20498
imp 20499 89
imp 20500 89
imp 733 20501
imp 20502 89
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
all 20507
imp 20508 89
imp 1115 20509
all 20510
spec 908 17 3033
spec 20511 5 20512
spec 20483 1 20513
mp 866 20514 3033
mp 905 20456 20515
intro 20516
mp 20455 3033 20517
intro 20518
gen 20519
mp 911 3033 20520
intro 20521
dne 20522
intro 20523
gen 20524
mp 20444 20452 20525
gen 20526
mp 914 20439 20527
intro 20528
s 14003
+ 20530 1
= 20531 1953
imp 20532 89
all 20533
imp 20534 89
+ 1958 14003
= 17 20536
imp 20537 89
all 20538
imp 20539 89
imp 20540 89
imp 20535 20541
imp 20542 89
imp 20543 89
imp 17779 20544
imp 20545 89
imp 20546 89
imp 733 20547
imp 20548 89
imp 20549 89
all 20550
imp 20551 89
imp 20552 89
all 20553
imp 20554 89
s 13961
+ 20556 1
= 20557 1716
imp 20558 89
all 20559
imp 20560 89
+ 1721 13961
= 17 20562
imp 20563 89
all 20564
imp 20565 89
imp 20566 89
imp 20561 20567
imp 20568 89
imp 20569 89
imp 19588 20570
imp 20571 89
imp 20572 89
imp 733 20573
imp 20574 89
imp 20575 89
all 20576
imp 20577 89
imp 20578 89
all 20579
imp 20580 89
= 7 381
imp 20582 89
all 20583
imp 20584 89
* 1 381
+ 20586 5
= 512 20587
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
imp 20585 20592
imp 20593 89
imp 20594 325
imp 1710 20595
all 20596
all 20597
imp 20598 89
imp 20569 20599
imp 20600 89
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
all 20605
imp 528 325
imp 3096 20607
all 20608
all 20609
imp 20610 89
imp 3114 20611
imp 20612 89
imp 20613 89
all 20614
imp 20615 89
imp 20616 89
all 20617
imp 20618 89
= 801 692
imp 20620 89
all 20621
imp 20622 89
imp 20623 89
imp 689 20624
imp 20625 89
imp 20626 325
imp 683 20627
all 20628
all 20629
imp 20630 89
imp 679 20631
imp 20632 89
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
all 20637
imp 20638 89
all 20639
all 20640
spec 715 5 3033
spec 20641 1 20642
spec 713 283 20643
spec 20619 1980 20644
* 512 690
s 20646
+ 20647 1
= 20648 3101
imp 20649 89
all 20650
imp 20651 89
+ 3106 20646
= 17 20653
imp 20654 89
all 20655
imp 20656 89
imp 20657 89
imp 20652 20658
imp 20659 89
imp 20660 89
imp 19674 20661
imp 20662 89
imp 20663 89
imp 733 20664
imp 20665 89
imp 20666 89
all 20667
imp 20668 89
imp 20669 89
all 20670
imp 20671 89
imp 3706 3568
all 20673
all 20674
* 519 801
s 20676
+ 20677 1
= 20678 3712
imp 20679 89
all 20680
imp 20681 89
+ 3717 20676
= 17 20683
imp 20684 89
all 20685
imp 20686 89
imp 20687 89
imp 20682 20688
imp 20689 89
imp 20690 89
imp 20675 20691
imp 20692 89
imp 20693 89
imp 733 20694
imp 20695 89
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
all 20700
imp 20701 89
= 112 726
imp 20703 89
all 20704
imp 20705 89
imp 20706 89
imp 724 20707
imp 20708 89
= 364 1802
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
imp 1801 20714
imp 20715 89
imp 19827 20716
imp 3096 20717
all 20718
all 20719
= 112 20653
imp 20721 89
all 20722
imp 20723 89
imp 20724 89
imp 20652 20725
imp 20726 89
imp 20727 89
imp 20720 20728
imp 20729 89
imp 20730 89
imp 20709 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
spec 20700 5 3033
spec 20734 1 3033
= 718 20276
imp 20739 89
all 20740
imp 20741 89
+ 20281 51
= 127 20743
imp 20744 89
all 20745
imp 20746 89
imp 20747 89
imp 20742 20748
imp 20749 89
= 216 867
imp 20751 89
all 20752
imp 20753 89
= 216 1761
imp 20755 89
all 20756
imp 20757 89
imp 3186 20273
imp 20758 20759
spec 20597 0 3033
spec 20760 51 20761
spec 220 364 3033
mp 20754 20762 20763
mp 20750 20764 3033
mp 733 3033 20765
= 5 519
imp 20767 89
* 741 364
s 20769
= 1088 20770
imp 20771 89
all 20772
imp 20773 89
* 1 20770
+ 20775 1086
= 512 20776
imp 20777 89
all 20778
imp 20779 89
imp 20780 89
imp 20774 20781
imp 20782 89
+ 741 1
= 20784 1706
imp 20785 89
all 20786
imp 20787 89
+ 19946 1
= 20789 3092
imp 20790 89
all 20791
imp 20792 89
* 19946 512
s 20794
= 7 20795
imp 20796 89
all 20797
imp 20798 89
* 1 20795
+ 20800 5
= 519 20801
imp 20802 89
all 20803
imp 20804 89
imp 20805 89
imp 20799 20806
imp 20807 89
* 19946 127
s 20809
= 7 20810
imp 20811 89
all 20812
imp 20813 89
* 1 20810
+ 20815 5
= 364 20816
imp 20817 89
all 20818
imp 20819 89
imp 20820 89
imp 20814 20821
imp 20822 89
imp 20808 20823
imp 20793 20824
* 1 690
imp 699 20594
imp 3706 20827
all 20828
spec 20829 6 3033
spec 20825 20826 20830
= 20789 6
imp 20832 89
all 20833
imp 20834 89
imp 4643 20835
spec 175 6 3033
spec 20836 519 20837
mp 1166 20838 3033
mp 20788 20831 20839
* 283 512
s 20841
= 7 20842
imp 20843 89
all 20844
imp 20845 89
* 1 20842
+ 20847 5
= 519 20848
imp 20849 89
all 20850
imp 20851 89
imp 20852 89
imp 20846 20853
imp 20854 89
= 1797 20795
imp 20856 89
all 20857
imp 20858 89
+ 20800 1795
= 519 20860
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 20859 20865
imp 20866 89
imp 20855 20867
imp 12359 20868
* 741 519
s 20870
= 3555 20871
imp 20872 89
all 20873
imp 20874 89
* 1 20871
+ 20876 3553
= 690 20877
imp 20878 89
all 20879
imp 20880 89
imp 20881 89
imp 20875 20882
imp 20883 89
imp 699 20884
imp 3656 20885
all 20886
spec 20887 5 3033
spec 20869 1 20888
mp 1166 20889 3033
all 20829
imp 10560 811
all 20892
all 20893
= 665 3092
imp 20895 89
all 20896
imp 20897 89
imp 624 20855
imp 20898 20899
imp 20894 20900
* 168 801
s 20902
= 7 20903
imp 20904 89
all 20905
imp 20906 89
* 1 20903
+ 20908 5
= 1674 20909
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
imp 20907 20914
imp 20915 89
imp 20916 699
imp 5567 20917
all 20918
all 20919
imp 20594 699
imp 3706 20921
imp 20920 20922
all 20923
* 168 1674
s 20925
= 7 20926
imp 20927 89
all 20928
imp 20929 89
* 1 20926
+ 20931 5
= 2265 20932
imp 20933 89
all 20934
imp 20935 89
imp 20936 89
imp 20930 20937
imp 20938 89
imp 20939 810
imp 511 20940
all 20941
all 20942
imp 528 810
imp 818 20944
imp 20943 20945
all 20946
all 20947
* 168 2265
s 20949
= 7 20950
imp 20951 89
all 20952
imp 20953 89
* 1 20950
+ 20955 5
= 2241 20956
imp 20957 89
all 20958
imp 20959 89
imp 20960 89
imp 20954 20961
imp 20962 89
= 1674 521
imp 20964 89
all 20965
imp 20966 89
imp 20967 89
imp 518 20968
imp 20969 89
imp 20963 20970
imp 511 20971
all 20972
all 20973
= 690 643
imp 20975 89
all 20976
imp 20977 89
imp 20978 89
imp 641 20979
imp 20980 89
imp 20981 20916
imp 818 20982
imp 20974 20983
all 20984
all 20985
all 20986
* 168 2241
s 20988
= 7 20989
imp 20990 89
all 20991
imp 20992 89
* 1 20989
+ 20994 5
= 2248 20995
imp 20996 89
all 20997
imp 20998 89
imp 20999 89
imp 20993 21000
imp 21001 89
imp 21002 528
imp 511 21003
all 21004
all 21005
imp 825 20939
imp 818 21007
imp 21006 21008
all 21009
all 21010
all 21011
all 21012
= 2236 803
imp 21014 89
all 21015
imp 21016 89
imp 21017 89
imp 800 21018
imp 21019 89
imp 21020 528
imp 511 21021
all 21022
all 21023
= 2241 521
imp 21025 89
all 21026
imp 21027 89
imp 21028 89
imp 518 21029
imp 21030 89
imp 825 21031
imp 818 21032
imp 21024 21033
all 21034
all 21035
all 21036
all 21037
all 21038
spec 834 364 3033
spec 21039 127 21040
spec 21013 112 21041
spec 20987 17 21042
spec 20948 1761 21043
spec 20924 5 21044
spec 20901 1 21045
mp 20891 21046 3033
mp 1710 21047 3033
mp 325 21048 3033
mp 20594 20890 21049
mp 20783 20840 21050
intro 21051
imp 1610 4643
imp 121 21053
spec 210 5 3033
spec 21054 519 21055
= 665 6
imp 21057 89
all 21058
imp 21059 89
imp 21060 121
spec 252 5 3033
spec 21061 519 21062
mp 1710 21063 3033
mp 13864 21056 21064
mp 20768 21065 3033
mp 1166 21052 21066
mp 1100 3033 21067
intro 21068
* 17 1674
s 21070
+ 21071 1
s 6
* 21073 127
s 21074
= 21072 21075
imp 21076 89
all 21077
imp 21078 89
* 1 21075
+ 21080 21070
= 364 21081
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
imp 21079 21086
imp 21087 89
subst 1574 5 519 3033 15814
* 6087 127
s 21090
= 1797 21091
imp 21092 89
all 21093
imp 21094 89
* 1 21091
+ 21096 1795
= 364 21097
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
imp 21095 21102
imp 21103 89
* 1706 112
s 21105
= 7 21106
imp 21107 89
all 21108
imp 21109 89
* 1 21106
+ 21111 5
= 127 21112
imp 21113 89
all 21114
imp 21115 89
imp 21116 89
imp 21110 21117
imp 21118 89
= 1762 21106
imp 21120 89
all 21121
imp 21122 89
+ 21111 519
= 127 21124
imp 21125 89
all 21126
imp 21127 89
imp 21128 89
imp 21123 21129
imp 21130 89
* 3092 127
s 21132
= 5360 21133
imp 21134 89
all 21135
imp 21136 89
* 1 21133
+ 21138 690
= 364 21139
imp 21140 89
all 21141
imp 21142 89
imp 21143 89
imp 21137 21144
imp 21145 89
= 7 21133
imp 21147 89
all 21148
imp 21149 89
+ 21138 5
= 364 21151
imp 21152 89
all 21153
imp 21154 89
imp 21155 89
imp 21150 21156
imp 21157 89
imp 21158 15689
imp 21146 21159
* 3290 364
s 21161
= 169 21162
imp 21163 89
all 21164
imp 21165 89
* 1 21162
+ 21167 17
= 512 21168
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
imp 21166 21173
imp 21174 89
= 7 21162
imp 21176 89
all 21177
imp 21178 89
+ 21167 5
= 512 21180
imp 21181 89
all 21182
imp 21183 89
imp 21184 89
imp 21179 21185
imp 21186 89
imp 21187 104
imp 21175 21188
all 21189
= 169 20842
imp 21191 89
all 21192
imp 21193 89
+ 20847 17
= 519 21195
imp 21196 89
all 21197
imp 21198 89
imp 21199 89
imp 21194 21200
imp 21201 89
imp 20855 104
imp 21202 21203
all 21204
all 21205
= 690 462
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
imp 460 21211
imp 21212 89
= 690 617
imp 21214 89
all 21215
imp 21216 89
imp 21217 89
imp 616 21218
imp 21219 89
imp 21220 104
imp 21213 21221
all 21222
all 21223
all 21224
spec 630 112 3033
spec 21225 17 21226
spec 21206 519 21227
spec 21190 512 21228
spec 21160 1 21229
* 1706 364
s 21231
= 1762 21232
imp 21233 89
all 21234
imp 21235 89
* 1 21232
+ 21237 519
= 512 21238
imp 21239 89
all 21240
imp 21241 89
imp 21242 89
imp 21236 21243
imp 21244 89
= 5360 1706
imp 21246 89
all 21247
imp 21248 89
= 6052 3092
imp 21250 89
all 21251
imp 21252 89
* 3092 512
s 21254
= 7 21255
imp 21256 89
all 21257
imp 21258 89
* 1 21255
+ 21260 5
= 519 21261
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
imp 21259 21266
imp 21267 89
imp 21268 21158
imp 21253 21269
spec 20829 519 3033
spec 21270 512 21271
spec 92 1761 3033
mp 21249 21272 21273
mp 21245 21274 3033
mp 21131 21230 21275
= 169 425
imp 21277 89
all 21278
imp 21279 89
* 1 425
+ 21281 17
= 364 21282
imp 21283 89
all 21284
imp 21285 89
imp 21286 89
imp 21280 21287
imp 21288 89
subst 21289 5 519 3033 3033
mp 21119 21276 21290
subst 21104 512 1 21291 3033
subst 21088 519 5 21089 21292
mp 1100 3033 21293
intro 21294
mp 20768 21069 21295
intro 21296
dne 21297
intro 21298
intro 21299
gen 21300
gen 21301
mp 19588 3033 21302
mp 20569 21303 3033
intro 21304
mp 20572 20766 21305
intro 21306
mp 20575 20738 21307
intro 21308
mp 20736 20737 21309
intro 21310
intro 21311
mp 20598 3033 3033
intro 21313
intro 21314
mp 20600 3033 21315
intro 21316
dne 21317
mp 20598 21312 21318
intro 21319
mp 20569 3033 3033
intro 21321
intro 21322
mp 20600 3033 21323
intro 21324
dne 21325
mp 20569 21320 21326
intro 21327
mp 20601 21328 3033
mp 20702 3033 21329
intro 21330
gen 21331
mp 20603 3033 21332
intro 21333
dne 21334
mp 20672 3033 21335
intro 21336
gen 21337
mp 20606 20645 21338
intro 21339
dne 21340
intro 21341
mp 679 3033 3033
intro 21343
intro 21344
mp 856 3033 21345
intro 21346
dne 21347
mp 679 21342 21348
intro 21349
mp 854 3033 3033
intro 21351
intro 21352
mp 856 3033 21353
intro 21354
dne 21355
mp 854 21350 21356
intro 21357
mp 857 3033 3033
intro 21359
intro 21360
mp 859 3033 21361
intro 21362
dne 21363
mp 857 21358 21364
intro 21365
mp 859 3033 20223
intro 21367
dne 21368
mp 733 21366 21369
intro 21370
mp 860 21371 3033
mp 20581 3033 21372
intro 21373
gen 21374
mp 862 3033 21375
intro 21376
dne 21377
mp 20555 3033 21378
intro 21379
gen 21380
mp 865 3033 21381
intro 21382
dne 21383
intro 21384
gen 21385
gen 21386
gen 21387
mp 909 20529 21388
intro 21389
* 283 519
s 21391
= 7 21392
imp 21393 89
all 21394
imp 21395 89
* 1 21392
+ 21397 5
= 690 21398
imp 21399 89
all 21400
imp 21401 89
imp 21402 89
imp 21396 21403
imp 21404 89
imp 21405 89
all 21406
imp 810 89
all 21408
imp 21409 89
= 1674 318
imp 21411 89
all 21412
imp 21413 89
imp 21414 89
imp 307 21415
imp 21416 89
imp 21417 89
all 21418
imp 21419 89
all 21420
spec 335 512 3033
spec 21421 364 21422
spec 21410 5 21423
= 169 21392
imp 21425 89
all 21426
imp 21427 89
+ 21397 17
= 690 21429
imp 21430 89
all 21431
imp 21432 89
imp 21433 89
imp 21428 21434
imp 21435 89
* 561 690
s 21437
= 7 21438
imp 21439 89
all 21440
imp 21441 89
* 1 21438
+ 21443 5
= 801 21444
imp 21445 89
all 21446
imp 21447 89
imp 21448 89
imp 21442 21449
imp 21450 89
* 561 512
s 21452
= 169 21453
imp 21454 89
all 21455
imp 21456 89
* 1 21453
+ 21458 17
= 519 21459
imp 21460 89
all 21461
imp 21462 89
imp 21463 89
imp 21457 21464
imp 21465 89
= 7 21453
imp 21467 89
all 21468
imp 21469 89
+ 21458 5
= 519 21471
imp 21472 89
all 21473
imp 21474 89
imp 21475 89
imp 21470 21476
imp 21477 89
imp 21478 104
imp 21466 21479
* 563 519
s 21481
= 169 21482
imp 21483 89
all 21484
imp 21485 89
* 1 21482
+ 21487 17
= 690 21488
imp 21489 89
all 21490
imp 21491 89
imp 21492 89
imp 21486 21493
imp 21494 89
= 7 21482
imp 21496 89
all 21497
imp 21498 89
+ 21487 5
= 690 21500
imp 21501 89
all 21502
imp 21503 89
imp 21504 89
imp 21499 21505
imp 21506 89
imp 21507 104
imp 21495 21508
all 21509
* 283 690
s 21511
= 169 21512
imp 21513 89
all 21514
imp 21515 89
* 1 21512
+ 21517 17
= 801 21518
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
imp 21516 21523
imp 21524 89
= 7 21512
imp 21526 89
all 21527
imp 21528 89
+ 21517 5
= 801 21530
imp 21531 89
all 21532
imp 21533 89
imp 21534 89
imp 21529 21535
imp 21536 89
imp 21537 104
imp 21525 21538
all 21539
all 21540
= 1674 462
imp 21542 89
all 21543
imp 21544 89
imp 21545 89
imp 460 21546
imp 21547 89
= 1674 617
imp 21549 89
all 21550
imp 21551 89
imp 21552 89
imp 616 21553
imp 21554 89
imp 21555 104
imp 21548 21556
all 21557
all 21558
all 21559
spec 630 364 3033
spec 21560 127 21561
spec 21541 17 21562
spec 21510 1 21563
spec 21480 5 21564
= 665 127
imp 21566 89
all 21567
imp 21568 89
= 562 364
imp 21570 89
all 21571
imp 21572 89
imp 21451 21478
imp 21573 21574
imp 683 20917
all 21576
spec 21577 17 3033
spec 21575 1 21578
mp 21569 21579 3033
mp 21405 21580 3033
mp 19945 21565 21581
mp 20111 21582 3033
subst 21451 1 5 21583 3033
mp 21436 3033 21584
intro 21585
gen 21586
mp 21407 21424 21587
intro 21588
dne 21589
intro 21590
intro 21591
intro 21592
gen 21593
gen 21594
gen 21595
gen 21596
gen 21597
gen 21598
gen 21599
mp 835 21390 21600
intro 21601
* 561 17
+ 21603 1
= 21604 148
imp 21605 89
all 21606
imp 21607 89
= 783 21603
imp 21609 89
all 21610
imp 21611 89
* 563 112
= 1126 21613
imp 21614 89
all 21615
imp 21616 89
+ 21613 1
= 21618 5
imp 21619 89
all 21620
imp 21621 89
imp 21622 9017
imp 21617 21623
= 19106 17
imp 21625 89
all 21626
imp 21627 89
= 19106 5
imp 21629 89
all 21630
imp 21631 89
imp 108 21632
imp 21628 21633
all 21634
spec 125 2714 3033
spec 21635 5639 21636
spec 21624 70 21637
+ 146 51
+ 21639 1
= 21640 21603
imp 21641 89
all 21642
imp 21643 89
= 783 21639
imp 21645 89
all 21646
imp 21647 89
+ 1124 51
= 1126 21649
imp 21650 89
all 21651
imp 21652 89
+ 21649 1
= 21654 5
imp 21655 89
all 21656
imp 21657 89
imp 21658 9017
imp 21653 21659
+ 148 51
spec 21635 21661 21636
spec 21660 5639 21662
= 2714 21661
= 782 1
imp 21665 9017
spec 110 2714 3033
spec 21666 21661 21667
+ 51 11946
= 1 21639
= 21639 1
+ 11946 51
spec 12132 51 12133
= 21639 16397
refl 21661
law 21675
subst 21674 148 11946 12136 21676
subst 21671 21672 21669 21673 21677
subst 21670 21661 21669 21678 21676
+ 1980 51
= 1 21680
= 21680 1
+ 11946 0
s 21683
+ 1980 0
s 21685
= 21686 193
add0 11946
law 21688
refl 21684
law 21690
subst 21687 21683 11946 21689 21691
addS 11946 0
law 21693
subst 21682 21684 11947 21692 21694
refl 21672
law 21696
subst 21681 21672 11947 21695 21697
= 782 193
refl 2714
law 21700
subst 21699 148 11946 12136 21701
subst 21665 11947 21672 21698 21702
subst 21665 21672 21669 21673 21703
subst 21665 21669 21661 21679 21704
mp 21664 21668 21705
mp 21648 21663 21706
+ 146 17
+ 21708 1
= 21709 21603
imp 21710 89
all 21711
imp 21712 89
= 21640 21708
imp 21714 89
all 21715
imp 21716 89
+ 1124 112
= 21654 21718
imp 21719 89
all 21720
imp 21721 89
+ 21718 1
= 21723 5
imp 21724 89
all 21725
imp 21726 89
imp 21727 21658
imp 21722 21728
+ 1280 51
+ 21730 1
= 21731 17
imp 21732 89
all 21733
imp 21734 89
= 21731 5
imp 21736 89
all 21737
imp 21738 89
imp 108 21739
imp 21735 21740
all 21741
+ 148 5
spec 125 21661 3033
spec 21742 21743 21744
spec 21729 5639 21745
= 147 146
imp 21747 89
all 21748
imp 21749 89
= 2870 1124
imp 21751 89
all 21752
imp 21753 89
= 21654 16467
imp 21755 89
all 21756
imp 21757 89
imp 229 21758
imp 21754 21759
= 2738 1280
imp 21761 89
all 21762
imp 21763 89
+ 1280 17
+ 21765 1
+ 1280 5
= 21766 21767
imp 21768 89
all 21769
imp 21770 89
imp 108 21771
imp 21764 21772
all 21773
= 2599 112
imp 21775 89
all 21776
imp 21777 89
+ 2598 17
+ 21779 1
= 21780 135
imp 21781 89
all 21782
imp 21783 89
imp 108 21784
imp 21778 21785
all 21786
all 21787
spec 144 148 3033
spec 21788 148 21789
spec 21774 51 21790
spec 21760 5 21791
spec 92 148 3033
mp 21750 21792 21793
mp 225 21794 3033
mp 21717 21746 21795
= 21743 5639
= 21708 1
imp 21798 21727
spec 110 21743 3033
spec 21799 5639 21800
+ 5 11946
= 1 21603
= 21603 1
* 17945 5
* 8261 17
= 21806 1
+ 719 148
+ 5415 146
= 21809 1
+ 5 148
+ 17 146
= 21812 25
refl 21811
law 21814
subst 21813 148 11946 12136 21815
+ 1 146
= 21809 21817
spec 56 5 3033
refl 21808
law 21820
subst 21818 719 5 21819 21821
subst 21810 21811 21802 21816 21822
* 8261 1
+ 55 12101
= 21824 21825
spec 8378 112 8379
spec 21826 5 21827
subst 21807 21808 21802 21823 21828
= 21603 11953
= 128 15679
spec 15 112 3033
spec 21831 51 21832
= 1 1367
= 1367 1
= 8488 193
refl 17977
law 21837
subst 21836 13815 112 13817 21838
addS 112 0
law 21840
subst 21835 17977 283 21839 21841
refl 16956
law 21843
subst 21834 16956 283 21842 21844
subst 15047 16956 17945 21833 21845
refl 5639
law 21847
subst 21830 283 17945 21846 21848
subst 21804 21805 21802 21829 21849
subst 21803 5639 21802 21850 21848
+ 11946 5
spec 12132 5 12133
= 21708 42
refl 21743
law 21855
subst 21854 148 11946 12136 21856
subst 21798 21852 21802 21853 21857
subst 21798 21802 5639 21851 21858
mp 21797 21801 21859
mp 21713 21796 21860
mp 21644 21707 21861
mp 21612 21638 21862
= 21618 1602
imp 21864 89
all 21865
imp 21866 89
imp 121 21867
imp 16788 21868
* 867 17
+ 21870 1
= 21871 9039
imp 21872 89
all 21873
imp 21874 89
imp 108 21875
imp 16798 21876
all 21877
* 1761 17
+ 21879 1
= 21880 148
imp 21881 89
all 21882
imp 21883 89
imp 108 21884
imp 16811 21885
all 21886
all 21887
spec 157 283 3033
spec 21888 17 21889
spec 21878 5 21890
spec 21869 1 21891
mp 781 21892 3033
mp 108 21893 3033
mp 21608 21863 21894
intro 21895
intro 21896
intro 21897
gen 21898
gen 21899
gen 21900
gen 21901
mp 794 21602 21902
intro 21903
mp 186 3033 14992
intro 21905
dne 21906
intro 21907
gen 21908
gen 21909
mp 777 21904 21910
intro 21911
= 51 726
imp 21913 89
all 21914
imp 21915 89
imp 21916 89
imp 724 21917
imp 21918 89
= 51 318
imp 21920 89
all 21921
imp 21922 89
imp 21923 89
imp 307 21924
imp 21925 89
s 19186
+ 21927 1
= 21928 743
imp 21929 89
all 21930
imp 21931 89
+ 748 19186
= 51 21933
imp 21934 89
all 21935
imp 21936 89
imp 21937 89
imp 21932 21938
imp 21939 89
imp 21926 21940
imp 737 21941
all 21942
all 21943
imp 21919 89
imp 21944 21945
imp 21946 89
imp 21947 89
imp 21919 21948
imp 21949 89
imp 21950 89
all 21951
imp 21952 89
spec 770 51 3033
= 718 5406
imp 21955 89
all 21956
imp 21957 89
* 1 5406
+ 21959 51
= 51 21960
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
imp 21958 21965
imp 21966 89
* 168 51
s 21968
= 7 21969
imp 21970 89
all 21971
imp 21972 89
* 1 21969
+ 21974 5
= 51 21975
imp 21976 89
all 21977
imp 21978 89
imp 21979 89
imp 21973 21980
imp 21981 89
* 741 51
s 21983
= 11948 21984
imp 21985 89
all 21986
imp 21987 89
* 1 21984
+ 21989 11946
= 51 21990
imp 21991 89
all 21992
imp 21993 89
imp 21994 89
imp 21988 21995
imp 21996 89
imp 21982 21997
imp 737 21998
all 21999
all 22000
imp 21967 89
imp 22001 22002
imp 22003 89
imp 22004 89
imp 21967 22005
imp 22006 89
spec 21951 51 3033
+ 717 0
= 22009 5406
spec 21956 0 3033
= 22009 1
= 1 5406
= 5406 1
= 5406 193
refl 5406
law 22016
subst 22015 5400 51 5401 22017
subst 22014 717 8351 8400 22018
subst 22013 5406 8351 22019 22017
+ 8351 0
add0 8351
law 22022
= 22009 13818
refl 22009
law 22025
subst 22024 717 8351 8400 22026
subst 22012 22021 8351 22023 22027
subst 22012 8351 5406 22020 22028
mp 22010 22011 22029
intro 22030
mp 21958 3033 22031
* 0 5406
+ 22033 51
= 51 22034
spec 21962 0 3033
= 1 22034
= 22034 1
+ 0 51
= 22034 16397
= 22033 1
* 0 8351
spec 49 8351 3033
= 22033 48
refl 22033
law 22045
subst 22044 5406 8351 22019 22046
subst 22041 22042 0 22043 22047
refl 22034
law 22049
subst 22040 22033 0 22048 22050
subst 22038 22039 51 17325 22051
subst 22037 22034 51 22052 22050
mp 22035 22036 22053
intro 22054
mp 21964 22032 22055
intro 22056
mp 21967 3033 22057
= 169 17
imp 22059 89
all 22060
imp 22061 89
spec 181 5 3033
= 2 17
imp 22064 89
all 22065
imp 22066 89
= 665 0
imp 22068 89
all 22069
imp 22070 89
imp 97 4643
imp 22071 22072
spec 19992 0 19993
spec 22073 5 22074
mp 737 22075 3033
spec 97 5 3033
mp 22067 22076 22077
mp 22062 22063 22078
intro 22079
dne 22080
intro 22081
intro 22082
gen 22083
gen 22084
mp 22001 3033 22085
mp 21967 22086 22057
intro 22087
mp 22004 22058 22088
intro 22089
mp 22007 22008 22090
intro 22091
mp 21953 21954 22092
intro 22093
gen 22094
mp 773 21912 22095
intro 22096
imp 363 268
imp 229 22098
all 22099
= 17252 5
imp 22101 89
all 22102
imp 22103 89
imp 22104 89
imp 22100 22105
imp 22106 89
imp 22107 89
imp 229 22108
imp 22109 89
imp 22110 89
all 22111
+ 512 112
+ 22113 1
= 22114 5
imp 22115 89
all 22116
imp 22117 89
imp 22118 89
imp 271 22119
imp 22120 89
imp 22121 89
imp 229 22122
imp 22123 89
imp 22124 89
all 22125
imp 22126 89
spec 281 113 3033
spec 22127 5 22128
imp 810 325
imp 997 22130
all 22131
all 22132
imp 22133 89
imp 1067 22134
imp 22135 89
imp 22136 89
all 22137
imp 22138 89
imp 22139 89
all 22140
imp 22141 89
imp 699 650
imp 683 22143
all 22144
all 22145
imp 22146 89
all 22147
imp 13652 268
imp 229 22149
all 22150
imp 810 650
imp 997 22152
all 22153
all 22154
imp 22155 89
all 22156
imp 22157 89
imp 2754 22158
imp 22151 22159
imp 229 22160
imp 20916 650
imp 511 22162
all 22163
all 22164
imp 22165 89
all 22166
imp 22167 89
imp 2615 22168
imp 271 22169
imp 229 22170
all 22171
= 2265 521
imp 22173 89
all 22174
imp 22175 89
imp 22176 89
imp 518 22177
imp 22178 89
imp 22179 650
imp 511 22180
all 22181
all 22182
imp 22183 89
all 22184
imp 22185 89
imp 5368 22186
imp 271 22187
imp 229 22188
all 22189
all 22190
spec 663 127 3033
spec 22191 112 22192
spec 22172 17 22193
spec 22161 1 22194
mp 229 22195 3033
mp 22100 22196 3033
= 2882 16334
imp 22198 89
all 22199
imp 22200 89
= 2750 22113
imp 22202 89
all 22203
imp 22204 89
imp 22118 2754
imp 22205 22206
= 2611 17
imp 22208 89
all 22209
imp 22210 89
imp 108 2615
imp 22211 22212
all 22213
spec 125 127 3033
spec 22214 15127 22215
spec 22207 1 22216
= 15127 15127
spec 22199 5 3033
refl 15127
law 22220
mp 22218 22219 22221
intro 22222
mp 22201 22217 22223
mp 22104 22224 3033
mp 2886 22197 22225
imp 20916 325
imp 1166 22227
all 22228
all 22229
imp 22230 89
imp 8911 22231
imp 22232 89
imp 22233 89
all 22234
imp 22235 89
imp 22236 89
all 22237
imp 22238 89
s 21613
= 562 22240
imp 22241 89
all 22242
imp 22243 89
* 1 22240
+ 22245 127
= 5 22246
imp 22247 89
all 22248
imp 22249 89
imp 22250 89
imp 22244 22251
imp 22252 89
= 127 20587
imp 22254 89
all 22255
imp 22256 89
imp 22257 89
imp 20585 22258
imp 22259 89
= 112 20587
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
imp 20585 22265
imp 22266 89
imp 22260 22267
imp 997 22268
all 22269
all 22270
imp 22271 89
imp 22253 22272
imp 22273 89
imp 22274 89
all 22275
imp 13652 416
imp 229 22277
all 22278
imp 15563 497
imp 229 22280
all 22281
* 867 127
s 22283
= 169 22284
imp 22285 89
all 22286
imp 22287 89
* 1 22284
+ 22289 17
= 5 22290
imp 22291 89
all 22292
imp 22293 89
imp 22294 89
imp 22288 22295
imp 22296 89
= 364 521
imp 22298 89
all 22299
imp 22300 89
imp 22301 89
imp 518 22302
imp 22303 89
imp 22304 535
imp 1166 22305
all 22306
all 22307
imp 22308 89
imp 22297 22309
imp 22310 89
imp 22311 89
all 22312
imp 22313 89
imp 264 22314
imp 22282 22315
imp 493 22316
imp 264 368
imp 229 22318
all 22319
= 5 20104
imp 22321 89
all 22322
imp 22323 89
imp 22324 89
imp 20103 22325
imp 22326 89
= 512 692
imp 22328 89
all 22329
imp 22330 89
imp 22331 89
imp 689 22332
imp 22333 89
= 112 692
imp 22335 89
all 22336
imp 22337 89
imp 22338 89
imp 689 22339
imp 22340 89
imp 22334 22341
imp 511 22342
all 22343
all 22344
imp 22345 89
imp 22327 22346
imp 22347 89
imp 22348 89
all 22349
imp 22350 89
imp 363 22351
imp 22320 22352
imp 359 22353
all 22354
spec 551 1 3033
spec 550 5 22356
spec 22355 112 22357
spec 22317 17 22358
mp 225 22359 3033
mp 22279 22360 3033
= 22114 17
imp 22362 89
all 22363
imp 22364 89
= 113 22113
imp 22366 89
all 22367
imp 22368 89
+ 519 127
= 128 22370
imp 22371 89
all 22372
imp 22373 89
+ 22370 1
= 22375 5
imp 22376 89
all 22377
imp 22378 89
imp 22379 635
imp 22374 22380
spec 20397 16334 20398
spec 22381 5 22382
+ 17 364
= 22384 16334
spec 22367 364 3033
spec 15166 364 15167
mp 22385 22386 22387
intro 22388
mp 22369 22383 22389
mp 22365 22390 3033
mp 117 22361 22391
imp 20939 325
imp 2420 22393
all 22394
all 22395
imp 22396 89
imp 7845 22397
imp 22398 89
imp 22399 89
all 22400
imp 22401 89
imp 22402 89
all 22403
imp 22404 89
spec 22403 1 3033
imp 810 22267
imp 997 22407
all 22408
all 22409
imp 22410 89
imp 22253 22411
imp 22412 89
spec 22234 17 3033
mp 22253 3033 3033
= 364 20848
imp 22416 89
all 22417
imp 22418 89
imp 22419 89
imp 20846 22420
imp 22421 89
= 127 20848
imp 22423 89
all 22424
imp 22425 89
imp 22426 89
imp 20846 22427
imp 22428 89
imp 22422 22429
imp 11872 22430
= 364 692
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
imp 689 22436
imp 22437 89
imp 22334 22438
imp 2420 22439
all 22440
spec 22441 5 3033
spec 22431 1 22442
mp 997 22443 3033
* 283 801
s 22445
= 7 22446
imp 22447 89
all 22448
imp 22449 89
* 1 22446
+ 22451 5
= 1674 22452
imp 22453 89
all 22454
imp 22455 89
imp 22456 89
imp 22450 22457
imp 22458 89
imp 22459 22422
imp 11872 22460
imp 20939 22334
imp 2420 22462
all 22463
spec 22464 5 3033
spec 22461 1 22465
mp 997 22466 3033
mp 810 22467 3033
mp 22260 22444 22468
intro 22469
intro 22470
gen 22471
gen 22472
mp 22410 22415 22473
intro 22474
mp 22413 22414 22475
intro 22476
mp 22236 22406 22477
intro 22478
intro 22479
mp 22271 3033 3033
intro 22481
intro 22482
mp 22273 3033 22483
intro 22484
dne 22485
mp 22271 22480 22486
intro 22487
intro 22415
intro 22489
mp 22273 3033 22490
intro 22491
dne 22492
mp 22253 22488 22493
intro 22494
mp 22274 22495 3033
mp 22405 3033 22496
intro 22497
gen 22498
mp 22276 22392 22499
intro 22500
dne 22501
mp 22239 3033 22502
intro 22503
gen 22504
mp 22148 22226 22505
intro 22506
dne 22507
intro 22508
mp 22104 3033 3033
intro 22510
intro 22511
mp 22106 3033 22512
intro 22513
dne 22514
mp 22104 22509 22515
intro 22516
mp 22100 3033 3033
intro 22518
intro 22519
mp 22106 3033 22520
intro 22521
dne 22522
mp 22100 22517 22523
intro 22524
mp 22107 3033 3033
intro 22526
intro 22527
mp 22109 3033 22528
intro 22529
dne 22530
mp 22107 22525 22531
intro 22532
mp 229 3033 3033
intro 22534
intro 22535
mp 22109 3033 22536
intro 22537
dne 22538
mp 229 22533 22539
intro 22540
mp 22110 22541 3033
mp 22142 3033 22542
intro 22543
gen 22544
mp 22112 22129 22545
intro 22546
dne 22547
gen 22548
gen 22549
gen 22550
gen 22551
mp 716 22097 22552
intro 22553
imp 699 22267
imp 15126 22555
all 22556
all 22557
imp 22558 89
all 22559
imp 22560 89
imp 264 22561
all 22562
= 25 17
imp 22564 89
all 22565
imp 22566 89
spec 22562 5 3033
spec 92 5 3033
mp 22567 22568 22569
intro 22570
= 169 561
imp 22572 89
all 22573
imp 22574 89
imp 22575 22555
all 22576
all 22577
imp 22578 89
all 22579
imp 22580 89
imp 423 22581
imp 22562 22582
all 22583
imp 737 651
all 22585
all 22586
imp 22587 89
all 22588
imp 22589 89
imp 22067 22590
ind 22562
= 0 318
imp 22593 89
all 22594
imp 22595 89
imp 22596 89
imp 307 22597
imp 22598 89
imp 20594 22599
imp 737 22600
all 22601
all 22602
spec 22588 0 3033
mp 22603 22604 22085
intro 22605
intro 22606
mp 22591 22592 22607
mp 264 3033 3033
= 169 563
imp 22610 89
all 22611
imp 22612 89
imp 810 535
imp 22613 22614
all 22615
all 22616
imp 22617 89
all 22618
imp 22619 89
imp 20855 89
all 22621
imp 699 89
all 22623
imp 22624 89
= 801 318
imp 22626 89
all 22627
imp 22628 89
imp 22629 89
imp 307 22630
imp 22631 89
imp 22632 89
all 22633
imp 22634 89
all 22635
spec 335 364 3033
spec 22636 127 22637
spec 22625 5 22638
imp 20916 22341
imp 871 22640
all 22641
all 22642
imp 22643 89
all 22644
imp 22645 89
= 169 2205
imp 22647 89
all 22648
imp 22649 89
+ 2210 17
= 5 22651
imp 22652 89
all 22653
imp 22654 89
imp 22655 89
imp 22650 22656
imp 22657 89
imp 22438 22341
imp 683 22659
all 22660
all 22661
imp 22662 89
imp 22658 22663
imp 22664 89
imp 22665 89
all 22666
= 59 512
imp 22668 89
all 22669
imp 22670 89
imp 13652 22671
imp 229 22672
all 22673
* 563 512
s 22675
= 169 22676
imp 22677 89
all 22678
imp 22679 89
* 1 22676
+ 22681 17
= 5 22682
imp 22683 89
all 22684
imp 22685 89
imp 22686 89
imp 22680 22687
imp 22688 89
= 512 803
imp 22690 89
all 22691
imp 22692 89
imp 22693 89
imp 800 22694
imp 22695 89
= 112 803
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 800 22701
imp 22702 89
imp 22696 22703
imp 997 22704
all 22705
all 22706
imp 22707 89
imp 22689 22708
imp 22709 89
imp 22710 89
all 22711
imp 22712 89
imp 13652 22713
imp 22674 22714
imp 1227 22715
= 59 519
imp 22717 89
all 22718
imp 22719 89
imp 264 22720
imp 229 22721
all 22722
= 5 21429
imp 22724 89
all 22725
imp 22726 89
imp 22727 89
imp 21428 22728
imp 22729 89
= 519 20909
imp 22731 89
all 22732
imp 22733 89
imp 22734 89
imp 20907 22735
imp 22736 89
= 112 20909
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
imp 20907 22742
imp 22743 89
imp 22737 22744
imp 511 22745
all 22746
all 22747
imp 22748 89
imp 22730 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 15563 22754
imp 22723 22755
imp 2733 22756
all 22757
= 690 521
imp 22759 89
all 22760
imp 22761 89
imp 22762 89
imp 518 22763
imp 22764 89
imp 22765 535
imp 511 22766
all 22767
all 22768
imp 22769 89
imp 507 22770
imp 22771 89
imp 22772 89
all 22773
imp 22774 89
imp 264 22775
imp 500 22776
imp 493 22777
all 22778
all 22779
spec 551 5 3033
spec 22780 112 22781
spec 22758 17 22782
spec 22716 1 22783
mp 359 22784 3033
= 8 519
imp 22786 89
all 22787
imp 22788 89
imp 22789 22671
imp 229 22790
spec 22791 1 3033
mp 229 22792 3033
= 128 512
imp 22794 89
all 22795
imp 22796 89
= 25 364
imp 22798 89
all 22799
imp 22800 89
imp 2886 108
imp 22801 22802
spec 125 1 3033
spec 124 112 22804
spec 22803 364 22805
mp 363 22806 3033
mp 22797 22807 3033
mp 15563 22793 22808
intro 22809
intro 22810
gen 22811
mp 371 22785 22812
= 2611 127
imp 22814 89
all 22815
imp 22816 89
imp 5368 108
imp 13864 22818
spec 124 512 22804
spec 22819 112 22820
= 7 2190
imp 22822 89
all 22823
imp 22824 89
+ 2195 5
= 690 22826
imp 22827 89
all 22828
imp 22829 89
imp 22830 89
imp 22825 22831
imp 22832 89
imp 22833 2173
imp 810 13891
all 22835
imp 21417 14346
all 22837
all 22838
spec 556 512 3033
spec 22839 364 22840
spec 22836 17 22841
spec 22834 1 22842
mp 20855 22843 3033
mp 22789 22821 22844
mp 22817 22845 3033
mp 363 22813 22846
imp 20939 22703
imp 1947 22848
all 22849
all 22850
imp 22851 89
all 22852
imp 22853 89
spec 22852 1 3033
imp 6481 89
= 512 21530
imp 22857 89
all 22858
imp 22859 89
imp 22860 89
imp 21529 22861
imp 22862 89
= 127 21530
imp 22864 89
all 22865
imp 22866 89
imp 22867 89
imp 21529 22868
imp 22869 89
imp 22863 22870
imp 4721 22871
= 364 20909
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
imp 20907 22877
imp 22878 89
imp 22737 22879
imp 1166 22880
all 22881
spec 22882 5 3033
spec 22872 1 22883
mp 683 22884 3033
* 283 1674
s 22886
= 7 22887
imp 22888 89
all 22889
imp 22890 89
* 1 22887
+ 22892 5
= 2265 22893
imp 22894 89
all 22895
imp 22896 89
imp 22897 89
imp 22891 22898
imp 22899 89
imp 22900 22863
imp 4721 22901
imp 20963 22737
imp 1166 22903
all 22904
spec 22905 5 3033
spec 22902 1 22906
mp 683 22907 3033
mp 20916 22908 3033
mp 22438 22885 22909
intro 22910
spec 21054 364 21055
spec 21061 364 21062
mp 871 22913 3033
mp 1996 22912 22914
mp 22856 22915 3033
mp 683 22911 22916
mp 22341 3033 22917
intro 22918
* 6 690
s 22920
= 169 22921
imp 22922 89
all 22923
imp 22924 89
* 1 22921
+ 22926 17
= 127 22927
imp 22928 89
all 22929
imp 22930 89
imp 22931 89
imp 22925 22932
imp 22933 89
subst 1574 5 364 3033 15814
* 867 801
s 22936
= 7 22937
imp 22938 89
all 22939
imp 22940 89
* 1 22937
+ 22942 5
= 1674 22943
imp 22944 89
all 22945
imp 22946 89
imp 22947 89
imp 22941 22948
imp 22949 89
= 127 3372
imp 22951 89
all 22952
imp 22953 89
imp 22954 89
imp 3371 22955
imp 22956 89
= 562 22937
imp 22958 89
all 22959
imp 22960 89
+ 22942 127
= 1674 22962
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
imp 22961 22967
imp 22968 89
= 7 2260
imp 22970 89
all 22971
imp 22972 89
+ 2266 5
= 2265 22974
imp 22975 89
all 22976
imp 22977 89
imp 22978 89
imp 22973 22979
imp 22980 89
imp 22981 7196
imp 2274 22982
= 169 5017
imp 22984 89
all 22985
imp 22986 89
+ 5022 17
= 2241 22988
imp 22989 89
all 22990
imp 22991 89
imp 22992 89
imp 22987 22993
imp 22994 89
= 7 5017
imp 22996 89
all 22997
imp 22998 89
+ 5022 5
= 2241 23000
imp 23001 89
all 23002
imp 23003 89
imp 23004 89
imp 22999 23005
imp 23006 89
imp 23007 104
imp 22995 23008
all 23009
* 283 2241
s 23011
= 169 23012
imp 23013 89
all 23014
imp 23015 89
* 1 23012
+ 23017 17
= 2248 23018
imp 23019 89
all 23020
imp 23021 89
imp 23022 89
imp 23016 23023
imp 23024 89
= 7 23012
imp 23026 89
all 23027
imp 23028 89
+ 23017 5
= 2248 23030
imp 23031 89
all 23032
imp 23033 89
imp 23034 89
imp 23029 23035
imp 23036 89
imp 23037 104
imp 23025 23038
all 23039
all 23040
= 2236 462
imp 23042 89
all 23043
imp 23044 89
imp 23045 89
imp 460 23046
imp 23047 89
= 2236 617
imp 23049 89
all 23050
imp 23051 89
imp 23052 89
imp 616 23053
imp 23054 89
imp 23055 104
imp 23048 23056
all 23057
all 23058
all 23059
spec 630 801 3033
spec 23060 690 23061
spec 23041 364 23062
spec 23010 112 23063
spec 22983 1 23064
mp 22969 23065 3033
mp 22950 23066 3033
subst 22957 112 1 23067 3033
intro 23068
* 6 1674
s 23070
= 169 23071
imp 23072 89
all 23073
imp 23074 89
* 1 23071
+ 23076 17
= 2265 23077
imp 23078 89
all 23079
imp 23080 89
imp 23081 89
imp 23075 23082
imp 23083 89
refl 364
law 23085
subst 15316 364 5 22935 23086
subst 23084 5 364 23087 3033
mp 22950 23069 23088
subst 22934 364 5 22935 23089
mp 22341 3033 23090
intro 23091
mp 22856 22919 23092
intro 23093
dne 23094
intro 23095
intro 23096
gen 23097
gen 23098
mp 22643 22855 23099
intro 23100
intro 23101
mp 22662 3033 3033
intro 23103
intro 23104
mp 22664 3033 23105
intro 23106
dne 23107
mp 22662 23102 23108
intro 23109
mp 22658 3033 3033
intro 23111
intro 23112
mp 22664 3033 23113
intro 23114
dne 23115
mp 22658 23110 23116
intro 23117
mp 22665 23118 3033
mp 22854 3033 23119
intro 23120
gen 23121
mp 22667 22847 23122
intro 23123
dne 23124
mp 22646 3033 23125
intro 23126
gen 23127
mp 22622 22639 23128
intro 23129
dne 23130
mp 22620 3033 23131
intro 23132
gen 23133
mp 22560 22609 23134
intro 23135
dne 23136
intro 23137
= 25 168
imp 23139 89
all 23140
imp 23141 89
imp 186 108
imp 23142 23143
spec 124 193 22804
spec 23144 17 23145
spec 102 1 3033
mp 102 23146 23147
mp 423 23148 3033
mp 264 23138 23149
intro 23150
intro 23151
gen 23152
mp 22584 22608 23153
mp 22563 22571 23154
intro 23155
intro 23156
intro 23157
gen 23158
gen 23159
gen 23160
gen 23161
mp 664 22554 23162
intro 23163
+ 470 5
= 23165 364
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
imp 616 23170
imp 23171 89
+ 470 17
= 23173 364
imp 23174 89
all 23175
imp 23176 89
imp 23177 89
imp 460 23178
imp 23179 89
= 665 2205
imp 23181 89
all 23182
imp 23183 89
* 2205 1
+ 23185 112
= 23186 512
imp 23187 89
all 23188
imp 23189 89
imp 23190 89
imp 23184 23191
imp 23192 89
+ 23185 5
= 23194 512
imp 23195 89
all 23196
imp 23197 89
imp 23198 89
imp 2209 23199
imp 23200 89
imp 23201 1609
imp 23193 23202
* 22676 1
+ 23204 17
= 23205 519
imp 23206 89
all 23207
imp 23208 89
imp 23209 89
imp 22680 23210
imp 23211 89
= 7 22676
imp 23213 89
all 23214
imp 23215 89
+ 23204 5
= 23217 519
imp 23218 89
all 23219
imp 23220 89
imp 23221 89
imp 23216 23222
imp 23223 89
imp 23224 104
imp 23212 23225
all 23226
= 587 690
imp 23228 89
all 23229
imp 23230 89
imp 23231 89
imp 586 23232
imp 23233 89
= 289 690
imp 23235 89
all 23236
imp 23237 89
imp 23238 89
imp 287 23239
imp 23240 89
imp 23241 104
imp 23234 23242
all 23243
all 23244
spec 606 127 3033
spec 23245 302 23246
spec 23227 5 23247
spec 23203 1 23248
imp 2218 23201
* 514 1
+ 23251 5
= 23252 519
imp 23253 89
all 23254
imp 23255 89
imp 23256 89
imp 518 23257
imp 23258 89
imp 528 23259
all 23260
= 690 318
imp 23262 89
all 23263
imp 23264 89
imp 23265 89
imp 307 23266
imp 23267 89
= 309 690
imp 23269 89
all 23270
imp 23271 89
imp 23272 89
imp 307 23273
imp 23274 89
imp 23268 23275
all 23276
all 23277
spec 611 127 3033
spec 23278 112 23279
spec 23261 17 23280
spec 23250 5 23281
mp 469 23282 3033
mp 23180 23249 23283
spec 23250 1 23281
mp 624 23285 3033
mp 23172 23284 23286
intro 23287
intro 23288
gen 23289
gen 23290
gen 23291
gen 23292
gen 23293
mp 631 23164 23294
intro 23295
mp 307 3033 3033
intro 23297
intro 23298
mp 324 3033 23299
intro 23300
dne 23301
mp 307 3033 23302
mp 322 3033 3033
intro 23304
intro 23305
mp 324 3033 23306
intro 23307
dne 23308
spec 23175 1 3033
* 428 5
+ 23311 17
= 23312 1
subst 4682 127 318 3033 4684
= 23312 42
= 470 461
spec 66 303 3033
spec 23316 1 23317
refl 309
law 23319
subst 23315 308 317 23318 23320
subst 23313 318 127 23314 23321
mp 310 23310 23322
intro 23323
mp 23177 3033 23324
intro 23325
gen 23326
mp 321 23309 23327
intro 23328
dne 23329
mp 313 23303 23330
intro 23331
intro 23332
gen 23333
gen 23334
gen 23335
gen 23336
mp 612 23296 23337
intro 23338
imp 573 89
all 23340
+ 568 17
= 569 23342
= 15679 15165
imp 23344 12314
spec 15684 17 15685
spec 23345 568 23346
+ 19804 127
= 23348 1
= 512 1
* 563 1
+ 23351 112
+ 19804 112
= 23352 23353
imp 264 1609
imp 121 23355
spec 214 5 3033
spec 23356 1 23357
= 665 563
imp 23359 89
all 23360
imp 23361 89
= 562 867
imp 23363 89
all 23364
imp 23365 89
+ 1017 112
= 23367 512
+ 23351 127
= 23369 512
imp 23370 204
imp 23368 23371
imp 23366 23372
= 2258 1761
imp 23374 89
all 23375
imp 23376 89
+ 1170 127
= 23378 519
* 867 1
+ 23380 364
= 23381 519
imp 23382 204
imp 23379 23383
imp 23377 23384
all 23385
= 1997 1706
imp 23387 89
all 23388
imp 23389 89
+ 2424 364
= 23391 690
* 1761 1
+ 23393 17
= 23394 690
imp 23395 204
imp 23392 23396
imp 23390 23397
all 23398
all 23399
= 562 3092
imp 23401 89
all 23402
imp 23403 89
+ 3676 112
= 23405 801
* 1706 1
+ 23407 17
= 23408 801
imp 23409 204
imp 23406 23410
imp 23404 23411
all 23412
all 23413
all 23414
all 15614
spec 581 364 3033
spec 23416 127 23417
spec 23415 17 23418
spec 23400 112 23419
spec 23386 1 23420
spec 23373 5 23421
mp 23362 23422 3033
mp 573 23423 3033
mp 570 23424 3033
mp 108 23358 23425
= 2258 867
imp 23427 89
all 23428
imp 23429 89
= 23348 512
= 23352 512
imp 23432 264
imp 23431 23433
imp 23430 23434
= 1997 1761
imp 23436 89
all 23437
imp 23438 89
+ 1170 364
= 23440 519
+ 23380 127
= 23442 519
imp 23443 204
imp 23441 23444
imp 23439 23445
all 23446
= 1762 1706
imp 23448 89
all 23449
imp 23450 89
+ 2424 512
= 23452 690
imp 23453 23396
imp 23451 23454
all 23455
all 23456
spec 23415 112 23418
spec 23457 17 23458
spec 23447 5 23459
spec 23435 1 23460
mp 567 23461 3033
mp 570 23462 3033
mp 573 23463 3033
mp 204 23426 23464
subst 1574 5 1 23465 15814
subst 12450 1 5 23466 12459
refl 23342
law 23468
subst 23354 5 1 23467 23469
= 1 23367
refl 572
law 23472
subst 23471 572 364 3033 23473
subst 23350 572 23342 23470 23474
subst 23349 364 23342 23475 3033
mp 23343 23347 23476
mp 12298 3033 23477
intro 23478
gen 23479
mp 23341 3033 23480
intro 23481
dne 23482
mp 37 3033 23483
intro 23484
gen 23485
mp 590 3033 23486
intro 23487
dne 23488
intro 23489
mp 598 3033 3033
intro 23491
intro 23492
mp 600 3033 23493
intro 23494
dne 23495
mp 598 23490 23496
intro 23497
mp 287 3033 3033
intro 23499
intro 23500
mp 600 3033 23501
intro 23502
dne 23503
mp 287 23498 23504
intro 23505
mp 601 23506 3033
intro 23507
mp 591 3033 3033
intro 23509
intro 23510
mp 593 3033 23511
intro 23512
dne 23513
mp 591 23508 23514
intro 23515
intro 15925
intro 23517
mp 593 3033 23518
intro 23519
dne 23520
mp 586 23516 23521
intro 23522
mp 594 23523 3033
intro 23524
intro 23525
gen 23526
gen 23527
gen 23528
gen 23529
mp 607 23339 23530
intro 23531
s 23348
+ 23533 1
= 23534 23348
imp 23535 89
all 23536
imp 23537 89
spec 181 569 3033
+ 23367 1
= 23540 23348
imp 23541 89
all 23542
imp 23543 89
= 23534 23367
imp 23545 89
all 23546
imp 23547 89
+ 20149 364
s 23549
+ 23550 1
+ 21870 127
= 23551 23552
imp 23553 89
all 23554
imp 23555 89
+ 23552 1
= 23557 5
imp 23558 89
all 23559
imp 23560 89
= 23551 5
imp 23562 89
all 23563
imp 23564 89
imp 23561 23565
imp 23556 23566
* 1761 127
+ 23568 512
s 23569
+ 23570 1
= 23571 17
imp 23572 89
all 23573
imp 23574 89
= 23571 5
imp 23576 89
all 23577
imp 23578 89
imp 108 23579
imp 23575 23580
all 23581
s 569
spec 125 23583 3033
spec 23582 572 23584
spec 23567 569 23585
+ 19804 563
+ 23587 1
= 23588 23367
imp 23589 89
all 23590
imp 23591 89
= 23534 23587
imp 23593 89
all 23594
imp 23595 89
+ 20149 867
= 23551 23597
imp 23598 89
all 23599
imp 23600 89
+ 23597 1
= 23602 5
imp 23603 89
all 23604
imp 23605 89
imp 23606 23565
imp 23601 23607
+ 568 561
spec 23582 23609 23584
spec 23608 572 23610
+ 19804 561
+ 23612 1
= 23613 23587
imp 23614 89
all 23615
imp 23616 89
= 23534 23612
imp 23618 89
all 23619
imp 23620 89
+ 20149 563
= 23551 23622
imp 23623 89
all 23624
imp 23625 89
+ 23622 1
= 23627 5
imp 23628 89
all 23629
imp 23630 89
imp 23631 23565
imp 23626 23632
+ 568 283
spec 23582 23634 23584
spec 23633 23609 23635
= 23583 23634
= 23533 1
imp 23638 23565
spec 110 23583 3033
spec 23639 23634 23640
= 1 23612
addS 568 112
law 23643
refl 23634
law 23645
subst 23642 23634 23583 23644 23646
mp 23637 23641 23647
mp 23621 23636 23648
+ 19804 1
= 23650 19804
imp 23651 89
all 23652
imp 23653 89
+ 20149 1
= 23655 20149
imp 23656 89
all 23657
imp 23658 89
+ 20149 5
= 23627 23660
imp 23661 89
all 23662
imp 23663 89
imp 3476 23664
imp 23659 23665
+ 23568 1
= 23667 23568
imp 23668 89
all 23669
imp 23670 89
+ 23568 17
+ 23672 1
+ 23568 5
= 23673 23674
imp 23675 89
all 23676
imp 23677 89
imp 108 23678
imp 23671 23679
all 23680
+ 21231 1
= 23682 112
imp 23683 89
all 23684
imp 23685 89
+ 21231 17
+ 23687 1
= 23688 135
imp 23689 89
all 23690
imp 23691 89
imp 108 23692
imp 23686 23693
all 23694
all 23695
spec 144 568 3033
spec 23696 568 23697
spec 23681 283 23698
spec 23666 561 23699
spec 92 568 3033
mp 23654 23700 23701
mp 567 23702 3033
mp 23617 23649 23703
mp 23596 23611 23704
+ 1017 1
= 23706 23367
imp 23707 89
all 23708
imp 23709 89
= 23588 1017
imp 23711 89
all 23712
imp 23713 89
= 23602 21870
imp 23715 89
all 23716
imp 23717 89
= 21871 5
imp 23719 89
all 23720
imp 23721 89
imp 23722 23606
imp 23718 23723
+ 23568 1761
+ 23725 1
= 23726 17
imp 23727 89
all 23728
imp 23729 89
= 23726 5
imp 23731 89
all 23732
imp 23733 89
imp 108 23734
imp 23730 23735
all 23736
spec 125 23609 3033
spec 23737 571 23738
spec 23724 572 23739
* 563 168
+ 23741 1
= 23742 1017
imp 23743 89
all 23744
imp 23745 89
= 23588 23741
imp 23747 89
all 23748
imp 23749 89
* 867 283
= 23602 23751
imp 23752 89
all 23753
imp 23754 89
+ 23751 1
= 23756 5
imp 23757 89
all 23758
imp 23759 89
imp 23760 23606
imp 23755 23761
* 561 6
spec 23737 23763 23738
spec 23762 571 23764
= 23609 23763
= 23587 1
imp 23767 23606
spec 110 23609 3033
spec 23768 23763 23769
= 1 23741
mulS 561 5
law 23772
refl 23763
law 23774
subst 23771 23763 23609 23773 23775
mp 23766 23770 23776
mp 23750 23765 23777
= 23756 1170
imp 23779 89
all 23780
imp 23781 89
imp 4643 23782
imp 20148 23783
= 1762 1761
imp 23785 89
all 23786
imp 23787 89
= 21880 2424
imp 23789 89
all 23790
imp 23791 89
imp 108 23792
imp 23788 23793
all 23794
= 5360 112
imp 23796 89
all 23797
imp 23798 89
* 1706 17
+ 23800 1
= 23801 148
imp 23802 89
all 23803
imp 23804 89
imp 108 23805
imp 23799 23806
all 23807
all 23808
spec 157 561 3033
spec 23809 561 23810
spec 23795 6 23811
spec 23784 1 23812
mp 20144 23813 20182
mp 186 23814 3033
mp 23746 23778 23815
mp 23714 23740 23816
= 572 572
spec 23708 17 3033
mp 23818 23819 23473
intro 23820
mp 23710 23817 23821
mp 23592 23705 23822
mp 23548 23586 23823
= 572 569
= 23367 1
imp 23826 23561
spec 110 572 3033
spec 23827 569 23828
= 1 23348
refl 569
law 23831
subst 23830 569 364 3033 23832
subst 23826 364 569 23833 3033
mp 23825 23829 23834
mp 23544 23824 23835
mp 23538 23539 23836
intro 23837
mp 186 23838 14992
intro 23839
dne 23840
intro 23841
intro 23842
intro 23843
gen 23844
gen 23845
gen 23846
gen 23847
gen 23848
gen 23849
mp 582 23532 23850
intro 23851
imp 12450 89
spec 210 1 3033
spec 209 5 23854
imp 272 264
spec 206 5 3033
spec 23856 1 23857
mp 200 23858 3033
mp 204 23855 23859
imp 1609 121
spec 110 5 3033
spec 23861 1 23862
subst 12450 1 5 3033 12459
mp 104 23863 23864
mp 108 3033 23865
intro 23866
mp 23853 23860 23867
intro 23868
gen 23869
gen 23870
mp 560 23852 23871
intro 23872
+ 5 317
= 23874 127
spec 22799 317 3033
* 5 428
+ 17 23877
= 23878 1
spec 15200 317 15201
subst 23879 318 127 23314 23880
mp 23875 23876 23881
intro 23882
mp 22801 3033 23883
intro 23884
gen 23885
mp 321 23309 23886
intro 23887
dne 23888
intro 23889
gen 23890
gen 23891
gen 23892
gen 23893
mp 557 23873 23894
intro 23895
s 15638
* 23897 1
* 2205 17
s 23899
= 23898 23900
imp 23901 89
all 23902
imp 23903 89
imp 1452 23904
all 23905
imp 23906 89
all 23907
imp 204 368
imp 229 23909
all 23910
* 6 512
s 23912
* 23913 1
* 20842 17
s 23915
= 23914 23916
imp 23917 89
all 23918
imp 23919 89
imp 423 23920
all 23921
imp 23922 89
all 23923
imp 23924 89
imp 23911 23925
imp 359 23926
spec 442 17 3033
spec 23927 5 23928
mp 493 23929 3033
mp 500 23930 3033
+ 2210 112
= 5 23932
imp 23933 89
all 23934
imp 23935 89
imp 23936 89
imp 23184 23937
imp 23938 89
imp 699 22341
imp 683 23940
all 23941
all 23942
imp 23943 89
imp 23939 23944
imp 23945 89
imp 23946 89
all 23947
imp 23948 89
s 23311
* 427 364
+ 23951 17
* 23950 23952
+ 364 23953
= 23954 462
imp 23955 89
all 23956
imp 23957 89
imp 23958 89
imp 460 23959
imp 23960 89
* 22676 112
s 23962
* 22675 519
+ 23964 127
* 23963 23965
+ 519 23966
= 23967 521
imp 23968 89
all 23969
imp 23970 89
imp 23971 89
imp 518 23972
imp 23973 89
imp 528 23974
imp 511 23975
all 23976
all 23977
imp 23978 89
imp 23961 23979
imp 23980 89
s 308
* 302 127
+ 23983 5
* 23982 23984
+ 127 23985
spec 23947 23986 3033
= 25 427
imp 23988 89
all 23989
imp 23990 89
imp 121 21060
spec 175 5 3033
spec 23992 302 23993
= 128 427
imp 23995 89
all 23996
imp 23997 89
imp 2886 121
imp 2379 23999
= 128 17
imp 24001 89
all 24002
imp 24003 89
imp 108 635
imp 24004 24005
all 24006
spec 125 5 3033
spec 24007 112 24008
spec 24000 302 24009
mp 2151 24010 3033
= 13770 427
imp 24012 89
all 24013
imp 24014 89
= 128 3172
imp 24016 89
all 24017
imp 24018 89
= 2882 8356
imp 24020 89
all 24021
imp 24022 89
= 13702 5
imp 24024 89
all 24025
imp 24026 89
imp 24027 2886
imp 24023 24028
spec 3485 13782 3486
spec 24029 302 24030
= 112 13782
imp 7196 2886
spec 110 112 3033
spec 24033 13782 24034
= 1 3172
refl 13782
law 24037
subst 24036 13782 112 13820 24038
mp 24032 24035 24039
mp 24019 24031 24040
= 13702 568
imp 24042 89
all 24043
imp 24044 89
imp 2886 24045
imp 15523 24046
= 216 563
imp 24048 89
all 24049
imp 24050 89
= 13795 1017
imp 24052 89
all 24053
imp 24054 89
imp 108 24055
imp 24051 24056
all 24057
= 13795 148
imp 24059 89
all 24060
imp 24061 89
imp 108 24062
imp 493 24063
all 24064
all 24065
spec 157 51 3033
spec 24066 168 24067
spec 24058 112 24068
spec 24047 112 24069
spec 220 17 3033
mp 15519 24070 24071
mp 14127 24072 14165
mp 24015 24041 24073
mp 23998 24011 24074
mp 23991 23994 24075
mp 460 3033 24076
* 1 23984
+ 24078 127
* 24079 303
+ 24080 5
= 23986 24081
spec 23956 24079 3033
s 470
* 24084 23952
+ 364 24085
* 1 23952
+ 24087 364
* 24088 428
+ 24089 17
= 24086 24090
s 23185
* 2204 512
+ 24093 5
* 24092 24094
+ 512 24095
* 1 24094
+ 24097 512
* 24098 2205
+ 24099 5
= 24096 24100
all 24101
s 23204
* 22675 17
+ 24104 5
* 24103 24105
+ 17 24106
* 1 24105
+ 24108 17
* 24109 22676
+ 24110 5
= 24107 24111
all 24112
all 24113
spec 455 302 3033
spec 24114 127 24115
spec 24102 5 24116
spec 24091 1 24117
mp 24082 24083 24118
intro 24119
mp 23958 24077 24120
intro 24121
mp 23961 3033 24122
= 23251 23966
imp 24124 89
all 24125
imp 24126 89
* 21392 1
= 24128 5
imp 24129 89
all 24130
imp 24131 89
= 10373 21429
imp 24133 89
all 24134
imp 24135 89
imp 24136 89
imp 21428 24137
imp 24138 89
imp 24132 24139
imp 21436 24140
+ 24093 112
* 23900 24142
= 169 21438
imp 24144 89
all 24145
imp 24146 89
+ 21443 17
= 801 24148
imp 24149 89
all 24150
imp 24151 89
imp 24152 89
imp 24147 24153
imp 24154 89
* 21438 1
= 24156 5
imp 24157 89
all 24158
imp 24159 89
+ 801 5
= 24161 24148
imp 24162 89
all 24163
imp 24164 89
imp 24165 89
imp 24147 24166
imp 24167 89
imp 24160 24168
imp 24155 24169
all 24170
= 169 22446
imp 24172 89
all 24173
imp 24174 89
+ 22451 17
= 1674 24176
imp 24177 89
all 24178
imp 24179 89
imp 24180 89
imp 24175 24181
imp 24182 89
* 22446 1
= 24184 5
imp 24185 89
all 24186
imp 24187 89
+ 1674 5
= 24189 24176
imp 24190 89
all 24191
imp 24192 89
imp 24193 89
imp 24175 24194
imp 24195 89
imp 24188 24196
imp 24183 24197
all 24198
all 24199
= 2265 462
imp 24201 89
all 24202
imp 24203 89
imp 24204 89
imp 460 24205
imp 24206 89
+ 2265 5
= 24208 462
imp 24209 89
all 24210
imp 24211 89
imp 24212 89
imp 460 24213
imp 24214 89
imp 474 24215
imp 24207 24216
all 24217
all 24218
all 24219
spec 488 512 3033
spec 24220 364 24221
spec 24200 5 24222
spec 24171 1 24223
spec 24141 24143 24224
mp 528 24225 3033
= 23251 23963
imp 24227 89
all 24228
imp 24229 89
* 867 519
s 24231
* 24232 127
s 24233
= 24128 24234
imp 24235 89
all 24236
imp 24237 89
* 24234 5
= 24128 24239
imp 24240 89
all 24241
imp 24242 89
imp 24238 24243
= 24156 17
imp 24245 89
all 24246
imp 24247 89
= 24156 69
imp 24249 89
all 24250
imp 24251 89
imp 24248 24252
all 24253
spec 249 23897 3033
spec 24254 23900 24255
spec 24244 24142 24256
* 6 519
s 24258
* 24259 1
= 24260 24234
imp 24261 89
all 24262
imp 24263 89
imp 2869 24264
spec 24265 5 3033
mp 511 24266 3033
mp 24230 24257 24267
mp 24127 24226 24268
intro 24269
intro 24270
gen 24271
gen 24272
mp 23978 24123 24273
intro 24274
mp 23981 23987 24275
intro 24276
mp 23949 3033 24277
intro 24278
gen 24279
mp 23908 23931 24280
intro 24281
dne 24282
intro 24283
intro 24284
intro 24285
gen 24286
gen 24287
gen 24288
gen 24289
mp 552 23896 24290
intro 24291
mp 460 3033 3033
intro 24293
intro 24294
mp 468 3033 24295
intro 24296
dne 24297
mp 460 3033 24298
mp 466 3033 3033
intro 24300
intro 24301
mp 468 3033 24302
intro 24303
dne 24304
= 17260 23932
imp 24306 89
all 24307
imp 24308 89
= 23185 17
imp 24310 89
all 24311
+ 519 112
+ 22681 127
= 24313 24314
imp 24315 89
all 24316
imp 24317 89
* 8 2205
+ 24319 112
= 17260 24320
spec 24316 8 3033
* 18 22676
+ 24323 127
= 15165 24324
* 5 2205
+ 24326 112
= 1 519
refl 512
law 24329
subst 24328 512 24327 3033 24330
* 17 22676
+ 24332 127
+ 24333 1
= 24334 24324
* 22676 5
= 1 24336
refl 23185
law 24338
subst 24337 23185 17 3033 24339
subst 1555 17 23185 24340 5394
+ 24333 24336
= 24342 1
* 1 16477
* 5 16477
+ 738 112
+ 24345 24346
+ 5 24347
+ 8383 24348
+ 24344 24349
+ 1 24350
= 1 24324
= 24324 1
+ 24345 738
+ 5 24354
+ 8383 24355
+ 24344 24356
+ 1 24357
+ 24358 112
* 5 16484
* 17 16484
+ 24361 12697
+ 17 24362
+ 923 24363
+ 24360 24364
+ 5 24365
+ 24366 127
= 24367 1
+ 24357 112
+ 1 24369
+ 24365 127
+ 5 24371
= 24372 8
= 24371 1
+ 24356 112
+ 24344 24375
+ 24364 127
+ 24360 24377
+ 24360 1
= 24378 24379
= 24377 1
+ 24355 112
+ 8383 24382
+ 24363 127
+ 923 24384
= 24385 14331
= 24384 1
+ 24354 112
+ 5 24388
+ 24362 127
+ 17 24390
= 24391 25
+ 24362 1
+ 24361 12698
= 24393 24394
* 112 16600
+ 24396 5
+ 24397 1
+ 24396 8
= 24398 24399
all 24400
spec 23 24345 3033
spec 24401 738 24402
spec 24395 112 24403
refl 24389
law 24405
subst 24392 24388 24347 24404 24406
+ 24363 1
+ 17 24393
= 24408 24409
+ 112 8
= 159 24411
all 24412
spec 23 5 3033
spec 24413 24354 24414
spec 24410 112 24415
subst 24387 24389 24348 24407 24416
refl 24383
law 24418
subst 24386 24382 24348 24417 24419
+ 24364 1
+ 923 24408
= 24421 24422
spec 16217 24355 16218
spec 24423 112 24424
subst 24381 24383 24349 24420 24425
refl 24376
law 24427
subst 24380 24375 24349 24426 24428
+ 24365 1
+ 24360 24421
= 24430 24431
* 17 16600
+ 24433 5
+ 24434 1
+ 24433 8
= 24435 24436
all 24437
spec 23 24344 3033
spec 24438 24356 24439
spec 24432 112 24440
subst 24374 24376 24350 24429 24441
refl 24370
law 24443
subst 24373 24369 24350 24442 24444
+ 24366 1
+ 5 24430
= 24446 24447
spec 23 1 3033
spec 22 24357 24449
spec 24448 112 24450
subst 24368 24370 24351 24445 24451
= 24324 15679
= 24323 1
+ 16477 364
+ 51 24455
* 13 24456
+ 5 17
+ 16484 512
+ 51 24459
* 24458 24460
= 24461 1
+ 24344 8383
+ 1 24463
+ 24464 24355
+ 24360 923
+ 5 24466
+ 24467 24363
= 24468 1
+ 24463 24355
+ 1 24470
+ 24466 24363
+ 5 24472
= 24473 8
+ 24466 1
+ 24360 14331
= 24475 24476
spec 24438 8383 24439
spec 24477 24355 24478
refl 24471
law 24480
subst 24474 24470 24357 24479 24481
+ 24467 1
+ 5 24475
= 24483 24484
spec 22 24463 24449
spec 24485 24355 24486
subst 24469 24471 24358 24482 24487
* 1 24456
* 5 24456
+ 24489 24490
* 5 24460
* 17 24460
+ 24492 24493
= 24494 1
+ 24464 24490
+ 24467 24493
= 24497 24483
= 24493 1
* 5 51
* 5 24455
+ 24500 24501
* 17 24459
+ 15169 24503
= 24504 1
+ 5 24501
+ 17 24503
= 24507 25
+ 16484 1
* 17 24509
+ 24361 70
= 24510 24511
* 112 8
+ 148 238
= 24513 24514
all 24515
spec 74 5 3033
spec 24516 16477 24517
spec 24512 364 24518
refl 24506
law 24520
subst 24508 24501 24354 24519 24521
+ 1 24503
= 24504 24523
refl 24502
law 24525
subst 24524 24500 5 19011 24526
subst 24505 24506 24355 24522 24527
* 17 216
+ 15169 70
= 24529 24530
spec 24516 51 24517
spec 24531 24455 24532
subst 24499 24502 24355 24528 24533
refl 24496
law 24535
subst 24498 24490 24355 24534 24536
+ 1 24493
= 24494 24538
= 24492 1
* 1 24455
+ 52 24541
* 5 24459
+ 24500 24543
= 24544 1
+ 1 24541
+ 5 24543
= 24547 8
* 5 24509
+ 24360 59
= 24549 24550
spec 74 1 3033
spec 73 16477 24552
spec 24551 364 24553
refl 24546
law 24555
subst 24548 24541 24463 24554 24556
+ 1 24543
= 24544 24558
spec 53 1 3033
refl 24542
law 24561
subst 24559 52 1 24560 24562
subst 24545 24546 24464 24557 24563
* 5 216
+ 24500 59
= 24565 24566
spec 73 51 24552
spec 24567 24455 24568
subst 24540 24542 24464 24564 24569
refl 24491
law 24571
subst 24539 24489 24464 24570 24572
subst 24495 24496 24465 24537 24573
* 24458 1
+ 59 70
= 24575 24576
spec 79 5 12126
spec 24577 24456 24578
subst 24462 24491 24465 24574 24579
subst 24462 24465 24358 24488 24580
* 13 2205
* 24458 22676
= 24583 24575
= 22676 1
+ 24455 51
+ 24459 51
= 24587 1
+ 16477 8417
+ 16484 216
+ 51 24509
= 24590 24591
+ 16600 8
+ 16600 1
+ 5 24594
= 24593 24595
all 24596
spec 34 16477 3033
spec 24597 51 24598
spec 24592 364 24599
+ 16477 8274
+ 16484 1359
= 24602 24509
refl 24601
law 24604
subst 24603 8274 8417 11438 24605
+ 24459 1
+ 16484 2750
= 24607 24608
+ 16600 5
+ 24610 1
= 24611 24593
all 24612
spec 23 16477 3033
spec 24613 364 24614
spec 24609 51 24615
subst 24588 24601 24589 24606 24616
subst 24588 24589 24456 24600 24617
s 24455
= 1 24587
+ 24455 0
s 24621
+ 24459 0
s 24623
= 24624 193
add0 24455
law 24626
refl 24622
law 24628
subst 24625 24621 24455 24627 24629
addS 24455 0
law 24631
subst 24588 24622 24619 24630 24632
refl 24586
law 24634
subst 24620 24586 24619 24633 24635
= 22676 193
= 22675 1
* 8261 364
* 8417 512
= 24640 1
+ 364 16477
spec 11436 16477 11437
+ 8356 16477
+ 3157 16484
+ 1 16484
= 24645 24646
refl 24644
law 24648
subst 24647 8356 364 11498 24649
* 8417 1
+ 55 15300
= 24651 24652
spec 8378 127 8379
spec 24653 364 24654
subst 24641 24644 24642 24650 24655
subst 24641 24642 24455 24643 24656
= 22675 11510
refl 2204
law 24659
subst 24658 561 8261 8503 24660
subst 24638 24639 24455 24657 24661
refl 2205
law 24663
subst 24637 2204 24455 24662 24664
subst 24585 24619 24586 24636 24665
subst 24585 24586 24456 24618 24666
refl 24582
law 24668
subst 24584 2205 24456 24667 24669
= 24323 22681
spec 15200 1 15201
refl 24319
law 24673
subst 24671 8 13 24672 24674
subst 24454 24582 24457 24670 24675
subst 24454 24457 24358 24581 24676
refl 24320
law 24678
subst 24453 24319 24358 24677 24679
subst 24353 24359 24351 24452 24680
subst 24352 24320 24351 24681 24679
+ 24348 24464
+ 12697 127
+ 24361 24684
+ 17 24685
+ 24686 24467
= 24687 1
+ 8383 24347
+ 24344 24689
+ 1 24690
+ 5 24691
+ 923 24685
+ 24360 24693
+ 5 24694
+ 17 24695
= 24696 1
+ 5 24690
+ 1 24698
+ 17 24694
+ 5 24700
= 24701 8
= 24700 1
+ 5 24689
+ 24344 24704
+ 17 24693
+ 24360 24706
= 24707 24379
+ 17 14331
= 24709 16212
+ 5 113
= 24411 24711
all 24712
spec 34 5 3033
spec 24713 8383 24714
spec 24710 24347 24715
refl 24705
law 24717
subst 24708 24704 24349 24716 24718
+ 17 24379
+ 24360 25
= 24720 24721
spec 24713 24344 24714
spec 24722 24689 24723
subst 24703 24705 24350 24719 24724
refl 24699
law 24726
subst 24702 24698 24350 24725 24727
spec 24713 1 24714
spec 32 24690 24729
subst 24697 24699 24351 24728 24730
+ 24347 24464
+ 5 24732
+ 24685 24467
+ 17 24734
= 24735 25
= 24734 1
+ 8383 24346
+ 24344 24738
+ 1 24739
+ 24345 24740
+ 923 24684
+ 24360 24742
+ 5 24743
+ 24361 24744
= 24745 1
+ 24345 24739
+ 1 24747
+ 24361 24743
+ 5 24749
= 24750 8
= 24749 1
+ 24345 24738
+ 24344 24753
+ 24361 24742
+ 24360 24755
= 24756 24379
+ 24361 14331
+ 24361 1
+ 923 24759
= 24758 24760
+ 24396 1
+ 5 24762
= 24399 24763
all 24764
spec 34 24345 3033
spec 24765 8383 24766
spec 24761 24346 24767
refl 24754
law 24769
subst 24757 24753 24689 24768 24770
+ 24361 24379
+ 24360 24759
= 24772 24773
spec 24765 24344 24766
spec 24774 24738 24775
subst 24752 24754 24690 24771 24776
refl 24748
law 24778
subst 24751 24747 24690 24777 24779
+ 24361 8
+ 5 24759
= 24781 24782
spec 24765 1 24766
spec 24783 24739 24784
subst 24746 24748 24691 24780 24785
+ 24346 24464
+ 24345 24787
+ 24684 24467
+ 24361 24789
= 24790 24759
= 24789 1
+ 8383 112
+ 24344 24793
+ 1 24794
+ 738 24795
+ 923 127
+ 24360 24797
+ 5 24798
+ 12697 24799
= 24800 1
+ 738 24794
+ 1 24802
+ 12697 24798
+ 5 24804
= 24805 8
= 24804 1
+ 738 24793
+ 24344 24808
+ 12697 24797
+ 24360 24810
= 24811 24379
+ 12697 14331
+ 923 12698
= 24813 24814
+ 9658 8
+ 9658 1
+ 5 24817
= 24816 24818
all 24819
spec 34 738 3033
spec 24820 8383 24821
spec 24815 112 24822
refl 24809
law 24824
subst 24812 24808 24738 24823 24825
+ 12697 24379
+ 24360 12698
= 24827 24828
spec 24820 24344 24821
spec 24829 24793 24830
subst 24807 24809 24739 24826 24831
refl 24803
law 24833
subst 24806 24802 24739 24832 24834
+ 12697 8
+ 5 12698
= 24836 24837
spec 24820 1 24821
spec 24838 24794 24839
subst 24801 24803 24740 24835 24840
+ 112 24464
+ 738 24842
+ 127 24467
+ 12697 24844
= 24845 12698
= 24844 1
+ 112 24463
+ 1 24848
+ 127 24466
+ 5 24850
= 24851 8
= 24850 1
+ 112 8383
+ 24344 24854
+ 127 923
+ 24360 24856
= 24857 24379
spec 21831 8383 21832
refl 24855
law 24860
subst 24858 24854 24793 24859 24861
+ 127 24379
+ 24360 128
= 24863 24864
+ 364 8
+ 5 2882
= 24866 24867
all 24868
spec 34 112 3033
spec 24869 24344 24870
spec 24865 8383 24871
subst 24853 24855 24794 24862 24872
refl 24849
law 24874
subst 24852 24848 24794 24873 24875
spec 24869 1 24870
spec 19275 24463 24877
subst 24847 24849 24795 24876 24878
refl 24843
law 24880
subst 24846 24842 24795 24879 24881
+ 24684 1
+ 12697 128
= 24883 24884
+ 9658 5
+ 24886 1
= 24887 24816
all 24888
spec 23 738 3033
spec 24889 112 24890
spec 24885 24464 24891
subst 24792 24843 24796 24882 24892
subst 24792 24796 24740 24841 24893
refl 24788
law 24895
subst 24791 24787 24740 24894 24896
+ 24685 1
+ 24361 24883
= 24898 24899
spec 24401 24346 24402
spec 24900 24464 24901
subst 24737 24788 24741 24897 24902
subst 24737 24741 24691 24786 24903
refl 24733
law 24905
subst 24736 24732 24691 24904 24906
+ 24686 1
+ 17 24898
= 24908 24909
spec 24413 24347 24414
spec 24910 24464 24911
subst 24688 24733 24692 24907 24912
subst 24688 24692 24351 24731 24913
+ 24348 23185
+ 24686 24336
= 24916 24908
= 24336 1
* 24456 1
* 24460 5
= 24920 1
* 24455 1
+ 55 24922
* 24459 5
+ 719 24924
= 24925 1
+ 1 24922
+ 5 24924
= 24928 8
= 24924 1
* 16477 1
+ 24931 15300
* 16484 5
+ 24933 12055
= 24934 1
+ 24344 15300
+ 24360 12055
= 24937 24379
refl 24936
law 24939
subst 24938 15300 8383 16249 24940
= 24934 16375
= 24933 1
* 127 8383
* 364 923
= 24945 1
* 12102 364
* 738 1
* 5 15300
= 24948 24949
spec 85 127 19190
spec 24950 364 24951
* 12101 364
* 9039 512
= 24954 11510
spec 16581 1 16582
refl 24953
law 24957
subst 24955 12101 12102 24956 24958
= 1 24954
spec 16645 1 16646
spec 19201 364 24961
subst 24960 24953 24944 24962 24958
subst 24946 24953 24947 24959 24963
subst 24946 24947 24344 24952 24964
* 127 15300
* 364 12055
= 24967 15300
refl 24966
law 24969
subst 24968 15300 8383 16249 24970
spec 16660 1 16661
subst 24943 24966 24944 24971 24972
subst 24943 24944 24344 24965 24973
refl 24932
law 24975
subst 24942 24931 24344 24974 24976
subst 24935 24936 24463 24941 24977
* 24459 1
+ 16658 16246
= 24979 24980
* 24610 1
* 16600 1
+ 24983 59
= 24982 24984
all 24985
spec 80 16477 3033
spec 24986 364 24987
spec 24981 1 24988
subst 24930 24932 24463 24978 24989
refl 24927
law 24991
subst 24929 24922 24463 24990 24992
+ 1 24924
= 24925 24994
refl 24923
law 24996
subst 24995 55 1 18298 24997
subst 24926 24927 24464 24993 24998
* 24460 1
+ 55 24979
= 25000 25001
spec 8378 24455 8379
spec 25002 1 25003
subst 24921 24923 24464 24999 25004
= 24336 64
subst 25006 2205 24456 24667 24339
subst 24918 24919 24464 25005 25007
refl 24915
law 25009
subst 24917 23185 24464 25008 25010
+ 1 24336
= 24342 25012
= 24333 1
= 24333 15679
= 24332 1
= 24332 70
refl 24326
law 25018
subst 25017 2205 24456 24667 25019
subst 25016 24490 24355 24534 25020
refl 24327
law 25022
subst 25015 24326 24355 25021 25023
subst 25014 24382 24348 24417 25024
+ 24327 23185
refl 25026
law 25027
subst 25013 24327 24348 25025 25028
subst 24343 24915 24683 25011 25029
subst 24343 24683 24351 24914 25030
subst 24343 24351 24320 24682 25031
subst 24335 23185 17 24341 25032
subst 24325 24327 512 24331 25033
mp 24321 24322 25034
intro 25035
mp 24318 3033 25036
intro 25037
gen 25038
mp 24312 3033 25039
intro 25040
dne 25041
mp 24309 3033 25042
intro 25043
gen 25044
mp 465 24305 25045
intro 25046
dne 25047
mp 479 24299 25048
intro 25049
intro 25050
intro 25051
gen 25052
gen 25053
gen 25054
gen 25055
gen 25056
mp 489 24292 25057
intro 25058
* 666 1597
+ 112 25060
= 25061 1
* 1 11946
* 1 1881
* 17 1323
* 1 25065
+ 17 1881
+ 5 25067
+ 25066 25068
+ 25064 25069
+ 25063 25070
+ 64 25071
* 5 1597
+ 25073 112
* 25074 561
+ 25075 17
= 1 25076
= 25076 1
+ 25066 25067
+ 25064 25079
+ 25063 25080
+ 64 25081
+ 25082 5
* 5 1980
* 5 12145
* 112 9179
* 5 25086
+ 112 12145
+ 25087 25088
+ 25085 25089
+ 25084 25090
+ 12160 25091
+ 25092 17
= 25093 1
+ 25081 5
+ 64 25095
+ 25091 17
+ 12160 25097
= 25098 15060
= 25097 1
+ 25080 5
+ 25063 25101
+ 25090 17
+ 25084 25103
+ 25084 1
= 25104 25105
= 25103 1
+ 25079 5
+ 25064 25108
+ 25089 17
+ 25085 25110
+ 25085 1
= 25111 25112
= 25110 1
+ 25067 5
+ 25066 25115
+ 25088 17
+ 25087 25117
+ 25087 1
= 25118 25119
= 25117 1
+ 5 1881
+ 17 25122
+ 112 25
+ 17 113
= 25124 25125
spec 19276 5 19277
spec 25126 1881 25127
+ 1881 5
+ 17 25129
+ 12145 17
+ 112 25131
= 25132 113
+ 12145 1
+ 1 12145
= 25134 25135
spec 15 1881 3033
spec 25136 5 25137
refl 25130
law 25139
subst 25133 25129 25122 25138 25140
+ 25088 1
+ 112 25134
= 25142 25143
spec 19291 1881 19292
spec 25144 5 25145
subst 25121 25130 25123 25141 25146
subst 25121 25123 25068 25128 25147
refl 25116
law 25149
subst 25120 25115 25068 25148 25150
+ 25089 1
+ 25087 25142
= 25152 25153
* 127 3781
* 17 25155
+ 25156 5
+ 25157 1
+ 25156 8
= 25158 25159
all 25160
spec 23 25066 3033
spec 25161 25067 25162
spec 25154 5 25163
subst 25114 25116 25069 25151 25164
refl 25109
law 25166
subst 25113 25108 25069 25165 25167
+ 25090 1
+ 25085 25152
= 25169 25170
+ 16489 1
+ 16478 8
= 25172 25173
all 25174
spec 23 25064 3033
spec 25175 25079 25176
spec 25171 5 25177
subst 25107 25109 25070 25168 25178
refl 25102
law 25180
subst 25106 25101 25070 25179 25181
+ 25091 1
+ 25084 25169
= 25183 25184
* 17 875
+ 25186 5
+ 25187 1
+ 25186 8
= 25188 25189
all 25190
spec 23 25063 3033
spec 25191 25080 25192
spec 25185 5 25193
subst 25100 25102 25071 25182 25194
refl 25096
law 25196
subst 25099 25095 25071 25195 25197
+ 25092 1
+ 12160 25183
= 25199 25200
+ 25129 1
+ 1881 8
= 25202 25203
all 25204
spec 23 64 3033
spec 25205 25081 25206
spec 25201 5 25207
subst 25094 25096 25072 25198 25208
= 25076 42
= 25075 1
+ 25064 17
+ 64 25212
* 25213 17945
+ 25085 112
+ 12160 25215
* 25216 8261
= 25217 1
+ 64 25063
+ 25219 25080
+ 12160 25084
+ 25221 1
+ 12160 25105
= 25222 25223
spec 25205 25063 25206
spec 25224 25080 25225
* 64 17945
* 25212 17945
+ 25227 25228
* 12160 8261
* 25215 8261
+ 25230 25231
= 25232 1
+ 25219 25228
+ 25221 25231
= 25235 25222
= 25231 1
+ 25064 25066
+ 25238 25067
+ 25085 25087
+ 25240 1
+ 25085 25119
= 25241 25242
spec 25175 25066 25176
spec 25243 25067 25244
* 25064 17945
* 17 17945
+ 25246 25247
* 25085 8261
* 112 8261
+ 25249 25250
= 25251 1
+ 25238 25247
+ 25240 25250
= 25254 25241
= 25250 1
+ 15169 1881
+ 15171 12145
= 25258 25135
refl 25257
law 25260
subst 25259 15169 17 15180 25261
spec 15187 112 15193
subst 25256 25257 25067 25262 25263
refl 25253
law 25265
subst 25255 25247 25067 25264 25266
+ 1 25250
= 25251 25268
= 25249 1
* 25064 51
* 25064 112
+ 25271 25272
* 25085 51
* 25085 127
+ 25274 25275
= 25276 1
+ 25064 25272
+ 25085 25275
= 25279 25112
= 25275 1
* 1881 112
* 1 25282
* 12145 127
* 5 25284
= 25285 59
spec 12198 112 12199
refl 25283
law 25288
subst 25286 25282 25065 25287 25289
* 25085 1
* 5 12196
= 25291 25292
spec 85 1881 19190
spec 25293 112 25294
subst 25281 25283 25066 25290 25295
refl 25278
law 25297
subst 25280 25272 25066 25296 25298
+ 1 25275
= 25276 25300
spec 53 25064 3033
refl 25273
law 25303
subst 25301 25271 25064 25302 25304
subst 25277 25278 25238 25299 25305
* 25085 216
+ 25274 25291
= 25307 25308
* 16478 8
* 16478 5
* 16478 1
+ 25311 25312
= 25310 25313
all 25314
spec 74 25064 3033
spec 25315 51 25316
spec 25309 112 25317
subst 25270 25273 25238 25306 25318
refl 25248
law 25320
subst 25269 25246 25238 25319 25321
subst 25252 25253 25239 25267 25322
* 25215 1
+ 25291 238
= 25324 25325
* 16489 1
+ 25312 59
= 25327 25328
all 25329
spec 80 25064 3033
spec 25330 17 25331
spec 25326 17945 25332
subst 25237 25248 25239 25323 25333
subst 25237 25239 25080 25245 25334
refl 25234
law 25336
subst 25236 25228 25080 25335 25337
+ 1 25231
= 25232 25339
= 25230 1
* 64 51
* 64 112
+ 25342 25343
* 12160 51
* 12160 127
+ 25345 25346
= 25347 1
+ 64 25343
+ 12160 25346
= 25350 15060
* 12160 1
* 5 70
= 25352 25353
spec 85 5 19190
spec 25354 112 25355
refl 25349
law 25357
subst 25351 25343 25063 25356 25358
+ 1 25346
= 25347 25360
spec 53 64 3033
refl 25344
law 25363
subst 25361 25342 64 25362 25364
subst 25348 25349 25219 25359 25365
* 12160 216
+ 25345 25352
= 25367 25368
* 1881 8
+ 12154 12162
= 25370 25371
all 25372
spec 74 64 3033
spec 25373 51 25374
spec 25369 112 25375
subst 25341 25344 25219 25366 25376
refl 25229
law 25378
subst 25340 25227 25219 25377 25379
subst 25233 25234 25220 25338 25380
* 25216 1
+ 25352 25324
= 25382 25383
* 25129 1
+ 12162 59
= 25385 25386
all 25387
spec 80 64 3033
spec 25388 25212 25389
spec 25384 17945 25390
subst 25218 25229 25220 25381 25391
subst 25218 25220 25082 25226 25392
* 25213 283
* 25216 561
= 25395 25382
refl 25394
law 25397
subst 25396 283 17945 21846 25398
* 1 561
= 25075 25400
= 25074 1
+ 64 25064
+ 25403 17
+ 12160 25085
+ 25405 1
+ 12160 25112
= 25406 25407
spec 25205 25064 25206
spec 25408 17 25409
= 25074 15165
= 25073 1
* 1 25122
* 5 25
+ 12160 59
= 25414 25415
spec 73 5 24552
spec 25416 1881 25417
= 25073 59
= 1597 1
= 1597 42
refl 445
law 25422
subst 25421 348 1881 12105 25423
subst 25420 25129 25122 25138 25424
refl 448
law 25426
subst 25419 445 25122 25425 25427
subst 25412 25413 25403 25418 25428
refl 449
law 25430
subst 25411 448 25403 25429 25431
subst 25402 25404 25213 25410 25432
refl 450
law 25434
subst 25401 449 25213 25433 25435
subst 25211 25394 25214 25399 25436
subst 25211 25214 25082 25393 25437
refl 451
law 25439
subst 25210 450 25082 25438 25440
subst 25078 25083 25072 25209 25441
subst 25077 451 25072 25442 25440
+ 25066 25122
+ 25064 25444
+ 25063 25445
+ 64 25446
+ 17 25447
+ 17 12145
+ 25087 25449
+ 25085 25450
+ 25084 25451
+ 12160 25452
+ 112 25453
= 25454 1
+ 17 25446
+ 64 25456
+ 112 25452
+ 12160 25458
= 25459 15060
= 25458 1
+ 17 25445
+ 25063 25462
+ 112 25451
+ 25084 25464
= 25465 25105
= 25464 1
+ 17 25444
+ 25064 25468
+ 112 25450
+ 25085 25470
= 25471 25112
= 25470 1
+ 25066 25123
+ 112 25449
+ 25087 25475
= 25476 25119
refl 25474
law 25478
subst 25477 25123 25068 25128 25479
+ 112 25119
+ 25087 113
= 25481 25482
spec 19276 25066 19277
spec 25483 25122 25484
subst 25473 25474 25069 25480 25485
refl 25469
law 25487
subst 25472 25468 25069 25486 25488
+ 112 25112
+ 25085 113
= 25490 25491
spec 19276 25064 19277
spec 25492 25444 25493
subst 25467 25469 25070 25489 25494
refl 25463
law 25496
subst 25466 25462 25070 25495 25497
+ 112 25105
+ 25084 113
= 25499 25500
spec 19276 25063 19277
spec 25501 25445 25502
subst 25461 25463 25071 25498 25503
refl 25457
law 25505
subst 25460 25456 25071 25504 25506
+ 112 15060
+ 12160 113
= 25508 25509
spec 19276 64 19277
spec 25510 25446 25511
subst 25455 25457 25072 25507 25512
= 25061 113
= 25060 1
+ 1 1044
+ 51 25516
* 25517 25122
+ 5 19186
+ 51 25519
* 25520 25449
= 25521 1
+ 25063 25238
+ 64 25523
+ 25122 25524
+ 25084 25240
+ 12160 25526
+ 25449 25527
= 25528 1
+ 25066 1881
+ 25064 25530
+ 25063 25531
+ 64 25532
+ 5 25533
+ 25087 12145
+ 25085 25535
+ 25084 25536
+ 12160 25537
+ 17 25538
= 25539 1
+ 5 25532
+ 64 25541
+ 17 25537
+ 12160 25543
= 25544 15060
= 25543 1
+ 5 25531
+ 25063 25547
+ 17 25536
+ 25084 25549
= 25550 25105
= 25549 1
+ 5 25530
+ 25064 25553
+ 17 25535
+ 25085 25555
= 25556 25112
+ 17 25119
+ 25087 25
= 25558 25559
spec 24713 25066 24714
spec 25560 1881 25561
refl 25554
law 25563
subst 25557 25553 25444 25562 25564
+ 17 25112
+ 25085 25
= 25566 25567
spec 24713 25064 24714
spec 25568 25530 25569
subst 25552 25554 25445 25565 25570
refl 25548
law 25572
subst 25551 25547 25445 25571 25573
+ 17 25105
+ 25084 25
= 25575 25576
spec 24713 25063 24714
spec 25577 25531 25578
subst 25546 25548 25446 25574 25579
refl 25542
law 25581
subst 25545 25541 25446 25580 25582
+ 17 15060
+ 12160 25
= 25584 25585
spec 24713 64 24714
spec 25586 25532 25587
subst 25540 25542 25447 25583 25588
+ 1881 25524
+ 5 25590
+ 12145 25527
+ 17 25592
= 25593 25
= 25592 1
+ 1881 25523
+ 64 25596
+ 12145 25526
+ 12160 25598
= 25599 15060
= 25598 1
+ 1881 25238
+ 25063 25602
+ 12145 25240
+ 25084 25604
= 25605 25105
= 25604 1
+ 1881 25066
+ 25064 25608
+ 12145 25087
+ 25085 25610
= 25611 25112
spec 25136 25066 25137
refl 25609
law 25614
subst 25612 25608 25530 25613 25615
+ 12145 25112
+ 25085 25134
= 25617 25618
+ 16477 8
+ 16477 1
+ 5 25621
= 25620 25622
all 25623
spec 34 1881 3033
spec 25624 25064 25625
spec 25619 25066 25626
subst 25607 25609 25531 25616 25627
refl 25603
law 25629
subst 25606 25602 25531 25628 25630
+ 12145 25105
+ 25084 25134
= 25632 25633
spec 25624 25063 25625
spec 25634 25238 25635
subst 25601 25603 25532 25631 25636
refl 25597
law 25638
subst 25600 25596 25532 25637 25639
+ 12145 15060
+ 12160 25134
= 25641 25642
spec 25624 64 25625
spec 25643 25523 25644
subst 25595 25597 25533 25640 25645
refl 25591
law 25647
subst 25594 25590 25533 25646 25648
+ 25449 1
+ 17 25134
= 25650 25651
spec 24413 1881 24414
spec 25652 25524 25653
subst 25529 25591 25534 25649 25654
subst 25529 25534 25447 25589 25655
* 51 25122
* 25516 25122
+ 25657 25658
* 51 25449
* 25519 25449
+ 25660 25661
= 25662 1
+ 25122 25658
+ 25449 25661
= 25665 25650
= 25661 1
+ 25063 25066
+ 25403 25668
+ 25084 25087
+ 25405 25670
= 25671 1
+ 25064 25668
+ 64 25673
+ 25085 25670
+ 12160 25675
= 25676 15060
+ 25085 25105
+ 25084 25112
= 25678 25679
+ 16478 1
+ 5 25681
= 25173 25682
all 25683
spec 34 25064 3033
spec 25684 25063 25685
spec 25680 25066 25686
refl 25674
law 25688
subst 25677 25673 25523 25687 25689
spec 25408 25668 25409
subst 25672 25674 25524 25690 25691
* 1044 25122
+ 25413 25693
* 5 25449
* 19186 25449
+ 25695 25696
= 25697 1
+ 25403 25693
+ 25405 25696
= 25700 25406
= 25696 1
* 1044 5
* 1044 1881
+ 25703 25704
* 19186 17
* 19186 12145
+ 25706 25707
= 25708 1
+ 25063 25704
+ 25084 25707
= 25711 25105
= 25707 1
* 112 1881
* 1 25714
* 127 12145
* 5 25716
= 25717 59
= 25716 1
* 348 112
* 1514 127
= 25721 12102
refl 25720
law 25723
subst 25722 348 1881 12105 25724
= 1 25721
* 1514 1
* 127 238
= 25727 25728
spec 19202 17 19203
spec 25729 112 25730
subst 25726 25720 25714 25731 25724
subst 25719 25720 25282 25725 25732
subst 25719 25282 25065 25287 25733
refl 25715
law 25735
subst 25718 25714 25065 25734 25736
spec 19189 1881 19191
subst 25713 25715 25066 25737 25738
refl 25710
law 25740
subst 25712 25704 25066 25739 25741
+ 1 25707
= 25708 25743
= 25706 1
* 1 148
* 5 146
= 25747 59
refl 25746
law 25749
subst 25748 148 11946 12136 25750
spec 19189 5 19191
subst 25745 25746 25063 25751 25752
refl 25705
law 25754
subst 25744 25703 25063 25753 25755
subst 25709 25710 25668 25742 25756
* 19186 25
+ 25706 19187
= 25758 25759
* 1744 8
* 1744 5
* 1744 1
+ 25762 25763
= 25761 25764
all 25765
spec 74 1044 3033
spec 25766 5 25767
spec 25760 1881 25768
subst 25702 25705 25668 25757 25769
refl 25699
law 25771
subst 25701 25693 25668 25770 25772
+ 1 25696
= 25697 25774
refl 25694
law 25776
subst 25775 25413 25403 25418 25777
subst 25698 25699 25669 25773 25778
* 25519 1
+ 59 19187
= 25780 25781
spec 79 1044 12126
spec 25782 25122 25783
subst 25667 25694 25669 25779 25784
subst 25667 25669 25524 25692 25785
refl 25664
law 25787
subst 25666 25658 25524 25786 25788
+ 1 25661
= 25662 25790
= 25660 1
* 51 1881
+ 719 25793
* 51 12145
+ 5415 25795
= 25796 1
+ 5 25793
+ 17 25795
= 25799 25
spec 56 1881 3033
refl 25798
law 25802
subst 25800 25793 1881 25801 25803
+ 1 25795
= 25796 25805
refl 25794
law 25807
subst 25806 719 5 21819 25808
subst 25797 25798 25122 25804 25809
* 51 25
+ 5415 55
= 25811 25812
spec 8464 5 8465
spec 25813 1881 25814
subst 25792 25794 25122 25810 25815
refl 25659
law 25817
subst 25791 25657 25122 25816 25818
subst 25663 25664 25525 25789 25819
* 25520 1
+ 55 25780
= 25821 25822
spec 8378 25516 8379
spec 25823 25122 25824
subst 25522 25659 25525 25820 25825
subst 25522 25525 25447 25656 25826
* 25517 445
* 25520 1597
= 25829 25821
refl 25828
law 25831
subst 25830 445 25122 25425 25832
* 1 1597
= 25060 25834
= 666 1
+ 25516 51
+ 25519 51
= 25838 1
+ 51 1044
+ 1 25840
+ 5 216
= 25842 8304
spec 34 1 3033
spec 33 51 25844
spec 25843 1044 25845
+ 1044 51
+ 1 25847
+ 19186 51
+ 5 25849
= 25850 8
+ 19186 1
+ 1 19186
= 25852 25853
spec 15 1044 3033
spec 25854 51 25855
refl 25848
law 25857
subst 25851 25847 25840 25856 25858
+ 25519 1
+ 5 25852
= 25860 25861
spec 22 1044 24449
spec 25862 51 25863
subst 25839 25848 25841 25859 25864
subst 25839 25841 25517 25846 25865
s 25516
= 1 25838
+ 25516 0
s 25869
+ 25519 0
s 25871
= 25872 193
add0 25516
law 25874
refl 25870
law 25876
subst 25873 25869 25516 25875 25877
addS 25516 0
law 25879
subst 25839 25870 25867 25878 25880
refl 25837
law 25882
subst 25868 25837 25867 25881 25883
= 666 193
= 568 1
* 17945 1
* 8261 5
= 25888 1
+ 55 238
+ 719 1602
= 25891 1
+ 1 238
+ 5 1602
= 25894 8
refl 25893
law 25896
subst 25895 238 1044 19194 25897
+ 1 1602
= 25891 25899
refl 25890
law 25901
subst 25900 55 1 18298 25902
subst 25892 25893 25516 25898 25903
spec 21826 1 21827
subst 25889 25890 25516 25904 25905
= 568 64
refl 288
law 25908
subst 25907 283 17945 21846 25909
subst 25886 25887 25516 25906 25910
refl 444
law 25912
subst 25885 288 25516 25911 25913
subst 25836 25867 25837 25884 25914
subst 25836 25837 25517 25866 25915
refl 446
law 25917
subst 25835 444 25517 25916 25918
subst 25515 25828 25518 25833 25919
subst 25515 25518 25447 25827 25920
refl 447
law 25922
subst 25514 446 25447 25921 25923
subst 25062 25448 25072 25513 25924
subst 25062 25072 451 25443 25925
gen 25926
gen 25927
gen 25928
gen 25929
mp 456 25059 25930
intro 25931
imp 423 23904
all 25933
imp 25934 89
all 25935
imp 25936 89
imp 204 25937
all 25938
spec 25938 1 3033
mp 92 25940 9066
intro 25941
imp 287 23904
all 25943
imp 25944 89
all 25945
imp 25946 89
imp 379 25947
imp 25938 25948
all 25949
= 7 0
imp 25951 89
all 25952
imp 25953 89
imp 25954 434
all 25955
imp 25956 89
all 25957
imp 25958 89
imp 97 25959
ind 25938
s 15573
* 25962 1
* 303 0
s 25964
= 25963 25965
imp 25966 89
all 25967
imp 25968 89
imp 25954 25969
all 25970
spec 25957 0 3033
spec 181 1 3033
imp 97 186
imp 737 25974
imp 108 4643
imp 2723 25976
all 25977
spec 125 193 3033
spec 25978 0 25979
spec 25975 1 25980
mp 25954 25981 3033
mp 97 25982 12496
mp 180 25973 25983
intro 25984
dne 25985
intro 25986
gen 25987
mp 25971 25972 25988
intro 25989
intro 25990
mp 25960 25961 25991
spec 23144 5 23145
mp 102 25993 23147
mp 379 25994 3033
mp 204 3033 25995
* 22676 17
s 25997
= 23914 25998
imp 25999 89
all 26000
imp 26001 89
imp 15894 26002
all 26003
imp 26004 89
all 26005
imp 26006 89
* 384 5
= 26008 24092
imp 26009 89
all 26010
imp 26011 89
imp 26012 89
all 26013
* 514 5
= 26015 24103
imp 26016 89
all 26017
imp 26018 89
imp 26019 89
all 26020
imp 26021 89
imp 1452 26022
imp 14127 26023
imp 22674 26024
imp 1227 26025
imp 15563 22720
imp 229 26027
all 26028
* 685 5
s 24128
= 26030 26031
imp 26032 89
all 26033
imp 26034 89
imp 26035 89
all 26036
imp 26037 89
imp 379 26038
imp 22801 26039
imp 26029 26040
imp 2733 26041
all 26042
= 59 690
imp 26044 89
all 26045
imp 26046 89
imp 363 26047
imp 229 26048
all 26049
* 796 5
* 21512 1
s 26052
= 26051 26053
imp 26054 89
all 26055
imp 26056 89
imp 26057 89
all 26058
imp 26059 89
imp 379 26060
imp 375 26061
imp 26050 26062
imp 2593 26063
all 26064
all 26065
spec 400 112 3033
spec 26066 17 26067
spec 26043 17 26068
spec 26026 5 26069
mp 359 26070 3033
mp 371 26071 3033
mp 12039 26072 12070
mp 818 26073 3033
* 24232 17
s 26075
= 24260 26076
imp 26077 89
all 26078
imp 26079 89
imp 15909 26080
all 26081
imp 26082 89
all 26083
imp 26084 89
= 7 867
imp 26086 89
all 26087
imp 26088 89
* 22921 1
* 2276 17
s 26091
= 26090 26092
imp 26093 89
all 26094
imp 26095 89
imp 26089 26096
all 26097
imp 26098 89
all 26099
imp 26100 89
* 127 26076
+ 26102 17
* 24232 26103
s 26104
= 24260 26105
imp 26106 89
all 26107
imp 26108 89
imp 15909 26109
all 26110
* 17 24092
+ 26112 1
spec 26099 26113 3033
* 796 1
= 26115 5
imp 26116 89
all 26117
imp 26118 89
s 24336
* 23963 26120
* 112 26120
+ 26122 5
* 22676 26123
s 26124
= 1 26105
* 24232 1
s 26127
* 127 26128
+ 26129 1
* 24232 26130
s 26131
* 24234 26128
= 26132 26133
* 2276 1
s 26135
* 5 26136
+ 26137 1
* 2276 26138
s 26139
* 2276 5
s 26141
* 26142 26136
= 26140 26143
all 26144
spec 411 22676 3033
spec 26145 112 26146
spec 26134 5 26147
refl 26125
law 26149
subst 26126 26125 26121 26148 26150
imp 3998 89
* 24234 26076
= 24260 26153
imp 26154 89
all 26155
imp 26156 89
* 2276 364
s 26158
= 26115 26159
imp 26160 89
all 26161
imp 26162 89
* 26159 5
= 26115 26164
imp 26165 89
all 26166
imp 26167 89
imp 26163 26168
= 24184 17
imp 26170 89
all 26171
imp 26172 89
= 24184 69
imp 26174 89
all 26175
imp 26176 89
imp 26173 26177
all 26178
* 193 512
s 26180
spec 249 26181 3033
spec 26179 23963 26182
spec 26169 26120 26183
= 26090 26159
imp 26185 89
all 26186
imp 26187 89
imp 2869 26188
spec 26189 1 3033
spec 209 127 23854
spec 252 1 3033
spec 251 127 26192
mp 15909 26193 3033
mp 13652 26191 26194
mp 26152 26195 3033
mp 1487 26190 26196
mp 24264 26184 26197
mp 26157 3033 26198
intro 26199
* 2276 112
s 26201
* 26159 26202
= 26090 26203
imp 26204 89
all 26205
imp 26206 89
subst 12450 1 127 3033 12459
* 867 690
s 26209
* 26210 1
= 26211 5
imp 26212 89
all 26213
imp 26214 89
* 26120 23963
= 1 26153
* 24234 1
* 1 24234
= 26218 26219
spec 66 23963 3033
spec 26220 26120 26221
refl 26121
law 26223
subst 26217 26121 26216 26222 26224
* 21482 1
= 26226 26076
imp 26227 89
all 26228
imp 26229 89
= 26211 26202
imp 26231 89
all 26232
imp 26233 89
* 26202 5
= 26211 26235
imp 26236 89
all 26237
imp 26238 89
imp 26234 26239
* 1761 801
s 26241
* 26242 1
= 26243 17
imp 26244 89
all 26245
imp 26246 89
= 26243 69
imp 26248 89
all 26249
imp 26250 89
imp 26247 26251
all 26252
spec 249 21453 3033
spec 26253 26120 26254
spec 26240 23963 26255
* 21453 17
= 26257 26120
spec 26228 17 3033
mp 26258 26259 3033
intro 26260
mp 26230 26256 26261
subst 26215 26216 26121 26225 26262
subst 26207 127 1 26208 26263
mp 26157 3033 26264
intro 26265
mp 26152 26200 26266
intro 26267
dne 26268
subst 26119 26121 26125 26151 26269
intro 26270
gen 26271
mp 26111 26114 26272
intro 26273
mp 26101 3033 26274
intro 26275
gen 26276
mp 26011 3033 26277
intro 26278
dne 26279
mp 26085 3033 26280
intro 26281
gen 26282
mp 26014 26074 26283
intro 26284
dne 26285
mp 26007 3033 26286
intro 26287
gen 26288
mp 25936 25996 26289
intro 26290
dne 26291
intro 26292
intro 26293
gen 26294
mp 25950 25992 26295
mp 25939 25942 26296
intro 26297
intro 26298
gen 26299
gen 26300
mp 443 25932 26301
intro 26302
* 17 2714
+ 26304 5
* 112 26305
s 26306
= 26307 1
* 5 2348
* 1 26309
+ 11953 12160
+ 26310 26311
+ 51 26312
* 12053 2714
= 1 26314
= 26314 1
+ 51 12160
+ 51 11953
* 26317 26318
+ 51 1881
* 26320 21669
= 26321 1
+ 26310 12160
+ 26318 26323
* 5 25065
+ 26325 1881
+ 21669 26326
= 26327 1
+ 11953 26323
+ 51 26329
+ 11946 26326
+ 51 26331
= 26332 216
+ 26325 1
+ 11946 26334
+ 26325 12095
= 26335 26336
+ 1980 8
+ 5 1981
= 26338 26339
all 26340
spec 34 11953 3033
spec 26341 26310 26342
spec 26337 12160 26343
refl 26330
law 26345
subst 26333 26329 26312 26344 26346
+ 21669 1
+ 51 12095
= 26348 26349
spec 8306 11953 8307
spec 26350 26323 26351
subst 26328 26330 26313 26347 26352
* 51 26318
* 12160 26318
+ 26354 26355
* 51 21669
* 1881 21669
+ 26357 26358
= 26359 1
+ 26318 26355
+ 21669 26358
= 26362 26348
= 26358 1
+ 12160 26310
spec 15062 26310 15063
* 12160 11953
+ 25345 26367
* 1881 51
* 1881 11946
+ 26369 26370
= 26371 1
+ 12160 26367
+ 1881 26370
= 26374 1882
= 26370 1
* 1 2348
* 5 26377
* 5 1323
* 17 26379
= 26380 1
* 64 2348
spec 25354 2348 25355
* 59 2348
* 69 1323
* 1 1323
= 26385 26386
= 70 11953
spec 66 5 3033
spec 26388 1 26389
refl 26384
law 26391
subst 26387 59 64 26390 26392
= 1 26385
spec 12115 1 12116
spec 84 2348 26395
subst 26394 26384 26378 26396 26392
subst 26381 26384 26382 26393 26397
subst 26381 26382 26310 26383 26398
* 17 11953
* 5 26400
* 112 11946
* 17 26402
= 26403 70
= 26402 1
* 11953 17
* 11946 1
* 5 238
= 26407 26408
spec 85 17 19190
spec 26409 17 26410
* 70 17
* 148 112
= 26413 1044
spec 12170 1 12171
refl 26412
law 26416
subst 26414 70 11953 26415 26417
= 1 26413
spec 12183 1 12184
spec 12114 17 26420
subst 26419 26412 26400 26421 26417
subst 26405 26412 26406 26418 26422
subst 26405 26406 26377 26411 26423
refl 26401
law 26425
subst 26404 26400 26377 26424 26426
spec 12164 11953 12165
subst 26376 26401 26378 26427 26428
subst 26376 26378 26310 26399 26429
refl 26373
law 26431
subst 26375 26367 26310 26430 26432
+ 1 26370
= 26371 26434
spec 53 12160 3033
refl 26368
law 26437
subst 26435 25345 12160 26436 26438
subst 26372 26373 26365 26433 26439
* 1881 216
+ 26369 12162
= 26441 26442
* 12145 8
* 12145 5
+ 26445 12196
= 26444 26446
all 26447
spec 74 12160 3033
spec 26448 51 26449
spec 26443 11953 26450
subst 26364 26368 26365 26440 26451
subst 26364 26365 26323 26366 26452
refl 26361
law 26454
subst 26363 26355 26323 26453 26455
+ 1 26358
= 26359 26457
= 26357 1
* 51 11953
+ 5400 26460
* 51 11946
+ 5400 26462
= 26463 1
+ 51 26460
+ 51 26462
= 26466 216
spec 56 11953 3033
refl 26465
law 26469
subst 26467 26460 11953 26468 26470
+ 1 26462
= 26463 26472
refl 26461
law 26474
subst 26473 5400 51 5401 26475
subst 26464 26465 26318 26471 26476
spec 8460 11953 8466
subst 26459 26461 26318 26477 26478
refl 26356
law 26480
subst 26458 26354 26318 26479 26481
subst 26360 26361 26324 26456 26482
* 26320 1
+ 55 12162
= 26484 26485
spec 8378 12160 8379
spec 26486 26318 26487
subst 26322 26356 26324 26483 26488
subst 26322 26324 26313 26353 26489
* 26317 402
* 26320 2714
= 26492 26484
= 2714 1
+ 11953 51
= 12095 12086
spec 15 11953 3033
spec 26496 51 26497
s 11953
= 1 21672
= 21672 1
+ 11953 0
s 26502
= 21684 193
add0 11953
law 26505
refl 26503
law 26507
subst 26504 26502 11953 26506 26508
addS 11953 0
law 26510
subst 26501 26503 26499 26509 26511
refl 26495
law 26513
subst 26500 26495 26499 26512 26514
= 2714 193
refl 402
law 26517
subst 26516 70 11953 26415 26518
subst 26494 26499 26495 26515 26519
subst 26494 26495 26318 26498 26520
refl 26491
law 26522
subst 26493 402 26318 26521 26523
* 1 2714
= 26314 26525
= 12053 1
+ 12160 51
spec 15062 51 15063
s 12160
+ 1881 51
= 1 26531
= 26531 1
+ 12160 0
s 26534
+ 1881 0
s 26536
= 26537 193
add0 12160
law 26539
refl 26535
law 26541
subst 26538 26534 12160 26540 26542
addS 12160 0
law 26544
subst 26533 26535 26530 26543 26545
refl 26528
law 26547
subst 26532 26528 26530 26546 26548
= 12053 193
refl 407
law 26551
subst 26550 69 12160 12172 26552
subst 26527 26530 26528 26549 26553
subst 26527 26528 26317 26529 26554
refl 408
law 26556
subst 26526 407 26317 26555 26557
subst 26316 26491 26319 26524 26558
subst 26316 26319 26313 26490 26559
subst 26315 408 26313 26560 26557
+ 26312 51
+ 11946 1881
+ 26325 26563
+ 26564 51
= 26565 1
+ 51 26311
+ 26310 26567
+ 26325 216
+ 51 26334
= 26569 26570
* 17 25086
+ 26572 8
+ 26572 1
+ 5 26574
= 26573 26575
all 26576
spec 34 26310 3033
spec 26577 51 26578
spec 26571 26311 26579
+ 26311 51
+ 26310 26581
+ 26563 51
+ 26325 26583
= 26584 26334
= 26583 1
+ 11953 26317
+ 11946 216
= 26588 26349
spec 26341 51 26342
spec 26589 12160 26590
+ 11953 26528
+ 11946 26531
= 26593 12095
refl 26592
law 26595
subst 26594 26528 26317 26529 26596
+ 26563 1
+ 11946 1882
= 26598 26599
+ 1980 5
+ 26601 1
= 26602 26338
all 26603
spec 23 11953 3033
spec 26604 12160 26605
spec 26600 51 26606
subst 26586 26592 26587 26597 26607
subst 26586 26587 26567 26591 26608
refl 26582
law 26610
subst 26585 26581 26567 26609 26611
+ 26564 1
+ 26325 26598
= 26613 26614
+ 26572 5
+ 26616 1
= 26617 26573
all 26618
spec 23 26310 3033
spec 26619 26311 26620
spec 26615 51 26621
subst 26566 26582 26568 26612 26622
subst 26566 26568 26313 26580 26623
s 26312
= 1 26565
+ 26312 0
s 26627
+ 26564 0
s 26629
= 26630 193
add0 26312
law 26632
refl 26628
law 26634
subst 26631 26627 26312 26633 26635
addS 26312 0
law 26637
subst 26566 26628 26625 26636 26638
refl 26562
law 26640
subst 26626 26562 26625 26639 26641
= 26307 193
= 26306 1
* 1 12160
+ 26645 5
+ 1 26646
* 17 26647
+ 12082 17
+ 5 26649
* 112 26650
= 26651 1
* 17 26646
+ 70 26653
* 112 26649
+ 148 26655
= 26656 1
+ 11953 26653
+ 11946 26655
= 26659 12095
= 26655 1
* 17 26645
+ 26662 69
* 112 12082
+ 26664 348
= 26665 1
+ 26310 69
+ 26325 348
= 26668 26334
refl 26667
law 26670
subst 26669 69 12160 12172 26671
= 26665 15178
= 26664 1
* 17 12160
* 1 26675
* 5 25714
= 26677 59
= 25714 1
* 12160 17
spec 12164 17 12165
* 69 17
= 25720 1044
refl 26682
law 26684
subst 26683 69 12160 12172 26685
= 1 25720
spec 12179 17 12185
subst 26687 26682 26675 26688 26685
subst 26679 26682 26680 26686 26689
subst 26679 26680 26309 26681 26690
refl 26676
law 26692
subst 26678 26675 26309 26691 26693
* 11953 12160
spec 26409 12160 26410
* 70 12160
* 148 1881
= 26698 25064
refl 26697
law 26700
subst 26699 70 11953 26415 26701
= 1 26698
spec 12114 12160 26420
subst 26703 26697 26662 26704 26701
subst 26674 26697 26695 26702 26705
subst 26674 26695 26676 26696 26706
subst 26674 26676 26310 26694 26707
refl 26663
law 26709
subst 26673 26662 26310 26708 26710
subst 26666 26667 26323 26672 26711
+ 12082 1
* 112 26713
+ 26664 238
= 26714 26715
spec 15191 26645 15192
spec 26716 5 26717
subst 26661 26663 26323 26712 26718
refl 26658
law 26720
subst 26660 26653 26323 26719 26721
+ 1 26655
= 26656 26723
refl 26654
law 26725
subst 26724 70 11953 26415 26726
subst 26657 26658 26329 26722 26727
spec 15191 1 15192
spec 24515 26646 26729
subst 26652 26654 26329 26728 26730
subst 26652 26329 26312 26344 26731
= 26306 238
= 26305 1
+ 26646 1
+ 26649 5
= 26736 1
+ 26645 13
+ 12082 8
+ 5 26713
= 26739 26740
+ 12146 8
+ 5 12147
= 26742 26743
all 26744
spec 34 26645 3033
spec 26745 1 26746
spec 26741 5 26747
+ 26645 8
+ 12082 18
= 26750 26713
refl 26749
law 26752
subst 26751 8 13 24672 26753
+ 26649 1
+ 12082 25
= 26755 26756
+ 12146 5
+ 26758 1
= 26759 26742
all 26760
spec 23 26645 3033
spec 26761 5 26762
spec 26757 1 26763
subst 26737 26749 26738 26754 26764
subst 26737 26738 26647 26748 26765
= 26305 13
= 26304 1
* 5 26318
* 17 21669
= 26770 1
+ 5 26645
spec 15200 26645 15201
* 5 11953
+ 24500 26774
+ 15169 12157
= 26776 1
+ 5 26774
+ 17 12157
= 26779 25
= 12157 1
* 64 17
spec 25354 17 25355
* 59 17
= 12167 1044
refl 26784
law 26786
subst 26785 59 64 26390 26787
= 1 12167
spec 84 17 26395
subst 26789 26784 26774 26790 26787
subst 26781 26784 26782 26788 26791
subst 26781 26782 26645 26783 26792
refl 26778
law 26794
subst 26780 26774 26645 26793 26795
+ 1 12157
= 26776 26797
refl 26775
law 26799
subst 26798 24500 5 19011 26800
subst 26777 26778 26772 26796 26801
spec 24531 11953 24532
subst 26771 26775 26772 26802 26803
subst 26771 26772 26646 26773 26804
= 26304 70
refl 403
law 26807
subst 26806 402 26318 26521 26808
subst 26768 26769 26646 26805 26809
refl 404
law 26811
subst 26767 403 26646 26810 26812
subst 26734 26735 26647 26766 26813
refl 405
law 26815
subst 26733 404 26647 26814 26816
subst 26644 26648 26312 26732 26817
refl 406
law 26819
subst 26643 405 26312 26818 26820
subst 26308 26625 26562 26642 26821
subst 26308 26562 26313 26624 26822
subst 26308 26313 408 26561 26823
gen 26824
gen 26825
gen 26826
mp 412 26303 26827
intro 26828
* 20842 5
* 21453 1
s 26831
= 26830 26832
imp 26833 89
all 26834
imp 26835 89
imp 26836 89
all 26837
imp 26838 89
= 58 364
imp 26840 89
all 26841
spec 22673 193 3033
spec 220 1 3033
mp 220 26843 26844
imp 635 186
imp 15126 26846
spec 25978 17 25979
spec 26847 112 26848
+ 193 5
= 26850 17
spec 421 5 3033
+ 6 17
= 26853 1
+ 51 13
+ 168 5
= 1 26856
= 26856 1
+ 15161 5
= 26859 1
+ 51 18
= 26861 216
refl 8304
law 26863
subst 26862 8 13 24672 26864
+ 15161 1
+ 51 25
= 26866 26867
spec 8306 5 8307
spec 26868 1 26869
subst 26860 8304 26855 26865 26870
= 26856 13
refl 7
law 26873
subst 26872 6 8302 15222 26874
subst 26858 8303 26855 26871 26875
subst 26857 7 26855 26876 26874
+ 216 5
spec 8306 1 8307
spec 8305 5 26879
= 26853 42
refl 26850
law 26882
subst 26881 193 216 16415 26883
subst 26854 26878 26855 26880 26884
subst 26854 26855 7 26877 26885
subst 26854 7 17 3033 26886
mp 26851 26852 26887
intro 26888
mp 423 26849 26889
mp 9028 26890 3033
mp 1452 26845 26891
* 2190 5
s 26226
= 26893 26894
imp 26895 89
all 26896
imp 26897 89
imp 26898 89
all 26899
imp 26900 89
* 20842 1
* 20841 20841
* 20841 26903
s 26904
= 26902 26905
imp 26906 89
all 26907
= 216 20841
imp 26909 89
all 26910
imp 26911 89
spec 346 380 3033
= 216 568
imp 26914 89
all 26915
imp 26916 89
imp 229 26917
imp 15523 26918
spec 236 168 3033
spec 26919 364 26920
mp 15519 26921 24071
mp 2733 26922 3033
mp 26912 26913 26923
* 563 690
s 26925
* 26926 5
s 26211
= 26927 26928
imp 26929 89
all 26930
imp 26931 89
imp 26932 89
all 26933
imp 26934 89
* 561 2189
* 21603 26936
+ 26937 5
* 2190 26938
= 26939 26894
imp 26940 89
all 26941
imp 26942 89
* 283 20841
* 5639 26944
+ 26945 1
spec 26933 26946 3033
* 20842 26946
* 21453 26945
s 26949
= 26948 26950
spec 26941 26945 3033
= 26939 1
* 20842 26945
+ 26954 26902
* 2190 26937
+ 26956 26893
= 26957 1
+ 26954 26905
* 2189 2189
* 2189 26960
s 26961
+ 26956 26962
= 26963 1
* 513 26945
s 26965
+ 26954 26966
* 21391 26937
s 26968
+ 26956 26969
= 26970 1
+ 20842 513
* 26972 26945
s 26973
+ 2190 21391
* 26975 26937
s 26976
* 1 26937
s 26978
= 26977 26979
= 1 21482
= 21482 1
+ 283 168
* 26983 512
s 26984
+ 561 283
* 26986 519
s 26987
= 26988 1
+ 20841 513
s 26990
= 1 26975
+ 2190 1
+ 2189 1
s 26994
= 26993 26995
spec 11 20841 3033
spec 26996 513 26997
refl 26972
law 26999
subst 26992 26972 26991 26998 27000
= 26988 193
* 26986 1
+ 571 288
= 27003 27004
+ 563 5
* 27006 1
+ 23351 59
= 27007 27008
all 27009
spec 80 283 3033
spec 27010 168 27011
spec 27005 512 27012
refl 26985
law 27014
subst 27002 26984 26990 27013 27015
subst 26989 26991 26972 27001 27016
s 10453
= 21482 27018
+ 283 17
s 27020
= 1 26986
addS 283 17
law 27023
refl 26983
law 27025
subst 27022 26983 27021 27024 27026
= 563 193
+ 561 112
= 1 27029
refl 27020
law 27031
subst 27030 27020 127 3033 27032
refl 561
law 27034
subst 27028 127 27020 27033 27035
subst 8484 27021 26983 27027 27036
refl 21453
law 27038
subst 27019 561 26983 27037 27039
subst 26982 26985 26972 27017 27040
subst 26981 21453 26972 27041 27039
refl 26974
law 27043
subst 26980 26972 21453 27042 27044
+ 26954 26965
s 27046
+ 26956 26968
s 27048
= 27049 193
= 1 26976
* 26975 1
* 2190 1
* 21391 1
+ 27053 27054
= 27052 27055
+ 26926 5
* 27057 1
* 26926 1
+ 27059 59
= 27058 27060
all 27061
spec 80 20842 3033
spec 27062 513 27063
spec 27056 26945 27064
refl 26973
law 27066
subst 27051 26973 27046 27065 27067
refl 27047
law 27069
subst 27050 27046 26973 27068 27070
addS 26954 26965
law 27072
subst 26971 27047 26974 27071 27073
subst 26971 26974 26950 27045 27074
+ 26956 193
= 26963 27076
= 1 26968
= 26968 1
* 168 5639
* 512 26944
* 27080 27081
* 519 26936
* 1 27083
= 27084 26961
* 283 21603
= 1 27086
= 27086 1
* 283 15585
* 283 17
* 561 27090
= 27091 571
refl 27089
law 27093
subst 27092 15585 512 3033 27094
+ 12082 11946
+ 12160 27096
+ 5 27097
= 1 27091
= 27091 1
+ 5 12160
* 17945 27101
* 8261 25067
= 27103 1
+ 27101 27096
+ 25067 1
+ 17 1882
= 27106 27107
spec 24413 12160 24414
spec 27108 27096 27109
* 51 27101
* 112 27101
+ 27111 27112
* 51 25067
* 127 25067
+ 27114 27115
= 27116 1
+ 27101 27112
+ 25067 27115
= 27119 27106
= 27115 1
+ 11946 12082
spec 12132 12082 12133
* 112 12160
+ 148 27124
* 127 1881
+ 146 27126
= 27127 1
+ 11946 27124
+ 1980 27126
= 27130 1981
= 27126 1
* 148 17
* 146 112
= 27134 1044
refl 27133
law 27136
subst 27135 148 11946 12136 27137
= 1 27134
* 146 1
* 127 70
= 27140 27141
spec 19202 5 19203
spec 27142 17 27143
subst 27139 27133 27124 27144 27137
subst 27132 27133 12091 27138 27145
subst 27132 12091 12098 12118 27146
subst 27132 12098 12082 12108 27147
refl 27129
law 27149
subst 27131 27124 12082 27148 27150
+ 1 27126
= 27127 27152
refl 27125
law 27154
subst 27153 148 11946 12136 27155
subst 27128 27129 27122 27151 27156
* 127 25
+ 146 12101
= 27158 27159
* 364 8
+ 9039 15300
= 27161 27162
all 27163
spec 74 112 3033
spec 27164 5 27165
spec 27160 12160 27166
subst 27121 27125 27122 27157 27167
subst 27121 27122 27096 27123 27168
refl 27118
law 27170
subst 27120 27112 27096 27169 27171
+ 1 27115
= 27116 27173
= 27114 1
* 51 12160
+ 719 27176
+ 5415 25793
= 27178 1
+ 5 27176
+ 17 25793
= 27181 25
spec 56 12160 3033
refl 27180
law 27184
subst 27182 27176 12160 27183 27185
+ 1 25793
= 27178 27187
refl 27177
law 27189
subst 27188 719 5 21819 27190
subst 27179 27180 27101 27186 27191
spec 25813 12160 25814
subst 27175 27177 27101 27192 27193
refl 27113
law 27195
subst 27174 27111 27101 27194 27196
subst 27117 27118 27105 27172 27197
spec 21826 27101 21827
subst 27104 27113 27105 27198 27199
subst 27104 27105 27098 27110 27200
* 17945 15585
* 8261 27090
= 27203 21824
= 27090 1
* 15161 5
* 17945 17
= 27207 1
+ 719 69
+ 5415 348
= 27210 1
+ 5 69
+ 17 348
= 27213 25
refl 27212
law 27215
subst 27214 69 12160 12172 27216
= 27210 15178
refl 27209
law 27219
subst 27218 719 5 21819 27220
subst 27211 27212 27101 27217 27221
= 25887 25890
spec 8378 17 8379
spec 27223 5 27224
subst 27208 27209 27101 27222 27225
= 27090 11953
refl 15585
law 27228
subst 27227 168 15161 17988 27229
subst 27205 27206 27101 27226 27230
refl 27202
law 27232
subst 27204 15585 27101 27231 27233
* 1 27090
= 27091 27235
subst 27236 283 17945 21846 27094
subst 27100 27202 27102 27234 27237
subst 27100 27102 27098 27201 27238
subst 27099 27089 27098 27239 27094
* 15161 21802
+ 17 1980
* 17945 27242
= 27243 1
+ 12160 12082
+ 21802 27245
+ 1881 12146
+ 27242 27247
= 27248 1
+ 11946 27245
+ 5 27250
+ 1980 27247
+ 17 27252
= 27253 25
= 27252 1
+ 12160 27122
+ 1980 12146
+ 1881 27257
= 27258 1882
refl 27256
law 27260
subst 27259 27122 27096 27123 27261
+ 1980 1882
+ 1881 1981
= 27263 27264
+ 875 8
+ 5 14213
= 27266 27267
all 27268
spec 34 11946 3033
spec 27269 12160 27270
spec 27265 12082 27271
subst 27255 27256 27097 27262 27272
refl 27251
law 27274
subst 27254 27250 27097 27273 27275
+ 27242 1
+ 17 1981
= 27277 27278
spec 24413 11946 24414
spec 27279 27245 27280
subst 27249 27251 27098 27276 27281
* 51 21802
* 17 21802
+ 27283 27284
* 51 27242
* 112 27242
+ 27286 27287
= 27288 1
+ 21802 27284
+ 27242 27287
= 27291 27277
= 27287 1
+ 69 12157
+ 348 12158
= 27295 1
+ 12160 12157
+ 1881 12158
= 27298 1882
refl 27297
law 27300
subst 27299 12157 12082 12189 27301
+ 1 12158
= 27295 27303
refl 27294
law 27305
subst 27304 69 12160 12172 27306
subst 27296 27297 27245 27302 27307
* 112 25
+ 348 238
= 27309 27310
spec 15191 5 15192
spec 27311 11946 27312
subst 27293 27294 27245 27308 27313
refl 27290
law 27315
subst 27292 27284 27245 27314 27316
+ 1 27287
= 27288 27318
= 27286 1
+ 719 26462
* 51 1980
+ 5415 27322
= 27323 1
+ 5 26462
+ 17 27322
= 27326 25
spec 56 11946 3033
refl 27325
law 27329
subst 27327 26462 11946 27328 27330
+ 1 27322
= 27323 27332
refl 27321
law 27334
subst 27333 719 5 21819 27335
subst 27324 27325 21802 27331 27336
spec 25813 11946 25814
subst 27320 27321 21802 27337 27338
refl 27285
law 27340
subst 27319 27283 21802 27339 27341
subst 27289 27290 27246 27317 27342
spec 27223 21802 27224
subst 27244 27285 27246 27343 27344
subst 27244 27246 27098 27282 27345
* 15161 5639
* 17945 21603
= 27348 25887
refl 27347
law 27350
subst 27349 5639 21802 21850 27351
* 1 21603
= 27086 27353
refl 27080
law 27355
subst 27354 168 15161 17988 27356
subst 27088 27347 27241 27352 27357
subst 27088 27241 27098 27346 27358
subst 27088 27098 27089 27240 27359
subst 27088 27089 20841 27095 27360
subst 27087 27080 20841 27361 27356
* 2189 1
= 27363 26961
= 1 27083
= 27083 1
* 512 283
* 27367 20841
* 519 561
* 27369 2189
* 1 2189
= 27370 27371
= 16386 10453
spec 66 512 3033
spec 27373 283 27374
refl 27368
law 27376
subst 27372 27367 20841 27375 27377
= 1 27370
* 27369 1
* 519 571
= 27380 27381
* 4256 1
* 690 59
= 27383 27384
all 27385
spec 86 512 3033
spec 27386 283 27387
spec 27382 20841 27388
subst 27379 27368 27081 27389 27377
subst 27366 27368 26903 27378 27390
refl 27081
law 27392
subst 27365 27081 26903 27391 27393
refl 26904
law 27395
subst 27364 26903 27081 27394 27396
subst 27085 20841 27080 27362 27397
* 21603 1
* 21391 27399
* 27086 16386
= 27400 27401
* 21437 59
* 690 1
* 568 27404
= 27403 27405
all 27406
* 19804 59
* 1017 70
= 27408 27409
all 27410
all 27411
spec 354 168 3033
spec 27412 512 27413
spec 27407 5639 27414
spec 27402 26944 27415
subst 27079 27082 26904 27398 27416
refl 26965
law 27418
subst 27078 26965 26904 27417 27419
refl 26959
law 27421
subst 27077 26904 26965 27420 27422
subst 26964 26967 26950 27075 27423
+ 26956 1
= 26957 27425
refl 26955
law 27427
subst 27426 26902 26905 3033 27428
subst 26958 26959 26950 27424 27429
+ 26937 1
* 2190 27431
+ 26956 27053
= 27432 27433
* 26926 8
+ 26927 27059
= 27435 27436
all 27437
spec 74 20842 3033
spec 27438 26945 27439
spec 27434 1 27440
subst 26953 26955 26950 27430 27441
mp 26951 26952 27442
intro 27443
mp 26943 26947 27444
intro 27445
mp 26935 3033 27446
intro 27447
gen 27448
mp 26908 26924 27449
intro 27450
dne 27451
mp 26901 3033 27452
intro 27453
gen 27454
mp 26842 26892 27455
intro 27456
dne 27457
mp 26839 3033 27458
intro 27459
gen 27460
mp 378 3033 27461
intro 27462
dne 27463
intro 27464
intro 27465
intro 27466
intro 27467
gen 27468
gen 27469
gen 27470
gen 27471
mp 401 26829 27472
intro 27473
* 1514 69
= 27475 1
* 112 83
* 112 69
* 127 27478
= 27479 1
* 112 25353
* 146 148
= 1 27482
spec 27142 70 27143
refl 350
law 27485
subst 27483 350 27481 27484 27486
= 27479 12101
= 27478 1
= 1 12190
= 12190 1
= 12190 70
refl 25353
law 27493
subst 27492 70 11953 26415 27494
subst 27491 26774 26645 26793 27495
subst 27490 25353 26645 27496 27494
* 17 64
= 27124 1
* 1 69
= 12098 59
refl 27500
law 27502
subst 27501 69 12160 12172 27503
* 11953 5
spec 26409 5 26410
* 70 5
= 27133 11953
refl 27507
law 27509
subst 27508 70 11953 26415 27510
= 1 27133
spec 12114 5 26420
subst 27512 27507 27498 27513 27510
subst 27499 27507 27505 27511 27514
subst 27499 27505 27500 27506 27515
subst 27499 27500 26645 27504 27516
= 27478 238
refl 83
law 27519
subst 27518 59 64 26390 27520
subst 27489 27498 26645 27517 27521
subst 27489 26645 25353 27497 27522
refl 27477
law 27524
subst 27488 83 25353 27523 27525
subst 27480 27481 350 27487 27526
spec 25729 59 25730
subst 27476 27477 350 27527 27528
gen 27529
gen 27530
gen 27531
gen 27532
mp 355 27474 27533
intro 27534
* 17 2348
s 27536
= 15588 27537
imp 27538 89
all 27539
imp 27540 89
s 59
* 6 27542
= 27543 341
spec 27539 27542 3033
s 64
* 193 27546
* 1 1
* 1 27548
s 27549
= 27547 27550
* 6 5
s 27552
* 21073 27553
= 27554 1
+ 27548 27549
+ 27548 27556
+ 27548 27557
+ 1 27558
+ 1 27559
+ 1 27560
+ 51 27561
+ 51 27562
* 193 193
* 193 27564
s 27565
* 6 6
* 6 27567
s 27568
= 1 27569
= 27569 1
+ 27562 51
+ 339 340
+ 339 27573
+ 339 27574
+ 5 27575
+ 5 27576
+ 5 27577
+ 51 27578
+ 27579 51
= 27580 1
+ 27561 51
+ 51 27582
+ 27578 51
+ 51 27584
= 27585 216
= 27584 1
+ 51 27560
+ 1 27588
spec 25843 27560 25845
+ 27560 51
+ 1 27591
+ 27577 51
+ 5 27593
= 27594 8
= 27593 1
+ 51 27559
+ 1 27597
spec 25843 27559 25845
+ 27559 51
+ 1 27600
+ 27576 51
+ 5 27602
= 27603 8
= 27602 1
+ 51 27558
+ 1 27606
spec 25843 27558 25845
+ 27558 51
+ 1 27609
+ 27575 51
+ 5 27611
= 27612 8
= 27611 1
+ 51 27557
+ 27548 27615
+ 339 216
+ 339 1
+ 51 27618
= 27617 27619
+ 2348 8
+ 2348 1
+ 5 27622
= 27621 27623
all 27624
spec 34 27548 3033
spec 27625 51 27626
spec 27620 27557 27627
+ 27557 51
+ 27548 27629
+ 27574 51
+ 339 27631
= 27632 27618
= 27631 1
+ 51 27556
+ 27548 27635
spec 27620 27556 27627
+ 27556 51
+ 27548 27638
+ 27573 51
+ 339 27640
= 27641 27618
= 27640 1
+ 51 27549
+ 27548 27644
spec 27620 27549 27627
+ 27549 51
+ 27548 27647
+ 340 51
+ 339 27649
= 27650 27618
+ 340 1
+ 1 340
= 27652 27653
spec 15 27549 3033
spec 27654 51 27655
refl 27648
law 27657
subst 27651 27647 27644 27656 27658
+ 27573 1
+ 339 27652
= 27660 27661
+ 2348 5
+ 27663 1
= 27664 27621
all 27665
spec 23 27548 3033
spec 27666 27549 27667
spec 27662 51 27668
subst 27643 27648 27645 27659 27669
subst 27643 27645 27635 27646 27670
refl 27639
law 27672
subst 27642 27638 27635 27671 27673
+ 27574 1
+ 339 27660
= 27675 27676
spec 27666 27556 27667
spec 27677 51 27678
subst 27634 27639 27636 27674 27679
subst 27634 27636 27615 27637 27680
refl 27630
law 27682
subst 27633 27629 27615 27681 27683
+ 27575 1
+ 339 27675
= 27685 27686
spec 27666 27557 27667
spec 27687 51 27688
subst 27614 27630 27616 27684 27689
subst 27614 27616 27606 27628 27690
refl 27610
law 27692
subst 27613 27609 27606 27691 27693
+ 27576 1
+ 5 27685
= 27695 27696
spec 22 27558 24449
spec 27697 51 27698
subst 27605 27610 27607 27694 27699
subst 27605 27607 27597 27608 27700
refl 27601
law 27702
subst 27604 27600 27597 27701 27703
+ 27577 1
+ 5 27695
= 27705 27706
spec 22 27559 24449
spec 27707 51 27708
subst 27596 27601 27598 27704 27709
subst 27596 27598 27588 27599 27710
refl 27592
law 27712
subst 27595 27591 27588 27711 27713
+ 27578 1
+ 5 27705
= 27715 27716
spec 22 27560 24449
spec 27717 51 27718
subst 27587 27592 27589 27714 27719
subst 27587 27589 27562 27590 27720
refl 27583
law 27722
subst 27586 27582 27562 27721 27723
+ 27579 1
+ 51 27715
= 27725 27726
spec 8306 27561 8307
spec 27727 51 27728
subst 27581 27583 27563 27724 27729
s 27562
= 1 27580
+ 27562 0
s 27733
+ 27579 0
s 27735
= 27736 193
add0 27562
law 27738
refl 27734
law 27740
subst 27737 27733 27562 27739 27741
addS 27562 0
law 27743
subst 27581 27734 27731 27742 27744
refl 27572
law 27746
subst 27732 27572 27731 27745 27747
= 27569 193
= 27568 1
+ 1 27548
+ 1 27751
+ 51 27752
* 216 27753
+ 5 339
+ 5 27755
+ 51 27756
* 8302 27757
= 27758 1
+ 1 27557
+ 27753 27760
+ 5 27574
+ 27757 27762
= 27763 1
+ 27752 27760
+ 51 27765
+ 27756 27762
+ 51 27767
= 27768 216
= 27767 1
+ 27751 27760
+ 1 27771
+ 27755 27762
+ 5 27773
= 27774 8
= 27773 1
+ 27548 27760
+ 1 27777
+ 339 27762
+ 5 27779
= 27780 8
+ 339 8
+ 5 27618
= 27782 27783
spec 27625 1 27626
spec 27784 27557 27785
refl 27778
law 27787
subst 27781 27777 27559 27786 27788
+ 27755 1
= 27790 27783
spec 22 27548 24449
spec 27791 27760 27792
subst 27776 27778 27560 27789 27793
refl 27772
law 27795
subst 27775 27771 27560 27794 27796
+ 27756 1
+ 5 27790
= 27798 27799
spec 22 27751 24449
spec 27800 27760 27801
subst 27770 27772 27561 27797 27802
refl 27766
law 27804
subst 27769 27765 27561 27803 27805
+ 27757 1
+ 51 27798
= 27807 27808
spec 8306 27752 8307
spec 27809 27760 27810
subst 27764 27766 27562 27806 27811
* 51 27753
* 1 27753
+ 27813 27814
* 51 27757
* 5 27757
+ 27816 27817
= 27818 1
+ 27753 27814
+ 27757 27817
= 27821 27807
= 27817 1
* 1 27752
+ 52 27824
* 5 27756
+ 24500 27826
= 27827 1
+ 1 27824
+ 5 27826
= 27830 8
= 27826 1
* 1 27751
+ 27548 27833
* 5 27755
+ 339 27835
= 27836 27618
* 5 8
+ 339 59
= 27838 27839
spec 73 1 24552
spec 27840 27548 27841
refl 27834
law 27843
subst 27837 27833 27556 27842 27844
spec 27840 27751 27841
subst 27832 27834 27557 27845 27846
refl 27829
law 27848
subst 27831 27824 27557 27847 27849
+ 1 27826
= 27827 27851
refl 27825
law 27853
subst 27852 52 1 24560 27854
subst 27828 27829 27760 27850 27855
spec 24567 27752 24568
subst 27823 27825 27760 27856 27857
refl 27820
law 27859
subst 27822 27814 27760 27858 27860
+ 1 27817
= 27818 27862
= 27816 1
* 51 27752
+ 5400 27865
* 51 27756
+ 5400 27867
= 27868 1
+ 51 27865
+ 51 27867
= 27871 216
= 27867 1
* 51 27751
+ 55 27874
* 51 27755
+ 719 27876
= 27877 1
+ 1 27874
+ 5 27876
= 27880 8
= 27876 1
* 51 27548
+ 55 27883
* 51 339
+ 719 27885
= 27886 1
+ 1 27883
+ 5 27885
= 27889 8
spec 56 27548 3033
refl 27888
law 27892
subst 27890 27883 27548 27891 27893
+ 1 27885
= 27886 27895
refl 27884
law 27897
subst 27896 55 1 18298 27898
subst 27887 27888 27751 27894 27899
spec 8464 1 8465
spec 8463 27548 27901
subst 27882 27884 27751 27900 27902
refl 27879
law 27904
subst 27881 27874 27751 27903 27905
+ 1 27876
= 27877 27907
refl 27875
law 27909
subst 27908 55 1 18298 27910
subst 27878 27879 27752 27906 27911
spec 8463 27751 27901
subst 27873 27875 27752 27912 27913
refl 27870
law 27915
subst 27872 27865 27752 27914 27916
+ 1 27867
= 27868 27918
refl 27866
law 27920
subst 27919 5400 51 5401 27921
subst 27869 27870 27753 27917 27922
spec 8460 27752 8466
subst 27864 27866 27753 27923 27924
refl 27815
law 27926
subst 27863 27813 27753 27925 27927
subst 27819 27820 27761 27861 27928
spec 8378 1 8379
spec 8377 27753 27930
subst 27759 27815 27761 27929 27931
subst 27759 27761 27562 27812 27932
* 216 27564
* 8302 27567
= 27935 8375
= 27567 1
* 216 216
* 8302 8302
= 27939 1
+ 216 27751
spec 8305 27751 26879
* 1 216
+ 8458 27943
* 51 8302
* 5 8302
+ 27945 27946
= 27947 1
+ 216 27943
+ 8302 27946
= 27950 8303
= 27946 1
+ 52 27548
+ 24500 339
+ 1 339
= 27954 27955
refl 27953
law 27957
subst 27956 52 1 24560 27958
spec 24567 1 24568
subst 27952 27953 27751 27959 27960
refl 27949
law 27962
subst 27951 27943 27751 27961 27963
+ 1 27946
= 27947 27965
= 27945 1
+ 5400 719
= 27968 1
+ 51 55
+ 51 719
= 27971 216
refl 27970
law 27973
subst 27972 55 1 18298 27974
+ 1 719
= 27968 27976
refl 8459
law 27978
subst 27977 5400 51 5401 27979
subst 27969 27970 216 27975 27980
spec 8460 1 8466
subst 27967 8459 216 27981 27982
refl 27944
law 27984
subst 27966 8458 216 27983 27985
subst 27948 27949 27941 27964 27986
spec 8377 216 27930
subst 27940 27944 27941 27987 27988
subst 27940 27941 27753 27942 27989
* 216 193
* 8302 6
= 27992 8375
refl 27991
law 27994
subst 27993 193 216 16415 27995
* 1 6
= 27567 27997
refl 27564
law 27999
subst 27998 193 216 16415 28000
subst 27937 27991 27938 27996 28001
subst 27937 27938 27753 27990 28002
refl 27934
law 28004
subst 27936 27564 27753 28003 28005
* 1 27567
= 27568 28007
refl 27565
law 28009
subst 28008 193 216 16415 28010
subst 27750 27934 27754 28006 28011
subst 27750 27754 27562 27933 28012
refl 27566
law 28014
subst 27749 27565 27562 28013 28015
subst 27571 27731 27572 27748 28016
subst 27571 27572 27563 27730 28017
subst 27570 27566 27563 28018 28015
+ 51 216
+ 51 27751
* 28020 28021
+ 51 8302
+ 51 27755
* 28023 28024
= 28025 1
+ 1 27760
+ 51 28027
+ 28021 28028
+ 5 27762
+ 51 28030
+ 28024 28031
= 28032 1
+ 27751 28028
+ 51 28034
+ 27755 28031
+ 51 28036
= 28037 216
= 28036 1
+ 27548 28028
+ 1 28040
+ 339 28031
+ 5 28042
= 28043 8
= 28042 1
+ 27548 28027
+ 51 28046
+ 339 28030
+ 51 28048
= 28049 216
= 28048 1
spec 27784 27760 27785
subst 28051 27778 27560 27789 28052
refl 28047
law 28054
subst 28050 28046 27560 28053 28055
spec 27620 28027 27627
subst 28045 28047 27588 28056 28057
refl 28041
law 28059
subst 28044 28040 27588 28058 28060
spec 27791 28028 27792
subst 28039 28041 27589 28061 28062
subst 28039 27589 27562 27590 28063
refl 28035
law 28065
subst 28038 28034 27562 28064 28066
+ 28024 1
+ 51 27790
= 28068 28069
spec 8306 27751 8307
spec 28070 28028 28071
subst 28033 28035 27563 28067 28072
* 51 28021
* 216 28021
+ 28074 28075
* 51 28024
* 8302 28024
+ 28077 28078
= 28079 1
+ 28021 28075
+ 28024 28078
= 28082 28068
= 28078 1
+ 1 27556
+ 28021 28085
+ 5 27573
+ 28024 28087
= 28088 1
+ 27751 28085
+ 51 28090
+ 27755 28087
+ 51 28092
= 28093 216
= 28092 1
+ 27548 28085
+ 1 28096
+ 339 28087
+ 5 28098
= 28099 8
spec 27784 27556 27785
refl 28097
law 28102
subst 28100 28096 27760 28101 28103
spec 27791 28085 27792
subst 28095 28097 28027 28104 28105
refl 28091
law 28107
subst 28094 28090 28027 28106 28108
spec 28070 28085 28071
subst 28089 28091 28028 28109 28110
* 1 28021
+ 28074 28112
* 5 28024
+ 28077 28114
= 28115 1
+ 28021 28112
+ 28024 28114
= 28118 28068
= 28114 1
+ 52 27833
+ 24500 27835
= 28122 1
+ 1 27833
+ 5 27835
= 28125 8
refl 28124
law 28127
subst 28126 27833 27556 27842 28128
+ 1 27835
= 28122 28130
refl 28121
law 28132
subst 28131 52 1 24560 28133
subst 28123 28124 28085 28129 28134
spec 24567 27751 24568
subst 28120 28121 28085 28135 28136
refl 28117
law 28138
subst 28119 28112 28085 28137 28139
+ 1 28114
= 28115 28141
= 28077 1
+ 5400 27874
+ 5400 27876
= 28145 1
+ 51 27874
+ 51 27876
= 28148 216
refl 28147
law 28150
subst 28149 27874 27751 27903 28151
= 28145 27907
refl 28144
law 28154
subst 28153 5400 51 5401 28155
subst 28146 28147 28021 28152 28156
spec 8460 27751 8466
subst 28143 28144 28021 28157 28158
refl 28113
law 28160
subst 28142 28074 28021 28159 28161
subst 28116 28117 28086 28140 28162
spec 8377 28021 27930
subst 28084 28113 28086 28163 28164
subst 28084 28086 28028 28111 28165
refl 28081
law 28167
subst 28083 28075 28028 28166 28168
+ 1 28078
= 28079 28170
refl 28076
law 28172
subst 28171 28074 28021 28159 28173
subst 28080 28081 28029 28169 28174
* 28023 1
+ 55 8375
= 28176 28177
spec 8378 216 8379
spec 28178 28021 28179
subst 28026 28076 28029 28175 28180
subst 28026 28029 27563 28073 28181
* 193 1
s 28183
* 28020 28184
* 28023 27553
= 28186 28176
= 27553 1
+ 27751 51
+ 27755 51
= 28190 1
+ 51 27548
+ 1 28192
spec 25843 27548 25845
+ 27548 51
+ 1 28195
+ 339 51
+ 5 28197
= 28198 8
= 27618 27955
spec 15 27548 3033
spec 28200 51 28201
refl 28196
law 28203
subst 28199 28195 28192 28202 28204
spec 27791 51 27792
subst 28191 28196 28193 28205 28206
subst 28191 28193 28021 28194 28207
s 27751
= 1 28190
+ 27751 0
s 28211
+ 27755 0
s 28213
= 28214 193
add0 27751
law 28216
refl 28212
law 28218
subst 28215 28211 27751 28217 28219
addS 27751 0
law 28221
subst 28191 28212 28209 28220 28222
refl 28189
law 28224
subst 28210 28189 28209 28223 28225
= 27553 193
= 27552 1
* 216 1
* 8302 5
= 28230 1
+ 55 27548
+ 719 339
= 28233 27955
refl 28232
law 28235
subst 28234 55 1 18298 28236
spec 8377 1 27930
subst 28231 28232 27751 28237 28238
= 27552 64
refl 28183
law 28241
subst 28240 193 216 16415 28242
subst 28228 28229 27751 28239 28243
refl 28184
law 28245
subst 28227 28183 27751 28244 28246
subst 28188 28209 28189 28226 28247
subst 28188 28189 28021 28208 28248
refl 28185
law 28250
subst 28187 28184 28021 28249 28251
* 1 27553
= 27554 28253
s 193
= 21073 1
+ 216 51
+ 8302 51
= 28258 1
+ 51 16397
+ 51 15199
= 28261 216
refl 28260
law 28263
subst 28262 16397 216 16399 28264
spec 8305 51 26879
subst 28259 28260 28020 28265 28266
s 216
= 1 28258
+ 216 0
s 28270
+ 8302 0
s 28272
= 28273 193
add0 216
law 28275
refl 28271
law 28277
subst 28274 28270 216 28276 28278
addS 216 0
law 28280
subst 28259 28271 28268 28279 28281
refl 28257
law 28283
subst 28269 28257 28268 28282 28284
= 21073 193
refl 28255
law 28287
subst 28286 193 216 16415 28288
subst 28256 28268 28257 28285 28289
subst 28256 28257 28020 28267 28290
* 28255 28184
refl 28292
law 28293
subst 28254 28255 28020 28291 28294
subst 27555 28185 28022 28252 28295
subst 27555 28022 27563 28182 28296
subst 27555 27563 27566 28019 28297
subst 27551 193 5 15874 28298
mp 27544 27545 28299
intro 28300
mp 27541 3033 28301
intro 28302
gen 28303
mp 196 15867 28304
intro 28305
dne 28306
intro 28307
gen 28308
mp 347 27535 28309
intro 28310
spec 198 1 3033
mp 192 28312 12597
intro 28313
gen 28314
mp 338 28311 28315
intro 28316
imp 316 89
all 28318
= 23165 17
imp 28320 89
all 28321
imp 28322 89
imp 28323 89
imp 616 28324
imp 28325 89
imp 28326 89
all 28327
imp 28328 89
* 193 5
spec 300 28330 3033
spec 28329 17 28331
imp 624 89
all 28333
imp 28334 89
spec 28333 1 3033
imp 23172 624
* 381 1
+ 28338 5
= 28339 512
imp 28340 89
all 28341
imp 28342 89
imp 28343 89
imp 20585 28344
imp 28345 89
imp 28346 20594
all 28347
= 309 519
imp 28349 89
all 28350
imp 28351 89
imp 28352 89
imp 307 28353
imp 28354 89
= 519 318
imp 28356 89
all 28357
imp 28358 89
imp 28359 89
imp 307 28360
imp 28361 89
imp 28355 28362
all 28363
all 28364
spec 329 112 3033
spec 28365 17 28366
spec 28348 5 28367
spec 28337 1 28368
mp 316 28369 3033
mp 325 28336 28370
intro 28371
mp 28335 3033 28372
intro 28373
gen 28374
mp 28319 28332 28375
intro 28376
dne 28377
gen 28378
gen 28379
gen 28380
mp 336 28317 28381
intro 28382
mp 315 3033 23299
intro 28384
dne 28385
mp 307 3033 28386
mp 313 3033 3033
intro 28388
intro 28389
mp 315 3033 28390
intro 28391
dne 28392
spec 464 1 3033
= 1 23312
subst 28395 309 127 3033 23320
subst 15564 309 318 23321 28396
mp 319 28394 28397
intro 28398
mp 466 3033 28399
intro 28400
gen 28401
mp 312 28393 28402
intro 28403
dne 28404
mp 322 28387 28405
intro 28406
intro 28407
gen 28408
gen 28409
gen 28410
gen 28411
mp 330 28383 28412
intro 28413
= 289 168
imp 28415 89
all 28416
imp 28417 89
imp 28418 89
imp 287 28419
imp 28420 89
imp 28421 89
all 28422
imp 28423 89
imp 299 28424
all 28425
= 15879 0
imp 28427 89
all 28428
imp 28429 89
imp 28430 89
imp 15878 28431
imp 28432 89
imp 28433 89
all 28434
imp 28435 89
ind 299
+ 58 0
= 28438 0
imp 28439 89
all 28440
imp 28441 89
imp 28442 89
imp 220 28443
imp 28444 89
spec 28434 0 3033
mp 220 3033 26844
* 193 0
+ 28448 0
= 28449 0
spec 28440 0 3033
* 6 0
+ 28452 0
= 28453 1
mul0 193
law 28455
add0 28448
law 28457
subst 28454 28448 0 28456 28458
mp 28450 28451 28459
intro 28460
mp 28442 28447 28461
intro 28462
mp 28445 28446 28463
intro 28464
mp 28436 28437 28465
+ 571 5
= 28467 283
imp 28468 89
all 28469
imp 28470 89
imp 28471 89
imp 15894 28472
imp 28473 89
imp 28474 89
all 28475
imp 28476 89
mp 293 3033 3033
intro 28478
intro 28479
mp 295 3033 28480
intro 28481
dne 28482
+ 23351 5
= 28484 561
imp 28485 89
all 28486
imp 28487 89
imp 28488 89
imp 15909 28489
imp 28490 89
imp 28491 89
all 28492
imp 28493 89
= 6 283
imp 28495 89
= 20784 561
imp 28497 89
all 28498
imp 28499 89
+ 571 168
= 28501 283
imp 28502 89
all 28503
imp 28504 89
imp 28505 89
imp 28500 28506
imp 28507 89
spec 28492 6 3033
imp 15198 89
= 20789 5
imp 28511 89
all 28512
imp 28513 89
imp 28510 28514
imp 4643 28515
spec 210 6 3033
spec 28516 283 28517
mp 22575 28518 3033
mp 28496 28519 3033
mp 28500 3033 28520
+ 288 6
= 28522 168
spec 28503 1 3033
+ 568 168
= 28525 1
s 289
s 23342
= 28528 193
refl 28527
law 28530
subst 28529 289 17 3033 28531
addS 288 5
law 28533
subst 28526 28527 168 28532 28534
mp 28523 28524 28535
intro 28536
mp 28505 28521 28537
intro 28538
mp 28508 28509 28539
intro 28540
mp 28494 3033 28541
intro 28542
+ 571 0
= 28544 283
imp 28545 89
all 28546
imp 28547 89
imp 28548 89
imp 15523 28549
imp 28550 89
spec 28492 0 3033
spec 220 112 3033
mp 15523 3033 28553
* 283 193
+ 28555 0
= 28556 168
spec 28546 193 3033
+ 23763 0
= 28559 1
+ 288 283
= 23609 1
+ 64 1
+ 64 168
= 28563 28564
= 1 561
= 1 168
refl 6
law 28568
subst 28567 6 283 3033 28569
subst 28566 283 6 28570 15075
+ 58 6
refl 28572
law 28573
subst 28565 6 283 28571 28574
subst 28562 28522 168 28535 28575
mulS 283 1
law 28577
add0 28555
law 28579
subst 28560 28555 28561 28578 28580
subst 28560 28561 168 28576 28581
mp 28557 28558 28582
intro 28583
mp 28548 28554 28584
intro 28585
mp 28551 28552 28586
intro 28587
mp 28494 3033 28588
intro 28589
mp 28496 28543 28590
intro 28591
dne 28592
mp 28494 3033 28593
intro 28594
gen 28595
mp 292 28483 28596
intro 28597
dne 28598
intro 28599
mp 295 3033 23501
intro 28601
dne 28602
mp 287 28600 28603
mp 28477 3033 28604
intro 28605
gen 28606
mp 298 3033 28607
intro 28608
dne 28609
intro 28610
gen 28611
mp 28426 28466 28612
gen 28613
mp 301 28414 28614
intro 28615
= 8 283
imp 28617 89
all 28618
imp 28619 89
imp 28620 268
imp 229 28621
all 28622
imp 28623 272
imp 28624 89
imp 28625 89
imp 229 28626
imp 28627 89
imp 28628 89
all 28629
imp 28630 89
imp 280 28631
all 28632
= 8 0
imp 28634 89
all 28635
imp 28636 89
imp 28637 268
imp 229 28638
all 28639
imp 28640 200
imp 28641 89
imp 28642 89
imp 229 28643
imp 28644 89
imp 28645 89
all 28646
imp 28647 89
ind 280
= 59 168
imp 28650 89
all 28651
imp 28652 89
imp 28637 28653
imp 229 28654
all 28655
imp 102 89
imp 28656 28657
imp 28658 89
imp 28659 89
imp 220 28660
imp 28661 89
spec 28646 193 3033
= 216 0
imp 28664 89
all 28665
imp 28666 89
spec 181 0 3033
spec 3325 1 3326
spec 3324 0 28669
mp 229 28670 3033
mp 28637 28671 3033
mp 28667 28668 28672
intro 28673
dne 28674
intro 28675
intro 28676
gen 28677
mp 28656 3033 28678
mp 102 28679 23147
intro 28680
mp 28659 28447 28681
intro 28682
mp 28662 28663 28683
intro 28684
mp 28648 28649 28685
= 8 561
imp 28687 89
all 28688
imp 28689 89
imp 28690 268
imp 229 28691
all 28692
imp 635 89
imp 28693 28694
imp 28695 89
imp 28696 89
imp 229 28697
imp 28698 89
imp 28699 89
all 28700
imp 28701 89
* 5 168
= 216 28703
imp 28704 89
all 28705
imp 28706 89
* 17 283
= 59 28708
imp 28709 89
all 28710
imp 28711 89
imp 28620 28712
imp 229 28713
all 28714
= 113 28703
imp 28716 89
all 28717
imp 28718 89
imp 28719 89
imp 28715 28720
imp 28721 89
imp 28722 89
imp 28707 28723
imp 28724 89
spec 28700 27997 3033
spec 235 6 18517
mp 229 28727 3033
spec 220 5 3033
mp 15834 28728 28729
mp 28707 3033 28730
imp 28567 89
= 70 112
imp 28733 89
all 28734
imp 28735 89
= 70 148
imp 28737 89
all 28738
imp 28739 89
imp 28736 28740
spec 249 1 3033
spec 248 5 28742
spec 28741 168 28743
imp 363 416
imp 229 28745
spec 28746 1 3033
mp 229 28747 3033
spec 251 17 26192
spec 209 168 23854
mp 28620 28750 3033
mp 28732 28751 3033
mp 287 28749 28752
mp 264 28748 28753
mp 268 28744 28754
mp 28712 3033 28755
intro 28756
= 64 28703
spec 28710 5 3033
= 11953 28708
subst 12450 1 168 3033 12459
* 1 283
= 288 28762
spec 66 168 3033
spec 28763 5 28764
subst 28760 168 1 28761 28765
mp 28758 28759 28766
intro 28767
mp 28712 3033 28768
intro 28769
mp 28732 28757 28770
intro 28771
dne 28772
intro 28773
intro 28774
gen 28775
mp 28715 3033 28776
= 8 28703
imp 28778 89
all 28779
imp 28780 89
spec 20397 1 20398
spec 24006 27997 28782
mp 121 28783 3033
spec 259 1 3033
spec 258 6 28785
mp 15834 28786 28729
mp 28781 28784 28787
mp 28719 28777 28788
intro 28789
mp 28722 28731 28790
intro 28791
mp 28725 28726 28792
intro 28793
intro 28794
mp 121 3033 3033
intro 28796
intro 28797
mp 273 3033 28798
intro 28799
dne 28800
mp 121 28795 28801
intro 28802
mp 271 3033 3033
intro 28804
intro 28805
mp 273 3033 28806
intro 28807
dne 28808
mp 271 28803 28809
intro 28810
mp 274 3033 3033
intro 28812
intro 28813
mp 276 3033 28814
intro 28815
dne 28816
mp 274 28811 28817
intro 28818
mp 276 3033 22536
intro 28820
dne 28821
mp 229 28819 28822
intro 28823
mp 277 28824 3033
mp 28702 3033 28825
intro 28826
gen 28827
mp 279 3033 28828
intro 28829
dne 28830
intro 28831
gen 28832
mp 28633 28686 28833
gen 28834
mp 282 28616 28835
intro 28836
+ 15169 1
= 28838 69
imp 28839 89
all 28840
imp 28841 89
= 25 15169
imp 28843 89
all 28844
imp 28845 89
= 113 15171
imp 28847 89
all 28848
imp 28849 89
+ 15171 1
= 28851 5
imp 28852 89
all 28853
imp 28854 89
imp 28855 121
imp 28850 28856
spec 24007 24500 24008
spec 28857 59 28858
= 5 24500
spec 23861 24500 23862
= 1 15169
refl 24500
law 28863
subst 28862 24500 5 19011 28864
mp 28860 28861 28865
mp 28846 28859 28866
= 28851 148
imp 28868 89
all 28869
imp 28870 89
imp 229 28871
imp 12039 28872
all 14863
spec 9060 5 9061
spec 28874 51 28875
spec 28873 1 28876
mp 22567 28877 22569
mp 229 28878 3033
mp 28842 28867 28879
intro 28880
gen 28881
gen 28882
mp 260 28837 28883
intro 28884
+ 15203 1
= 28886 15199
imp 28887 89
all 28888
imp 28889 89
= 19289 18
imp 28891 89
all 28892
imp 28893 89
imp 28894 24004
all 28895
spec 166 5 3033
spec 28896 1 28897
spec 164 51 28898
= 169 15199
imp 28900 89
all 28901
imp 28902 89
= 28886 168
imp 28904 89
all 28905
imp 28906 89
= 16957 283
imp 28908 89
all 28909
imp 28910 89
= 16957 5
imp 28912 89
all 28913
imp 28914 89
imp 4643 28915
imp 28911 28916
= 16962 17
imp 28918 89
all 28919
imp 28920 89
imp 108 17196
imp 28921 28922
all 28923
spec 125 15199 3033
spec 28924 6 28925
spec 28917 16397 28926
= 15199 6
imp 15205 28915
spec 110 15199 3033
spec 28929 6 28930
subst 28567 6 8302 15222 28569
subst 15205 8302 6 28932 15202
mp 28928 28931 28933
mp 28907 28927 28934
= 7 15199
imp 28936 89
all 28937
imp 28938 89
imp 186 4643
imp 15572 28940
spec 19992 193 19993
spec 28941 16397 28942
mp 173 28943 3033
= 193 16397
imp 16396 186
spec 110 193 3033
spec 28946 16397 28947
subst 16400 16397 216 16399 16413
subst 16396 216 16397 28949 16415
mp 28945 28948 28950
mp 28939 28944 28951
mp 28903 28935 28952
mp 28890 28899 28953
intro 28954
gen 28955
gen 28956
mp 253 28885 28957
intro 28958
= 12101 348
imp 28960 89
all 28961
imp 28962 89
* 112 64
= 28964 69
spec 28961 64 3033
* 127 12160
= 28967 1
* 238 5
* 1602 17
= 28970 11953
refl 28969
law 28972
subst 28971 238 17 3033 28973
= 1 28970
spec 12182 5 19204
subst 28975 28969 28964 28976 28973
subst 28968 28969 69 28974 28977
mp 28965 28966 28978
intro 28979
mp 28963 3033 28980
intro 28981
gen 28982
mp 241 3033 28983
intro 28984
dne 28985
intro 28986
gen 28987
gen 28988
gen 28989
mp 250 28959 28990
intro 28991
+ 5400 1
= 28993 69
imp 28994 89
all 28995
imp 28996 89
= 216 5400
imp 28998 89
all 28999
imp 29000 89
= 28993 5
imp 29002 89
all 29003
imp 29004 89
imp 29005 229
imp 29001 29006
spec 3325 5400 3326
spec 29007 59 29008
= 51 5400
imp 7076 229
spec 110 51 3033
spec 29011 5400 29012
= 1 5400
refl 5400
law 29015
subst 29014 5400 51 5401 29016
mp 29010 29013 29017
mp 29001 29009 29018
= 28993 148
imp 29020 89
all 29021
imp 29022 89
imp 229 29023
imp 493 29024
= 13795 1602
imp 29026 89
all 29027
imp 29028 89
imp 108 29029
imp 359 29030
all 29031
spec 24066 5 24067
spec 29032 51 29033
spec 29025 1 29034
mp 225 29035 3033
mp 229 29036 3033
mp 28997 29019 29037
intro 29038
intro 29039
gen 29040
gen 29041
mp 237 28992 29042
intro 29043
gen 15840
mp 221 29044 29045
intro 29046
spec 19992 1 19993
spec 25977 5 29048
spec 21054 1 21055
mp 108 29050 3033
mp 187 29051 3033
mp 186 29049 29052
mp 204 29053 3033
mp 22062 22063 29054
intro 29055
dne 29056
intro 29057
intro 29058
gen 29059
gen 29060
mp 215 29047 29061
intro 29062
mp 192 28312 3033
spec 779 1 3033
+ 561 5
= 29066 1
= 1 133
refl 135
law 29069
subst 29068 135 17 3033 29070
subst 1555 17 135 29071 5394
= 29066 128
+ 51 15165
+ 112 193
+ 127 6
= 1 29076
= 29076 1
+ 127 8302
= 29079 1
+ 51 15127
= 29081 216
spec 21831 1 21832
refl 19271
law 29084
subst 29082 113 15165 29083 29085
+ 127 216
+ 51 128
= 29087 29088
spec 24869 51 24870
spec 29089 1 29090
subst 29080 19271 29074 29086 29091
= 29076 128
refl 29075
law 29094
subst 29093 193 216 16415 29095
subst 29078 19270 29074 29092 29096
subst 29077 29075 29074 29097 29095
+ 17945 1
+ 8261 5
= 29100 1
+ 8261 1
= 29102 29088
spec 8306 112 8307
spec 29103 1 29104
subst 29101 19271 29074 29086 29105
= 29066 13
refl 665
law 29108
subst 29107 283 17945 21846 29109
subst 29067 29099 29074 29106 29110
subst 29067 29074 29075 29098 29111
subst 29073 193 5 15874 29112
subst 29067 135 17 29072 29113
mp 2720 29065 29114
intro 29115
mp 781 3033 29116
intro 29117
gen 29118
mp 196 29064 29119
intro 29120
dne 29121
mp 2723 3033 29122
intro 29123
= 112 113
subst 29125 0 1 12595 19043
subst 8148 25 5 3033 29126
mp 37 3033 29127
intro 29128
dne 29129
mp 2723 3033 29130
intro 29131
mp 192 29124 29132
intro 29133
dne 29134
mp 2723 3033 29135
intro 29136
gen 29137
mp 107 3033 29138
intro 29139
dne 29140
intro 29141
intro 29142
gen 29143
gen 29144
mp 211 29063 29145
intro 29146
= 8 168
imp 29148 89
all 29149
imp 29150 89
imp 774 29151
all 29152
imp 206 29153
all 29154
imp 97 89
imp 29156 28637
all 29157
ind 206
mp 97 3033 12496
intro 29160
dne 29161
intro 29162
gen 29163
mp 29158 29159 29164
= 25 283
imp 29166 89
all 29167
imp 29168 89
spec 175 1 3033
spec 174 17 29170
imp 28694 363
spec 29172 1 3033
imp 635 15547
spec 175 17 3033
spec 29174 1 29175
mp 121 29176 3033
subst 1399 193 5 15874 29177
mp 2723 3033 29178
intro 29179
mp 272 29173 29180
mp 264 29171 29181
subst 28690 193 5 15874 29182
mp 29169 3033 29183
intro 29184
gen 29185
mp 196 29064 29186
intro 29187
dne 29188
mp 29151 3033 29189
intro 29190
spec 97 6 3033
subst 28620 0 1 12595 29192
mp 29151 3033 29193
intro 29194
mp 192 29191 29195
intro 29196
dne 29197
intro 29198
gen 29199
intro 29200
gen 29201
mp 29155 29165 29202
mp 207 29147 29203
intro 29204
= 193 0
imp 29206 89
= 6 193
imp 29208 89
all 29209
imp 29210 89
imp 29207 29211
imp 198 29212
all 29213
imp 12573 89
= 0 193
imp 29216 89
all 29217
imp 29218 89
imp 29215 29219
ind 198
mp 12573 3033 12272
intro 29222
dne 29223
intro 29224
mp 29220 29221 29225
= 193 193
spec 29209 1 3033
refl 193
law 29229
mp 29227 29228 29230
intro 29231
intro 29232
intro 29233
gen 29234
mp 29214 29226 29235
mp 199 29205 29236
intro 29237
mp 186 29049 3033
spec 110 1 3033
spec 109 5 29240
subst 1574 5 1 3033 15814
mp 12450 29241 29242
mp 204 29239 29243
mp 22062 22063 29244
intro 29245
intro 29246
gen 29247
gen 29248
mp 190 29238 29249
intro 29250
nz 1
law 29252
+ 5 193
= 29254 15206
+ 1 6
= 29256 13818
= 6 0
imp 29257 29258
+ 1 168
= 29260 13
= 168 5
imp 29261 29262
all 29263
spec 46 193 3033
spec 29264 0 29265
spec 29259 5 29266
+ 17 6
= 29268 1
= 1 15208
refl 15206
law 29271
subst 29270 15206 5 15212 29272
subst 26858 5 15206 29273 3033
+ 17 8302
= 29275 1
+ 17 216
= 29277 26867
spec 24713 51 24714
spec 29278 1 29279
subst 29276 8304 26855 26865 29280
= 29268 25
refl 29254
law 29283
subst 29282 193 216 16415 29284
subst 29269 25842 26855 29281 29285
subst 29269 26855 7 26877 29286
subst 29269 7 15206 29274 29287
mp 29255 29267 29288
mp 29206 29253 29289
mp 89 3033 29290
intro 29291
gen 29292
mp 179 3033 29293
intro 29294
dne 29295
intro 29296
gen 29297
mp 182 29251 29298
intro 29299
spec 15570 1 3033
= 16765 193
= 1 135
refl 25
law 29304
subst 29303 25 5 3033 29305
subst 1574 5 25 29306 15814
= 16765 1
+ 51 42
s 25
= 1 16766
= 16766 1
+ 42 51
+ 5 112
+ 29314 51
= 29315 1
+ 1 15161
spec 25843 17 25845
+ 1 15203
+ 5 16956
= 29320 8
refl 29319
law 29322
subst 29321 15203 15161 17976 29323
+ 29314 1
= 29325 24711
spec 22 17 24449
spec 29326 51 29327
subst 29316 29319 29317 29324 29328
subst 29316 29317 29309 29318 29329
s 42
= 1 29315
+ 42 0
s 29333
+ 29314 0
s 29335
= 29336 193
add0 42
law 29338
refl 29334
law 29340
subst 29337 29333 42 29339 29341
addS 42 0
law 29343
subst 29316 29334 29331 29342 29344
refl 29313
law 29346
subst 29332 29313 29331 29345 29347
= 16766 193
spec 15166 1 15167
refl 29310
law 29351
subst 29349 25 42 29350 29352
subst 29312 29331 29313 29348 29353
subst 29312 29313 29309 29330 29354
subst 29311 29310 29309 29355 29352
+ 17945 5
= 29357 1
+ 51 135
= 29359 216
refl 26867
law 29361
subst 29360 25 42 29350 29362
= 29099 19271
spec 8306 17 8307
spec 29364 1 29365
subst 29358 26867 29309 29363 29366
= 16765 13
refl 169
law 29369
subst 29368 168 15161 17988 29370
subst 29308 26866 29309 29367 29371
subst 29308 29309 29310 29356 29372
subst 29302 25 5 29307 29373
mp 170 29301 29374
intro 29375
mp 15572 3033 29376
intro 29377
gen 29378
mp 107 3033 29379
intro 29380
dne 29381
intro 29382
gen 29383
gen 29384
mp 176 29300 29385
intro 29386
spec 130 1 3033
+ 113 5
= 29389 18
= 19289 113
= 15127 112
imp 29391 29392
= 17252 8
= 16334 5
imp 29394 29395
all 29396
spec 40 113 3033
spec 29397 17 29398
spec 29393 5 29399
+ 15127 17
= 29401 1
+ 1 29314
+ 133 5
= 1 29404
= 29404 1
+ 19242 5
= 29407 1
+ 5 15165
spec 32 112 24729
+ 17 15127
= 29411 25
refl 24711
law 29413
subst 29412 113 15165 29083 29414
+ 19242 1
+ 17 128
= 29416 29417
spec 24413 112 24414
spec 29418 1 29419
subst 29408 24711 29409 29415 29420
subst 29408 29409 29403 29410 29421
= 29404 13
spec 21831 5 21832
refl 159
law 29425
subst 29423 135 29314 29424 29426
subst 29406 29325 29403 29422 29427
subst 29405 159 29403 29428 29426
+ 15165 5
+ 5 127
+ 29431 17
= 29432 1
+ 1 135
+ 5 133
= 29435 8
refl 29434
law 29437
subst 29436 135 29314 29424 29438
+ 29431 1
= 29440 19274
spec 22 112 24449
spec 29441 5 29442
subst 29433 29434 29403 29439 29443
= 29401 42
refl 29389
law 29446
subst 29445 113 15165 29083 29447
subst 29402 29430 29403 29444 29448
subst 29402 29403 159 29429 29449
subst 29402 159 18 3033 29450
mp 29390 29400 29451
mp 114 29388 29452
intro 29453
mp 132 3033 29454
intro 29455
gen 29456
mp 162 3033 29457
intro 29458
dne 29459
intro 29460
gen 29461
gen 29462
gen 29463
mp 167 29387 29464
intro 29465
= 2870 146
imp 29467 89
all 29468
imp 29469 89
= 2738 1124
imp 29471 89
all 29472
imp 29473 89
+ 11946 12101
+ 1124 29475
= 29476 146
spec 29472 29475 3033
+ 1980 64
+ 1280 29479
= 29480 1044
= 1 17260
refl 475
law 29483
subst 29482 475 127 3033 29484
subst 4682 127 475 29485 4684
* 17260 5
+ 1980 29487
+ 1280 29488
* 17260 1
= 29489 29490
= 1 15127
refl 113
law 29493
subst 29492 113 17 3033 29494
subst 1555 17 113 29495 5394
= 29489 1
+ 11946 875
+ 8383 29498
+ 64 29499
* 475 113
* 17260 15127
= 1 29502
= 29502 1
+ 5 364
* 29505 15165
+ 17 512
* 29507 29431
= 29508 1
+ 64 11946
+ 8383 875
+ 29510 29511
+ 12160 1980
+ 923 14003
+ 29513 29514
= 29515 1
+ 11946 29511
+ 64 29517
+ 1980 29514
+ 12160 29519
= 29520 15060
+ 1980 14331
+ 923 1981
= 29522 29523
spec 27269 8383 27270
spec 29524 875 29525
refl 29518
law 29527
subst 29521 29517 29499 29526 29528
+ 29513 1
+ 12160 1981
= 29530 29531
spec 25205 11946 25206
spec 29532 29511 29533
subst 29516 29518 29500 29529 29534
* 5 15165
* 364 15165
+ 29536 29537
* 17 29431
* 512 29431
+ 29539 29540
= 29541 1
+ 29510 29537
+ 29513 29540
= 29544 29530
= 29540 1
+ 15300 1124
+ 12055 1280
= 29548 1
+ 8383 1124
+ 923 1280
= 29551 14331
spec 16247 112 16248
refl 29550
law 29554
subst 29552 1124 875 29553 29555
+ 1 1280
= 29548 29557
refl 29547
law 29559
subst 29558 15300 8383 16249 29560
subst 29549 29550 29511 29556 29561
spec 16570 112 16571
subst 29546 29547 29511 29562 29563
refl 29543
law 29565
subst 29545 29537 29511 29564 29566
+ 1 29540
= 29541 29568
= 29539 1
+ 59 11946
+ 69 1980
= 29572 12131
refl 29571
law 29574
subst 29573 59 64 26390 29575
spec 24516 1 24517
spec 72 112 29577
subst 29570 29571 29510 29576 29578
refl 29538
law 29580
subst 29569 29536 29510 29579 29581
subst 29542 29543 29512 29567 29582
* 29507 1
+ 70 16246
= 29584 29585
* 135 1
+ 238 59
= 29587 29588
all 29589
spec 80 5 3033
spec 29590 364 29591
spec 29586 15165 29592
subst 29509 29538 29512 29583 29593
subst 29509 29512 29500 29535 29594
* 29505 113
* 29507 15127
= 29597 29584
refl 29596
law 29599
subst 29598 113 15165 29083 29600
* 1 15127
= 29502 29602
spec 11436 5 11437
refl 29501
law 29605
subst 29603 475 29505 29604 29606
subst 29504 29596 29506 29601 29607
subst 29504 29506 29500 29595 29608
subst 29503 29501 29500 29609 29606
+ 8383 11946
+ 64 29611
+ 875 29612
+ 923 1980
+ 12160 29614
+ 14003 29615
= 29616 1
+ 875 29611
+ 64 29618
+ 14003 29614
+ 12160 29620
= 29621 15060
= 29620 1
+ 875 11946
+ 8383 29624
+ 14003 1980
+ 923 29626
= 29627 14331
+ 1 14003
= 14004 29629
spec 15 875 3033
spec 29630 11946 29631
refl 29625
law 29633
subst 29628 29624 29498 29632 29634
+ 14003 14331
+ 923 14004
= 29636 29637
+ 13961 8
+ 5 13962
= 29639 29640
all 29641
spec 34 875 3033
spec 29642 8383 29643
spec 29638 11946 29644
subst 29623 29625 29499 29635 29645
refl 29619
law 29647
subst 29622 29618 29499 29646 29648
+ 14003 15060
+ 12160 14004
= 29650 29651
spec 29642 64 29643
spec 29652 29611 29653
subst 29617 29619 29500 29649 29654
* 475 1
+ 11946 29656
+ 875 29657
+ 14003 29488
= 29659 14004
= 29488 1
+ 64 8383
+ 11946 29662
+ 12160 923
+ 1980 29664
= 29665 1
+ 11946 8383
+ 64 29667
+ 1980 923
+ 12160 29669
= 29670 15060
spec 12132 8383 12133
refl 29668
law 29673
subst 29671 29667 29611 29672 29674
+ 1980 15060
= 29676 29531
spec 27269 64 27270
spec 29677 8383 29678
subst 29666 29668 29612 29675 29679
= 29488 1981
= 29487 1
* 29505 1
* 29507 5
= 29684 1
+ 59 15300
+ 69 12055
= 29687 1
+ 64 15300
+ 12160 12055
= 29690 15060
refl 29689
law 29692
subst 29691 15300 8383 16249 29693
= 29687 16375
refl 29686
law 29696
subst 29695 59 64 26390 29697
subst 29688 29689 29662 29694 29698
spec 29586 1 29592
subst 29685 29686 29662 29699 29700
= 29487 64
refl 29656
law 29703
subst 29702 475 29505 29604 29704
subst 29682 29683 29662 29701 29705
refl 29657
law 29707
subst 29681 29656 29662 29706 29708
subst 29661 29663 29612 29680 29709
refl 29658
law 29711
subst 29660 29657 29612 29710 29712
+ 1 29488
= 29489 29714
+ 1124 29657
refl 29716
law 29717
subst 29715 1124 875 29553 29718
subst 29497 29658 29613 29713 29719
subst 29497 29613 29500 29655 29720
subst 29497 29500 29501 29610 29721
subst 29491 113 17 29496 29722
subst 29481 475 127 29486 29723
mp 29477 29478 29724
intro 29725
mp 29474 3033 29726
intro 29727
gen 29728
mp 116 3033 29729
intro 29730
dne 29731
mp 29470 3033 29732
intro 29733
gen 29734
mp 131 3033 29735
intro 29736
dne 29737
intro 29738
intro 29739
gen 29740
gen 29741
gen 29742
gen 29743
mp 158 29466 29744
intro 29745
+ 16734 1
= 29747 133
imp 29748 89
all 29749
imp 29750 89
+ 1127 1
= 29752 16734
imp 29753 89
all 29754
imp 29755 89
+ 16734 8
= 29757 133
spec 29754 8 3033
+ 1127 18
= 29760 15165
= 29760 17261
= 29760 1
+ 5 19266
+ 1 29764
+ 475 113
+ 17260 15127
= 1 29767
= 29767 1
+ 29505 15165
+ 29507 29431
= 29771 1
+ 1 19266
+ 5 29773
spec 32 19266 24729
+ 364 15165
+ 5 29776
+ 512 29431
+ 17 29778
= 29779 25
= 29778 1
+ 1 16734
+ 5 1127
= 29783 8
spec 11436 112 11437
refl 29782
law 29786
subst 29784 16734 19266 29785 29787
spec 11430 1 11431
spec 8268 112 29789
subst 29781 29782 29773 29788 29790
refl 29777
law 29792
subst 29780 29776 29773 29791 29793
+ 29507 1
+ 17 2750
= 29795 29796
spec 24413 364 24414
spec 29797 15165 29798
subst 29772 29777 29774 29794 29799
subst 29772 29774 29765 29775 29800
+ 29505 113
+ 29507 15127
= 29803 29795
refl 29802
law 29805
subst 29804 113 15165 29083 29806
+ 1 15127
= 29767 29808
refl 29766
law 29810
subst 29809 475 29505 29604 29811
subst 29769 29802 29770 29807 29812
subst 29769 29770 29765 29801 29813
subst 29768 29766 29765 29814 29811
+ 19266 13
+ 127 512
+ 29817 24458
= 29818 1
+ 1 29505
+ 112 29820
+ 5 29507
+ 127 29822
= 29823 1
+ 112 29505
+ 1 29825
+ 127 29507
+ 5 29827
= 29828 8
+ 127 25
= 29830 29417
spec 24869 5 24870
spec 29831 364 29832
refl 29826
law 29834
subst 29829 29825 29764 29833 29835
spec 19275 29505 24877
subst 29824 29826 29765 29836 29837
+ 364 13
+ 112 29839
+ 512 24458
+ 127 29841
= 29842 128
= 29841 1
+ 1 475
+ 5 17260
= 29846 8
refl 29845
law 29848
subst 29847 475 29505 29604 29849
spec 8268 5 29789
subst 29844 29845 29820 29850 29851
refl 29840
law 29853
subst 29843 29839 29820 29852 29854
+ 29817 1
+ 127 2750
= 29856 29857
+ 475 1
= 29859 24866
all 29860
spec 23 112 3033
spec 29861 364 29862
spec 29858 13 29863
subst 29819 29840 29821 29855 29864
subst 29819 29821 29765 29838 29865
+ 19266 8
+ 29817 18
= 29868 29856
refl 29867
law 29870
subst 29869 8 13 24672 29871
+ 1 18
= 29760 29873
refl 29757
law 29875
subst 29874 16734 19266 29785 29876
subst 29763 29867 29816 29872 29877
subst 29763 29816 29765 29866 29878
subst 29763 29765 29766 29815 29879
subst 29762 113 17 29496 29880
subst 29761 475 127 29486 29881
mp 29758 29759 29882
intro 29883
mp 29756 3033 29884
intro 29885
gen 29886
mp 116 3033 29887
intro 29888
dne 29889
mp 29751 3033 29890
intro 29891
gen 29892
mp 131 3033 29893
intro 29894
dne 29895
intro 29896
intro 29897
gen 29898
gen 29899
gen 29900
gen 29901
mp 145 29746 29902
intro 29903
= 19273 17
spec 9048 8 3033
+ 364 18
= 29907 1
= 29907 13
= 1 16334
subst 29910 15127 112 3033 22221
subst 3998 112 15127 29911 4000
+ 1 29431
+ 16334 5
= 1 29914
= 29914 1
+ 22384 5
= 29917 1
+ 5 15679
spec 32 127 24729
+ 17 475
= 29921 25
spec 8278 1 8279
refl 19274
law 29924
subst 29922 128 15679 29923 29925
+ 22384 1
+ 17 2882
= 29927 29928
spec 24413 127 24414
spec 29929 1 29930
subst 29918 19274 29919 29926 29931
subst 29918 29919 29913 29920 29932
= 29914 13
spec 8278 5 8279
refl 19289
law 29936
subst 29934 15127 29431 29935 29937
subst 29916 29440 29913 29933 29938
subst 29915 19289 29913 29939 29937
+ 127 13
+ 364 24458
= 29942 1
+ 5 16334
= 29944 8
refl 29808
law 29946
subst 29945 15127 29431 29935 29947
spec 8269 1 8270
spec 24868 5 29949
subst 29943 29808 29913 29948 29950
= 29907 2882
refl 19273
law 29953
subst 29952 8 13 24672 29954
subst 29908 29941 29913 29951 29955
subst 29908 29913 19289 29940 29956
subst 29909 15127 112 29912 29957
subst 29908 113 17 29496 29958
mp 29905 29906 29959
intro 29960
mp 9050 3033 29961
intro 29962
gen 29963
mp 116 3033 29964
intro 29965
dne 29966
mp 24004 3033 29967
intro 29968
gen 29969
mp 116 3033 29970
intro 29971
dne 29972
intro 29973
intro 29974
gen 29975
gen 29976
gen 29977
mp 126 29904 29978
intro 29979
= 15206 1
spec 106 0 3033
= 15208 1
subst 29983 5 1 3033 15212
mp 29981 29982 29984
intro 29985
intro 29986
gen 29987
gen 29988
mp 111 29980 29989
intro 29990
= 16397 193
spec 100 51 3033
= 1 6
subst 29994 193 216 16415 29230
subst 16401 216 193 29995 16399
mp 29992 29993 29996
intro 29997
gen 29998
mp 103 29991 29999
intro 30000
spec 95 1 3033
mp 3 30002 15384
intro 30003
gen 30004
mp 98 30001 30005
intro 30006
= 13818 1
spec 90 0 3033
mp 30008 30009 16405
intro 30010
gen 30011
mp 93 30007 30012
intro 30013
* 69 193
* 5 193
* 17 30016
= 30015 30017
imp 84 30018
all 30019
* 59 0
* 1 0
* 5 30022
= 30021 30023
ind 84
* 69 0
= 30026 1
= 17764 70
= 1 12575
mul0 1
law 30030
refl 30022
law 30032
subst 30029 30022 0 30031 30033
refl 12575
law 30035
subst 30028 0 30022 30034 30036
= 1 17764
mul0 5
law 30039
subst 30038 12575 0 30040 30036
subst 12263 12575 30023 30037 30041
mul0 59
law 30043
subst 30027 0 30023 30042 30044
mp 30024 30025 30045
* 348 6
= 30047 1
+ 82 69
+ 2564 348
= 30050 1
+ 83 69
+ 27478 348
= 30053 1
+ 59 5
* 17 30055
+ 69 17
* 112 30057
= 30058 238
= 1 1645
mulS 5 1
law 30061
refl 30016
law 30063
subst 30060 30016 30055 30062 30064
refl 30056
law 30066
subst 30059 30055 30016 30065 30067
= 1 30058
* 112 1441
+ 27478 238
= 30070 30071
spec 15191 59 15192
spec 30072 5 30073
subst 30069 30056 30052 30074 30067
subst 30054 30056 30017 30068 30075
= 30050 15178
refl 30049
law 30078
subst 30077 82 83 3033 30079
subst 30051 30052 30017 30076 30080
mulS 69 1
law 30082
subst 30048 30049 30017 30081 30083
intro 30084
gen 30085
mp 30020 30046 30086
gen 30087
gen 30088
mp 87 30014 30089
intro 30090
* 15134 5
= 30092 1
* 1 18
* 5 15134
= 30095 1
+ 11953 64
+ 11946 12160
= 30098 1
+ 70 64
+ 148 12160
= 30101 1500
spec 66 1 3033
spec 65 5 30103
refl 30100
law 30105
subst 30102 64 59 30104 30106
= 30098 15053
spec 65 17 30103
refl 30097
law 30110
subst 30108 11953 70 30109 30111
subst 30099 30100 77 30107 30112
* 5 113
+ 11946 59
= 30114 30115
spec 73 17 24552
spec 30116 5 30117
subst 30096 30097 77 30113 30118
* 15134 1
* 1 15134
= 30120 30121
spec 66 18 3033
spec 30122 1 30123
subst 30093 30094 77 30119 30124
gen 30125
gen 30126
gen 30127
mp 81 30091 30128
intro 30129
* 17 29254
* 17 193
+ 69 30132
= 30131 30133
imp 72 30134
all 30135
* 5 13818
+ 59 12575
= 30137 30138
ind 72
* 17 15206
= 30141 1
= 69 1
+ 59 0
+ 69 0
= 30145 1441
refl 30144
law 30147
subst 30146 0 12575 30041 30148
= 1 30145
add0 59
law 30151
subst 30150 30144 59 30152 30148
subst 30143 30144 30138 30149 30153
= 30141 70
refl 30137
law 30156
subst 30155 13818 1 16405 30157
subst 30142 59 30138 30154 30158
mp 30139 30140 30159
* 112 29268
= 30161 1
* 17 9
s 18
* 112 30164
= 30165 1
+ 68 17
* 112 18
+ 30168 112
= 30169 1
+ 71 17
+ 348 148
+ 30172 112
= 30173 1
+ 70 17
+ 69 30175
+ 148 112
+ 348 30177
= 30178 1453
* 112 6
= 1 30180
mulS 17 1
law 30182
refl 30132
law 30184
subst 30181 30132 30175 30183 30185
refl 30176
law 30187
subst 30179 30175 30132 30186 30188
+ 30172 1
+ 348 1500
= 30190 30191
+ 12300 1
+ 1514 8
= 30193 30194
all 30195
spec 23 69 3033
spec 30196 70 30197
spec 30192 17 30198
subst 30174 30176 30133 30189 30199
= 30169 15165
refl 30167
law 30202
subst 30201 68 71 3033 30203
subst 30170 30171 30133 30200 30204
mulS 17 8
law 30206
subst 30166 30167 30133 30205 30207
= 30161 238
addS 5 1
law 30210
refl 30131
law 30212
subst 30209 29254 9 30211 30213
subst 30162 30163 30133 30208 30214
intro 30215
gen 30216
mp 30136 30160 30217
gen 30218
gen 30219
mp 75 30130 30220
intro 30221
= 30016 28330
imp 65 30223
all 30224
= 30022 48
ind 65
= 12575 1
= 1 15386
spec 49 1 3033
refl 48
law 30231
subst 30229 48 0 30230 30232
subst 30228 0 48 30233 30031
mp 30226 30227 30234
= 1645 1
= 30057 1
+ 64 5
* 6 17
= 1 30239
spec 62 1 3033
spec 61 5 30241
refl 28330
law 30243
subst 30240 28330 30238 30242 30244
= 30057 42
refl 30055
law 30247
subst 30246 59 64 3033 30248
subst 30237 30238 28330 30245 30249
subst 30236 30055 28330 30250 30062
intro 30251
gen 30252
mp 30225 30235 30253
gen 30254
mp 67 30222 30255
intro 30256
* 6 193
+ 30016 193
= 30258 30259
imp 61 30260
all 30261
+ 30022 0
= 28448 30263
ind 61
= 28452 1
+ 12575 0
= 1 30267
add0 30022
law 30269
refl 30263
law 30271
subst 30268 30263 30022 30270 30272
subst 12263 30022 30263 30273 30034
subst 30266 0 30263 30274 28456
mp 30264 30265 30275
* 168 6
= 30277 1
+ 15585 168
= 30279 1
+ 60 6
+ 69 5
+ 30282 168
= 30283 1
+ 60 5
s 30285
+ 30282 17
s 30287
= 30288 1
+ 30055 1
s 30290
+ 30057 5
s 30292
= 30293 1
+ 30055 193
+ 30057 6
= 30296 29256
refl 30295
law 30298
subst 30297 30055 30016 30065 30299
= 1 30296
addS 30055 1
law 30302
subst 30301 30295 30291 30303 30299
subst 30294 30295 30259 30300 30304
= 30288 193
+ 30282 1
+ 1441 5
= 30307 30308
+ 445 1
+ 1453 5
= 30310 30311
all 30312
spec 29 59 3033
spec 30313 1 30314
spec 30309 5 30315
refl 30286
law 30317
subst 30306 30285 30290 30316 30318
subst 30289 30291 30259 30305 30319
addS 60 5
law 30321
subst 30284 30286 30259 30320 30322
= 30279 29260
subst 30324 58 60 3033 28574
subst 30280 30281 30259 30323 30325
mulS 6 1
law 30327
subst 30278 28572 30259 30326 30328
intro 30329
gen 30330
mp 30262 30276 30331
gen 30332
mp 63 30257 30333
intro 30334
* 51 193
= 30336 193
imp 56 30337
all 30338
* 51 0
= 30340 0
ind 56
mul0 51
law 30343
mp 30341 30342 30344
* 51 6
= 30346 1
+ 55 51
+ 719 51
= 30349 1
+ 55 0
s 30351
+ 719 0
s 30353
= 30354 1
s 55
= 720 193
refl 30356
law 30358
subst 30357 55 1 3033 30359
= 30354 193
add0 55
law 30362
refl 30352
law 30364
subst 30361 30351 55 30363 30365
subst 30355 30356 193 30360 30366
addS 55 0
law 30368
subst 30350 30352 193 30367 30369
mulS 51 1
law 30371
subst 30347 30348 193 30370 30372
intro 30373
gen 30374
mp 30339 30345 30375
mp 57 30335 30376
intro 30377
= 24500 1
+ 30022 1
+ 12575 5
= 30381 1
= 30381 13
refl 30380
law 30384
subst 30383 30022 0 30031 30385
subst 30382 2 1 15384 30386
mulS 1 0
law 30388
subst 30379 30380 1 30387 30389
gen 30390
mp 54 30378 30391
intro 30392
* 0 193
= 30394 0
imp 49 30395
all 30396
* 0 0
= 30398 0
ind 49
mul0 0
law 30401
mp 30399 30400 30402
* 0 6
= 30404 1
+ 48 0
+ 15386 0
= 30407 1
add0 48
law 30409
subst 30408 48 0 3033 30410
mulS 0 1
law 30412
subst 30405 30406 0 30411 30413
intro 30414
gen 30415
mp 30397 30403 30416
mp 50 30393 30417
intro 30418
= 113 25
imp 30420 12298
= 128 8
imp 30422 3806
all 30423
spec 40 17 3033
spec 30424 5 30425
spec 30421 1 30426
= 135 1
= 29314 1
spec 14 5 16398
subst 30429 13 8 30430 3033
subst 30428 42 8 30431 29350
mp 36 30427 30432
intro 30433
gen 30434
gen 30435
gen 30436
mp 47 30419 30437
intro 30438
+ 17 193
= 30440 29254
imp 30441 37
imp 38 30442
all 30443
= 15206 13818
imp 30445 104
ind 38
subst 29983 13818 1 16405 3033
subst 1609 15206 1 30448 29273
intro 30449
mp 30446 30447 30450
= 29310 9
inj 25 8
law 30453
+ 112 6
= 30455 1
subst 30456 29254 9 30211 3033
= 1 30455
addS 17 1
law 30459
refl 30440
law 30461
subst 30458 30440 29310 30460 30462
subst 29312 30440 9 30457 30463
mp 30452 30454 30464
mp 36 3033 30465
intro 30466
intro 30467
gen 30468
mp 30444 30451 30469
gen 30470
gen 30471
mp 41 30439 30472
intro 30473
+ 112 18
= 30475 1
+ 15134 5
= 30477 1
+ 24458 1
+ 17 112
+ 30480 1
= 30481 25125
spec 24413 17 24414
spec 30482 1 30483
= 30477 13
spec 15166 5 15167
refl 19
law 30487
subst 30485 18 24458 30486 30488
subst 30478 30479 31 30484 30489
= 1 30477
+ 15134 1
= 30492 25124
spec 19291 5 19292
spec 30493 1 30494
subst 30491 19 20 30495 30488
subst 30476 19 31 30490 30496
gen 30497
gen 30498
gen 30499
mp 35 30474 30500
intro 30501
+ 17 13
+ 135 17
= 1 30504
spec 19291 1 19292
spec 24412 5 30506
refl 26
law 30508
subst 30505 26 30503 30507 30509
= 30475 113
refl 20
law 30512
subst 30511 8 13 24672 30513
subst 30476 30503 26 30510 30514
subst 30478 20 26 30515 30495
gen 30516
gen 30517
gen 30518
mp 30 30502 30519
intro 30520
+ 18 193
+ 17 29254
= 30522 30523
imp 21 30524
all 30525
+ 8 0
+ 5 13818
= 30527 30528
ind 21
+ 18 0
= 30531 1
= 18 25
= 1 15206
refl 13818
law 30535
subst 30534 13818 1 16405 30536
refl 8
law 30538
subst 30533 1 13818 30537 30539
add0 8
law 30541
subst 30532 8 30528 30540 30542
mp 30529 30530 30543
+ 15134 6
= 30545 1
s 19
s 30477
= 30548 1
s 20
s 30475
= 30551 1
+ 17 9
+ 112 30164
= 30554 113
= 1 29268
subst 30556 29254 9 30211 29284
refl 30553
law 30558
subst 30555 9 29254 30557 30559
= 1 30554
addS 17 8
law 30562
subst 30561 30553 30550 30563 30559
subst 30552 30553 30523 30560 30564
= 30548 193
refl 30547
law 30567
subst 30566 19 20 3033 30568
subst 30549 30550 30523 30565 30569
addS 18 1
law 30571
subst 30546 30547 30523 30570 30572
intro 30573
gen 30574
mp 30526 30544 30575
gen 30576
gen 30577
mp 24 30521 30578
intro 30579
= 29254 26850
imp 14 30581
all 30582
= 13818 2
ind 14
+ 0 5
= 1 30586
refl 2
law 30588
subst 30587 2 1 15384 30589
subst 29981 1 2 30590 16405
mp 30584 30585 30591
= 30164 1
s 13
= 1 26853
spec 11 1 3033
spec 10 5 30596
subst 30595 26850 30594 30597 26883
= 30164 193
refl 9
law 30600
subst 30599 8 13 3033 30601
subst 30593 30594 26850 30598 30602
subst 29269 9 26850 30603 30211
intro 30604
gen 30605
mp 30583 30592 30606
gen 30607
mp 16 30580 30608
intro 30609
+ 6 193
s 29254
= 30611 30612
imp 10 30613
all 30614
+ 193 0
= 30616 16402
ind 10
+ 6 0
= 30619 1
subst 29208 1 13818 30537 29230
add0 193
law 30622
subst 30620 193 16402 30621 30623
mp 30617 30618 30624
+ 168 6
= 30626 1
s 7
s 26856
= 30629 1
s 9
s 30164
= 30632 193
refl 30631
law 30634
subst 30633 9 29254 30557 30635
= 30629 193
refl 30628
law 30638
subst 30637 7 9 3033 30639
subst 30630 30631 30612 30636 30640
addS 6 1
law 30642
subst 30627 30628 30612 30641 30643
intro 30644
gen 30645
mp 30615 30625 30646
gen 30647
mp 12 30610 30648
intro 30649
+ 0 193
= 30651 193
imp 3 30652
all 30653
+ 0 0
= 30655 0
ind 3
add0 0
law 30658
mp 30656 30657 30659
+ 0 6
= 30661 1
s 2
s 30586
= 30664 193
refl 30663
law 30666
subst 30665 2 1 3033 30667
addS 0 1
law 30669
subst 30662 30663 193 30668 30670
intro 30671
gen 30672
mp 30654 30660 30673
mp 4 30650 30674"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 5 result11
    (link Peanis.Theory.pa target part11.rest 3 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 2 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 1 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 + n9) = n1) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n8) * n7))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n8) + n15) = n1) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n8) * n7))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 = (n12 * n12)) → ((((((∀ n15 : Nat, ((((Nat.succ n0) + n15) = n12) → False)) → False) → (((n13 = n0) → ((n14 = 0) → False)) → False)) → ((((∀ n15 : Nat, (((n12 + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n12) → False)) → False) → (((n13 = n10) → ((n14 = ((Nat.succ (Nat.succ 0)) * n11)) → False)) → False)) → ((((∀ n15 : Nat, (((n12 + n15) = n10) → False)) → False) → ((((((n12 = 0) → (n13 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n12) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n12) → False)) → False) → ((((n12 * n13) + n15) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((n14 = (Nat.succ ((Nat.succ (Nat.succ 0)) * n11))) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False))))))))))) → (∀ n8 : Nat, (((∀ n9 : Nat, (((n8 + n9) = n1) → False)) → False) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n8) * n7))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n9) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n9)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n9))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n13 : Nat, ((((Nat.succ n0) + n13) = n12) → False)) → False))) → (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n11) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n9)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n9))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n11) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n11)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n9)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n9))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n12 = 0) → (n10 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n12) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n12) → False)) → False) → ((((n12 * n10) + n14) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n14 : Nat, (((n12 + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n0) + n14) = n13) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 + n9) = n1) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n8) * n7))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n8) + n15) = n1) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n8) * n7))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 = (n12 * n12)) → ((((((∀ n15 : Nat, (((n0 + n15) = n12) → False)) → False) → ((((((n0 = 0) → (n13 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n0) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n0) → False)) → False) → ((((n0 * n13) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((n14 = 0) → False)) → False)) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n12) → False)) → False) → (((n13 = n10) → ((n14 = (Nat.succ ((Nat.succ (Nat.succ 0)) * n11))) → False)) → False)) → ((((∀ n15 : Nat, (((n12 + n15) = n10) → False)) → False) → ((((((n12 = 0) → (n13 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n12) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n12) → False)) → False) → ((((n12 * n13) + n15) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((n14 = ((Nat.succ (Nat.succ 0)) * n11)) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False))))))))))) → (∀ n8 : Nat, (((∀ n9 : Nat, (((n8 + n9) = n1) → False)) → False) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n8) * n7))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n9) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n9)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n9))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n13 : Nat, ((((Nat.succ n0) + n13) = n12) → False)) → False))) → (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n11) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n9)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n9))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n11) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n11)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n9)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n9))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n0 = 0) → (n10 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n0) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → ((((n0 * n10) + n14) = n13) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, (((n0 + n14) = n13) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n0)) → ((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 + n9) = n1)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) ∧ (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n8) * n7))) + n11))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n8) + n15) = n1)) → ((((∃ n15 : Nat, (((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) ∧ (((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n8) * n7))) + n11)))))) → ((((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)))) ∧ (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n13)))) ∧ ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n14)))))) → ((n9 = (n12 * n12)) ∧ (((∃ n15 : Nat, (((Nat.succ n0) + n15) = n12)) → ((n13 = n0) ∧ (n14 = 0))) ∧ ((∃ n15 : Nat, ((n12 + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n10) + n15) = n12)) → ((n13 = n10) ∧ (n14 = ((Nat.succ (Nat.succ 0)) * n11)))) ∧ ((∃ n15 : Nat, ((n12 + n15) = n10)) → ((((n12 = 0) → (n13 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n12)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n12)) ∧ (((n12 * n13) + n15) = n10))))) ∧ (n14 = (Nat.succ ((Nat.succ (Nat.succ 0)) * n11))))))))))))))))))) → (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 + n9) = n1)) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) ∧ (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n8) * n7))) + n11)))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n9)) → ((∀ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n9)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n9))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)))))))) → (∃ n13 : Nat, (((Nat.succ n0) + n13) = n12)))) → (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n11)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n9)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n9))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n11) * n15))) + n12)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n11))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n9)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n9))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n15))) + n13)))))))) → ((((n12 = 0) → (n10 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n12)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n12)) ∧ (((n12 * n10) + n14) = n0))))) ∧ ((∃ n14 : Nat, ((n12 + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n0) + n14) = n13))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → ((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 + n9) = n1)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) ∧ (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n8) * n7))) + n11))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n8) + n15) = n1)) → ((((∃ n15 : Nat, (((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) ∧ (((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n8) * n7))) + n11)))))) → ((((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)))) ∧ (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n13)))) ∧ ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n14)))))) → ((n9 = (n12 * n12)) ∧ (((∃ n15 : Nat, ((n0 + n15) = n12)) → ((((n0 = 0) → (n13 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n0)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n0)) ∧ (((n0 * n13) + n15) = n12))))) ∧ (n14 = 0))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n10) + n15) = n12)) → ((n13 = n10) ∧ (n14 = (Nat.succ ((Nat.succ (Nat.succ 0)) * n11))))) ∧ ((∃ n15 : Nat, ((n12 + n15) = n10)) → ((((n12 = 0) → (n13 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n12)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n12)) ∧ (((n12 * n13) + n15) = n10))))) ∧ (n14 = ((Nat.succ (Nat.succ 0)) * n11)))))))))))))))))) → (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 + n9) = n1)) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) ∧ (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n8) * n7))) + n11)))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n9)) → ((∀ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n9)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n9))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)))))))) → (∃ n13 : Nat, (((Nat.succ n0) + n13) = n12)))) → (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n11)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n9)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n9))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n11) * n15))) + n12)))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n11))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n9)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n9))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n15))) + n13)))))))) → ((((n0 = 0) → (n10 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n0)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n0)) ∧ (((n0 * n10) + n14) = n13))))) ∧ ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, ((n0 + n14) = n13))))))))))))))))))))))))))))) :=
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
