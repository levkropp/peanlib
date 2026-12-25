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
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
= 11 4
imp 12 6
all 13
imp 14 6
* 4 2
v n2
= 16 17
imp 18 6
all 19
imp 20 6
= 2 1
imp 22 6
= 2 4
imp 23 24
imp 21 25
all 26
imp 27 6
imp 15 28
imp 29 6
imp 30 6
v n3
= 32 1
= 17 1
imp 33 34
imp 33 6
= 11 32
imp 37 6
all 38
imp 39 6
* 32 2
v n4
= 41 42
imp 43 6
all 44
imp 45 6
s 4
+ 47 2
= 48 42
imp 49 6
all 50
imp 51 6
v n5
= 16 53
imp 54 6
all 55
imp 56 6
imp 57 6
imp 52 58
imp 15 59
all 60
imp 61 6
imp 46 62
imp 63 6
imp 64 6
imp 40 65
imp 66 6
imp 36 67
imp 68 6
imp 35 69
imp 70 6
= 4 1
imp 33 72
= 11 17
imp 74 6
all 75
imp 76 6
* 17 2
= 78 42
imp 79 6
all 80
imp 81 6
= 48 32
imp 83 6
all 84
imp 85 6
imp 86 58
imp 15 87
all 88
imp 89 6
imp 82 90
imp 91 6
imp 92 6
imp 77 93
imp 94 6
imp 36 95
imp 96 6
imp 73 97
imp 98 6
= 4 0
= 2 0
imp 100 101
= 3 17
imp 103 6
all 104
imp 105 6
* 17 4
+ 107 2
= 108 42
imp 109 6
imp 86 110
imp 111 6
imp 112 6
all 113
imp 114 6
imp 106 115
imp 116 6
imp 102 117
imp 118 6
+ 32 2
= 120 4
imp 121 6
all 122
imp 123 6
imp 119 124
imp 99 125
imp 71 126
all 127
all 128
all 129
imp 31 130
imp 9 131
all 132"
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
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 7 17
imp 226 89
all 227
imp 228 89
imp 210 229
all 230
all 231
imp 196 89
imp 233 214
all 234
all 235
s 51
+ 237 1
= 238 17
imp 239 89
all 240
imp 241 89
= 70 122
imp 243 89
all 244
imp 245 89
= 238 5
imp 247 89
all 248
imp 249 89
= 7 122
imp 251 89
all 252
imp 253 89
= 59 137
imp 255 89
all 256
imp 257 89
imp 258 89
imp 254 259
imp 250 260
all 261
imp 262 89
imp 246 263
imp 264 89
imp 265 89
imp 242 266
imp 267 89
= 59 122
imp 269 89
all 270
imp 271 89
imp 229 259
imp 250 273
all 274
imp 275 89
imp 272 276
imp 277 89
imp 278 89
imp 250 279
imp 280 89
imp 281 114
imp 268 282
all 283
all 284
all 285
= 17 51
= 5 51
imp 287 288
imp 287 89
imp 290 268
imp 291 89
imp 289 292
imp 293 89
= 1 51
imp 287 295
imp 290 281
imp 297 89
imp 296 298
imp 299 89
imp 300 114
imp 294 301
all 302
all 303
all 304
= 59 17
imp 306 89
all 307
imp 308 89
imp 300 214
all 310
imp 309 311
imp 250 312
all 313
all 314
imp 288 295
imp 288 89
imp 272 89
imp 229 318
imp 250 319
all 320
imp 321 89
imp 309 322
imp 323 89
imp 324 89
imp 250 325
imp 326 89
imp 317 327
imp 328 89
imp 316 329
imp 330 89
imp 331 309
all 332
all 333
+ 51 1
= 335 5
imp 336 89
all 337
imp 338 89
imp 339 207
all 340
s 137
+ 342 1
v n5
s 344
= 343 345
imp 346 89
all 347
imp 348 89
* 342 5
+ 350 122
= 351 344
* 342 1
+ 353 17
= 354 344
imp 355 214
imp 352 356
imp 349 357
all 358
all 359
all 360
all 361
all 362
all 363
s 122
+ 365 1
= 366 344
imp 367 89
all 368
imp 369 89
* 137 122
+ 371 17
= 372 344
imp 373 89
imp 370 374
imp 375 89
= 7 344
imp 377 89
all 378
imp 379 89
* 137 5
+ 381 1
= 382 344
imp 383 89
imp 380 384
imp 385 89
= 122 5
= 17 1
imp 388 89
imp 387 389
imp 390 89
imp 386 391
imp 376 392
all 393
all 394
all 395
all 396
all 397
all 398
= 17 0
= 5 0
imp 400 401
= 335 122
imp 403 89
all 404
imp 405 89
= 7 137
imp 407 89
all 408
imp 409 89
* 122 17
+ 411 1
= 412 137
imp 413 89
imp 410 414
imp 415 89
imp 416 89
all 417
imp 418 89
imp 406 419
imp 420 89
imp 402 421
imp 422 89
imp 400 201
+ 158 1
= 425 137
imp 426 89
imp 410 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 406 432
imp 433 89
imp 424 434
imp 435 89
imp 436 114
imp 423 437
all 438
all 439
all 440
all 441
+ 69 1
= 443 122
imp 444 89
imp 254 445
imp 446 89
imp 447 423
all 448
all 449
all 450
all 451
= 335 6
imp 453 89
all 454
imp 455 89
all 456
imp 331 339
all 458
all 459
imp 401 201
= 335 17
imp 462 89
all 463
imp 464 89
imp 447 89
all 466
imp 467 89
imp 465 468
imp 469 89
imp 461 470
imp 471 89
imp 472 306
imp 294 473
all 474
all 475
all 476
= 70 5
imp 478 89
all 479
imp 480 89
imp 295 89
= 1 5
imp 482 483
imp 309 484
all 485
imp 486 89
imp 250 487
imp 488 89
imp 489 89
imp 197 490
imp 317 491
imp 481 492
all 493
all 494
imp 196 490
imp 242 496
imp 481 497
all 498
all 499
imp 483 89
imp 501 89
imp 482 502
imp 503 89
imp 504 89
imp 309 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 490 510
imp 250 511
all 512
= 48 5
imp 514 89
all 515
imp 516 89
imp 517 201
all 518
imp 401 89
imp 202 520
imp 481 521
all 522
all 523
= 25 69
imp 525 89
all 526
imp 527 89
imp 339 528
all 529
all 530
imp 202 118
imp 481 532
all 533
all 534
imp 229 89
imp 250 536
imp 537 89
imp 538 89
imp 309 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 490 544
imp 250 545
all 546
imp 309 89
imp 229 548
imp 250 549
all 550
imp 551 89
imp 250 552
imp 553 89
imp 489 554
imp 554 489
imp 556 89
imp 555 557
imp 558 89
all 559
* 122 1
= 561 17
imp 562 89
all 563
imp 564 89
= 561 5
imp 566 89
all 567
imp 568 89
imp 481 569
imp 565 570
all 571
all 572
all 573
imp 327 489
all 575
all 576
imp 331 489
all 578
imp 482 579
all 580
imp 183 118
all 582
all 583
imp 327 89
all 585
imp 586 89
imp 587 89
all 321
imp 588 589
all 590
imp 281 89
all 592
imp 593 89
imp 309 594
imp 250 595
all 596
all 597
imp 331 89
all 599
imp 600 89
all 601
imp 331 229
all 603
imp 490 604
imp 604 490
imp 606 89
imp 605 607
imp 608 89
imp 250 609
all 610
imp 472 118
imp 294 612
all 613
all 614
imp 490 615
imp 339 616
all 617
= 1 122
= 122 51
imp 620 288
imp 620 89
= 70 137
imp 623 89
all 624
imp 625 89
= 59 344
imp 627 89
all 628
imp 629 89
imp 630 89
imp 254 631
imp 250 632
all 633
imp 634 89
imp 626 635
imp 636 89
imp 637 89
imp 242 638
imp 639 89
imp 622 640
imp 641 89
imp 621 642
imp 643 89
imp 620 287
= 238 122
imp 646 89
all 647
imp 648 89
= 561 137
imp 650 89
all 651
imp 652 89
imp 410 631
imp 250 654
all 655
imp 656 89
imp 653 657
imp 658 89
imp 659 89
imp 649 660
imp 661 89
imp 622 662
imp 663 89
imp 645 664
imp 665 89
= 137 51
imp 667 620
imp 667 89
= 238 137
imp 670 89
all 671
imp 672 89
* 137 1
= 674 344
imp 675 89
all 676
imp 677 89
v n6
= 59 679
imp 680 89
all 681
imp 682 89
imp 683 89
imp 380 684
imp 250 685
all 686
imp 687 89
imp 678 688
imp 689 89
imp 690 89
imp 673 691
imp 692 89
imp 669 693
imp 694 89
imp 668 695
imp 696 89
imp 667 295
imp 229 684
imp 250 699
all 700
imp 701 89
imp 630 702
imp 703 89
imp 704 89
imp 250 705
imp 706 89
imp 669 707
imp 708 89
imp 698 709
imp 710 89
= 122 1
imp 711 712
imp 697 713
= 344 51
imp 715 288
imp 715 89
= 70 679
imp 718 89
all 719
imp 720 89
v n7
= 59 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 254 727
imp 250 728
all 729
imp 730 89
imp 721 731
imp 732 89
imp 733 89
imp 242 734
imp 735 89
imp 717 736
imp 737 89
imp 716 738
imp 739 89
imp 715 295
imp 229 727
imp 250 742
all 743
imp 744 89
imp 683 745
imp 746 89
imp 747 89
imp 250 748
imp 749 89
imp 717 750
imp 751 89
imp 741 752
imp 753 89
imp 754 114
imp 740 755
all 756
hyp
spec 304 122 758
spec 757 17 759
spec 714 5 760
mp 666 761 758
mp 644 762 758
refl 17
law 764
subst 619 17 5 763 765
= 443 137
imp 767 89
imp 254 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 465 773
imp 774 89
imp 461 775
imp 776 89
imp 667 287
= 561 344
imp 779 89
all 780
imp 781 89
imp 410 684
imp 250 783
all 784
imp 785 89
imp 782 786
imp 787 89
imp 788 89
imp 649 789
imp 790 89
imp 669 791
imp 792 89
imp 778 793
imp 794 89
= 425 344
imp 796 89
imp 410 797
imp 798 89
imp 799 89
all 800
imp 801 89
imp 406 802
imp 803 89
imp 424 804
imp 805 89
imp 806 131
imp 795 807
= 443 679
imp 809 89
imp 254 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 465 815
imp 816 89
imp 461 817
imp 818 89
imp 819 118
imp 740 820
all 821
= 1 137
imp 482 823
imp 630 824
all 825
imp 826 89
imp 673 827
imp 828 89
imp 829 89
= 335 137
imp 831 89
all 832
imp 833 89
spec 617 122 758
mp 834 835 758
mp 830 836 758
spec 822 5 837
spec 808 1 838
mp 644 839 758
mp 777 840 758
subst 214 5 17 766 841
intro 842
intro 843
intro 844
gen 845
gen 846
gen 847
intro 848
intro 849
gen 850
intro 851
imp 620 295
imp 229 631
imp 250 854
all 855
imp 856 89
imp 258 857
imp 858 89
imp 859 89
imp 250 860
imp 861 89
imp 622 862
imp 863 89
imp 853 864
imp 865 89
imp 866 214
imp 711 214
all 868
imp 258 869
imp 250 870
spec 314 17 758
spec 871 1 872
= 51 1
imp 874 89
imp 875 250
imp 339 876
spec 220 51 758
spec 877 1 878
= 0 1
imp 880 89
imp 881 339
imp 107 882
spec 220 0 758
spec 883 1 884
spec 107 1 758
mp 107 885 886
= 335 0
imp 888 89
all 889
imp 890 89
spec 191 0 758
= 69 1
* 5 0
mul0 5
law 895
= 69 70
refl 59
law 898
subst 897 1 0 758 899
subst 893 894 0 896 900
= 1 69
imp 436 243
imp 666 903
imp 667 288
= 70 344
imp 906 89
all 907
imp 908 89
imp 254 684
imp 250 910
all 911
imp 912 89
imp 909 913
imp 914 89
imp 915 89
imp 242 916
imp 917 89
imp 669 918
imp 919 89
imp 905 920
imp 921 89
= 443 344
imp 923 89
imp 254 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 465 929
imp 930 89
imp 461 931
imp 932 89
imp 933 255
imp 922 934
all 935
spec 476 17 758
spec 936 5 937
spec 904 1 938
mp 294 939 758
mp 472 940 758
subst 902 59 17 941 899
subst 712 59 0 901 942
subst 339 17 0 943 758
mp 891 892 944
intro 945
refl 0
law 947
subst 201 0 1 758 948
mp 201 946 949
intro 950
mp 881 887 951
mp 339 879 952
= 366 122
imp 954 89
all 955
imp 956 89
spec 191 17 758
* 5 51
* 17 51
= 960 1
= 960 70
refl 1
law 963
subst 483 1 51 758 964
refl 959
law 966
subst 962 51 1 965 967
subst 961 59 17 941 968
= 1 960
spec 53 5 758
subst 970 959 5 971 967
subst 388 959 17 969 972
imp 866 410
imp 482 619
imp 258 975
all 976
imp 977 89
imp 649 978
imp 979 89
imp 980 89
all 974
imp 981 982
imp 982 981
imp 984 89
imp 983 985
spec 610 17 758
= 51 17
imp 988 89
spec 877 17 878
mp 406 990 758
refl 51
law 992
subst 295 51 17 758 993
mp 287 758 994
intro 995
mp 989 991 996
mp 649 987 997
mp 983 758 758
intro 999
intro 1000
mp 986 998 1001
intro 1002
dne 1003
mp 981 1004 758
spec 974 5 1005
mp 294 1006 758
subst 410 5 17 973 1007
mp 957 958 1008
intro 1009
subst 295 51 1 758 993
mp 295 1010 1011
intro 1012
mp 875 953 1013
mp 250 873 1014
= 64 17
spec 270 5 758
* 5 17
= 1018 1
* 1 17
= 70 1020
spec 66 5 758
spec 1021 1 1022
subst 902 59 64 1023 899
subst 1019 59 17 941 1024
mp 1016 1017 1025
intro 1026
mp 272 1015 1027
spec 867 5 1028
mp 294 1029 758
mp 118 758 1030
intro 1031
imp 388 131
spec 120 5 758
spec 1033 1 1034
subst 388 51 1 965 758
mp 114 1035 1036
intro 1037
* 51 5
= 1039 1
subst 893 17 51 758 941
= 1039 64
= 1 17
refl 5
law 1044
subst 1043 5 51 758 1045
refl 55
law 1047
subst 1042 51 5 1046 1048
subst 1040 59 51 1041 1049
= 1 1039
spec 56 1 758
subst 1051 55 1 1052 1048
subst 114 55 51 1050 1053
mp 295 1038 1054
intro 1055
mp 289 758 758
intro 1057
intro 1058
mp 293 758 1059
intro 1060
dne 1061
mp 287 1062 758
mp 288 1056 1063
mp 118 758 1064
intro 1065
mp 290 1032 1066
intro 1067
dne 1068
intro 1069
intro 1070
gen 1071
gen 1072
intro 1073
intro 1074
gen 1075
mp 618 852 1076
intro 1077
spec 220 1 758
spec 219 5 1079
= 8 122
imp 1081 89
all 1082
imp 1083 89
imp 300 1084
= 70 17
imp 1086 89
all 1087
imp 1088 89
all 867
imp 272 1090
imp 250 1091
spec 314 5 758
spec 1092 5 1093
mp 242 1094 758
spec 92 5 758
mp 1089 1095 1096
spec 1085 1 1097
mp 331 1098 758
mp 214 1080 1099
imp 482 1043
imp 272 1101
all 1102
imp 1103 89
imp 242 1104
imp 1105 89
imp 300 489
spec 580 5 758
= 238 51
imp 1109 89
all 1110
imp 1111 89
spec 191 51 758
subst 250 5 51 758 758
mp 1112 1113 1114
intro 1115
mp 317 1108 1116
spec 1107 1 1117
mp 331 1118 758
subst 489 1 5 758 1119
mp 1106 758 1120
intro 1121
mp 501 1100 1122
intro 1123
gen 1124
intro 1125
mp 605 758 1126
spec 601 1 758
imp 1106 89
spec 499 1 758
spec 498 5 1130
imp 300 272
spec 333 5 758
spec 1132 1 1133
mp 331 1134 758
mp 309 1131 1135
mp 328 758 758
intro 1137
intro 1138
mp 330 758 1139
intro 1140
dne 1141
mp 317 1142 1116
mp 250 758 758
intro 1144
intro 1145
mp 326 1143 1146
intro 1147
dne 1148
mp 250 1136 1149
imp 300 254
spec 1151 1 758
mp 331 1152 758
mp 229 1150 1153
mp 1129 758 1154
intro 1155
gen 1156
mp 600 1128 1157
intro 1158
dne 1159
intro 1160
mp 606 1127 1161
intro 1162
intro 1163
gen 1164
mp 611 1078 1165
intro 1166
spec 597 1 758
spec 596 1 1168
mp 201 758 949
intro 1170
mp 881 887 1171
mp 339 879 1172
mp 295 758 1011
intro 1174
mp 875 1173 1175
mp 250 1169 1176
spec 92 1 758
mp 92 1177 1178
imp 300 89
all 1180
imp 1181 89
spec 1180 1 758
mp 288 758 758
intro 1184
dne 1185
intro 1186
mp 316 758 1187
intro 758
mp 328 1188 1189
intro 1190
mp 331 1183 1191
intro 1192
mp 1182 758 1193
intro 1194
gen 1195
mp 586 1179 1196
intro 1197
dne 1198
mp 601 758 1199
intro 1200
* 237 1
= 1202 5
imp 1203 89
all 1204
imp 1205 89
= 238 237
imp 1207 89
all 1208
imp 1209 89
spec 596 237 1168
spec 102 237 758
mp 1210 1211 1212
subst 483 1 0 758 964
* 237 0
= 1215 0
= 1202 0
imp 1217 89
spec 1218 0 758
= 1215 1
+ 51 51
* 1221 0
mul0 1221
law 1223
* 1 0
= 1215 1225
= 1 1221
= 1221 1
+ 51 0
s 1229
= 1230 203
add0 51
law 1232
refl 1230
law 1234
subst 1231 1229 51 1233 1235
addS 51 0
law 1237
subst 1228 1230 237 1236 1238
refl 1221
law 1240
subst 1227 1221 237 1239 1241
refl 1215
law 1243
subst 1226 237 1221 1242 1244
subst 1220 1222 0 1224 1245
mp 1216 1219 1246
intro 1247
subst 1206 0 1 1214 1248
mp 1206 1213 1249
mp 586 1250 1196
intro 1251
dne 1252
mp 601 758 1253
intro 1254
mp 202 1201 1255
intro 1256
dne 1257
mp 601 758 1258
intro 1259
= 51 51
imp 295 1261
= 7 51
imp 1263 89
all 1264
imp 1265 89
imp 1266 548
imp 250 1267
all 1268
imp 1269 89
imp 97 1270
imp 1271 89
imp 1272 89
imp 1112 1273
imp 1274 89
imp 482 1275
imp 1276 89
imp 1262 1277
imp 1278 89
spec 599 51 758
intro 993
mp 1262 758 1281
mp 295 758 758
intro 1283
dne 1284
intro 1285
mp 1276 1282 1286
intro 1287
mp 1279 1280 1288
intro 1289
mp 601 758 1290
intro 1291
mp 482 1260 1292
intro 1293
dne 1294
gen 1295
mp 602 1167 1296
intro 1297
= 7 6
imp 1299 89
all 1300
imp 1301 89
= 7 178
imp 1303 89
all 1304
imp 1305 89
imp 1306 318
imp 250 1307
imp 594 89
spec 590 5 758
mp 1309 1310 758
spec 275 203 1311
spec 1308 1 1312
mp 250 1313 758
spec 102 203 758
mp 1302 1314 1315
mp 309 1316 758
intro 1317
dne 1318
intro 1319
intro 1320
gen 1321
gen 1322
mp 598 1298 1323
intro 1324
all 1308
imp 321 1326
all 1327
= 7 0
imp 1329 89
all 1330
imp 1331 89
imp 1332 548
imp 250 1333
all 1334
ind 321
spec 191 1 758
= 179 0
imp 1338 89
all 1339
imp 1340 89
imp 107 196
imp 1341 1342
= 366 17
imp 1344 89
all 1345
imp 1346 89
= 366 5
imp 1348 89
all 1349
imp 1350 89
imp 118 1351
imp 1347 1352
all 1353
spec 135 203 758
spec 1354 0 1355
spec 1343 1 1356
mp 1332 1357 758
mp 107 1358 886
mp 190 1337 1359
intro 1360
intro 1361
intro 1362
gen 1363
mp 1335 1336 1364
imp 862 89
all 1366
imp 1367 89
spec 1366 5 758
spec 224 1 758
spec 223 5 1370
spec 583 1 758
spec 582 5 1372
mp 1306 1373 758
mp 214 1371 1374
spec 235 1 758
spec 234 5 1376
mp 536 1377 758
mp 118 1375 1378
subst 250 1 5 1379 758
mp 242 758 1380
subst 258 1 5 1379 758
mp 246 758 1382
mp 262 1383 758
intro 1384
mp 265 1381 1385
intro 1386
mp 268 1369 1387
intro 1388
mp 1368 758 1389
mp 89 758 1390
intro 1391
spec 261 1 758
mp 250 1393 758
mp 229 1394 758
mp 272 1395 758
mp 89 758 1396
intro 1397
mp 536 1392 1398
intro 1399
dne 1400
intro 1401
intro 1402
intro 1403
gen 1404
intro 1405
gen 1406
mp 1328 1365 1407
intro 1408
gen 1409
mp 591 1325 1410
intro 1411
+ 17 51
+ 1413 1
+ 5 51
= 1414 1415
imp 1416 89
all 1417
imp 1418 89
+ 137 5
+ 1420 1
= 1421 18
imp 1422 89
all 1423
imp 1424 89
= 138 17
imp 1426 89
all 1427
imp 1428 89
imp 1425 1429
all 1430
spec 176 5 758
spec 1431 1 1432
spec 174 51 1433
= 179 1415
imp 1435 89
all 1436
imp 1437 89
= 1414 178
imp 1439 89
all 1440
imp 1441 89
+ 122 51
+ 1443 1
= 1444 365
imp 1445 89
all 1446
imp 1447 89
= 1444 5
imp 1449 89
all 1450
imp 1451 89
imp 1351 1452
imp 1448 1453
+ 1 51
+ 137 51
+ 1456 1
= 1457 17
imp 1458 89
all 1459
imp 1460 89
= 1457 5
imp 1462 89
all 1463
imp 1464 89
imp 118 1465
imp 1461 1466
all 1467
spec 135 1415 758
spec 1468 6 1469
spec 1454 1455 1470
= 1415 6
= 1413 1
imp 1473 1452
spec 120 1415 758
spec 1474 6 1475
+ 51 5
= 1 178
= 178 1
= 25 42
spec 15 5 758
spec 1480 51 1481
= 1 1413
+ 5 0
s 1484
+ 17 0
s 1486
= 1487 203
add0 5
law 1489
refl 1485
law 1491
subst 1488 1484 5 1490 1492
addS 5 0
law 1494
subst 1473 1485 6 1493 1495
refl 1415
law 1497
subst 1483 1415 6 1496 1498
subst 1479 1415 1477 1482 1499
refl 6
law 1501
subst 1478 6 1477 1500 1502
subst 1473 1477 6 1503 1482
mp 1472 1476 1504
mp 1442 1471 1505
= 7 1415
imp 1507 89
all 1508
imp 1509 89
= 366 178
imp 1511 89
all 1512
imp 1513 89
imp 196 1351
imp 1514 1515
= 343 17
imp 1517 89
all 1518
imp 1519 89
= 343 5
imp 1521 89
all 1522
imp 1523 89
imp 118 1524
imp 1520 1525
all 1526
spec 135 6 758
spec 1527 203 1528
spec 1516 1455 1529
mp 183 1530 758
= 203 1455
= 6 1
imp 1533 196
spec 120 203 758
spec 1534 1455 1535
= 1 1415
spec 15 1 758
spec 14 51 1538
refl 1455
law 1540
subst 1537 1455 335 1539 1541
= 1415 1
+ 1 0
s 1544
= 1485 203
add0 1
law 1547
refl 1545
law 1549
subst 1546 1544 1 1548 1550
addS 1 0
law 1552
subst 1543 1545 203 1551 1553
subst 1537 1455 203 1554 1541
subst 1533 1455 335 1539 1555
subst 1533 335 1455 1542 1556
mp 1532 1536 1557
mp 1510 1531 1558
mp 1438 1506 1559
mp 1419 1434 1560
intro 1561
gen 1562
gen 1563
mp 584 1412 1564
intro 1565
imp 281 489
spec 576 5 758
spec 1567 1 1568
mp 317 1142 758
mp 327 1569 1570
intro 1571
gen 1572
intro 1573
gen 1574
mp 581 1566 1575
intro 1576
spec 559 1 758
mp 556 758 758
intro 1579
intro 1580
mp 558 1578 1581
intro 1582
dne 1583
mp 265 758 758
intro 1585
intro 1586
mp 267 758 1587
intro 1588
dne 1589
mp 262 758 758
intro 1591
intro 1592
mp 264 1590 1593
intro 1594
dne 1595
spec 261 1 1596
mp 250 1597 758
mp 229 1598 758
imp 569 481
imp 246 1600
spec 573 1 758
spec 572 5 1602
spec 1601 17 1603
mp 309 1604 758
mp 246 1605 758
mp 272 1599 1606
intro 1607
intro 1608
intro 1609
gen 1610
mp 551 1144 1611
intro 1612
mp 554 1584 1613
intro 1614
mp 321 758 758
intro 1616
intro 1617
mp 323 758 1618
intro 1619
dne 1620
mp 321 1615 1621
intro 1622
mp 309 758 758
intro 1624
intro 1625
mp 323 758 1626
intro 1627
dne 1628
mp 309 1623 1629
intro 1630
mp 324 758 758
intro 1632
intro 1633
mp 326 758 1634
intro 1635
dne 1636
mp 324 1631 1637
intro 1638
mp 326 758 1146
intro 1640
dne 1641
mp 250 1639 1642
intro 1643
mp 327 1644 758
intro 1645
gen 1646
gen 1647
mp 577 1577 1648
intro 1649
= 674 17
imp 1651 89
all 1652
imp 1653 89
* 344 1
= 1655 122
imp 1656 89
all 1657
imp 1658 89
* 137 59
= 1660 17
spec 1657 59 758
* 344 69
= 1663 1
* 381 1
* 344 17
* 1666 5
= 1667 1
= 1667 64
refl 1665
law 1670
subst 1669 381 122 758 1671
subst 1668 561 17 758 1672
= 1 1667
* 1666 1
* 344 70
= 1675 1676
* 679 5
* 1678 1
* 679 59
= 1679 1680
all 1681
spec 86 137 758
spec 1682 5 1683
spec 1677 1 1684
subst 1674 1665 1660 1685 1671
subst 1664 1665 17 1673 1686
mp 1661 1662 1687
intro 1688
mp 1659 758 1689
intro 1690
gen 1691
mp 564 758 1692
intro 1693
dne 1694
mp 1654 758 1695
intro 1696
gen 1697
mp 564 758 1698
intro 1699
dne 1700
intro 1701
intro 1702
gen 1703
gen 1704
gen 1705
mp 574 1650 1706
intro 1707
mp 488 758 1146
intro 1709
dne 1710
mp 250 758 1711
mp 309 1131 758
mp 250 1713 758
mp 229 1714 758
mp 1106 1715 758
intro 1716
intro 1717
intro 1718
gen 1719
mp 551 1712 1720
intro 1721
intro 1722
mp 555 758 1723
spec 546 1 758
mp 250 1725 758
mp 490 1726 758
imp 254 318
imp 250 1728
spec 1729 1 758
mp 250 1730 758
mp 229 1731 758
mp 309 1732 758
intro 1733
mp 229 758 758
intro 1735
intro 1736
mp 537 758 1737
intro 1738
dne 1739
mp 229 1734 1740
intro 1741
mp 537 758 1146
intro 1743
dne 1744
mp 250 1742 1745
intro 1746
mp 538 758 758
intro 1748
intro 1749
mp 540 758 1750
intro 1751
dne 1752
mp 538 1747 1753
intro 1754
mp 540 758 1626
intro 1756
dne 1757
mp 309 1755 1758
intro 1759
mp 541 1760 758
mp 89 758 1761
intro 1762
gen 1763
mp 543 1727 1764
intro 1765
dne 1766
intro 1767
dne 1768
intro 1769
mp 551 758 758
intro 1771
intro 1772
mp 553 758 1773
intro 1774
dne 1775
mp 551 1770 1776
intro 1777
mp 553 758 1146
intro 1779
dne 1780
mp 250 1778 1781
intro 1782
mp 554 1783 758
intro 1784
mp 556 1724 1785
intro 1786
gen 1787
mp 560 1708 1788
intro 1789
spec 512 1 758
mp 250 1791 758
mp 490 1792 758
imp 254 89
imp 250 1794
imp 1795 89
imp 1796 89
imp 272 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
spec 1800 1 758
spec 523 1 758
spec 522 5 1804
mp 309 1805 758
= 0 5
imp 339 881
spec 199 0 758
spec 1808 5 1809
= 335 237
imp 1811 89
all 1812
imp 1813 89
imp 250 339
imp 1814 1815
imp 118 339
imp 465 1817
all 1818
spec 135 51 758
spec 1819 237 1820
spec 1816 5 1821
spec 112 51 758
mp 1814 1822 1823
mp 242 1824 758
mp 465 1810 1825
subst 1043 5 0 758 1045
mp 1807 1826 1827
intro 1828
mp 520 1806 1829
mp 201 1830 949
intro 1831
mp 881 887 1832
mp 339 879 1833
mp 875 1834 1175
mp 250 758 1835
spec 534 1 758
spec 533 5 1837
mp 309 1838 758
mp 520 1839 1829
mp 214 1080 1840
mp 501 1841 758
mp 229 1836 1842
intro 1843
mp 538 1624 1844
intro 1845
mp 541 1803 1846
intro 1847
intro 1848
mp 501 758 758
intro 1850
intro 1851
mp 503 758 1852
intro 1853
dne 1854
mp 501 1849 1855
intro 1856
mp 482 758 758
intro 1858
intro 1859
mp 503 758 1860
intro 1861
dne 1862
mp 482 1857 1863
intro 1864
mp 504 758 758
intro 1866
intro 1867
mp 506 758 1868
intro 1869
dne 1870
mp 504 1865 1871
intro 1872
mp 506 758 1626
intro 1874
dne 1875
mp 309 1873 1876
intro 1877
mp 507 1878 758
mp 1802 758 1879
intro 1880
gen 1881
mp 509 1793 1882
intro 1883
dne 1884
intro 1885
intro 1886
gen 1887
mp 547 1790 1888
intro 1889
= 425 17
imp 1891 89
all 1892
imp 1893 89
= 123 158
imp 1895 89
all 1896
imp 1897 89
= 138 156
imp 1899 89
all 1900
imp 1901 89
= 157 5
imp 1903 89
all 1904
imp 1905 89
= 138 5
imp 1907 89
all 1908
imp 1909 89
imp 1906 1910
imp 1902 1911
+ 344 1
= 1913 17
imp 1914 89
all 1915
imp 1916 89
= 1913 5
imp 1918 89
all 1919
imp 1920 89
imp 118 1921
imp 1917 1922
all 1923
spec 135 17 758
spec 1924 70 1925
spec 1912 5 1926
= 138 381
imp 1928 89
all 1929
imp 1930 89
imp 339 1931
spec 530 17 758
spec 1932 1 1933
mp 339 1934 1172
mp 1898 1927 1935
= 158 1
imp 1937 1906
spec 120 70 758
spec 1938 5 1939
mp 478 1940 758
mp 1894 1936 1941
intro 1942
* 17 0
mul0 17
law 1945
= 158 561
refl 70
law 1948
subst 1947 1 0 758 1949
subst 1937 1944 0 1946 1950
= 1 158
subst 1952 70 5 758 1949
subst 388 70 0 1951 1953
mp 401 758 1954
intro 1955
mp 202 1943 1956
mp 127 758 1957
intro 1958
gen 1959
mp 480 758 1960
intro 1961
dne 1962
intro 1963
intro 1964
gen 1965
gen 1966
mp 535 1890 1967
intro 1968
+ 960 1
= 1970 69
imp 1971 89
all 1972
imp 1973 89
= 25 960
imp 1975 89
all 1976
imp 1977 89
* 122 51
= 123 1979
imp 1980 89
all 1981
imp 1982 89
+ 1979 1
= 1984 5
imp 1985 89
all 1986
imp 1987 89
imp 1988 131
imp 1983 1989
imp 118 1910
imp 1429 1991
all 1992
spec 135 5 758
spec 1993 959 1994
spec 1990 59 1995
= 5 959
spec 1033 959 1034
mp 1997 1998 972
mp 1978 1996 1999
= 25 17
imp 2001 89
all 2002
imp 2003 89
= 123 122
imp 2005 89
all 2006
imp 2007 89
= 1984 158
imp 2009 89
all 2010
imp 2011 89
imp 339 2012
imp 2008 2013
= 138 137
imp 2015 89
all 2016
imp 2017 89
= 157 381
imp 2019 89
all 2020
imp 2021 89
imp 118 2022
imp 2018 2023
all 2024
= 1913 122
imp 2026 89
all 2027
imp 2028 89
+ 1666 1
= 2030 158
imp 2031 89
all 2032
imp 2033 89
imp 118 2034
imp 2029 2035
all 2036
all 2037
spec 167 5 758
spec 2038 5 2039
spec 2025 51 2040
spec 2014 1 2041
spec 102 5 758
mp 2004 2042 2043
mp 339 2044 758
mp 1974 2000 2045
intro 2046
gen 2047
gen 2048
mp 531 1969 2049
intro 2050
spec 518 1 758
subst 309 5 0 758 758
mp 517 2052 2053
mp 201 758 2054
intro 2055
intro 2056
intro 2057
gen 2058
gen 2059
mp 524 2051 2060
intro 2061
spec 49 1 758
* 0 5
= 1 2064
refl 48
law 2066
subst 2065 48 5 758 2067
subst 388 48 0 2063 2068
mp 401 758 2069
intro 2070
gen 2071
mp 516 758 2072
intro 2073
dne 2074
intro 2075
gen 2076
mp 519 2062 2077
intro 2078
imp 1043 89
imp 2080 89
imp 482 2081
imp 2082 89
imp 2083 89
imp 272 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
spec 2087 1 758
mp 501 1858 758
intro 2091
mp 504 1624 2092
intro 2093
mp 507 2090 2094
intro 2095
mp 2089 758 2096
intro 2097
dne 2098
intro 2099
intro 2100
gen 2101
mp 486 1144 2102
intro 2103
mp 489 758 2104
intro 2105
dne 2106
intro 2107
intro 2108
gen 2109
mp 513 2079 2110
intro 2111
imp 389 490
imp 290 2113
imp 569 2114
spec 494 5 758
spec 2115 1 2116
mp 481 2117 758
= 51 5
imp 250 875
spec 199 51 758
spec 2120 5 2121
mp 242 2122 758
mp 2119 2123 1046
intro 2124
mp 317 2118 2125
imp 1351 389
spec 199 5 758
spec 2127 1 2128
mp 196 2129 758
mp 197 2126 2130
intro 2131
intro 2132
intro 2133
gen 2134
gen 2135
mp 500 2112 2136
intro 2137
mp 486 758 758
intro 2139
intro 2140
mp 488 758 2141
intro 2142
dne 2143
spec 485 5 2144
mp 481 2145 758
mp 317 2146 758
mp 114 758 2147
intro 2148
intro 2149
intro 2150
intro 2151
gen 2152
gen 2153
mp 495 2138 2154
intro 2155
imp 866 258
spec 333 17 758
spec 2157 5 2158
mp 294 2159 758
= 69 122
= 411 1
= 411 561
= 122 0
imp 2164 400
+ 371 1
= 2166 344
imp 2167 89
imp 380 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 834 2173
imp 2174 89
imp 2165 2175
imp 2176 89
imp 2164 201
imp 386 89
all 2179
imp 2180 89
imp 834 2181
imp 2182 89
imp 2178 2183
imp 2184 89
imp 2185 388
imp 2177 2186
= 137 0
imp 2188 401
= 335 344
imp 2190 89
all 2191
imp 2192 89
= 7 679
imp 2194 89
all 2195
imp 2196 89
= 2030 679
imp 2198 89
imp 2197 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2193 2204
imp 2205 89
imp 2189 2206
imp 2207 89
imp 2188 201
* 344 5
+ 2210 1
= 2211 679
imp 2212 89
imp 2197 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2193 2218
imp 2219 89
imp 2209 2220
imp 2221 89
imp 2222 114
imp 2208 2223
all 2224
= 412 722
imp 2226 89
imp 410 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 406 2232
imp 2233 89
imp 402 2234
imp 2235 89
= 425 722
imp 2237 89
imp 410 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 406 2243
imp 2244 89
imp 424 2245
imp 2246 89
imp 2247 114
imp 2236 2248
all 2249
all 2250
spec 441 122 758
spec 2251 17 2252
spec 2225 5 2253
spec 2187 1 2254
mp 423 2255 758
+ 70 0
= 2257 122
imp 2258 89
imp 406 2259
imp 2260 89
imp 2164 401
= 157 344
imp 2263 89
imp 380 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 834 2269
imp 2270 89
imp 2262 2271
imp 2272 89
imp 429 2273
imp 386 2208
all 2275
imp 812 2236
all 2277
all 2278
spec 451 122 758
spec 2279 17 2280
spec 2276 1 2281
spec 2274 0 2282
imp 711 339
spec 459 122 758
spec 2284 17 2285
mp 666 2286 758
mp 406 758 2287
+ 158 0
= 2289 1
* 1 122
= 561 2291
spec 66 17 758
spec 2292 1 2293
subst 1952 70 1020 2294 1949
+ 1020 0
add0 1020
law 2297
= 2289 1544
refl 2257
law 2300
subst 2299 70 1020 2294 2301
subst 2290 2296 1020 2298 2302
subst 2290 1020 70 2295 2303
subst 2290 70 122 758 2304
mp 2258 2288 2305
intro 2306
mp 2261 2283 2307
mp 436 2256 2308
refl 69
law 2310
subst 2163 5 1 2309 2311
subst 2162 70 122 758 2312
mp 2161 758 2313
intro 2314
gen 2315
mp 245 2160 2316
intro 2317
dne 2318
intro 2319
intro 2320
gen 2321
gen 2322
gen 2323
mp 477 2156 2324
intro 2325
spec 1816 1 1821
= 2 51
imp 2328 89
all 2329
imp 2330 89
imp 107 456
spec 185 0 758
spec 2332 51 2333
spec 107 51 758
mp 2331 2334 2335
mp 1814 2327 2336
mp 326 1570 1146
intro 2338
dne 2339
mp 250 2337 2340
mp 339 758 2341
intro 2342
mp 316 758 758
intro 2344
intro 2345
mp 330 758 2346
intro 2347
dne 2348
mp 288 2349 758
subst 483 1 51 2350 964
spec 456 0 758
subst 339 51 1 2351 2352
mp 339 758 2353
intro 2354
mp 317 2343 2355
intro 2356
dne 2357
intro 2358
gen 2359
gen 2360
mp 460 2326 2361
intro 2362
spec 2332 1 2333
mp 107 2364 886
gen 2365
mp 457 2363 2366
intro 2367
= 0 17
spec 1808 17 1809
= 335 178
imp 2371 89
all 2372
imp 2373 89
imp 196 339
imp 2374 2375
spec 1819 203 1820
spec 2376 17 2377
mp 456 2378 2365
mp 254 758 758
intro 2380
intro 2381
mp 446 758 2382
intro 2383
dne 2384
mp 254 2379 2385
mp 406 2370 2386
subst 619 17 0 758 765
mp 2369 2387 2388
intro 2389
dne 2390
intro 2391
mp 402 758 2392
spec 417 1 758
mp 447 2394 758
intro 2395
intro 2396
mp 420 2393 2397
intro 2398
intro 2399
gen 2400
gen 2401
gen 2402
gen 2403
mp 452 2368 2404
intro 2405
imp 400 89
mp 420 758 758
intro 2408
intro 2409
mp 422 758 2410
intro 2411
dne 2412
imp 2369 89
= 2 122
imp 2415 89
all 2416
imp 2417 89
spec 883 17 884
spec 107 17 758
mp 2418 2419 2420
subst 201 0 17 758 948
mp 400 758 2422
intro 2423
mp 2414 2421 2424
mp 406 2413 2425
mp 2270 758 758
intro 2427
intro 2428
mp 2272 758 2429
intro 2430
dne 2431
= 0 122
imp 2433 89
= 2 137
imp 2435 89
all 2436
imp 2437 89
spec 883 122 884
spec 107 122 758
mp 2438 2439 2440
subst 201 0 122 758 948
mp 2164 758 2442
intro 2443
mp 2434 2441 2444
mp 834 2432 2445
= 122 17
imp 2447 197
= 179 344
imp 2449 89
all 2450
imp 2451 89
+ 371 5
= 2453 344
imp 2454 89
imp 2452 2455
imp 2456 89
= 366 679
imp 2458 89
all 2459
imp 2460 89
* 344 137
+ 2462 17
= 2463 679
imp 2464 89
imp 2461 2465
imp 2466 89
* 344 122
+ 2468 1
= 2469 679
imp 2470 89
imp 2197 2471
imp 2472 89
= 137 122
imp 2474 389
imp 2475 89
imp 2473 2476
imp 2467 2477
= 343 722
imp 2479 89
all 2480
imp 2481 89
* 679 344
+ 2483 122
= 2484 722
imp 2485 89
imp 2482 2486
imp 2487 89
= 7 722
imp 2489 89
all 2490
imp 2491 89
+ 1678 1
= 2493 722
imp 2494 89
imp 2492 2495
imp 2496 89
= 344 5
imp 712 89
imp 2498 2499
imp 2500 89
imp 2497 2501
imp 2488 2502
all 2503
v n8
= 366 2505
imp 2506 89
all 2507
imp 2508 89
* 722 679
+ 2510 17
= 2511 2505
imp 2512 89
imp 2509 2513
imp 2514 89
= 7 2505
imp 2516 89
all 2517
imp 2518 89
* 722 5
+ 2520 1
= 2521 2505
imp 2522 89
imp 2519 2523
imp 2524 89
= 679 5
imp 2526 389
imp 2527 89
imp 2525 2528
imp 2515 2529
all 2530
all 2531
v n9
= 366 2533
imp 2534 89
all 2535
imp 2536 89
* 2505 122
+ 2538 17
= 2539 2533
imp 2540 89
imp 2537 2541
imp 2542 89
= 7 2533
imp 2544 89
all 2545
imp 2546 89
* 2505 5
+ 2548 1
= 2549 2533
imp 2550 89
imp 2547 2551
imp 2552 89
imp 2553 391
imp 2543 2554
all 2555
all 2556
all 2557
v n10
= 372 2559
imp 2560 89
imp 370 2561
imp 2562 89
= 382 2559
imp 2564 89
imp 380 2565
imp 2566 89
imp 2567 391
imp 2563 2568
all 2569
all 2570
all 2571
all 2572
spec 398 344 758
spec 2573 137 2574
spec 2558 122 2575
spec 2532 5 2576
spec 2504 17 2577
spec 2478 1 2578
mp 2457 2579 758
mp 2266 2580 758
mp 2447 758 758
intro 2582
intro 2583
mp 2448 2581 2584
intro 2585
dne 2586
intro 2587
mp 2263 758 758
intro 2589
intro 2590
mp 2265 758 2591
intro 2592
dne 2593
mp 2263 2588 2594
intro 2595
mp 380 758 758
intro 2597
intro 2598
mp 2265 758 2599
intro 2600
dne 2601
mp 380 2596 2602
intro 2603
mp 2266 2604 758
mp 2447 758 2605
intro 2606
gen 2607
mp 2268 2446 2608
intro 2609
dne 2610
intro 2611
mp 413 758 758
intro 2613
intro 2614
mp 415 758 2615
intro 2616
dne 2617
mp 413 2612 2618
intro 2619
mp 410 758 758
intro 2621
intro 2622
mp 415 758 2623
intro 2624
dne 2625
mp 410 2620 2626
intro 2627
mp 416 2628 758
mp 37 758 2629
intro 2630
gen 2631
mp 418 2426 2632
intro 2633
dne 2634
mp 114 758 2635
intro 2636
mp 424 758 758
intro 2638
intro 2639
mp 435 758 2640
intro 2641
dne 2642
mp 400 2643 758
subst 483 1 0 2644 964
mp 402 758 758
intro 2646
intro 2647
mp 422 758 2648
intro 2649
dne 2650
mp 400 2651 758
subst 388 0 1 2645 2652
mp 114 758 2653
intro 2654
mp 2407 2637 2655
intro 2656
dne 2657
intro 2658
intro 2659
gen 2660
gen 2661
gen 2662
gen 2663
mp 442 2406 2664
intro 2665
= 344 203
imp 2667 89
all 2668
spec 340 137 758
= 335 365
imp 2671 89
all 2672
imp 2673 89
= 335 342
imp 2675 89
all 2676
imp 2677 89
imp 1524 339
imp 2678 2679
spec 1819 178 1820
spec 2680 137 2681
spec 2332 17 2333
mp 2418 2683 2420
mp 2674 2682 2684
mp 370 758 758
intro 2686
intro 2687
mp 375 758 2688
intro 2689
dne 2690
mp 370 2685 2691
mp 2193 2670 2692
= 137 17
imp 387 89
imp 2694 2695
imp 2696 89
= 343 6
imp 2698 89
all 2699
imp 2700 89
* 203 137
+ 2702 122
= 2703 679
imp 2704 89
imp 2701 2705
imp 2706 89
* 203 17
+ 2708 5
= 2709 679
imp 2710 89
imp 183 2711
imp 2712 89
= 123 344
imp 2714 89
all 2715
imp 2716 89
+ 679 1
= 2718 5
imp 2719 89
all 2720
imp 2721 89
= 8 679
imp 2723 89
all 2724
imp 2725 89
= 344 1
imp 2726 2727
imp 2722 2728
spec 224 137 758
spec 2729 17 2730
* 6 122
+ 2732 17
= 2733 722
+ 58 137
= 2735 722
= 8 137
imp 2737 89
all 2738
imp 2739 89
imp 2736 2740
imp 2734 2741
imp 1514 2742
= 343 365
imp 2744 89
all 2745
imp 2746 89
* 178 5
+ 2748 122
= 2749 2505
* 178 1
+ 2751 344
= 2752 2505
imp 2753 214
imp 2750 2754
imp 2747 2755
all 2756
+ 345 1
= 2758 342
imp 2759 89
all 2760
imp 2761 89
* 365 5
+ 2763 137
= 2764 2533
* 365 1
+ 2766 17
= 2767 2533
imp 2768 214
imp 2765 2769
imp 2762 2770
all 2771
all 2772
= 351 2559
= 354 2559
imp 2775 214
imp 2774 2776
imp 349 2777
all 2778
all 2779
all 2780
v n11
= 351 2782
= 354 2782
imp 2784 214
imp 2783 2785
imp 349 2786
all 2787
all 2788
all 2789
all 2790
spec 363 679 758
spec 2791 1 2792
spec 2781 5 2793
spec 2773 122 2794
spec 2757 17 2795
spec 2743 137 2796
mp 183 2797 758
mp 2710 2798 758
mp 2704 2799 758
mp 2029 2731 2800
= 2758 178
imp 2802 89
all 2803
imp 2804 89
* 6 344
+ 2806 137
= 2807 722
+ 58 17
= 2809 722
imp 2810 2726
imp 2808 2811
imp 2805 2812
s 679
+ 2814 1
= 2815 365
imp 2816 89
all 2817
imp 2818 89
+ 2748 344
= 2820 2505
+ 2751 122
= 2822 2505
imp 2823 214
imp 2821 2824
imp 2819 2825
all 2826
s 722
+ 2828 1
= 2829 342
imp 2830 89
all 2831
imp 2832 89
+ 2763 679
= 2834 2533
imp 2835 2769
imp 2833 2836
all 2837
all 2838
spec 2781 122 2793
spec 2839 5 2840
spec 2827 137 2841
spec 2813 17 2842
mp 2701 2843 758
mp 2704 2844 758
mp 2710 2845 758
mp 2717 2801 2846
mp 2694 758 2847
+ 2702 5
= 2703 2849
+ 1 137
= 2851 42
imp 2852 2694
+ 1 344
= 2854 13
imp 2855 2498
all 2856
spec 46 122 758
spec 2857 5 2858
spec 2853 2702 2859
= 2807 1
= 722 1
= 2733 2809
= 1 344
refl 137
law 2865
subst 2864 137 17 2847 2866
refl 2709
law 2868
subst 2863 17 137 2867 2869
= 1 2733
subst 2871 2709 679 758 2869
subst 2862 2709 2849 2870 2872
subst 2861 679 2849 2873 758
mp 2850 2860 2874
mp 387 2848 2875
intro 2876
intro 2877
mp 2710 758 758
intro 2879
intro 2880
mp 2712 758 2881
intro 2882
dne 2883
mp 2710 2878 2884
intro 2885
mp 183 758 758
intro 2887
intro 2888
mp 2712 758 2889
intro 2890
dne 2891
mp 183 2886 2892
intro 2893
+ 2291 17
= 2895 722
imp 2896 89
imp 1351 2897
imp 2898 89
subst 2899 344 203 758 758
mp 2713 2894 2900
intro 2901
mp 2704 758 758
intro 2903
intro 2904
mp 2706 758 2905
intro 2906
dne 2907
mp 2704 2902 2908
intro 2909
mp 2701 758 758
intro 2911
intro 2912
mp 2706 758 2913
intro 2914
dne 2915
mp 2701 2910 2916
intro 2917
= 2758 5
imp 2919 89
all 2920
imp 2921 89
* 1 344
+ 2923 137
= 2924 722
imp 2925 89
imp 2922 2926
imp 2927 89
subst 2928 344 203 758 758
mp 2707 2918 2929
mp 2697 758 2930
intro 2931
gen 2932
mp 2669 2693 2933
intro 2934
dne 2935
intro 2936
intro 2937
gen 2938
gen 2939
gen 2940
gen 2941
gen 2942
gen 2943
mp 399 2666 2944
intro 2945
* 345 17
+ 2947 137
s 2948
+ 2949 1
= 2950 2948
imp 2951 89
all 2952
imp 2953 89
spec 191 351 758
* 345 5
+ 2956 122
+ 2957 1
= 2958 2948
imp 2959 89
all 2960
imp 2961 89
= 2950 2957
imp 2963 89
all 2964
imp 2965 89
* 2814 122
+ 2967 344
s 2968
+ 2969 1
* 2814 17
+ 2971 137
= 2970 2972
imp 2973 89
all 2974
imp 2975 89
+ 2972 1
= 2977 5
imp 2978 89
all 2979
imp 2980 89
= 2970 5
imp 2982 89
all 2983
imp 2984 89
imp 2981 2985
imp 2976 2986
* 2828 137
+ 2988 679
s 2989
+ 2990 1
= 2991 17
imp 2992 89
all 2993
imp 2994 89
= 2991 5
imp 2996 89
all 2997
imp 2998 89
imp 118 2999
imp 2995 3000
all 3001
s 351
spec 135 3003 758
spec 3002 354 3004
spec 2987 351 3005
+ 2947 345
+ 3007 1
= 3008 2957
imp 3009 89
all 3010
imp 3011 89
= 2950 3007
imp 3013 89
all 3014
imp 3015 89
+ 2967 2814
= 2970 3017
imp 3018 89
all 3019
imp 3020 89
+ 3017 1
= 3022 5
imp 3023 89
all 3024
imp 3025 89
imp 3026 2985
imp 3021 3027
+ 350 342
spec 3002 3029 3004
spec 3028 354 3030
+ 2947 342
+ 3032 1
= 3033 3007
imp 3034 89
all 3035
imp 3036 89
= 2950 3032
imp 3038 89
all 3039
imp 3040 89
+ 2967 345
= 2970 3042
imp 3043 89
all 3044
imp 3045 89
+ 3042 1
= 3047 5
imp 3048 89
all 3049
imp 3050 89
imp 3051 2985
imp 3046 3052
+ 350 365
spec 3002 3054 3004
spec 3053 3029 3055
= 3003 3054
= 2949 1
imp 3058 2985
spec 120 3003 758
spec 3059 3054 3060
= 1 3032
addS 350 122
law 3063
refl 3054
law 3065
subst 3062 3054 3003 3064 3066
mp 3057 3061 3067
mp 3041 3056 3068
+ 2947 1
= 3070 2947
imp 3071 89
all 3072
imp 3073 89
+ 2967 1
= 3075 2967
imp 3076 89
all 3077
imp 3078 89
+ 2967 5
= 3047 3080
imp 3081 89
all 3082
imp 3083 89
imp 2922 3084
imp 3079 3085
+ 2988 1
= 3087 2988
imp 3088 89
all 3089
imp 3090 89
+ 2988 17
+ 3092 1
+ 2988 5
= 3093 3094
imp 3095 89
all 3096
imp 3097 89
imp 118 3098
imp 3091 3099
all 3100
s 2505
* 3102 344
+ 3103 1
= 3104 122
imp 3105 89
all 3106
imp 3107 89
+ 3103 17
+ 3109 1
= 3110 145
imp 3111 89
all 3112
imp 3113 89
imp 118 3114
imp 3108 3115
all 3116
all 3117
spec 154 350 758
spec 3118 350 3119
spec 3101 365 3120
spec 3086 342 3121
spec 102 350 758
mp 3074 3122 3123
mp 349 3124 758
mp 3037 3069 3125
mp 3016 3031 3126
+ 2956 1
= 3128 2957
imp 3129 89
all 3130
imp 3131 89
= 3008 2956
imp 3133 89
all 3134
imp 3135 89
= 3022 2971
imp 3137 89
all 3138
imp 3139 89
+ 2971 1
= 3141 5
imp 3142 89
all 3143
imp 3144 89
imp 3145 3026
imp 3140 3146
+ 2988 2828
+ 3148 1
= 3149 17
imp 3150 89
all 3151
imp 3152 89
= 3149 5
imp 3154 89
all 3155
imp 3156 89
imp 118 3157
imp 3153 3158
all 3159
spec 135 3029 758
spec 3160 353 3161
spec 3147 354 3162
* 345 178
+ 3164 1
= 3165 2956
imp 3166 89
all 3167
imp 3168 89
= 3008 3164
imp 3170 89
all 3171
imp 3172 89
* 2814 365
= 3022 3174
imp 3175 89
all 3176
imp 3177 89
+ 3174 1
= 3179 5
imp 3180 89
all 3181
imp 3182 89
imp 3183 3026
imp 3178 3184
* 342 6
spec 3160 3186 3161
spec 3185 353 3187
= 3029 3186
= 3007 1
imp 3190 3026
spec 120 3029 758
spec 3191 3186 3192
= 1 3164
mulS 342 5
law 3195
refl 3186
law 3197
subst 3194 3186 3029 3196 3198
mp 3189 3193 3199
mp 3173 3188 3200
= 2758 345
imp 3202 89
all 3203
imp 3204 89
= 2815 2814
imp 3206 89
all 3207
imp 3208 89
* 2814 5
= 3179 3210
imp 3211 89
all 3212
imp 3213 89
imp 1351 3214
imp 3209 3215
= 2829 2828
imp 3217 89
all 3218
imp 3219 89
* 2828 17
+ 3221 1
* 2828 5
= 3222 3223
imp 3224 89
all 3225
imp 3226 89
imp 118 3227
imp 3220 3228
all 3229
+ 3102 1
= 3231 122
imp 3232 89
all 3233
imp 3234 89
* 3102 17
+ 3236 1
= 3237 158
imp 3238 89
all 3239
imp 3240 89
imp 118 3241
imp 3235 3242
all 3243
all 3244
spec 167 342 758
spec 3245 342 3246
spec 3230 6 3247
spec 3216 1 3248
spec 102 342 758
mp 3205 3249 3250
mp 196 3251 758
mp 3169 3201 3252
mp 3136 3163 3253
= 354 354
spec 3130 17 758
refl 354
law 3257
mp 3255 3256 3258
intro 3259
mp 3132 3254 3260
mp 3012 3127 3261
mp 2966 3006 3262
= 354 351
= 2957 1
imp 3265 2981
spec 120 354 758
spec 3266 351 3267
= 1 2948
refl 351
law 3270
subst 3269 351 344 758 3271
subst 3265 344 351 3272 758
mp 3264 3268 3273
mp 2962 3263 3274
mp 2954 2955 3275
intro 3276
imp 214 89
spec 231 1 758
spec 230 5 3279
mp 3278 3280 758
mp 196 3277 3281
intro 3282
dne 3283
intro 3284
intro 3285
intro 3286
gen 3287
gen 3288
gen 3289
gen 3290
gen 3291
gen 3292
mp 364 2946 3293
intro 3294
spec 208 1 758
spec 1808 1 1809
mp 339 3297 758
mp 880 3298 1214
intro 3299
mp 202 3296 3300
intro 3301
gen 3302
mp 341 3295 3303
intro 3304
mp 326 1570 1634
intro 3306
dne 3307
mp 323 3308 1626
intro 3309
dne 3310
mp 309 758 3311
intro 3312
spec 97 5 758
subst 272 51 1 2351 3314
mp 309 758 3315
intro 3316
mp 317 3313 3317
intro 3318
dne 3319
intro 3320
gen 3321
gen 3322
mp 334 3305 3323
intro 3324
imp 1351 89
imp 3326 1084
spec 235 5 758
spec 3327 1 3328
mp 278 758 758
intro 3330
intro 3331
mp 280 758 3332
intro 3333
dne 3334
mp 275 758 758
intro 3336
intro 3337
mp 277 3335 3338
intro 3339
dne 3340
spec 274 5 3341
mp 242 3342 758
mp 196 3343 758
mp 246 3344 758
intro 3345
mp 297 758 758
intro 3347
intro 3348
mp 299 758 3349
intro 3350
dne 3351
mp 290 3352 758
mp 281 3346 3353
intro 3354
mp 233 3329 3355
mp 214 758 3356
intro 3357
mp 296 758 758
intro 3359
intro 3360
mp 299 758 3361
intro 3362
dne 3363
mp 287 3364 758
subst 483 1 51 3365 964
subst 1084 51 1 3366 1825
mp 214 758 3367
intro 3368
mp 290 3358 3369
intro 3370
dne 3371
intro 3372
gen 3373
intro 3374
intro 3375
gen 3376
gen 3377
mp 315 3325 3378
intro 3379
imp 862 388
imp 662 3381
imp 707 114
imp 918 3383
all 3384
spec 285 17 758
spec 3385 5 3386
spec 3382 1 3387
mp 291 758 758
intro 3389
intro 3390
mp 293 758 3391
intro 3392
dne 3393
mp 290 3394 758
mp 268 3388 3395
mp 281 3396 3353
mp 114 758 3397
intro 3398
subst 388 51 1 3366 1063
mp 114 758 3400
intro 3401
mp 290 3399 3402
intro 3403
dne 3404
intro 3405
intro 3406
gen 3407
gen 3408
gen 3409
mp 305 3380 3410
intro 3411
imp 1084 388
imp 131 3413
spec 224 5 758
spec 3414 1 3415
mp 118 3416 1378
mp 233 3329 758
mp 214 3417 3418
mp 114 758 3419
intro 3420
mp 280 758 1146
intro 3422
dne 3423
mp 250 1597 3424
mp 229 3425 758
mp 272 758 758
intro 3427
intro 3428
mp 277 3335 3429
intro 3430
dne 3431
mp 272 3426 3432
intro 3433
dne 3434
mp 114 758 3435
intro 3436
mp 536 3421 3437
intro 3438
dne 3439
mp 114 758 3440
intro 3441
mp 242 758 758
intro 3443
intro 3444
mp 267 758 3445
intro 3446
dne 3447
mp 242 3342 3448
mp 196 3449 758
mp 246 758 758
intro 3451
intro 3452
mp 264 1590 3453
intro 3454
dne 3455
mp 246 3450 3456
intro 3457
dne 3458
mp 114 758 3459
intro 3460
mp 233 3442 3461
intro 3462
dne 3463
intro 3464
intro 3465
gen 3466
gen 3467
gen 3468
mp 286 3412 3469
intro 3470
mp 196 758 3281
intro 3472
dne 3473
intro 3474
gen 3475
gen 3476
mp 236 3471 3477
intro 3478
imp 131 89
imp 3480 1084
spec 216 5 758
spec 3481 1 3482
mp 210 3483 758
mp 214 1080 3484
subst 483 1 5 758 964
mp 114 1035 3486
mp 118 758 3487
intro 3488
mp 501 3485 3489
intro 3490
gen 3491
gen 3492
mp 232 3479 3493
intro 3494
= 179 17
imp 3496 89
all 3497
imp 3498 89
spec 191 5 758
spec 1527 1 1528
spec 1353 5 3501
imp 389 1351
imp 131 3503
spec 220 5 758
spec 3504 1 3505
mp 118 3506 758
mp 197 3507 758
mp 196 3502 3508
mp 214 3509 758
mp 3499 3500 3510
intro 3511
dne 3512
intro 3513
intro 3514
gen 3515
gen 3516
mp 225 3495 3517
intro 3518
mp 202 3296 758
= 343 122
imp 3521 89
all 3522
imp 3523 89
spec 3522 1 758
+ 342 5
= 3526 1
= 1 143
refl 145
law 3529
subst 3528 145 17 758 3530
subst 619 17 145 3531 765
= 3526 138
subst 1043 5 203 758 1045
+ 1 122
+ 51 3535
+ 122 203
+ 137 6
= 1 3538
= 3538 1
+ 122 335
+ 137 1477
= 3542 1
+ 51 123
+ 51 1420
= 3545 335
= 138 2851
spec 15 122 758
spec 3547 1 3548
refl 3544
law 3550
subst 3546 123 3535 3549 3551
+ 137 335
+ 51 138
= 3553 3554
+ 344 8
+ 5 1913
= 3556 3557
all 3558
spec 34 122 758
spec 3559 51 3560
spec 3555 1 3561
subst 3543 3544 3536 3552 3562
= 3538 138
refl 3537
law 3565
subst 3564 203 335 1556 3566
subst 3540 3541 3536 3563 3567
subst 3539 3537 3536 3568 3566
+ 51 122
+ 3570 1
+ 51 137
+ 3572 5
= 3573 1
+ 3572 1
= 3575 3554
+ 1477 1
+ 51 8
= 3577 3578
all 3579
spec 23 51 758
spec 3580 122 3581
spec 3576 1 3582
subst 3574 3544 3536 3552 3583
= 3526 13
= 342 1
spec 3547 51 3548
= 1 1456
= 1456 1
+ 122 0
s 3590
+ 137 0
s 3592
= 3593 203
add0 122
law 3595
refl 3591
law 3597
subst 3594 3590 122 3596 3598
addS 122 0
law 3600
subst 3589 3591 365 3599 3601
refl 1443
law 3603
subst 3588 1443 365 3602 3604
subst 3586 1443 3570 3587 3605
refl 366
law 3607
subst 3585 365 3570 3606 3608
subst 3527 3571 3536 3584 3609
subst 3527 3536 3537 3569 3610
subst 3533 203 5 3534 3611
subst 3527 145 17 3532 3612
mp 1344 3525 3613
intro 3614
mp 3524 758 3615
intro 3616
gen 3617
mp 206 3520 3618
intro 3619
dne 3620
mp 1347 758 3621
intro 3622
= 122 123
= 1 3590
add0 17
law 3626
refl 1486
law 3628
subst 3625 1486 17 3627 3629
subst 3624 0 1 1214 3630
subst 712 25 5 758 3631
mp 37 758 3632
intro 3633
dne 3634
mp 1347 758 3635
intro 3636
mp 202 3623 3637
intro 3638
dne 3639
mp 1347 758 3640
intro 3641
gen 3642
mp 117 758 3643
intro 3644
dne 3645
intro 3646
intro 3647
gen 3648
gen 3649
mp 221 3519 3650
intro 3651
= 8 178
imp 3653 89
all 3654
imp 3655 89
imp 233 3656
all 3657
imp 216 3658
all 3659
imp 107 89
= 8 0
imp 3662 89
all 3663
imp 3664 89
imp 3661 3665
all 3666
ind 216
mp 107 758 886
intro 3669
dne 3670
intro 3671
gen 3672
mp 3667 3668 3673
= 25 365
imp 3675 89
all 3676
imp 3677 89
= 8 342
imp 3679 89
all 3680
imp 3681 89
spec 185 1 758
spec 184 17 3683
imp 1910 89
imp 3685 2740
spec 3686 1 758
imp 1910 2701
spec 185 17 758
spec 3688 1 3689
mp 131 3690 758
subst 1524 203 5 3534 3691
mp 1347 758 3692
intro 3693
mp 3480 3687 3694
mp 1084 3684 3695
subst 3682 203 5 3534 3696
mp 3678 758 3697
intro 3698
gen 3699
mp 206 3520 3700
intro 3701
dne 3702
mp 3656 758 3703
intro 3704
= 8 365
imp 3706 89
all 3707
imp 3708 89
spec 107 6 758
subst 3709 0 1 1214 3710
mp 3656 758 3711
intro 3712
mp 202 3705 3713
intro 3714
dne 3715
intro 3716
gen 3717
intro 3718
gen 3719
mp 3660 3674 3720
mp 217 3652 3721
intro 3722
= 203 0
imp 3724 89
= 6 203
imp 3726 89
all 3727
imp 3728 89
imp 3725 3729
imp 208 3730
all 3731
= 0 0
imp 3733 89
= 0 203
imp 3735 89
all 3736
imp 3737 89
imp 3734 3738
ind 208
mp 3733 758 948
intro 3741
dne 3742
intro 3743
mp 3739 3740 3744
= 203 203
spec 3727 1 758
refl 203
law 3748
mp 3746 3747 3749
intro 3750
intro 3751
intro 3752
gen 3753
mp 3732 3745 3754
mp 209 3723 3755
intro 3756
mp 196 3502 758
spec 120 1 758
spec 119 5 3759
subst 1043 5 1 758 1045
mp 483 3760 3761
mp 214 3758 3762
mp 3499 3500 3763
intro 3764
intro 3765
gen 3766
gen 3767
mp 200 3757 3768
intro 3769
nz 1
law 3771
+ 5 203
= 3773 1484
+ 1 6
= 3775 1544
= 6 0
imp 3776 3777
+ 1 178
= 3779 13
= 178 5
imp 3780 3781
all 3782
spec 46 203 758
spec 3783 0 3784
spec 3778 5 3785
+ 17 6
= 3787 1
+ 178 5
= 3789 1
= 1 1486
refl 1484
law 3792
subst 3791 1484 5 1490 3793
subst 3790 5 1484 3794 758
+ 51 13
= 1 3789
+ 51 17
+ 3798 5
= 3799 1
+ 51 18
= 3801 335
spec 1480 1 1481
refl 3578
law 3804
subst 3802 8 13 3803 3805
+ 3798 1
+ 51 25
= 3807 3808
spec 3580 5 3581
spec 3809 1 3810
subst 3800 3578 3796 3806 3811
= 3789 13
refl 7
law 3814
subst 3813 6 1477 1500 3815
subst 3790 3577 3796 3812 3816
subst 3797 7 3796 3817 3815
+ 5 335
+ 17 1477
= 3820 1
+ 17 335
= 3822 3808
+ 122 8
+ 5 123
= 3824 3825
all 3826
spec 34 5 758
spec 3827 51 3828
spec 3823 1 3829
subst 3821 3578 3796 3806 3830
= 3787 25
refl 3773
law 3833
subst 3832 203 335 1556 3834
subst 3788 3819 3796 3831 3835
subst 3788 3796 7 3818 3836
subst 3788 7 1484 3795 3837
mp 3774 3786 3838
mp 3724 3772 3839
mp 89 758 3840
intro 3841
gen 3842
mp 189 758 3843
intro 3844
dne 3845
intro 3846
gen 3847
mp 192 3770 3848
intro 3849
spec 1512 1 758
+ 365 5
= 3852 203
= 1 145
refl 25
law 3855
subst 3854 25 5 758 3856
subst 1043 5 25 3857 1045
= 3852 1
+ 51 42
s 25
s 145
= 1 3862
= 3862 1
+ 42 51
+ 5 122
+ 3866 51
= 3867 1
+ 1 3798
= 3819 3578
spec 34 1 758
spec 33 51 3871
spec 3870 17 3872
+ 1 1413
+ 5 1443
= 3875 8
= 123 3535
spec 15 17 758
spec 3877 51 3878
refl 3874
law 3880
subst 3876 1413 3798 3879 3881
+ 3866 1
= 3883 3825
spec 23 1 758
spec 22 17 3885
spec 3884 51 3886
subst 3868 3874 3869 3882 3887
subst 3868 3869 3860 3873 3888
s 42
= 1 3867
+ 42 0
s 3892
+ 3866 0
s 3894
= 3895 203
add0 42
law 3897
refl 3893
law 3899
subst 3896 3892 42 3898 3900
addS 42 0
law 3902
subst 3868 3893 3890 3901 3903
refl 3865
law 3905
subst 3891 3865 3890 3904 3906
= 3862 203
spec 3877 1 3878
refl 3861
law 3910
subst 3908 25 42 3909 3911
subst 3864 3890 3865 3907 3912
subst 3864 3865 3860 3889 3913
subst 3863 3861 3860 3914 3911
+ 3570 5
= 3916 1
+ 51 145
= 3918 335
refl 3808
law 3920
subst 3919 25 42 3909 3921
= 3571 3544
spec 3580 17 3581
spec 3923 1 3924
subst 3917 3808 3860 3922 3925
= 3852 13
= 365 1
= 1 1443
= 1443 1
= 3591 203
refl 1487
law 3932
subst 3931 1486 17 3627 3933
addS 17 0
law 3935
subst 3930 1487 178 3934 3936
refl 1413
law 3938
subst 3929 1413 178 3937 3939
subst 3928 1413 3798 3879 3940
refl 179
law 3942
subst 3927 178 3798 3941 3943
subst 3859 3807 3860 3926 3944
subst 3859 3860 3861 3915 3945
subst 3853 25 5 3858 3946
mp 180 3851 3947
intro 3948
mp 1514 758 3949
intro 3950
gen 3951
mp 117 758 3952
intro 3953
dne 3954
intro 3955
gen 3956
gen 3957
mp 186 3850 3958
intro 3959
spec 140 1 758
+ 123 5
= 3962 18
= 1421 123
= 1420 122
imp 3964 3965
+ 344 17
+ 3967 1
= 3968 8
= 3967 5
imp 3969 3970
all 3971
spec 40 123 758
spec 3972 17 3973
spec 3966 5 3974
+ 1420 17
= 3976 1
+ 1 3866
+ 143 5
= 1 3979
= 3979 1
+ 17 137
+ 3982 5
= 3983 1
+ 5 3535
spec 3827 1 3828
spec 32 122 3986
+ 17 1420
= 3988 25
refl 3825
law 3990
subst 3989 123 3535 3549 3991
+ 3982 1
+ 17 138
= 3993 3994
= 169 3824
all 3996
spec 23 5 758
spec 3997 122 3998
spec 3995 1 3999
subst 3984 3825 3985 3992 4000
subst 3984 3985 3978 3987 4001
= 3979 13
spec 3547 5 3548
refl 169
law 4005
subst 4003 145 3866 4004 4006
subst 3981 3883 3978 4002 4007
subst 3980 169 3978 4008 4006
+ 3535 5
+ 5 137
+ 4011 17
= 4012 1
+ 1 145
+ 5 143
= 4015 8
refl 4014
law 4017
subst 4016 145 3866 4004 4018
+ 4011 1
+ 5 138
= 4020 4021
spec 22 122 3885
spec 4022 5 4023
subst 4013 4014 3978 4019 4024
= 3976 42
refl 3962
law 4027
subst 4026 123 3535 3549 4028
subst 3977 4010 3978 4025 4029
subst 3977 3978 169 4009 4030
subst 3977 169 18 758 4031
mp 3963 3975 4032
mp 124 3961 4033
intro 4034
mp 142 758 4035
intro 4036
gen 4037
mp 172 758 4038
intro 4039
dne 4040
intro 4041
gen 4042
gen 4043
gen 4044
mp 177 3960 4045
intro 4046
= 2469 156
imp 4048 89
all 4049
imp 4050 89
* 679 137
+ 4052 1
= 4053 2468
imp 4054 89
all 4055
imp 4056 89
* 5 122
+ 4058 674
+ 2468 4059
= 4060 156
spec 4055 4059 758
* 17 137
+ 4063 64
+ 4052 4064
= 4065 2291
+ 344 5
+ 679 17
= 1 4068
refl 4067
law 4070
subst 4069 4067 137 758 4071
subst 2864 137 4067 4072 2866
* 4068 5
+ 4063 4074
+ 4052 4075
* 4068 1
= 4076 4077
= 1 1420
refl 123
law 4080
subst 4079 123 17 758 4081
subst 619 17 123 4082 765
= 4076 1
* 122 344
+ 4058 4085
+ 2923 4086
+ 64 4087
* 4067 123
* 4068 1420
= 1 4090
= 4090 1
+ 5 344
* 4093 3535
+ 17 679
* 4095 4011
= 4096 1
+ 64 4058
+ 2923 4085
+ 4098 4099
+ 1018 4063
* 5 679
* 137 679
+ 4102 4103
+ 4101 4104
= 4105 1
+ 4058 4099
+ 64 4107
+ 4063 4104
+ 1018 4109
+ 1018 1
= 4110 4111
+ 4102 1
+ 4063 4113
+ 4063 1
+ 4102 4115
= 4114 4116
+ 4085 8
+ 4085 1
+ 5 4119
= 4118 4120
all 4121
spec 34 4058 758
spec 4122 2923 4123
spec 4117 4085 4124
refl 4108
law 4126
subst 4112 4107 4087 4125 4127
+ 4101 1
+ 1018 4115
= 4129 4130
* 17 122
+ 4132 5
+ 4133 1
+ 4132 8
= 4134 4135
all 4136
spec 23 64 758
spec 4137 4058 4138
spec 4131 4099 4139
subst 4106 4108 4088 4128 4140
* 5 3535
* 344 3535
+ 4142 4143
* 17 4011
* 679 4011
+ 4145 4146
= 4147 1
+ 4098 4143
+ 4101 4146
= 4150 4129
= 4146 1
+ 1655 2468
+ 1678 4052
= 4154 1
+ 2923 2468
+ 4102 4052
= 4157 4113
* 679 1
* 1 679
= 4159 4160
spec 66 344 758
spec 4161 122 4162
refl 4156
law 4164
subst 4158 2468 4085 4163 4165
+ 1 4052
= 4154 4167
spec 4161 1 4162
refl 4153
law 4170
subst 4168 1655 2923 4169 4171
subst 4155 4156 4099 4166 4172
* 679 8
+ 1678 4159
= 4174 4175
* 722 8
* 722 1
+ 2520 4178
= 4177 4179
all 4180
spec 74 344 758
spec 4181 1 4182
spec 4176 122 4183
subst 4152 4153 4099 4173 4184
refl 4149
law 4186
subst 4151 4143 4099 4185 4187
+ 1 4146
= 4147 4189
= 4145 1
+ 59 4058
+ 69 4063
+ 1 4063
= 4193 4194
refl 4192
law 4196
subst 4195 59 64 1023 4197
* 122 8
+ 158 561
= 4199 4200
all 4201
spec 74 5 758
spec 4202 1 4203
spec 72 122 4204
subst 4191 4192 4098 4198 4205
refl 4144
law 4207
subst 4190 4142 4098 4206 4208
subst 4148 4149 4100 4188 4209
* 4095 1
+ 70 4159
= 4211 4212
* 145 1
+ 561 59
= 4214 4215
all 4216
spec 80 5 758
spec 4217 344 4218
spec 4213 3535 4219
subst 4097 4144 4100 4210 4220
subst 4097 4100 4088 4141 4221
* 4093 123
* 4095 1420
= 4224 4211
refl 4223
law 4226
subst 4225 123 3535 3549 4227
* 1 1420
= 4090 4229
+ 1 679
= 2718 4231
spec 15 344 758
spec 4232 5 4233
refl 4089
law 4235
subst 4230 4067 4093 4234 4236
subst 4092 4223 4094 4228 4237
subst 4092 4094 4088 4222 4238
subst 4091 4089 4088 4239 4236
+ 2923 4058
+ 64 4241
+ 4085 4242
+ 4102 4063
+ 1018 4244
+ 4103 4245
= 4246 1
+ 4085 4241
+ 64 4248
+ 4103 4244
+ 1018 4250
= 4251 4111
= 4250 1
+ 4085 4058
+ 2923 4254
+ 4103 4063
+ 4102 4256
= 4257 4113
+ 4103 1
+ 1 4103
= 4259 4260
spec 15 4085 758
spec 4261 4058 4262
refl 4255
law 4264
subst 4258 4254 4086 4263 4265
+ 4103 4113
+ 4102 4259
= 4267 4268
* 344 722
+ 4270 8
+ 4270 1
+ 5 4272
= 4271 4273
all 4274
spec 34 4085 758
spec 4275 2923 4276
spec 4269 4058 4277
subst 4253 4255 4087 4266 4278
refl 4249
law 4280
subst 4252 4248 4087 4279 4281
+ 4103 4111
+ 1018 4259
= 4283 4284
spec 4275 64 4276
spec 4285 4241 4286
subst 4247 4249 4088 4282 4287
* 4067 1
+ 4058 4289
+ 4085 4290
+ 4103 4075
= 4292 4259
= 4075 1
+ 64 2923
+ 4058 4295
+ 1018 4102
+ 4063 4297
= 4298 1
+ 4058 2923
+ 64 4300
+ 4063 4102
+ 1018 4302
= 4303 4111
= 4115 4194
spec 15 4058 758
spec 4305 2923 4306
refl 4301
law 4308
subst 4304 4300 4241 4307 4309
+ 4063 4111
= 4311 4130
spec 4122 64 4123
spec 4312 2923 4313
subst 4299 4301 4242 4310 4314
= 4075 4115
= 4074 1
* 4093 1
* 4095 5
= 4319 1
+ 59 1655
+ 69 1678
= 4322 1
+ 64 1655
+ 1018 1678
= 4325 4111
refl 4324
law 4327
subst 4326 1655 2923 4169 4328
+ 1 1678
= 4322 4330
refl 4321
law 4332
subst 4331 59 64 1023 4333
subst 4323 4324 4295 4329 4334
spec 4213 1 4219
subst 4320 4321 4295 4335 4336
= 4074 64
refl 4289
law 4339
subst 4338 4067 4093 4234 4340
subst 4317 4318 4295 4337 4341
refl 4290
law 4343
subst 4316 4289 4295 4342 4344
subst 4294 4296 4242 4315 4345
refl 4291
law 4347
subst 4293 4290 4242 4346 4348
+ 1 4075
= 4076 4350
+ 2468 4290
refl 4352
law 4353
subst 4351 2468 4085 4163 4354
subst 4084 4291 4243 4349 4355
subst 4084 4243 4088 4288 4356
subst 4084 4088 4089 4240 4357
subst 4078 123 17 4083 4358
subst 4066 4067 137 4073 4359
mp 4061 4062 4360
intro 4361
mp 4057 758 4362
intro 4363
gen 4364
mp 126 758 4365
intro 4366
dne 4367
mp 4051 758 4368
intro 4369
gen 4370
mp 141 758 4371
intro 4372
dne 4373
intro 4374
intro 4375
gen 4376
gen 4377
gen 4378
gen 4379
mp 168 4047 4380
intro 4381
+ 344 122
+ 4383 1
= 4384 143
imp 4385 89
all 4386
imp 4387 89
+ 679 137
+ 4389 1
= 4390 4383
imp 4391 89
all 4392
imp 4393 89
+ 4383 8
= 4395 143
spec 4392 8 758
+ 4389 18
= 4398 3535
+ 4068 1
= 4398 4400
= 4398 1
+ 122 344
+ 5 4403
+ 1 4404
+ 4067 123
+ 4068 1420
= 1 4407
= 4407 1
+ 4093 3535
+ 4095 4011
= 4411 1
+ 1 4403
+ 5 4413
spec 32 4403 3986
+ 344 3535
+ 5 4416
+ 679 4011
+ 17 4418
= 4419 25
= 4418 1
+ 1 4383
+ 5 4389
= 4423 8
spec 4232 122 4233
refl 4422
law 4426
subst 4424 4383 4403 4425 4427
+ 679 8
+ 5 2718
= 4429 4430
+ 722 8
+ 722 1
+ 5 4433
= 4432 4434
all 4435
spec 34 344 758
spec 4436 1 4437
spec 4431 122 4438
subst 4421 4422 4413 4428 4439
refl 4417
law 4441
subst 4420 4416 4413 4440 4442
+ 4095 1
+ 17 2718
= 4444 4445
spec 3997 344 3998
spec 4446 3535 4447
subst 4412 4417 4414 4443 4448
subst 4412 4414 4405 4415 4449
+ 4093 123
+ 4095 1420
= 4452 4444
refl 4451
law 4454
subst 4453 123 3535 3549 4455
+ 1 1420
= 4407 4457
refl 4406
law 4459
subst 4458 4067 4093 4234 4460
subst 4409 4451 4410 4456 4461
subst 4409 4410 4405 4450 4462
subst 4408 4406 4405 4463 4460
+ 4403 13
+ 137 679
+ 5 17
+ 4466 4467
= 4468 1
+ 1 4093
+ 122 4470
+ 5 4095
+ 137 4472
= 4473 1
+ 122 4093
+ 1 4475
+ 137 4095
+ 5 4477
= 4478 8
+ 137 25
= 4480 3994
spec 3559 5 3560
spec 4481 344 4482
refl 4476
law 4484
subst 4479 4475 4404 4483 4485
+ 137 8
= 4487 4021
spec 3559 1 3560
spec 4488 4093 4489
subst 4474 4476 4405 4486 4490
+ 344 13
+ 122 4492
+ 679 4467
+ 137 4494
= 4495 138
= 4494 1
+ 1 4067
+ 5 4068
= 4499 8
refl 4498
law 4501
subst 4500 4067 4093 4234 4502
spec 4431 5 4438
subst 4497 4498 4470 4503 4504
refl 4493
law 4506
subst 4496 4492 4470 4505 4507
+ 4466 1
+ 137 2718
= 4509 4510
+ 4067 1
= 4512 3556
all 4513
spec 23 122 758
spec 4514 344 4515
spec 4511 13 4516
subst 4469 4493 4471 4508 4517
subst 4469 4471 4405 4491 4518
+ 4403 8
+ 4466 18
= 4521 4509
refl 4520
law 4523
subst 4522 8 13 3803 4524
+ 1 18
= 4398 4526
refl 4395
law 4528
subst 4527 4383 4403 4425 4529
subst 4402 4520 4465 4525 4530
subst 4402 4465 4405 4519 4531
subst 4402 4405 4406 4464 4532
subst 4401 123 17 4083 4533
subst 4399 4067 137 4073 4534
mp 4396 4397 4535
intro 4536
mp 4394 758 4537
intro 4538
gen 4539
mp 126 758 4540
intro 4541
dne 4542
mp 4388 758 4543
intro 4544
gen 4545
mp 141 758 4546
intro 4547
dne 4548
intro 4549
intro 4550
gen 4551
gen 4552
gen 4553
gen 4554
mp 155 4382 4555
intro 4556
= 4487 17
spec 2027 8 758
+ 344 18
= 4560 1
= 4560 13
= 1 3967
refl 1420
law 4564
subst 4563 1420 122 758 4565
refl 122
law 4567
subst 823 122 1420 4566 4568
+ 1 4011
+ 3967 5
= 1 4571
= 4571 1
+ 17 344
+ 4574 5
= 4575 1
+ 5 2851
spec 32 137 3986
+ 17 4067
= 4579 25
= 1913 2854
spec 15 137 758
spec 4581 1 4582
refl 4021
law 4584
subst 4580 138 2851 4583 4585
+ 4574 1
+ 17 1913
= 4587 4588
spec 3997 137 3998
spec 4589 1 4590
subst 4576 4021 4577 4586 4591
subst 4576 4577 4570 4578 4592
= 4571 13
spec 4581 5 4582
refl 1421
law 4596
subst 4594 1420 4011 4595 4597
subst 4573 4020 4570 4593 4598
subst 4572 1421 4570 4599 4597
+ 137 13
+ 344 4467
= 4602 1
+ 5 3967
= 4604 8
refl 4457
law 4606
subst 4605 1420 4011 4595 4607
all 4431
spec 34 137 758
spec 4609 1 4610
spec 3558 5 4611
subst 4603 4457 4570 4608 4612
= 4560 1913
refl 4487
law 4615
subst 4614 8 13 3803 4616
subst 4561 4601 4570 4613 4617
subst 4561 4570 1421 4600 4618
subst 4562 1420 122 4569 4619
subst 4561 123 17 4083 4620
mp 4558 4559 4621
intro 4622
mp 2029 758 4623
intro 4624
gen 4625
mp 126 758 4626
intro 4627
dne 4628
mp 1429 758 4629
intro 4630
gen 4631
mp 126 758 4632
intro 4633
dne 4634
intro 4635
intro 4636
gen 4637
gen 4638
gen 4639
mp 136 4557 4640
intro 4641
= 1484 1
spec 116 0 758
= 1486 1
subst 4645 5 1 758 1490
mp 4643 4644 4646
intro 4647
intro 4648
gen 4649
gen 4650
mp 121 4642 4651
intro 4652
= 1455 203
spec 110 51 758
= 1 6
subst 4656 203 335 1556 3749
subst 1543 335 203 4657 1539
mp 4654 4655 4658
intro 4659
gen 4660
mp 113 4653 4661
intro 4662
spec 105 1 758
spec 3 1 758
mp 3 4664 4665
intro 4666
gen 4667
mp 108 4663 4668
intro 4669
= 1544 1
spec 100 0 758
mp 4671 4672 1548
intro 4673
gen 4674
mp 103 4670 4675
intro 4676
spec 95 1 758
mp 56 4678 1052
intro 4679
gen 4680
mp 98 4677 4681
intro 4682
spec 90 51 758
spec 53 1 758
mp 53 4684 4685
intro 4686
gen 4687
mp 93 4683 4688
intro 4689
* 69 203
* 5 203
* 17 4692
= 4691 4693
imp 84 4694
all 4695
* 59 0
* 5 1225
= 4697 4698
ind 84
* 69 0
= 4701 1
= 1944 70
= 1 894
mul0 1
law 4705
refl 1225
law 4707
subst 4704 1225 0 4706 4708
refl 894
law 4710
subst 4703 0 1225 4709 4711
= 1 1944
subst 4713 894 0 896 4711
subst 880 894 4698 4712 4714
mul0 59
law 4716
subst 4702 0 4698 4715 4717
mp 4699 4700 4718
* 411 6
= 4720 1
+ 82 69
* 411 5
+ 4723 411
= 4724 1
+ 83 69
* 122 69
+ 4727 411
= 4728 1
+ 59 5
* 17 4730
+ 69 17
* 122 4732
= 4733 561
* 17 6
= 1 4735
mulS 5 1
law 4737
refl 4692
law 4739
subst 4736 4692 4730 4738 4740
refl 4731
law 4742
subst 4734 4730 4692 4741 4743
= 1 4733
* 122 443
+ 4727 561
= 4746 4747
* 137 8
+ 381 674
= 4749 4750
all 4751
spec 74 17 758
spec 4752 59 4753
spec 4748 5 4754
subst 4745 4731 4726 4755 4743
subst 4729 4731 4693 4744 4756
+ 1 411
= 4724 4758
refl 4722
law 4760
subst 4759 82 83 758 4761
subst 4725 4726 4693 4757 4762
mulS 69 1
law 4764
subst 4721 4722 4693 4763 4765
intro 4766
gen 4767
mp 4696 4719 4768
gen 4769
gen 4770
mp 87 4690 4771
intro 4772
+ 122 17
* 4774 5
= 4775 1
* 1 18
* 5 4774
= 4778 1
+ 1020 64
+ 4058 1018
= 4781 1
+ 70 64
+ 158 1018
= 4784 425
spec 66 1 758
spec 65 5 4786
refl 4783
law 4788
subst 4785 64 59 4787 4789
+ 1 1018
= 4781 4791
spec 65 17 4786
refl 4780
law 4794
subst 4792 1020 70 4793 4795
subst 4782 4783 77 4790 4796
* 5 123
+ 4058 59
= 4798 4799
spec 74 1 758
spec 73 17 4801
spec 4800 5 4802
subst 4779 4780 77 4797 4803
* 4774 1
* 1 4774
= 4805 4806
spec 66 18 758
spec 4807 1 4808
subst 4776 4777 77 4804 4809
gen 4810
gen 4811
gen 4812
mp 81 4773 4813
intro 4814
* 17 3773
* 17 203
+ 69 4817
= 4816 4818
imp 72 4819
all 4820
* 5 1544
+ 59 894
= 4822 4823
ind 72
* 17 1484
= 4826 1
+ 59 0
+ 69 0
= 4829 443
refl 4828
law 4831
subst 4830 0 894 4714 4832
= 1 4829
add0 59
law 4835
subst 4834 4828 59 4836 4832
subst 893 4828 4823 4833 4837
= 4826 70
refl 4822
law 4840
subst 4839 1544 1 1548 4841
subst 4827 59 4823 4838 4842
mp 4824 4825 4843
* 122 3787
= 4845 1
* 17 9
s 18
* 122 4848
= 4849 1
+ 68 17
* 122 18
+ 4852 122
= 4853 1
+ 71 17
+ 411 158
+ 4856 122
= 4857 1
+ 70 17
+ 69 4859
+ 158 122
+ 411 4861
= 4862 412
* 122 6
= 1 4864
mulS 17 1
law 4866
refl 4817
law 4868
subst 4865 4817 4859 4867 4869
refl 4860
law 4871
subst 4863 4859 4817 4870 4872
+ 4856 1
+ 411 425
= 4874 4875
+ 2453 1
+ 371 8
= 4877 4878
all 4879
spec 23 69 758
spec 4880 70 4881
spec 4876 17 4882
subst 4858 4860 4818 4873 4883
= 4853 3535
refl 4851
law 4886
subst 4885 68 71 758 4887
subst 4854 4855 4818 4884 4888
mulS 17 8
law 4890
subst 4850 4851 4818 4889 4891
= 4845 561
addS 5 1
law 4894
refl 4816
law 4896
subst 4893 3773 9 4895 4897
subst 4846 4847 4818 4892 4898
intro 4899
gen 4900
mp 4821 4844 4901
gen 4902
gen 4903
mp 75 4815 4904
intro 4905
* 203 5
= 4692 4907
imp 65 4908
all 4909
= 1225 48
ind 65
= 894 1
subst 2065 48 0 2063 2067
subst 4913 0 48 4914 4706
mp 4911 4912 4915
= 4735 1
= 4732 1
+ 64 5
* 6 17
= 1 4920
spec 62 1 758
spec 61 5 4922
refl 4907
law 4924
subst 4921 4907 4919 4923 4925
= 4732 42
refl 4730
law 4928
subst 4927 59 64 758 4929
subst 4918 4919 4907 4926 4930
subst 4917 4730 4907 4931 4738
intro 4932
gen 4933
mp 4910 4916 4934
gen 4935
mp 67 4906 4936
intro 4937
* 6 203
+ 4692 203
= 4939 4940
imp 61 4941
all 4942
* 203 0
+ 1225 0
= 4944 4945
ind 61
* 6 0
= 4948 1
+ 894 0
= 1 4950
add0 1225
law 4952
refl 4945
law 4954
subst 4951 4945 1225 4953 4955
subst 880 1225 4945 4956 4709
mul0 203
law 4958
subst 4949 0 4945 4957 4959
mp 4946 4947 4960
* 178 6
= 4962 1
+ 58 6
+ 2748 178
= 4965 1
+ 60 6
+ 69 5
+ 4968 178
= 4969 1
+ 60 5
s 4971
+ 4968 17
s 4973
= 4974 1
+ 4730 1
s 4976
+ 4732 5
s 4978
= 4979 1
+ 4730 203
+ 4732 6
= 4982 3775
refl 4981
law 4984
subst 4983 4730 4692 4741 4985
= 1 4982
addS 4730 1
law 4988
subst 4987 4981 4977 4989 4985
subst 4980 4981 4940 4986 4990
= 4974 203
+ 4968 1
+ 443 5
= 4993 4994
+ 411 5
+ 4996 1
+ 412 5
= 4997 4998
all 4999
spec 29 59 758
spec 5000 1 5001
spec 4995 5 5002
refl 4972
law 5004
subst 4992 4971 4976 5003 5005
subst 4975 4977 4940 4991 5006
addS 60 5
law 5008
subst 4970 4972 4940 5007 5009
= 4965 3779
refl 4964
law 5012
subst 5011 58 60 758 5013
subst 4966 4967 4940 5010 5014
mulS 6 1
law 5016
subst 4963 4964 4940 5015 5017
intro 5018
gen 5019
mp 4943 4961 5020
gen 5021
mp 63 4938 5022
intro 5023
* 51 203
= 5025 203
imp 56 5026
all 5027
* 51 0
= 5029 0
ind 56
mul0 51
law 5032
mp 5030 5031 5033
* 51 6
= 5035 1
+ 55 51
+ 1039 51
= 5038 1
+ 55 0
s 5040
+ 1039 0
s 5042
= 5043 1
s 55
s 1039
= 5046 203
refl 5045
law 5048
subst 5047 55 1 758 5049
= 5043 203
add0 55
law 5052
refl 5041
law 5054
subst 5051 5040 55 5053 5055
subst 5044 5045 203 5050 5056
addS 55 0
law 5058
subst 5039 5041 203 5057 5059
mulS 51 1
law 5061
subst 5036 5037 203 5060 5062
intro 5063
gen 5064
mp 5028 5034 5065
mp 57 5024 5066
intro 5067
= 959 1
+ 1225 1
+ 894 5
= 5071 1
= 5071 13
refl 5070
law 5074
subst 5073 1225 0 4706 5075
subst 5072 2 1 4665 5076
mulS 1 0
law 5078
subst 5069 5070 1 5077 5079
gen 5080
mp 54 5068 5081
intro 5082
* 0 203
= 5084 0
imp 49 5085
all 5086
* 0 0
= 5088 0
ind 49
mul0 0
law 5091
mp 5089 5090 5092
* 0 6
= 5094 1
+ 48 0
+ 2064 0
= 5097 1
add0 48
law 5099
subst 5098 48 0 758 5100
mulS 0 1
law 5102
subst 5095 5096 0 5101 5103
intro 5104
gen 5105
mp 5087 5093 5106
mp 50 5083 5107
intro 5108
= 123 25
imp 5110 2447
= 138 8
= 137 5
imp 5112 5113
all 5114
spec 40 17 758
spec 5115 5 5116
spec 5111 1 5117
= 145 1
= 3866 1
spec 14 5 1538
subst 5120 13 8 5121 758
subst 5119 42 8 5122 3909
mp 36 5118 5123
intro 5124
gen 5125
gen 5126
gen 5127
mp 47 5109 5128
intro 5129
+ 17 203
= 5131 3773
imp 5132 37
imp 38 5133
all 5134
= 1484 1544
imp 5136 114
ind 38
subst 4645 1544 1 1548 758
subst 388 1484 1 5139 3794
intro 5140
mp 5137 5138 5141
= 3861 9
inj 25 8
law 5144
+ 122 6
= 5146 1
subst 5147 3773 9 4895 758
= 1 5146
addS 17 1
law 5150
refl 5131
law 5152
subst 5149 5131 3861 5151 5153
subst 3864 5131 9 5148 5154
mp 5143 5145 5155
mp 36 758 5156
intro 5157
intro 5158
gen 5159
mp 5135 5142 5160
gen 5161
gen 5162
mp 41 5130 5163
intro 5164
+ 122 18
= 5166 1
+ 4774 5
= 5168 1
+ 4467 1
+ 17 122
+ 5171 1
+ 17 123
= 5172 5173
spec 3997 17 3998
spec 5174 1 5175
= 5168 13
spec 3877 5 3878
refl 19
law 5179
subst 5177 18 4467 5178 5180
subst 5169 5170 31 5176 5181
= 1 5168
+ 4774 1
+ 122 25
= 5184 5185
= 1421 4487
all 5187
spec 23 17 758
spec 5188 5 5189
spec 5186 1 5190
subst 5183 19 20 5191 5180
subst 5167 19 31 5182 5192
gen 5193
gen 5194
gen 5195
mp 35 5165 5196
intro 5197
+ 17 13
+ 145 17
= 1 5200
spec 5188 1 5189
spec 3996 5 5202
refl 26
law 5204
subst 5201 26 5199 5203 5205
= 5166 123
refl 20
law 5208
subst 5207 8 13 3803 5209
subst 5167 5199 26 5206 5210
subst 5169 20 26 5211 5191
gen 5212
gen 5213
gen 5214
mp 30 5198 5215
intro 5216
+ 18 203
+ 17 3773
= 5218 5219
imp 21 5220
all 5221
+ 8 0
+ 5 1544
= 5223 5224
ind 21
+ 18 0
= 5227 1
= 18 25
= 1 1484
refl 1544
law 5231
subst 5230 1544 1 1548 5232
refl 8
law 5234
subst 5229 1 1544 5233 5235
add0 8
law 5237
subst 5228 8 5224 5236 5238
mp 5225 5226 5239
+ 4774 6
= 5241 1
s 19
s 5168
= 5244 1
s 20
s 5166
= 5247 1
+ 17 9
+ 122 4848
= 5250 123
= 1 3787
subst 5252 3773 9 4895 3834
refl 5249
law 5254
subst 5251 9 3773 5253 5255
= 1 5250
addS 17 8
law 5258
subst 5257 5249 5246 5259 5255
subst 5248 5249 5219 5256 5260
= 5244 203
refl 5243
law 5263
subst 5262 19 20 758 5264
subst 5245 5246 5219 5261 5265
addS 18 1
law 5267
subst 5242 5243 5219 5266 5268
intro 5269
gen 5270
mp 5222 5240 5271
gen 5272
gen 5273
mp 24 5217 5274
intro 5275
+ 203 5
= 3773 5277
imp 14 5278
all 5279
= 1544 2
ind 14
+ 0 5
= 1 5283
refl 2
law 5285
subst 5284 2 1 4665 5286
subst 4643 1 2 5287 1548
mp 5281 5282 5288
= 4848 1
s 13
+ 6 17
= 1 5292
spec 11 1 758
spec 10 5 5294
refl 5277
law 5296
subst 5293 5277 5291 5295 5297
= 4848 203
refl 9
law 5300
subst 5299 8 13 758 5301
subst 5290 5291 5277 5298 5302
subst 3788 9 5277 5303 4895
intro 5304
gen 5305
mp 5280 5289 5306
gen 5307
mp 16 5276 5308
intro 5309
+ 6 203
s 3773
= 5311 5312
imp 10 5313
all 5314
+ 203 0
= 5316 1545
ind 10
+ 6 0
= 5319 1
subst 3726 1 1544 5233 3749
add0 203
law 5322
subst 5320 203 1545 5321 5323
mp 5317 5318 5324
+ 178 6
= 5326 1
s 7
s 3789
= 5329 1
s 9
s 4848
= 5332 203
refl 5331
law 5334
subst 5333 9 3773 5253 5335
= 5329 203
refl 5328
law 5338
subst 5337 7 9 758 5339
subst 5330 5331 5312 5336 5340
addS 6 1
law 5342
subst 5327 5328 5312 5341 5343
intro 5344
gen 5345
mp 5315 5325 5346
gen 5347
mp 12 5310 5348
intro 5349
+ 0 203
= 5351 203
imp 3 5352
all 5353
+ 0 0
= 5355 0
ind 3
add0 0
law 5358
mp 5356 5357 5359
+ 0 6
= 5361 1
s 2
s 5283
= 5364 203
refl 5363
law 5366
subst 5365 2 1 758 5367
addS 0 1
law 5369
subst 5362 5363 203 5368 5370
intro 5371
gen 5372
mp 5354 5360 5373
mp 4 5350 5374"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 14
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 14 result3
    (link Peanis.Theory.pa target part3.rest 5 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((((∀ n4 : Nat, (((n1 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n3) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ ((∃ n4 : Nat, ((n1 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))))) → ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n3) + n4) = n0))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))))))))) :=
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
