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
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n2
= 11 1
= 5 1
imp 12 13
imp 12 7
= 4 11
imp 16 7
all 17
imp 18 7
* 11 3
v n3
= 20 21
imp 22 7
all 23
imp 24 7
s 5
+ 26 3
= 27 21
imp 28 7
all 29
imp 30 7
* 5 3
v n4
= 32 33
imp 34 7
all 35
imp 36 7
imp 37 7
imp 31 38
imp 10 39
all 40
imp 41 7
imp 25 42
imp 43 7
imp 44 7
imp 19 45
imp 46 7
imp 15 47
imp 48 7
imp 14 49
imp 50 7
= 32 21
imp 52 7
all 53
imp 54 7
= 3 1
imp 56 7
= 3 11
imp 57 58
imp 55 59
all 60
imp 61 7
imp 19 62
imp 63 7
+ 21 3
= 65 1
imp 66 7
all 67
imp 68 7
= 5 0
imp 69 70
= 21 0
imp 72 70
* 1 5
s 74
= 4 75
imp 76 7
all 77
imp 78 7
* 3 75
+ 80 1
= 11 81
imp 82 7
all 83
imp 84 7
imp 85 7
imp 79 86
imp 87 7
s 11
+ 89 3
v n7
= 90 91
imp 92 7
all 93
imp 94 7
* 89 21
s 96
= 27 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 5
= 33 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
v n8
* 5 111
s 112
+ 113 3
s 89
* 115 21
s 116
= 114 117
imp 118 7
all 119
imp 120 7
* 3 117
+ 122 112
= 33 123
imp 124 7
all 125
imp 126 7
imp 127 7
imp 121 128
imp 129 7
imp 110 130
imp 95 131
all 132
all 133
s 21
+ 135 3
v n5
s 137
* 138 5
s 139
= 136 140
imp 141 7
all 142
imp 143 7
* 3 140
+ 145 21
= 11 146
imp 147 7
all 148
imp 149 7
imp 150 7
imp 144 151
imp 152 7
imp 153 7
imp 134 154
imp 155 7
imp 156 7
imp 88 157
imp 158 7
imp 159 7
all 160
imp 161 7
imp 162 7
all 163
imp 164 7
* 3 5
= 166 33
imp 167 7
imp 165 168
imp 169 7
imp 170 7
all 171
imp 172 7
= 4 21
imp 174 7
all 175
imp 176 7
imp 72 7
* 21 3
= 179 5
imp 180 7
all 181
imp 182 7
imp 183 7
imp 178 184
imp 177 185
imp 186 7
imp 173 187
imp 188 7
imp 189 7
imp 73 190
imp 191 7
imp 192 7
imp 71 193
imp 194 7
imp 195 7
all 196
imp 197 7
imp 64 198
imp 64 7
= 3 0
imp 200 201
imp 202 7
imp 199 203
imp 204 7
imp 205 201
imp 51 206
all 207
all 208
imp 209 7
imp 10 210
all 211"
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
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
imp 183 118
all 241
all 242
= 7 17
imp 244 89
all 245
imp 246 89
imp 210 247
all 248
all 249
imp 196 89
imp 251 214
all 252
all 253
s 51
+ 255 1
= 256 5
imp 257 89
all 258
imp 259 89
= 59 17
imp 261 89
all 262
imp 263 89
= 59 122
imp 265 89
all 266
imp 267 89
imp 268 89
imp 247 269
imp 260 270
all 271
imp 272 89
imp 264 273
imp 274 89
imp 275 89
imp 260 276
imp 277 89
imp 278 89
all 279
imp 280 89
imp 281 89
all 272
imp 282 283
all 284
= 59 137
imp 286 89
all 287
imp 288 89
imp 289 89
imp 247 290
imp 260 291
all 292
imp 293 89
imp 268 294
imp 295 89
imp 296 89
imp 260 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 264 302
imp 260 303
all 304
all 305
= 5 51
= 1 51
imp 307 308
imp 307 89
imp 310 278
imp 311 89
imp 309 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
* 51 5
s 319
= 256 320
imp 321 89
all 322
imp 323 89
* 1 320
+ 325 51
= 17 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 324 331
imp 332 89
= 179 0
imp 334 89
all 335
imp 336 89
* 178 122
s 338
= 7 339
imp 340 89
all 341
imp 342 89
* 1 339
+ 344 5
= 137 345
imp 346 89
all 347
imp 348 89
imp 349 89
imp 343 350
imp 351 89
v n5
* 5 353
s 354
+ 355 1
s 178
* 357 122
s 358
= 356 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 354
= 137 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
imp 352 372
imp 337 373
all 374
all 375
imp 333 89
imp 376 377
imp 378 89
imp 379 89
imp 333 380
imp 381 89
imp 382 89
all 383
imp 384 89
imp 385 89
all 386
imp 387 89
all 388
s 137
+ 390 1
= 391 122
imp 392 89
all 393
imp 394 89
+ 51 1
= 396 17
imp 397 89
all 398
imp 399 89
s 156
+ 401 1
= 402 158
imp 403 89
all 404
imp 405 89
imp 118 406
imp 400 407
imp 395 408
all 409
all 410
all 411
all 412
= 396 6
imp 414 89
all 415
imp 416 89
all 417
= 396 5
imp 419 89
all 420
imp 421 89
= 396 69
imp 423 89
all 424
imp 425 89
imp 422 426
imp 400 427
all 428
all 429
* 122 1
= 431 17
imp 432 89
all 433
imp 434 89
= 431 69
imp 436 89
all 437
imp 438 89
imp 435 439
all 440
all 441
all 442
= 25 69
imp 444 89
all 445
imp 446 89
imp 422 447
all 448
all 449
= 8 122
imp 451 89
all 452
imp 453 89
imp 454 264
imp 422 455
all 456
imp 131 89
imp 457 458
imp 459 89
imp 460 89
imp 422 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
s 122
= 7 469
imp 470 89
all 471
imp 472 89
* 469 1
+ 474 5
= 475 17
imp 476 89
all 477
imp 478 89
imp 479 89
imp 473 480
imp 481 89
imp 482 89
all 483
imp 484 89
all 485
all 486
* 339 1
+ 488 5
= 489 137
imp 490 89
all 491
imp 492 89
imp 493 89
imp 343 494
imp 495 89
imp 496 352
all 497
all 498
all 499
all 500
imp 352 89
all 502
imp 503 89
all 504
all 505
all 506
imp 422 207
all 508
* 5 5
* 5 510
s 511
= 58 512
imp 513 89
all 514
imp 515 89
imp 422 516
all 517
* 122 17
* 519 59
* 158 70
= 520 521
all 522
all 523
all 524
all 525
= 396 137
imp 527 89
all 528
imp 529 89
= 8 137
imp 531 89
all 532
imp 533 89
= 59 353
imp 535 89
all 536
imp 537 89
imp 534 538
imp 422 539
all 540
= 25 122
imp 542 89
all 543
imp 544 89
* 178 353
s 546
* 547 5
* 469 353
s 549
* 550 1
s 551
= 548 552
imp 553 89
all 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 247 559
imp 545 560
imp 541 561
imp 530 562
all 563
all 564
all 565
all 566
s 70
* 5 568
+ 569 1
* 17 570
s 571
s 69
* 573 568
= 572 574
all 575
all 576
all 577
imp 214 268
imp 422 579
all 580
= 7 122
imp 582 89
all 583
imp 584 89
* 6 137
s 586
* 587 1
* 469 137
s 589
* 590 17
s 591
= 588 592
imp 593 89
all 594
imp 595 89
imp 585 596
all 597
imp 598 89
all 599
imp 600 89
imp 581 601
imp 400 602
all 603
all 604
s 474
+ 519 5
* 606 607
+ 17 608
* 1 607
+ 610 17
* 611 469
+ 612 5
= 609 613
all 614
all 615
all 616
all 617
= 179 590
imp 619 89
all 620
imp 621 89
* 1 590
+ 623 17
= 353 624
imp 625 89
all 626
imp 627 89
imp 628 89
imp 622 629
imp 630 89
* 590 1
= 632 5
imp 633 89
all 634
imp 635 89
+ 353 5
= 637 624
imp 638 89
all 639
imp 640 89
imp 641 89
imp 622 642
imp 643 89
imp 636 644
imp 631 645
all 646
all 647
all 648
all 649
all 650
= 396 122
imp 652 89
all 653
imp 654 89
imp 454 289
imp 422 656
all 657
= 5 624
imp 659 89
all 660
imp 661 89
imp 662 89
imp 622 663
imp 664 89
= 179 353
imp 666 89
all 667
imp 668 89
v n6
* 178 670
s 671
= 7 672
imp 673 89
all 674
imp 675 89
v n7
* 1 672
+ 678 5
= 677 679
imp 680 89
all 681
imp 682 89
imp 683 89
imp 676 684
imp 685 89
= 122 679
imp 687 89
all 688
imp 689 89
imp 690 89
imp 676 691
imp 692 89
imp 686 693
imp 669 694
all 695
all 696
imp 697 89
imp 665 698
imp 699 89
imp 700 89
all 701
imp 702 89
imp 454 703
imp 658 704
imp 655 705
all 706
all 707
all 708
all 709
imp 352 534
all 711
all 712
all 713
all 714
s 353
= 391 716
imp 717 89
all 718
imp 719 89
* 390 5
+ 721 122
= 722 353
* 390 1
+ 724 17
= 725 353
imp 726 214
imp 723 727
imp 720 728
all 729
all 730
all 731
all 732
all 733
all 734
= 179 469
imp 736 89
all 737
imp 738 89
+ 474 17
= 740 137
imp 741 89
all 742
imp 743 89
imp 744 89
imp 739 745
imp 746 89
= 475 137
imp 748 89
all 749
imp 750 89
imp 751 89
imp 473 752
imp 753 89
imp 754 114
imp 747 755
all 756
all 757
all 758
all 759
imp 352 496
all 761
all 762
all 763
all 764
= 7 590
imp 766 89
all 767
imp 768 89
+ 623 5
= 353 770
imp 771 89
all 772
imp 773 89
imp 774 89
imp 769 775
imp 776 89
imp 777 114
imp 631 778
all 779
all 780
all 781
all 782
all 783
= 138 5
imp 785 89
all 786
imp 787 89
* 178 137
s 789
= 7 790
imp 791 89
all 792
imp 793 89
* 1 790
+ 795 5
= 122 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 794 801
imp 802 89
imp 686 803
imp 669 804
all 805
all 806
imp 807 89
all 808
imp 809 89
imp 788 810
imp 457 811
imp 422 812
all 813
all 814
all 815
all 816
+ 469 1
s 721
= 818 819
imp 820 89
all 821
imp 822 89
* 1 819
+ 824 122
= 17 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 823 830
imp 831 89
= 179 670
imp 833 89
all 834
imp 835 89
* 178 677
s 837
= 7 838
imp 839 89
all 840
imp 841 89
v n8
* 1 838
+ 844 5
= 843 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 842 850
imp 851 89
imp 852 352
imp 836 853
all 854
all 855
imp 856 89
imp 832 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
all 865
all 866
all 867
all 868
* 178 843
s 870
= 7 871
imp 872 89
all 873
imp 874 89
v n9
* 1 871
+ 877 5
= 876 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 875 883
imp 884 89
imp 885 686
imp 669 886
all 887
all 888
= 179 122
imp 890 89
all 891
imp 892 89
= 353 796
imp 894 89
all 895
imp 896 89
imp 897 89
imp 794 898
imp 899 89
imp 900 686
imp 893 901
imp 889 902
all 903
all 904
all 905
all 906
all 907
all 908
all 909
* 5 677
s 911
+ 912 1
= 913 359
imp 914 89
all 915
imp 916 89
+ 364 911
= 137 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 917 923
imp 924 89
imp 352 925
imp 836 926
all 927
all 928
imp 832 89
imp 929 930
imp 931 89
imp 932 89
imp 333 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
s 670
= 179 942
imp 943 89
all 944
imp 945 89
imp 946 926
all 947
all 948
* 122 353
s 950
+ 951 1
s 390
* 953 5
s 954
= 952 955
imp 956 89
all 957
imp 958 89
* 1 955
+ 960 950
= 17 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 959 966
imp 967 89
imp 968 89
imp 949 969
imp 970 89
imp 971 89
imp 333 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 941 980
all 981
all 982
all 983
= 138 51
imp 985 89
all 986
imp 987 89
= 5 0
imp 988 989
= 17 0
imp 991 989
= 179 677
imp 993 89
all 994
imp 995 89
* 5 876
s 997
+ 998 1
= 999 359
imp 1000 89
all 1001
imp 1002 89
+ 364 997
= 137 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 352 1011
imp 996 1012
all 1013
all 1014
* 716 5
s 1016
= 818 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 122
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
imp 333 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
= 64 122
imp 1043 89
imp 1042 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
= 256 137
imp 1050 89
all 1051
imp 1052 89
imp 991 89
* 137 1
= 1055 5
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1054 1060
imp 1053 1061
imp 1062 89
imp 1049 1063
imp 1064 89
imp 1065 89
imp 992 1066
imp 1067 89
imp 1068 89
imp 990 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
all 1077
all 1078
= 256 17
imp 1080 89
all 1081
imp 1082 89
imp 308 89
= 1 17
imp 1084 1085
imp 268 1086
all 1087
imp 1088 89
imp 1083 1089
imp 1090 89
= 123 51
imp 1092 89
all 1093
imp 1094 89
imp 1095 989
= 122 0
imp 1097 989
* 5 843
s 1099
+ 1100 1
= 1101 359
imp 1102 89
all 1103
imp 1104 89
+ 364 1099
= 137 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1105 1111
imp 1112 89
imp 352 1113
imp 996 1114
all 1115
all 1116
imp 1117 1031
imp 1118 89
imp 1119 89
imp 333 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
= 64 137
imp 1129 89
imp 1128 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
= 256 122
imp 1136 89
all 1137
imp 1138 89
imp 1097 89
= 431 5
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1140 1145
imp 1139 1146
imp 1147 89
imp 1135 1148
imp 1149 89
imp 1150 89
imp 1098 1151
imp 1152 89
imp 1153 89
imp 1096 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1091 1159
imp 1091 89
imp 1161 201
imp 1162 89
imp 1160 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
all 1168
all 1169
imp 941 89
all 1171
imp 1172 89
all 1173
all 1174
= 70 5
imp 1176 89
all 1177
imp 1178 89
imp 1179 1144
imp 435 1180
all 1181
all 1182
all 1183
* 5 670
s 1185
+ 1186 1
= 1187 359
imp 1188 89
all 1189
imp 1190 89
+ 364 1185
= 137 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1191 1197
imp 1198 89
imp 352 1199
imp 337 1200
all 1201
all 1202
= 818 320
imp 1204 89
all 1205
imp 1206 89
+ 325 122
= 17 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1207 1213
imp 1214 89
imp 1215 89
imp 1203 1216
imp 1217 89
imp 1218 89
imp 333 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 308
all 1228
all 1229
= 818 955
imp 1231 89
all 1232
imp 1233 89
+ 960 122
= 17 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1234 1240
imp 1241 89
imp 1242 89
imp 949 1243
imp 1244 89
imp 1245 89
imp 333 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
* 1 122
= 5 1255
imp 1256 89
imp 1128 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1254 1262
all 1263
all 1264
all 1265
= 391 1017
imp 1267 89
all 1268
imp 1269 89
+ 1022 137
= 17 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1270 1276
imp 1277 89
imp 1278 89
imp 1117 1279
imp 1280 89
imp 1281 89
imp 333 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1128 114
imp 1290 1291
all 1292
all 1293
all 1294
all 1295
imp 836 1012
all 1297
all 1298
imp 1299 930
imp 1300 89
imp 1301 89
imp 333 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
+ 843 670
= 179 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 1012
all 1316
all 1317
* 353 122
s 1319
+ 1320 1
+ 670 137
s 1322
* 1323 5
s 1324
= 1321 1325
imp 1326 89
all 1327
imp 1328 89
* 1 1325
+ 1330 1319
= 17 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
imp 1329 1336
imp 1337 89
imp 1338 89
imp 1318 1339
imp 1340 89
imp 1341 89
imp 333 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1310 1350
all 1351
all 1352
imp 941 1353
all 1354
all 1355
all 1356
= 179 843
imp 1358 89
all 1359
imp 1360 89
imp 1361 1012
all 1362
all 1363
* 942 5
s 1365
= 391 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 137
= 17 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
imp 1379 89
imp 1364 1380
imp 1381 89
imp 1382 89
imp 333 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1042 1179
imp 1391 1392
imp 142 1393
all 1394
all 1395
all 1396
all 1397
all 1398
* 519 1
= 1400 158
imp 1401 89
all 1402
imp 1403 89
imp 1404 1179
imp 1054 1405
all 1406
all 1407
all 1408
= 256 353
imp 1410 89
all 1411
imp 1412 89
v n10
* 5 1414
s 1415
+ 1416 1
= 1417 359
imp 1418 89
all 1419
imp 1420 89
+ 364 1415
= 137 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 352 1429
imp 996 1430
all 1431
all 1432
imp 1433 1031
imp 1434 89
imp 1435 89
imp 333 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 1043
all 1445
* 353 1
= 1447 5
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
= 179 876
imp 1453 89
all 1454
imp 1455 89
imp 1456 1430
all 1457
all 1458
s 677
* 1460 5
s 1461
= 818 1462
imp 1463 89
all 1464
imp 1465 89
* 1 1462
+ 1467 122
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1466 1473
imp 1474 89
imp 1475 89
imp 1459 1476
imp 1477 89
imp 1478 89
imp 333 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 289
all 1488
= 138 17
imp 1490 89
all 1491
imp 1492 89
imp 1489 1493
imp 1493 1489
imp 1495 89
imp 1494 1496
imp 1497 89
imp 1452 1498
imp 1446 1499
imp 1054 1500
imp 1413 1501
all 1502
all 1503
all 1504
all 1505
all 1506
+ 353 1
= 1508 51
imp 1509 89
all 1510
imp 1511 89
imp 1512 991
imp 1097 991
imp 1361 1430
all 1515
all 1516
= 818 1366
imp 1518 89
all 1519
imp 1520 89
+ 1371 122
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1521 1527
imp 1528 89
imp 1529 89
imp 1517 1530
imp 1531 89
imp 1532 89
imp 333 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
* 1 17
= 1542 137
imp 1543 89
imp 1541 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
= 1447 17
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1140 1554
imp 1413 1555
imp 1556 89
imp 1549 1557
imp 1558 89
imp 1559 89
imp 1514 1560
imp 1561 89
imp 1562 89
imp 1513 1563
imp 1564 89
imp 1042 1043
imp 1565 1566
all 1567
all 1568
all 1569
all 1570
all 1571
all 1566
imp 1071 1573
all 1574
all 1575
all 1576
all 1577
imp 1071 1062
all 1579
all 1580
all 1581
all 1582
imp 1128 264
all 1584
imp 1512 989
imp 1444 1044
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1054 1452
imp 1413 1592
imp 1593 89
imp 1591 1594
imp 1595 89
imp 1596 89
imp 992 1597
imp 1598 89
imp 1599 89
imp 1586 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 131
all 1606
imp 1585 1607
imp 1607 1585
imp 1609 89
imp 1608 1610
imp 1611 89
imp 202 1612
imp 1139 1613
all 1614
all 1615
all 1616
imp 1042 289
all 1618
imp 1071 1619
all 1620
all 1621
all 1622
all 1623
= 0 0
imp 1625 989
= 64 0
imp 1627 89
imp 1128 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1625 89
imp 1634 1145
imp 1139 1635
imp 1636 89
imp 1633 1637
imp 1638 89
imp 1639 89
imp 1626 1640
imp 1641 89
imp 1642 89
imp 1096 1643
imp 1644 89
imp 1645 989
all 1646
all 1647
all 1648
imp 1071 990
all 1650
all 1651
all 1652
all 1653
+ 670 1
= 1655 51
imp 1656 89
all 1657
imp 1658 89
imp 1659 1097
= 137 0
imp 1661 1097
v n11
* 5 1663
s 1664
+ 1665 1
= 1666 359
imp 1667 89
all 1668
imp 1669 89
+ 364 1664
= 137 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1670 1676
imp 1677 89
imp 352 1678
imp 1456 1679
all 1680
all 1681
imp 1682 1476
imp 1683 89
imp 1684 89
imp 333 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
= 1255 353
imp 1694 89
imp 1693 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
= 256 670
imp 1701 89
all 1702
imp 1703 89
imp 1661 89
* 670 1
= 1706 122
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1705 1711
imp 1704 1712
imp 1713 89
imp 1700 1714
imp 1715 89
imp 1716 89
imp 1662 1717
imp 1718 89
imp 1719 89
imp 1660 1720
imp 1721 89
imp 1659 989
imp 1661 989
imp 996 1679
all 1725
all 1726
imp 1727 1031
imp 1728 89
imp 1729 89
imp 333 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
= 64 353
imp 1739 89
imp 1738 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
= 1706 5
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1705 1750
imp 1704 1751
imp 1752 89
imp 1745 1753
imp 1754 89
imp 1755 89
imp 1724 1756
imp 1757 89
imp 1758 89
imp 1723 1759
imp 1760 89
= 122 5
imp 1761 1762
imp 1722 1763
all 1764
all 1765
all 1766
all 1767
all 1768
all 1769
imp 1541 1130
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1140 1452
imp 1413 1776
imp 1777 89
imp 1775 1778
imp 1779 89
imp 1780 89
imp 1514 1781
imp 1782 89
imp 1783 89
imp 1513 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1444 1130
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 1778
imp 1795 89
imp 1796 89
imp 1098 1797
imp 1798 89
imp 1799 89
imp 1586 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 114
imp 1789 1806
all 1807
all 1808
all 1809
all 1810
= 1 122
imp 1084 1812
imp 289 1813
all 1814
imp 1815 89
imp 1139 1816
imp 1817 89
= 1 137
imp 1084 1819
imp 538 1820
all 1821
imp 1822 89
imp 1053 1823
imp 1824 89
imp 1825 1605
imp 1825 89
imp 1827 201
imp 1828 89
imp 1826 1829
imp 1830 89
imp 1831 131
all 1832
imp 1585 1833
imp 1833 1585
imp 1835 89
imp 1834 1836
imp 1837 89
imp 202 1838
imp 1818 1839
all 1840
all 1841
all 1842
= 179 51
imp 1844 89
all 1845
imp 1846 89
imp 1847 373
all 1848
all 1849
* 255 5
s 1851
= 818 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 122
= 17 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
imp 1865 89
imp 1850 1866
imp 1867 89
imp 1868 89
imp 333 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
all 1877
imp 1818 1074
imp 1818 89
imp 1880 201
imp 1881 89
imp 1879 1882
imp 1883 89
imp 1884 422
all 1885
imp 1179 1886
imp 1886 1179
imp 1888 89
imp 1887 1889
imp 1890 89
imp 202 1891
imp 1091 1892
all 1893
all 1894
= 1 5
imp 1084 1896
imp 264 1897
all 1898
imp 1899 89
imp 260 1900
imp 1901 89
imp 989 89
imp 1165 422
all 1904
imp 264 1905
imp 1903 1906
imp 1902 1907
all 1908
all 1909
imp 1902 89
imp 197 1911
imp 310 1912
imp 1179 1913
all 1914
all 1915
imp 196 1911
imp 1083 1917
imp 1179 1918
all 1919
all 1920
imp 1896 89
imp 1922 89
imp 1084 1923
imp 1924 89
imp 1925 89
imp 264 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1911 1931
imp 260 1932
all 1933
= 48 5
imp 1935 89
all 1936
imp 1937 89
imp 1938 201
all 1939
imp 202 1903
imp 1179 1941
all 1942
all 1943
imp 202 118
imp 1179 1945
all 1946
all 1947
imp 247 89
imp 260 1949
imp 1950 89
imp 1951 89
imp 264 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1911 1957
imp 260 1958
all 1959
imp 264 89
imp 247 1961
imp 260 1962
all 1963
imp 1964 89
imp 260 1965
imp 1966 89
imp 1902 1967
imp 1967 1902
imp 1969 89
imp 1968 1970
imp 1971 89
all 1972
imp 278 1902
all 1974
all 1975
imp 314 1902
all 1977
imp 1084 1978
all 1979
imp 314 264
all 1981
all 1982
= 17 51
imp 1984 307
imp 1984 89
= 70 122
imp 1987 89
all 1988
imp 1989 89
imp 585 290
imp 260 1991
all 1992
imp 1993 89
imp 1990 1994
imp 1995 89
imp 1996 89
imp 1083 1997
imp 1998 89
imp 1986 1999
imp 2000 89
imp 1985 2001
imp 2002 89
imp 1165 202
imp 2003 2004
all 2005
all 2006
imp 260 2007
all 2008
hyp
spec 317 1 2010
imp 1128 1740
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 1705 1145
imp 1139 2017
imp 2018 89
imp 2016 2019
imp 2020 89
imp 2021 89
imp 1724 2022
imp 2023 89
imp 2024 89
imp 1096 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 1091 2030
imp 2031 1163
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
spec 1169 5 2010
spec 2036 1 2037
= 122 51
imp 2039 1984
imp 2039 89
= 431 137
imp 2042 89
all 2043
imp 2044 89
= 7 137
imp 2046 89
all 2047
imp 2048 89
imp 538 89
imp 2049 2050
imp 260 2051
all 2052
imp 2053 89
imp 2045 2054
imp 2055 89
imp 2056 89
imp 1139 2057
imp 2058 89
imp 2041 2059
imp 2060 89
imp 2040 2061
imp 2062 89
imp 1042 1740
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 1705 1060
imp 1053 2069
imp 2070 89
imp 2068 2071
imp 2072 89
imp 2073 89
imp 1724 2074
imp 2075 89
imp 2076 89
imp 990 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 1818 2082
imp 2083 1882
imp 2084 89
imp 2085 202
imp 2063 2086
= 137 51
imp 2088 307
imp 2088 89
= 70 353
imp 2091 89
all 2092
imp 2093 89
= 59 670
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 585 2099
imp 260 2100
all 2101
imp 2102 89
imp 2094 2103
imp 2104 89
imp 2105 89
imp 1083 2106
imp 2107 89
imp 2090 2108
imp 2109 89
imp 2089 2110
imp 2111 89
= 353 0
imp 2113 989
= 64 670
imp 2115 89
imp 1128 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2113 89
imp 2122 1145
imp 1139 2123
imp 2124 89
imp 2121 2125
imp 2126 89
imp 2127 89
imp 2114 2128
imp 2129 89
imp 2130 89
imp 1096 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 1091 2136
imp 2137 1163
imp 2138 89
imp 2139 202
imp 2112 2140
all 2141
spec 2008 17 2010
mp 1139 2143 2010
spec 2142 5 2144
spec 2087 1 2145
mp 2003 2146 2010
mp 1165 2147 2010
imp 2085 201
imp 2063 2149
imp 2139 201
imp 2112 2151
all 2152
spec 2153 5 2010
spec 2150 1 2154
mp 2003 2155 2010
mp 1165 2156 2010
mp 201 2148 2157
mp 89 2010 2158
intro 2159
gen 2160
mp 1167 2038 2161
intro 2162
dne 2163
mp 89 2010 2164
intro 2165
gen 2166
mp 316 2011 2167
intro 2168
dne 2169
intro 2170
intro 2171
gen 2172
intro 2173
= 0 1
imp 2175 89
imp 422 2176
spec 199 0 2010
spec 2177 1 2178
imp 2085 422
imp 2139 422
all 2181
imp 289 2182
imp 1140 2183
imp 1902 2184
spec 1909 17 2010
spec 2185 5 2186
imp 2039 308
imp 247 2050
imp 260 2189
all 2190
imp 2191 89
imp 289 2192
imp 2193 89
imp 2194 89
imp 260 2195
imp 2196 89
imp 2041 2197
imp 2198 89
imp 2188 2199
imp 2200 89
imp 2201 1902
spec 1979 17 2010
= 51 17
= 51 1
imp 2205 89
imp 260 2206
spec 199 51 2010
spec 2207 17 2208
mp 1139 2209 2010
refl 17
law 2211
subst 1812 17 51 2010 2212
mp 2204 2210 2213
intro 2214
mp 1986 2203 2215
spec 2202 5 2216
mp 2003 2217 2010
mp 1091 2187 2218
= 0 17
spec 2177 17 2178
= 396 255
imp 2222 89
all 2223
imp 2224 89
imp 260 422
imp 2225 2226
imp 118 422
imp 400 2228
all 2229
spec 135 51 2010
spec 2230 255 2231
spec 2227 17 2232
= 2 51
imp 2234 89
all 2235
imp 2236 89
imp 107 417
spec 185 0 2010
spec 2238 51 2239
spec 107 51 2010
mp 2237 2240 2241
mp 2225 2233 2242
mp 1139 2243 2010
mp 655 2221 2244
subst 1812 17 0 2010 2212
mp 2220 2245 2246
intro 2247
mp 1054 2219 2248
imp 2201 289
spec 1982 17 2010
spec 2250 5 2251
mp 2003 2252 2010
mp 1990 2249 2253
spec 2180 1 2254
mp 1165 2255 2010
mp 422 2179 2256
refl 1
law 2258
subst 1896 1 0 2010 2259
mp 2175 2257 2260
intro 2261
intro 2262
intro 2263
gen 2264
gen 2265
intro 2266
gen 2267
mp 2009 2174 2268
intro 2269
mp 311 2010 2010
intro 2271
intro 2272
mp 313 2010 2273
intro 2274
dne 2275
mp 310 2276 2010
mp 275 2010 2010
intro 2278
intro 2279
mp 277 2277 2280
intro 2281
dne 2282
mp 264 2010 2010
intro 2284
intro 2285
mp 274 2283 2286
intro 2287
dne 2288
mp 264 2010 2289
intro 2290
mp 309 2010 2010
intro 2292
intro 2293
mp 313 2010 2294
intro 2295
dne 2296
mp 307 2297 2010
subst 1896 1 51 2298 2259
spec 97 5 2010
subst 268 51 1 2299 2300
mp 264 2010 2301
intro 2302
mp 310 2291 2303
intro 2304
dne 2305
intro 2306
gen 2307
gen 2308
mp 1983 2270 2309
intro 2310
imp 299 1902
spec 1975 5 2010
spec 2312 1 2313
mp 278 2314 2277
intro 2315
gen 2316
intro 2317
gen 2318
mp 1980 2311 2319
intro 2320
spec 1972 1 2010
mp 1969 2010 2010
intro 2323
intro 2324
mp 1971 2322 2325
intro 2326
dne 2327
mp 260 2010 2010
mp 1996 2010 2010
intro 2330
intro 2331
mp 1998 2010 2332
intro 2333
dne 2334
mp 1993 2010 2010
intro 2336
intro 2337
mp 1995 2335 2338
intro 2339
dne 2340
spec 1992 1 2341
mp 260 2342 2010
mp 247 2343 2010
imp 1144 1179
imp 1990 2345
spec 1183 1 2010
spec 1182 5 2347
spec 2346 17 2348
mp 264 2349 2010
mp 1990 2350 2010
mp 268 2344 2351
intro 2352
intro 2353
intro 2354
gen 2355
mp 1964 2329 2356
intro 2357
mp 1967 2328 2358
intro 2359
mp 272 2010 2010
intro 2361
intro 2362
mp 274 2010 2363
intro 2364
dne 2365
mp 272 2360 2366
intro 2367
mp 274 2010 2286
intro 2369
dne 2370
mp 264 2368 2371
intro 2372
mp 277 2010 2280
intro 2374
dne 2375
mp 275 2373 2376
intro 2377
intro 2329
intro 2379
mp 277 2010 2380
intro 2381
dne 2382
mp 260 2378 2383
intro 2384
mp 278 2385 2010
intro 2386
gen 2387
gen 2388
mp 1976 2321 2389
intro 2390
mp 1901 2010 2380
intro 2392
dne 2393
mp 260 2010 2394
spec 1920 1 2010
spec 1919 5 2396
mp 264 2397 2010
mp 260 2398 2010
mp 247 2399 2010
mp 1091 2400 2010
intro 2401
intro 2402
intro 2403
gen 2404
mp 1964 2395 2405
intro 2406
intro 2407
mp 1968 2010 2408
spec 1959 1 2010
mp 260 2410 2010
mp 1911 2411 2010
imp 585 269
imp 260 2413
spec 2414 1 2010
mp 260 2415 2010
mp 247 2416 2010
mp 264 2417 2010
intro 2418
mp 247 2010 2010
intro 2420
intro 2421
mp 1950 2010 2422
intro 2423
dne 2424
mp 247 2419 2425
intro 2426
mp 1950 2010 2380
intro 2428
dne 2429
mp 260 2427 2430
intro 2431
mp 1951 2010 2010
intro 2433
intro 2434
mp 1953 2010 2435
intro 2436
dne 2437
mp 1951 2432 2438
intro 2439
mp 1953 2010 2286
intro 2441
dne 2442
mp 264 2440 2443
intro 2444
mp 1954 2445 2010
mp 89 2010 2446
intro 2447
gen 2448
mp 1956 2412 2449
intro 2450
dne 2451
intro 2452
dne 2453
intro 2454
mp 1964 2010 2010
intro 2456
intro 2457
mp 1966 2010 2458
intro 2459
dne 2460
mp 1964 2455 2461
intro 2462
mp 1966 2010 2380
intro 2464
dne 2465
mp 260 2463 2466
intro 2467
mp 1967 2468 2010
intro 2469
mp 1969 2409 2470
intro 2471
gen 2472
mp 1973 2391 2473
intro 2474
spec 1933 1 2010
mp 260 2476 2010
mp 1911 2477 2010
imp 585 89
imp 260 2479
imp 2480 89
imp 2481 89
imp 268 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
spec 2485 1 2010
imp 2206 260
imp 422 2489
spec 220 51 2010
spec 2490 1 2491
imp 2176 422
imp 107 2493
spec 220 0 2010
spec 2494 1 2495
spec 107 1 2010
mp 107 2496 2497
spec 1943 1 2010
spec 1942 5 2499
mp 264 2500 2010
= 0 5
spec 2177 5 2178
spec 2227 5 2232
spec 112 51 2010
mp 2225 2504 2505
mp 1083 2506 2010
mp 400 2503 2507
refl 5
law 2509
subst 1085 5 0 2010 2510
mp 2502 2508 2511
intro 2512
mp 1903 2501 2513
refl 0
law 2515
subst 201 0 1 2010 2516
mp 201 2514 2517
intro 2518
mp 2176 2498 2519
mp 422 2492 2520
refl 51
law 2522
subst 308 51 1 2010 2523
mp 308 2010 2524
intro 2525
mp 2206 2521 2526
mp 260 2010 2527
spec 220 1 2010
spec 219 5 2529
spec 1947 1 2010
spec 1946 5 2531
mp 264 2532 2010
mp 1903 2533 2513
mp 214 2530 2534
mp 1922 2535 2010
mp 247 2528 2536
intro 2537
mp 1951 2284 2538
intro 2539
mp 1954 2488 2540
intro 2541
intro 2542
mp 1922 2010 2010
intro 2544
intro 2545
mp 1924 2010 2546
intro 2547
dne 2548
mp 1922 2543 2549
intro 2550
mp 1084 2010 2010
intro 2552
intro 2553
mp 1924 2010 2554
intro 2555
dne 2556
mp 1084 2551 2557
intro 2558
mp 1925 2010 2010
intro 2560
intro 2561
mp 1927 2010 2562
intro 2563
dne 2564
mp 1925 2559 2565
intro 2566
mp 1927 2010 2286
intro 2568
dne 2569
mp 264 2567 2570
intro 2571
mp 1928 2572 2010
mp 2487 2010 2573
intro 2574
gen 2575
mp 1930 2478 2576
intro 2577
dne 2578
intro 2579
intro 2580
gen 2581
mp 1960 2475 2582
intro 2583
+ 158 1
= 2585 17
imp 2586 89
all 2587
imp 2588 89
= 123 158
imp 2590 89
all 2591
imp 2592 89
= 138 156
imp 2594 89
all 2595
imp 2596 89
= 157 5
imp 2598 89
all 2599
imp 2600 89
imp 2601 788
imp 2597 2602
= 1508 17
imp 2604 89
all 2605
imp 2606 89
= 1508 5
imp 2608 89
all 2609
imp 2610 89
imp 118 2611
imp 2607 2612
all 2613
spec 135 17 2010
spec 2614 70 2615
spec 2603 5 2616
* 137 5
= 138 2618
imp 2619 89
all 2620
imp 2621 89
imp 422 2622
spec 449 17 2010
spec 2623 1 2624
mp 201 2010 2517
intro 2626
mp 2176 2498 2627
mp 422 2625 2628
mp 2593 2617 2629
= 158 1
imp 2631 2601
spec 120 70 2010
spec 2632 5 2633
mp 1176 2634 2010
mp 2589 2630 2635
intro 2636
= 17 1
* 17 0
mul0 17
law 2640
= 158 431
refl 70
law 2643
subst 2642 1 0 2010 2644
subst 2631 2639 0 2641 2645
= 1 158
subst 2647 70 5 2010 2644
subst 2638 70 0 2646 2648
mp 989 2010 2649
intro 2650
mp 202 2637 2651
mp 127 2010 2652
intro 2653
gen 2654
mp 1178 2010 2655
intro 2656
dne 2657
intro 2658
intro 2659
gen 2660
gen 2661
mp 1948 2584 2662
intro 2663
spec 1939 1 2010
subst 264 5 0 2010 2010
mp 1938 2665 2666
mp 201 2010 2667
intro 2668
intro 2669
intro 2670
gen 2671
gen 2672
mp 1944 2664 2673
intro 2674
spec 49 1 2010
* 0 5
= 1 2677
refl 48
law 2679
subst 2678 48 5 2010 2680
subst 2638 48 0 2676 2681
mp 989 2010 2682
intro 2683
gen 2684
mp 1937 2010 2685
intro 2686
dne 2687
intro 2688
gen 2689
mp 1940 2675 2690
intro 2691
imp 1085 89
imp 2693 89
imp 1084 2694
imp 2695 89
imp 2696 89
imp 268 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
spec 2700 1 2010
mp 1922 2552 2010
intro 2704
mp 1925 2284 2705
intro 2706
mp 1928 2703 2707
intro 2708
mp 2702 2010 2709
intro 2710
dne 2711
intro 2712
intro 2713
gen 2714
mp 1899 2329 2715
intro 2716
mp 1902 2010 2717
intro 2718
dne 2719
intro 2720
intro 2721
gen 2722
mp 1934 2692 2723
intro 2724
imp 2638 89
imp 2726 1911
imp 1986 2727
imp 1144 2728
spec 1915 5 2010
spec 2729 1 2730
mp 1179 2731 2010
= 51 5
spec 2207 5 2208
mp 1083 2734 2010
subst 1085 5 51 2010 2510
mp 2733 2735 2736
intro 2737
mp 310 2732 2738
= 818 5
imp 2740 89
all 2741
imp 2742 89
imp 2743 2726
spec 199 5 2010
spec 2744 1 2745
mp 196 2746 2010
mp 197 2739 2747
intro 2748
intro 2749
intro 2750
gen 2751
gen 2752
mp 1921 2725 2753
intro 2754
mp 1899 2010 2010
intro 2756
intro 2757
mp 1901 2010 2758
intro 2759
dne 2760
spec 1898 5 2761
mp 1179 2762 2010
mp 310 2763 2010
mp 114 2010 2764
intro 2765
intro 2766
intro 2767
intro 2768
gen 2769
gen 2770
mp 1916 2755 2771
intro 2772
imp 1905 264
imp 2774 89
imp 1906 2775
spec 1894 1 2010
spec 1893 5 2777
mp 1902 2778 2010
mp 1903 2779 2010
mp 1906 2010 2010
intro 2781
intro 2782
mp 2776 2780 2783
intro 2784
dne 2785
mp 264 2786 2010
intro 2787
intro 2788
intro 2789
gen 2790
gen 2791
mp 1910 2773 2792
intro 2793
imp 1847 926
all 2795
all 2796
imp 2797 1866
imp 2798 89
imp 2799 89
imp 333 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 264
all 2809
imp 2810 1886
imp 1886 2810
imp 2812 89
imp 2811 2813
imp 1847 1114
all 2815
all 2816
imp 2817 1866
imp 2818 89
imp 2819 89
imp 333 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 264
all 2829
imp 1831 422
all 2831
imp 2830 2832
imp 2832 2830
imp 2834 89
imp 2833 2835
imp 2836 89
imp 202 2837
imp 1818 2838
imp 1042 264
all 2840
= 1 353
imp 1084 2842
imp 2098 2843
all 2844
imp 2845 89
imp 1413 2846
imp 2847 89
imp 1738 1044
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 1054 1750
imp 1704 2854
imp 2855 89
imp 2853 2856
imp 2857 89
imp 2858 89
imp 992 2859
imp 2860 89
imp 2861 89
imp 1723 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2848 2867
imp 2848 89
imp 2869 201
imp 2870 89
imp 2868 2871
imp 2872 89
imp 2873 131
all 2874
imp 2841 2875
imp 2875 2841
imp 2877 89
imp 2876 2878
imp 2879 89
imp 202 2880
imp 1825 2881
all 2882
spec 1842 5 2010
spec 2883 51 2884
spec 2839 1 2885
mp 1091 2886 2010
mp 202 2887 2010
mp 2811 2010 2010
intro 2889
intro 2890
mp 2814 2888 2891
intro 2892
dne 2893
+ 716 1
= 2895 1852
imp 2896 89
all 2897
imp 2898 89
+ 1857 353
= 17 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2899 2905
imp 2906 89
imp 2907 89
imp 2797 2908
imp 2909 89
imp 2910 89
imp 333 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
= 391 1852
imp 2920 89
all 2921
imp 2922 89
+ 1857 137
= 17 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2930 89
imp 2931 89
imp 2817 2932
imp 2933 89
imp 2934 89
imp 333 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2828 114
imp 2943 2944
imp 1847 1012
all 2946
all 2947
imp 2948 2932
imp 2949 89
imp 2950 89
imp 333 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2948 1866
imp 2960 89
imp 2961 89
imp 333 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 114
imp 2959 2971
all 2972
imp 1433 1279
imp 2974 89
imp 2975 89
imp 333 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 1444 114
imp 2984 2985
all 2986
all 2987
spec 1295 17 2010
spec 2988 51 2989
spec 2973 1 2990
spec 2945 17 2991
mp 2808 2992 2010
spec 1877 17 2010
mp 2919 2993 2994
subst 1896 1 17 2995 2259
subst 268 17 1 2996 2010
intro 2997
gen 2998
mp 2810 2894 2999
intro 3000
mp 1887 2010 3001
imp 1847 1200
all 3003
all 3004
imp 3005 2932
imp 3006 89
imp 3007 89
imp 333 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
mp 2812 2010 2010
intro 3017
intro 3018
mp 2814 2888 3019
intro 3020
dne 3021
mp 1886 3022 2010
spec 2809 5 3023
spec 1877 5 2010
mp 3016 3024 3025
intro 3026
mp 1888 3002 3027
intro 3028
intro 3029
intro 3030
gen 3031
gen 3032
mp 1895 2794 3033
intro 3034
imp 3005 1866
imp 3036 89
imp 3037 89
imp 333 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
spec 56 1 2010
* 122 137
s 3048
+ 3049 1
= 3050 1852
imp 3051 89
all 3052
imp 3053 89
+ 1857 3048
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
imp 3062 89
imp 3005 3063
imp 3064 89
imp 3065 89
imp 333 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 1227 3074
spec 983 1 2010
spec 982 0 3076
spec 3075 51 3077
spec 388 1 2010
mp 388 3078 3079
subst 3046 55 1 3047 3080
gen 3081
mp 1878 3035 3082
intro 3083
imp 1738 1130
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 1140 1750
imp 1704 3090
imp 3091 89
imp 3089 3092
imp 3093 89
imp 3094 89
imp 1098 3095
imp 3096 89
imp 3097 89
imp 1723 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 788
spec 3104 1 2010
mp 1826 2010 2010
intro 3106
intro 3107
mp 1830 2010 3108
intro 3109
dne 3110
mp 1825 3111 2010
mp 1605 3105 3112
intro 3113
gen 3114
intro 3115
imp 1364 1530
imp 3117 89
imp 3118 89
imp 333 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 264
all 3128
imp 2867 788
all 3130
imp 3129 3131
imp 3131 3129
imp 3133 89
imp 3132 3134
imp 3135 89
imp 202 3136
imp 1053 3137
imp 1444 264
all 3139
+ 677 1
= 3141 51
imp 3142 89
all 3143
imp 3144 89
imp 3145 989
v n12
* 5 3147
s 3148
+ 3149 1
= 3150 359
imp 3151 89
all 3152
imp 3153 89
+ 364 3148
= 137 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3154 3160
imp 3161 89
imp 352 3162
imp 996 3163
all 3164
all 3165
imp 3166 1031
imp 3167 89
imp 3168 89
imp 333 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 1044
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
= 256 677
imp 3183 89
all 3184
imp 3185 89
* 677 1
= 3187 5
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 1054 3192
imp 3186 3193
imp 3194 89
imp 3182 3195
imp 3196 89
imp 3197 89
imp 992 3198
imp 3199 89
imp 3200 89
imp 3146 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 131
all 3207
imp 3140 3208
imp 3208 3140
imp 3210 89
imp 3209 3211
imp 3212 89
imp 202 3213
imp 1413 3214
all 3215
spec 1616 17 2010
spec 3216 5 3217
spec 3138 1 3218
mp 1139 2010 2010
intro 3220
intro 3221
mp 1817 2010 3222
intro 3223
dne 3224
mp 1139 3219 3225
mp 202 3226 2010
mp 1608 2010 2010
intro 3228
intro 3229
mp 1611 3227 3230
intro 3231
dne 3232
mp 1585 3233 2010
mp 1607 3116 3234
intro 3235
mp 1834 2010 3236
mp 1609 2010 2010
intro 3238
intro 3239
mp 1611 3227 3240
intro 3241
dne 3242
imp 2848 3103
imp 3244 2871
imp 3245 89
imp 3246 89
all 3247
spec 2036 122 2037
imp 1659 991
imp 1361 1679
all 3251
all 3252
imp 3253 1530
imp 3254 89
imp 3255 89
imp 333 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 1130
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 3092
imp 3270 89
imp 3271 89
imp 1514 3272
imp 3273 89
imp 3274 89
imp 3250 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3145 991
imp 1661 991
imp 1361 3163
all 3283
all 3284
imp 3285 1530
imp 3286 89
imp 3287 89
imp 333 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 1740
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 1705 3192
imp 3186 3302
imp 3303 89
imp 3301 3304
imp 3305 89
imp 3306 89
imp 3282 3307
imp 3308 89
imp 3309 89
imp 3281 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3177 1740
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 3304
imp 3321 89
imp 3322 89
imp 1724 3323
imp 3324 89
imp 3325 89
imp 3146 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 114
imp 3315 3332
+ 843 1
= 3334 51
imp 3335 89
all 3336
imp 3337 89
imp 3338 991
imp 2113 991
v n13
* 5 3341
s 3342
+ 3343 1
= 3344 359
imp 3345 89
all 3346
imp 3347 89
+ 364 3342
= 137 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3348 3354
imp 3355 89
imp 352 3356
imp 1361 3357
all 3358
all 3359
imp 3360 1530
imp 3361 89
imp 3362 89
imp 333 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 2116
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
= 256 843
imp 3377 89
all 3378
imp 3379 89
* 843 1
= 3381 5
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 2122 3386
imp 3380 3387
imp 3388 89
imp 3376 3389
imp 3390 89
imp 3391 89
imp 3340 3392
imp 3393 89
imp 3394 89
imp 3339 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3338 989
imp 996 3357
all 3402
all 3403
imp 3404 1031
imp 3405 89
imp 3406 89
imp 333 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 2116
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 3389
imp 3421 89
imp 3422 89
imp 2114 3423
imp 3424 89
imp 3425 89
imp 3401 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 114
imp 3400 3432
all 3433
+ 876 1
= 3435 51
imp 3436 89
all 3437
imp 3438 89
imp 3439 991
v n14
* 5 3441
s 3442
+ 3443 1
= 3444 359
imp 3445 89
all 3446
imp 3447 89
+ 364 3442
= 137 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3448 3454
imp 3455 89
imp 352 3456
imp 1361 3457
all 3458
all 3459
imp 3460 1530
imp 3461 89
imp 3462 89
imp 333 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 1130
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
= 256 876
imp 3477 89
all 3478
imp 3479 89
* 876 1
= 3481 5
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 1140 3486
imp 3480 3487
imp 3488 89
imp 3476 3489
imp 3490 89
imp 3491 89
imp 1514 3492
imp 3493 89
imp 3494 89
imp 3440 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3439 989
imp 996 3457
all 3502
all 3503
imp 3504 1031
imp 3505 89
imp 3506 89
imp 333 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 1130
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 3489
imp 3521 89
imp 3522 89
imp 1098 3523
imp 3524 89
imp 3525 89
imp 3501 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 114
imp 3500 3532
all 3533
all 3534
spec 1810 137 2010
spec 3535 17 3536
spec 3434 1 3537
spec 3333 5 3538
mp 3244 2010 2010
intro 3540
intro 3541
mp 3245 2010 3542
intro 3543
dne 3544
mp 2848 3545 2010
mp 3103 3539 3546
mp 3280 3547 2010
= 59 677
imp 3549 89
all 3550
imp 3551 89
= 1 670
imp 1084 3553
imp 3552 3554
all 3555
imp 3556 89
imp 1704 3557
imp 3558 89
imp 3559 3331
imp 3559 89
imp 3561 201
imp 3562 89
imp 3560 3563
imp 3564 89
imp 3565 2611
spec 3566 1 2010
mp 3246 3567 2010
subst 2611 1 5 3548 3568
mp 1493 2010 3569
intro 3570
gen 3571
mp 3248 3249 3572
intro 3573
dne 3574
intro 3575
gen 3576
mp 1607 3243 3577
intro 3578
mp 1835 3237 3579
intro 3580
intro 3581
intro 3582
gen 3583
gen 3584
gen 3585
mp 1843 3084 3586
intro 3587
imp 3264 1740
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 1753
imp 3594 89
imp 3595 89
imp 3282 3596
imp 3597 89
imp 3598 89
imp 3250 3599
imp 3600 89
imp 3601 89
all 3602
= 122 17
= 1542 353
imp 3605 89
imp 1693 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
= 1706 17
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 1705 3616
imp 1704 3617
imp 3618 89
imp 3611 3619
imp 3620 89
imp 3621 89
imp 1662 3622
imp 3623 89
imp 3624 89
imp 1660 3625
imp 3626 89
imp 3145 1661
imp 2113 1661
= 179 1414
imp 3630 89
all 3631
imp 3632 89
imp 3633 3163
all 3634
all 3635
s 843
* 3637 5
s 3638
= 818 3639
imp 3640 89
all 3641
imp 3642 89
* 1 3639
+ 3644 122
= 17 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3643 3650
imp 3651 89
imp 3652 89
imp 3636 3653
imp 3654 89
imp 3655 89
imp 333 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
= 1255 670
imp 3665 89
imp 3664 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
= 3187 122
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 2122 3676
imp 3186 3677
imp 3678 89
imp 3671 3679
imp 3680 89
imp 3681 89
imp 3629 3682
imp 3683 89
imp 3684 89
imp 3628 3685
imp 3686 89
imp 3145 1097
imp 2113 1097
imp 1456 3163
all 3690
all 3691
imp 3692 1476
imp 3693 89
imp 3694 89
imp 333 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 2116
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 2122 3192
imp 3186 3709
imp 3710 89
imp 3708 3711
imp 3712 89
imp 3713 89
imp 3689 3714
imp 3715 89
imp 3716 89
imp 3688 3717
imp 3718 89
= 137 122
imp 3719 3720
imp 3687 3721
imp 3338 2113
= 670 0
imp 3724 2113
= 179 1663
imp 3726 89
all 3727
imp 3728 89
imp 3729 3357
all 3730
all 3731
s 876
* 3733 5
s 3734
= 818 3735
imp 3736 89
all 3737
imp 3738 89
* 1 3735
+ 3740 122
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
imp 333 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
* 1 137
= 3761 677
imp 3762 89
imp 3760 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3724 89
= 3381 137
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3769 3774
imp 3380 3775
imp 3776 89
imp 3768 3777
imp 3778 89
imp 3779 89
imp 3725 3780
imp 3781 89
imp 3782 89
imp 3723 3783
imp 3784 89
imp 3724 989
= 64 677
imp 3787 89
imp 3415 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3769 3386
imp 3380 3794
imp 3795 89
imp 3793 3796
imp 3797 89
imp 3798 89
imp 3786 3799
imp 3800 89
imp 3801 89
imp 3401 3802
imp 3803 89
= 353 5
imp 3804 3805
imp 3785 3806
all 3807
imp 3439 3724
= 677 0
imp 3810 3724
= 179 3147
imp 3812 89
all 3813
imp 3814 89
imp 3815 3457
all 3816
all 3817
s 1414
* 3819 5
s 3820
= 818 3821
imp 3822 89
all 3823
imp 3824 89
* 1 3821
+ 3826 122
= 17 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3825 3832
imp 3833 89
imp 3834 89
imp 3818 3835
imp 3836 89
imp 3837 89
imp 333 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
= 1255 843
imp 3847 89
imp 3846 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3810 89
= 3481 122
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3854 3859
imp 3480 3860
imp 3861 89
imp 3853 3862
imp 3863 89
imp 3864 89
imp 3811 3865
imp 3866 89
imp 3867 89
imp 3809 3868
imp 3869 89
imp 3810 989
= 64 843
imp 3872 89
imp 3515 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3854 3486
imp 3480 3879
imp 3880 89
imp 3878 3881
imp 3882 89
imp 3883 89
imp 3871 3884
imp 3885 89
imp 3886 89
imp 3501 3887
imp 3888 89
= 670 5
imp 3889 3890
imp 3870 3891
all 3892
all 3893
+ 1414 1
= 3895 51
imp 3896 89
all 3897
imp 3898 89
imp 3899 1097
= 843 0
imp 3901 1097
v n15
* 5 3903
s 3904
+ 3905 1
= 3906 359
imp 3907 89
all 3908
imp 3909 89
+ 364 3904
= 137 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3910 3916
imp 3917 89
imp 352 3918
imp 1456 3919
all 3920
all 3921
imp 3922 1476
imp 3923 89
imp 3924 89
imp 333 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
= 1255 876
imp 3934 89
imp 3933 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
= 256 1414
imp 3941 89
all 3942
imp 3943 89
imp 3901 89
* 1414 1
= 3946 122
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3945 3951
imp 3944 3952
imp 3953 89
imp 3940 3954
imp 3955 89
imp 3956 89
imp 3902 3957
imp 3958 89
imp 3959 89
imp 3900 3960
imp 3961 89
imp 3899 989
imp 3901 989
imp 996 3919
all 3965
all 3966
imp 3967 1031
imp 3968 89
imp 3969 89
imp 333 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
= 64 876
imp 3979 89
imp 3978 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
= 3946 5
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3945 3990
imp 3944 3991
imp 3992 89
imp 3985 3993
imp 3994 89
imp 3995 89
imp 3964 3996
imp 3997 89
imp 3998 89
imp 3963 3999
imp 4000 89
imp 4001 1762
imp 3962 4002
all 4003
all 4004
all 4005
+ 1663 1
= 4007 51
imp 4008 89
all 4009
imp 4010 89
imp 4011 1097
v n16
* 5 4013
s 4014
+ 4015 1
= 4016 359
imp 4017 89
all 4018
imp 4019 89
+ 364 4014
= 137 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 352 4028
imp 1456 4029
all 4030
all 4031
imp 4032 1476
imp 4033 89
imp 4034 89
imp 333 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 1695
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
= 256 1663
imp 4049 89
all 4050
imp 4051 89
* 1663 1
= 4053 122
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 1705 4058
imp 4052 4059
imp 4060 89
imp 4048 4061
imp 4062 89
imp 4063 89
imp 1662 4064
imp 4065 89
imp 4066 89
imp 4012 4067
imp 4068 89
imp 4011 989
imp 996 4029
all 4071
all 4072
imp 4073 1031
imp 4074 89
imp 4075 89
imp 333 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 1740
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
= 4053 5
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 1705 4094
imp 4052 4095
imp 4096 89
imp 4089 4097
imp 4098 89
imp 4099 89
imp 1724 4100
imp 4101 89
imp 4102 89
imp 4070 4103
imp 4104 89
imp 4105 1762
imp 4069 4106
all 4107
all 4108
all 4109
all 4110
spec 1769 353 2010
spec 4111 137 4112
spec 4006 122 4113
spec 3894 5 4114
spec 3808 17 4115
spec 3722 1 4116
mp 3627 4117 2010
mp 3601 4118 2010
mp 3604 2010 4119
intro 4120
gen 4121
mp 3603 2010 4122
intro 4123
dne 4124
mp 37 2010 4125
intro 4126
gen 4127
mp 1788 2010 4128
intro 4129
dne 4130
intro 4131
intro 4132
gen 4133
gen 4134
gen 4135
gen 4136
mp 1811 3588 4137
intro 4138
imp 1659 89
= 25 137
imp 4141 89
all 4142
imp 4143 89
= 8 353
imp 4145 89
all 4146
imp 4147 89
= 137 1
imp 4148 4149
imp 2611 4150
spec 224 122 2010
spec 4151 5 4152
imp 1693 2098
all 4154
imp 4155 1493
imp 1493 4155
imp 4157 89
imp 4156 4158
imp 1738 1739
all 4160
imp 3296 2115
all 4162
imp 3664 3552
all 4164
= 1508 122
imp 4166 89
all 4167
imp 4168 89
imp 4165 4169
imp 4169 4165
imp 4171 89
imp 4170 4172
imp 4173 89
imp 3192 4174
imp 4163 4175
imp 2122 4176
imp 3186 4177
imp 3415 3787
all 4179
= 59 843
imp 4181 89
all 4182
imp 4183 89
imp 3760 4184
all 4185
= 1655 17
imp 4187 89
all 4188
imp 4189 89
imp 4186 4190
imp 4190 4186
imp 4192 89
imp 4191 4193
imp 4194 89
imp 3386 4195
imp 4180 4196
imp 3769 4197
imp 3380 4198
all 4199
imp 3515 1043
all 4201
imp 3846 289
all 4203
= 3141 17
imp 4205 89
all 4206
imp 4207 89
imp 4204 4208
imp 4208 4204
imp 4210 89
imp 4209 4211
imp 4212 89
imp 3486 4213
imp 4202 4214
imp 1054 4215
imp 3480 4216
all 4217
all 4218
imp 3978 1043
all 4220
imp 3933 289
all 4222
imp 4223 1493
imp 1493 4223
imp 4225 89
imp 4224 4226
imp 4227 89
imp 3990 4228
imp 4221 4229
imp 1054 4230
imp 3944 4231
all 4232
all 4233
all 4234
spec 1506 353 2010
spec 4235 122 4236
spec 4219 137 4237
spec 4200 5 4238
spec 4178 1 4239
= 3141 5
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
= 7 677
imp 4246 89
all 4247
imp 4248 89
imp 4245 4249
spec 249 353 2010
spec 4250 51 4251
mp 4140 4252 2010
mp 1704 4240 4253
mp 1705 4254 2010
imp 3296 2116
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 3711
imp 4261 89
imp 4262 89
imp 3340 4263
imp 4264 89
imp 4265 89
imp 3281 4266
imp 4267 89
imp 4268 4163
imp 3804 4180
all 4270
imp 3515 1044
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 1054 3486
imp 3480 4277
imp 4278 89
imp 4276 4279
imp 4280 89
imp 4281 89
imp 992 4282
imp 4283 89
imp 4284 89
imp 3501 4285
imp 4286 89
imp 4287 4202
all 4288
all 4289
spec 1577 353 2010
spec 4290 137 4291
spec 4271 5 4292
spec 4269 1 4293
mp 1761 4294 2010
mp 4161 4255 4295
imp 4268 3710
imp 3804 3795
all 4298
imp 4287 4278
all 4300
all 4301
spec 1582 353 2010
spec 4302 137 4303
spec 4299 5 4304
spec 4297 1 4305
mp 1761 4306 2010
mp 1704 4307 4253
mp 1705 4308 2010
mp 1750 4296 4309
mp 4156 2010 2010
intro 4311
intro 4312
mp 4159 4310 4313
intro 4314
dne 4315
imp 3664 2116
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 3711
imp 4322 89
imp 4323 89
imp 3629 4324
imp 4325 89
imp 4326 89
imp 3628 4327
imp 4328 89
imp 4329 4165
imp 3415 4184
all 4331
imp 3804 4332
all 4333
imp 3515 289
all 4335
imp 4287 4336
all 4337
all 4338
spec 1623 353 2010
spec 4339 137 4340
spec 4334 122 4341
spec 4330 17 4342
mp 1722 4343 2010
mp 4155 4316 4344
mp 1493 4153 4345
imp 1738 2098
all 4347
imp 4348 4144
imp 4144 4348
imp 4350 89
imp 4349 4351
imp 1693 1694
all 4353
imp 3664 2115
all 4355
imp 3296 3552
all 4357
= 123 353
imp 4359 89
all 4360
imp 4361 89
imp 4358 4362
imp 4362 4358
imp 4364 89
imp 4363 4365
imp 4366 89
imp 3192 4367
imp 4356 4368
imp 2122 4369
imp 3186 4370
imp 1456 3357
all 4372
all 4373
imp 4374 1476
imp 4375 89
imp 4376 89
imp 333 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 4184
all 4386
imp 4387 1493
imp 1493 4387
imp 4389 89
imp 4388 4390
imp 4391 89
imp 3386 4392
imp 4180 4393
imp 3769 4394
imp 3380 4395
all 4396
imp 3633 3457
all 4398
all 4399
imp 4400 3653
imp 4401 89
imp 4402 89
imp 333 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 289
all 4412
imp 4413 2607
imp 2607 4413
imp 4415 89
imp 4414 4416
imp 4417 89
imp 3486 4418
imp 4202 4419
imp 1054 4420
imp 3480 4421
all 4422
all 4423
spec 4235 5 4236
spec 4424 137 4425
spec 4397 122 4426
spec 4371 17 4427
mp 1704 4428 4253
mp 1705 4429 2010
imp 4329 4356
spec 4271 122 4292
spec 4431 17 4432
mp 1722 4433 2010
mp 4354 4430 4434
imp 4329 3710
spec 4299 122 4304
spec 4436 17 4437
mp 1722 4438 2010
mp 1704 4439 4253
mp 1705 4440 2010
mp 1711 4435 4441
mp 4349 2010 2010
intro 4443
intro 4444
mp 4352 4442 4445
intro 4446
dne 4447
imp 4268 4358
spec 4334 5 4341
spec 4449 1 4450
mp 1761 4451 2010
mp 4348 4448 4452
mp 4144 4346 4453
mp 1762 2010 4454
intro 4455
imp 1738 1628
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 1634 1750
imp 1704 4462
imp 4463 89
imp 4461 4464
imp 4465 89
imp 4466 89
imp 1626 4467
imp 4468 89
imp 4469 89
imp 1723 4470
imp 4471 89
imp 1625 991
imp 3296 1628
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 1634 3192
imp 3186 4479
imp 4480 89
imp 4478 4481
imp 4482 89
imp 4483 89
imp 4473 4484
imp 4485 89
imp 4486 89
imp 3281 4487
imp 4488 89
imp 4489 991
imp 3415 1628
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 1634 3386
imp 3380 4496
imp 4497 89
imp 4495 4498
imp 4499 89
imp 4500 89
imp 1626 4501
imp 4502 89
imp 4503 89
imp 3401 4504
imp 4505 89
imp 4506 989
all 4507
spec 1648 353 2010
spec 4508 5 4509
spec 4490 1 4510
imp 201 991
= 1542 5
imp 4513 89
imp 3296 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
= 3187 17
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 202 4524
imp 3186 4525
imp 4526 89
imp 4519 4527
imp 4528 89
imp 4529 89
imp 4512 4530
imp 4531 89
imp 4532 89
imp 3281 4533
imp 4534 89
subst 4535 137 0 2010 2010
mp 4472 4511 4536
subst 1085 5 0 4537 2510
imp 1625 1097
= 1255 0
imp 4540 89
imp 1693 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 1634 1711
imp 1704 4547
imp 4548 89
imp 4546 4549
imp 4550 89
imp 4551 89
imp 4539 4552
imp 4553 89
imp 4554 89
imp 1660 4555
imp 4556 89
imp 1625 1661
imp 3664 1628
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 4481
imp 4564 89
imp 4565 89
imp 4558 4566
imp 4567 89
imp 4568 89
imp 3628 4569
imp 4570 89
imp 4571 1661
spec 4508 122 4509
spec 4572 17 4573
imp 201 1661
= 3761 5
imp 4576 89
imp 3664 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
= 3187 137
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 202 4587
imp 3186 4588
imp 4589 89
imp 4582 4590
imp 4591 89
imp 4592 89
imp 4575 4593
imp 4594 89
imp 4595 89
imp 3628 4596
imp 4597 89
subst 4598 137 0 2010 2010
mp 4557 4574 4599
subst 4149 0 5 4538 4600
mp 1762 2010 4601
intro 4602
mp 1705 4456 4603
intro 4604
dne 4605
mp 1762 2010 4606
intro 4607
imp 4268 3281
imp 3804 3401
all 4610
imp 4287 3501
all 4612
all 4613
spec 1653 353 2010
spec 4614 137 4615
spec 4611 5 4616
spec 4609 1 4617
mp 1761 4618 2010
mp 1659 4619 2010
subst 1085 5 0 4620 2510
imp 4329 3628
spec 4611 122 4616
spec 4622 17 4623
mp 1722 4624 2010
mp 1659 4625 2010
subst 4149 0 5 4621 4626
mp 1762 2010 4627
intro 4628
mp 4140 4608 4629
intro 4630
dne 4631
intro 4632
intro 4633
gen 4634
gen 4635
gen 4636
gen 4637
gen 4638
gen 4639
mp 1770 4139 4640
intro 4641
mp 988 2010 2010
intro 4643
mp 1062 2010 2010
intro 4645
intro 4646
mp 1064 2010 4647
intro 4648
dne 4649
mp 1062 4644 4650
intro 4651
mp 1049 2010 2010
intro 4653
intro 4654
mp 1064 2010 4655
intro 4656
dne 4657
mp 1049 4652 4658
intro 4659
mp 1065 2010 2010
intro 4661
intro 4662
mp 1067 2010 4663
intro 4664
dne 4665
mp 1065 4660 4666
intro 4667
mp 992 2010 2010
intro 4669
intro 4670
mp 1067 2010 4671
intro 4672
dne 4673
mp 992 4668 4674
intro 4675
mp 1068 2010 2010
intro 4677
intro 4678
mp 1070 2010 4679
intro 4680
dne 4681
mp 1068 4676 4682
intro 4683
mp 990 2010 2010
intro 4685
intro 4686
mp 1070 2010 4687
intro 4688
dne 4689
mp 990 4684 4690
intro 4691
mp 1071 4692 2010
intro 4693
intro 4694
gen 4695
gen 4696
gen 4697
gen 4698
mp 1654 4642 4699
intro 4700
mp 1625 2010 2516
intro 4702
mp 1636 2010 2010
intro 4704
intro 4705
mp 1638 2010 4706
intro 4707
dne 4708
mp 1636 4703 4709
intro 4710
mp 1633 2010 2010
intro 4712
intro 4713
mp 1638 2010 4714
intro 4715
dne 4716
mp 1633 4711 4717
intro 4718
mp 1639 2010 2010
intro 4720
intro 4721
mp 1641 2010 4722
intro 4723
dne 4724
mp 1639 4719 4725
intro 4726
mp 1626 2010 2010
intro 4728
intro 4729
mp 1641 2010 4730
intro 4731
dne 4732
mp 1626 4727 4733
intro 4734
mp 1642 2010 2010
intro 4736
intro 4737
mp 1644 2010 4738
intro 4739
dne 4740
mp 1642 4735 4741
intro 4742
mp 1096 2010 2010
intro 4744
intro 4745
mp 1644 2010 4746
intro 4747
dne 4748
mp 1096 4743 4749
intro 4750
mp 1645 4751 2010
intro 4752
gen 4753
gen 4754
gen 4755
mp 1649 4701 4756
intro 4757
spec 287 5 2010
imp 1541 1543
imp 1722 4760
= 1542 670
imp 4762 89
imp 3664 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 2122 4524
imp 3186 4769
imp 4770 89
imp 4768 4771
imp 4772 89
imp 4773 89
imp 3629 4774
imp 4775 89
imp 4776 89
imp 3628 4777
imp 4778 89
imp 1693 1739
imp 4779 4780
all 4781
imp 3724 991
= 1542 677
imp 4784 89
imp 3371 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
= 3381 17
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 3769 4795
imp 3380 4796
imp 4797 89
imp 4790 4798
imp 4799 89
imp 4800 89
imp 4783 4801
imp 4802 89
imp 4803 89
imp 3339 4804
imp 4805 89
imp 3177 2115
imp 4806 4807
all 4808
all 4809
imp 3471 1544
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
= 3481 17
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 1140 4820
imp 3480 4821
imp 4822 89
imp 4815 4823
imp 4824 89
imp 4825 89
imp 1514 4826
imp 4827 89
imp 4828 89
imp 3440 4829
imp 4830 89
imp 3415 1043
imp 4831 4832
all 4833
all 4834
all 4835
spec 1571 137 2010
spec 4836 122 4837
spec 4810 17 4838
spec 4782 5 4839
spec 4761 1 4840
mp 1565 4841 2010
mp 1042 4842 2010
mp 1043 4759 4843
intro 4844
intro 4845
gen 4846
intro 4847
gen 4848
gen 4849
gen 4850
gen 4851
mp 1624 4758 4852
intro 4853
imp 3264 1129
all 4855
imp 3633 1679
all 4857
all 4858
imp 4859 3653
imp 4860 89
imp 4861 89
imp 333 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 538
all 4871
imp 4872 4169
imp 4169 4872
imp 4874 89
imp 4873 4875
imp 4876 89
imp 1750 4877
imp 4856 4878
imp 1140 4879
imp 1704 4880
imp 3177 1739
all 4882
imp 3729 3163
all 4884
all 4885
imp 4886 3749
imp 4887 89
imp 4888 89
imp 333 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 2098
all 4898
imp 4899 4190
imp 4190 4899
imp 4901 89
imp 4900 4902
imp 4903 89
imp 3192 4904
imp 4883 4905
imp 1705 4906
imp 3186 4907
all 4908
all 4832
imp 3815 3357
all 4911
all 4912
imp 4913 3835
imp 4914 89
imp 4915 89
imp 333 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 289
all 4925
imp 4926 4208
imp 4208 4926
imp 4928 89
imp 4927 4929
imp 4930 89
imp 3386 4931
imp 4910 4932
imp 1054 4933
imp 3380 4934
all 4935
all 4936
imp 1456 3457
all 4938
all 4939
imp 4940 1476
imp 4941 89
imp 4942 89
imp 333 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 289
all 4952
imp 4953 1493
imp 1493 4953
imp 4955 89
imp 4954 4956
imp 4957 89
imp 3486 4958
imp 4202 4959
imp 1054 4960
imp 3480 4961
all 4962
all 4963
all 4964
spec 1506 137 2010
spec 4965 122 4966
spec 4937 17 4967
spec 4909 5 4968
spec 4881 1 4969
mp 1413 4970 2010
mp 1054 4971 2010
imp 3277 4856
imp 3328 4883
all 4974
imp 3415 1044
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 1054 3386
imp 3380 4981
imp 4982 89
imp 4980 4983
imp 4984 89
imp 4985 89
imp 992 4986
imp 4987 89
imp 4988 89
imp 3401 4989
imp 4990 89
imp 4991 4910
all 4992
all 4993
spec 1577 137 2010
spec 4994 17 4995
spec 4975 5 4996
spec 4973 1 4997
mp 1602 4998 2010
mp 1446 4972 4999
imp 3277 3091
imp 3328 3303
all 5002
imp 4991 4982
all 5004
all 5005
spec 1582 137 2010
spec 5006 17 5007
spec 5003 5 5008
spec 5001 1 5009
mp 1602 5010 2010
mp 1413 5011 2010
mp 1054 5012 2010
mp 1452 5000 5013
mp 1494 2010 2010
intro 5015
intro 5016
mp 1497 5014 5017
intro 5018
dne 5019
mp 1489 5020 2010
mp 1493 2010 5021
intro 5022
gen 5023
mp 1604 2010 5024
intro 5025
dne 5026
intro 5027
gen 5028
intro 5029
mp 1608 2010 5030
imp 1605 89
all 5032
imp 2867 89
all 5034
imp 5035 89
spec 1078 17 2010
spec 5036 1 5037
imp 3127 268
all 5039
mp 1495 2010 2010
intro 5041
intro 5042
mp 1497 5014 5043
intro 5044
dne 5045
imp 3331 2611
spec 5047 5 2010
spec 3278 1 2010
mp 1602 5049 2010
intro 5050
mp 3280 5048 5051
mp 1493 5046 5052
mp 1489 2010 5053
intro 5054
gen 5055
mp 1604 2010 5056
intro 5057
dne 5058
mp 5040 2010 5059
intro 5060
gen 5061
mp 5033 5038 5062
intro 5063
dne 5064
intro 5065
mp 1609 5031 5066
intro 5067
intro 5068
intro 5069
gen 5070
gen 5071
gen 5072
mp 1617 4854 5073
intro 5074
mp 1053 2010 2010
mp 1054 5076 2010
intro 5077
mp 1062 5078 4650
intro 5079
mp 1049 5080 4658
intro 5081
mp 1065 5082 4666
intro 5083
mp 992 5084 4674
intro 5085
mp 1068 5086 4682
intro 5087
mp 990 5088 4690
intro 5089
mp 1071 5090 2010
intro 5091
intro 5092
intro 5093
gen 5094
gen 5095
gen 5096
gen 5097
mp 1583 5075 5098
intro 5099
intro 4843
gen 5101
intro 5102
gen 5103
gen 5104
gen 5105
gen 5106
mp 1578 5100 5107
intro 5108
* 5 17
= 5110 137
imp 1517 1380
imp 5112 89
imp 5113 89
imp 333 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
= 391 1462
imp 5123 89
all 5124
imp 5125 89
+ 1467 137
= 17 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5126 5132
imp 5133 89
imp 5134 89
imp 1682 5135
imp 5136 89
imp 5137 89
imp 333 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 1693 114
imp 5146 5147
= 391 3639
imp 5149 89
all 5150
imp 5151 89
+ 3644 137
= 17 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 5152 5158
imp 5159 89
imp 5160 89
imp 3636 5161
imp 5162 89
imp 5163 89
imp 333 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 3664 114
imp 5172 5173
all 5174
imp 3404 1279
imp 5176 89
imp 5177 89
imp 333 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 3415 114
imp 5186 5187
all 5188
all 5189
spec 1295 353 2010
spec 5190 122 5191
spec 5175 1 5192
spec 5148 5 5193
mp 1541 5194 2010
mp 5122 5195 2010
subst 1694 1 5 5196 2010
intro 5197
mp 1543 2010 2010
intro 5199
intro 5200
mp 1545 2010 5201
intro 5202
dne 5203
mp 1543 5198 5204
intro 5205
mp 1541 2010 2010
intro 5207
intro 5208
mp 1545 2010 5209
intro 5210
dne 5211
mp 1541 5206 5212
intro 5213
mp 1546 5214 2010
mp 5111 2010 5215
intro 5216
gen 5217
mp 1548 2010 5218
intro 5219
dne 5220
intro 5221
mp 1556 2010 2010
intro 5223
intro 5224
mp 1558 2010 5225
intro 5226
dne 5227
mp 1556 5222 5228
intro 5229
mp 1549 2010 2010
intro 5231
intro 5232
mp 1558 2010 5233
intro 5234
dne 5235
mp 1549 5230 5236
intro 5237
mp 1559 2010 2010
intro 5239
intro 5240
mp 1561 2010 5241
intro 5242
dne 5243
mp 1559 5238 5244
intro 5245
mp 1514 2010 2010
intro 5247
intro 5248
mp 1561 2010 5249
intro 5250
dne 5251
mp 1514 5246 5252
intro 5253
mp 1562 2010 2010
intro 5255
intro 5256
mp 1564 2010 5257
intro 5258
dne 5259
mp 1562 5254 5260
intro 5261
mp 1513 2010 2010
intro 5263
intro 5264
mp 1564 2010 5265
intro 5266
dne 5267
mp 1513 5262 5268
intro 5269
mp 1565 5270 2010
intro 5271
intro 5272
gen 5273
gen 5274
gen 5275
gen 5276
gen 5277
mp 1572 5109 5278
intro 5279
imp 1444 89
all 5281
imp 836 1679
all 5283
all 5284
imp 5285 930
imp 5286 89
imp 5287 89
imp 333 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
spec 1174 137 2010
spec 5299 5 5300
imp 4870 89
all 5302
imp 836 3163
all 5304
all 5305
imp 5306 930
imp 5307 89
imp 5308 89
imp 333 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
spec 1174 353 2010
spec 5320 137 5321
* 17 677
* 5323 1
= 5324 353
imp 5325 89
all 5326
imp 5327 89
* 17 122
= 5324 5329
imp 5330 89
all 5331
imp 5332 89
* 122 843
* 5334 1
= 5335 158
imp 5336 89
all 5337
imp 5338 89
imp 5339 3385
imp 1054 5340
* 156 1
= 5342 2618
imp 5343 89
all 5344
imp 5345 89
imp 5346 1179
imp 1140 5347
all 5348
spec 1408 5 2010
spec 5349 670 5350
spec 5341 17 5351
= 353 1
spec 49 17 2010
subst 4540 0 5 2511 5354
= 1 5329
refl 5110
law 5357
subst 5356 5110 137 2010 5358
subst 5353 5110 0 5355 5359
mp 1661 2010 5360
intro 5361
mp 1903 5352 5362
= 5335 5
imp 5364 89
all 5365
imp 5366 89
subst 5367 137 5110 5359 2010
mp 5333 5363 5368
mp 3675 2010 5369
intro 5370
= 5324 5
imp 5372 89
all 5373
imp 5374 89
= 5335 17
imp 5376 89
all 5377
imp 5378 89
imp 1179 5367
imp 5379 5380
* 137 876
* 5382 1
= 5383 17
imp 5384 89
all 5385
imp 5386 89
= 5383 5
imp 5388 89
all 5389
imp 5390 89
imp 1179 5391
imp 5387 5392
all 5393
spec 1183 1185 2010
spec 5394 1 5395
spec 5381 137 5396
= 179 3637
imp 5398 89
all 5399
imp 5400 89
imp 5401 1679
all 5402
all 5403
s 5382
+ 5405 1
s 942
* 5407 5
s 5408
= 5406 5409
imp 5410 89
all 5411
imp 5412 89
* 1 5409
+ 5414 5382
= 17 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5413 5420
imp 5421 89
imp 5422 89
imp 5404 5423
imp 5424 89
imp 5425 89
imp 333 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
= 391 670
imp 5435 89
all 5436
imp 5437 89
= 2895 677
imp 5439 89
all 5440
imp 5441 89
= 179 3733
imp 5443 89
all 5444
imp 5445 89
imp 5446 3163
all 5447
all 5448
* 353 1414
s 5450
+ 5451 1
s 1460
* 5453 5
s 5454
= 5452 5455
imp 5456 89
all 5457
imp 5458 89
* 1 5455
+ 5460 5450
= 17 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5459 5466
imp 5467 89
imp 5468 89
imp 5449 5469
imp 5470 89
imp 5471 89
imp 333 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 4897 5367
imp 5480 5481
imp 5442 5482
+ 942 1
= 5484 843
imp 5485 89
all 5486
imp 5487 89
= 179 3819
imp 5489 89
all 5490
imp 5491 89
imp 5492 3357
all 5493
all 5494
s 3637
* 5496 5
s 5497
= 391 5498
imp 5499 89
all 5500
imp 5501 89
* 1 5498
+ 5503 137
= 17 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5502 5509
imp 5510 89
imp 5511 89
imp 5495 5512
imp 5513 89
imp 5514 89
imp 333 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 4924 1179
imp 5523 5524
imp 5488 5525
all 5526
+ 1460 1
= 5528 122
imp 5529 89
all 5530
imp 5531 89
s 1663
= 179 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 3457
all 5538
all 5539
s 3733
* 5541 5
s 5542
= 391 5543
imp 5544 89
all 5545
imp 5546 89
* 1 5543
+ 5548 137
= 17 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5547 5554
imp 5555 89
imp 5556 89
imp 5540 5557
imp 5558 89
imp 5559 89
imp 333 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 3515 1179
imp 5568 5569
imp 5532 5570
all 5571
all 5572
imp 1361 3919
all 5574
all 5575
imp 5576 1380
imp 5577 89
imp 5578 89
imp 333 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 3978 1179
imp 5587 5588
imp 142 5589
all 5590
all 5591
all 5592
spec 1398 670 2010
spec 5593 469 5594
spec 5573 353 5595
spec 5527 1185 5596
spec 5483 1 5597
= 1655 137
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
spec 4250 122 4251
mp 5603 5604 2010
mp 5438 5598 5605
imp 3253 1380
imp 5607 89
imp 5608 89
imp 333 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
* 122 1414
s 5618
+ 5619 1
= 5620 5455
imp 5621 89
all 5622
imp 5623 89
+ 5460 5618
= 17 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5624 5630
imp 5631 89
imp 5632 89
imp 5449 5633
imp 5634 89
imp 5635 89
imp 333 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 3703 5644
imp 836 3357
all 5646
all 5647
imp 5648 930
imp 5649 89
imp 5650 89
imp 333 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 946 3357
all 5660
all 5661
* 122 1663
s 5663
+ 5664 1
= 5665 955
imp 5666 89
all 5667
imp 5668 89
+ 960 5663
= 17 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 5669 5675
imp 5676 89
imp 5677 89
imp 5662 5678
imp 5679 89
imp 5680 89
imp 333 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5659 5689
all 5690
spec 983 670 2010
spec 5691 122 5692
spec 5645 5 5693
mp 5617 5694 2010
mp 5434 5606 5695
mp 4870 5696 2010
mp 5375 5397 5697
spec 4898 1 2010
mp 4870 5699 2010
mp 538 5698 5700
mp 5328 5371 5701
intro 5702
imp 3703 1694
spec 5704 5 2010
mp 5617 5705 2010
mp 5111 5703 5706
mp 89 2010 5707
intro 5708
gen 5709
mp 5303 5322 5710
intro 5711
dne 5712
mp 89 2010 5713
intro 5714
gen 5715
mp 5282 5301 5716
intro 5717
dne 5718
intro 5719
dne 5720
intro 5721
mp 1494 2010 5722
imp 3264 89
all 5724
spec 5320 17 5321
= 1055 17
imp 5727 89
all 5728
imp 5729 89
imp 1179 1059
imp 5730 5731
all 5732
spec 1183 5 2010
spec 5733 1 5734
spec 1181 137 5735
imp 4859 5161
imp 5737 89
imp 5738 89
imp 333 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
= 3141 353
imp 5748 89
all 5749
imp 5750 89
= 2895 3735
imp 5752 89
all 5753
imp 5754 89
+ 3740 353
= 17 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5755 5761
imp 5762 89
imp 5763 89
imp 4886 5764
imp 5765 89
imp 5766 89
imp 333 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 3703 1144
imp 5775 5776
imp 5751 5777
= 3334 670
imp 5779 89
all 5780
imp 5781 89
= 391 3821
imp 5783 89
all 5784
imp 5785 89
+ 3826 137
= 17 5787
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 5786 5792
imp 5793 89
imp 5794 89
imp 4913 5795
imp 5796 89
imp 5797 89
imp 333 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 3633 3357
all 5807
all 5808
imp 5809 3653
imp 5810 89
imp 5811 89
imp 333 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 1179
imp 5806 5821
imp 5782 5822
all 5823
= 3435 122
imp 5825 89
all 5826
imp 5827 89
= 179 3341
imp 5829 89
all 5830
imp 5831 89
imp 5832 3457
all 5833
all 5834
* 5533 5
s 5836
= 391 5837
imp 5838 89
all 5839
imp 5840 89
* 1 5837
+ 5842 137
= 17 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5841 5848
imp 5849 89
imp 5850 89
imp 5835 5851
imp 5852 89
imp 5853 89
imp 333 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 5569
imp 5828 5863
all 5864
all 5865
spec 5593 353 5594
spec 5866 122 5867
spec 5824 5 5868
spec 5778 1 5869
mp 5602 5870 2010
mp 5747 5871 2010
mp 3264 5872 2010
mp 1179 5736 5873
spec 536 17 2010
spec 5704 1 2010
mp 3264 5876 2010
mp 1543 5875 5877
intro 5878
mp 538 5874 5879
mp 2094 2010 5880
intro 5881
gen 5882
mp 5725 5726 5883
intro 5884
dne 5885
intro 5886
gen 5887
intro 5888
mp 1495 5723 5889
intro 5890
intro 5891
intro 5892
intro 5893
intro 5894
gen 5895
gen 5896
gen 5897
gen 5898
gen 5899
mp 1507 5280 5900
intro 5901
spec 433 1 2010
= 137 203
imp 5904 89
all 5905
spec 208 122 2010
mp 1140 5907 2010
= 158 17
* 158 203
= 5910 230
* 156 203
* 122 203
= 5912 5913
= 156 122
imp 5914 5915
* 1319 203
= 5917 231
= 1319 5
imp 5918 5919
all 5920
spec 239 158 2010
spec 5921 17 5922
spec 5916 1 5923
= 5342 431
* 156 353
= 5926 1
* 137 122
* 5928 5
* 17 137
* 353 137
* 5931 17
= 5932 1
* 1 353
= 1447 5934
spec 66 137 2010
spec 5935 17 5936
subst 5933 156 5930 5937 2010
* 5 3048
= 1 5932
* 3048 5
* 137 353
* 5942 17
= 5943 1
* 5 137
* 122 5945
* 17 353
* 137 5947
= 5948 1
* 5 122
* 5950 137
* 5930 1
* 17 1055
= 5952 5953
* 158 1
* 122 59
= 5955 5956
all 5957
spec 86 5 2010
spec 5958 122 5959
spec 5954 137 5960
* 158 137
= 5926 5934
= 1055 3761
spec 66 122 2010
spec 5964 5 5965
refl 5962
law 5967
subst 5963 158 5950 5966 5968
= 1 5926
* 137 70
= 5342 5971
* 353 5
* 5973 1
* 353 59
= 5974 5975
all 5976
spec 86 122 2010
spec 5977 5 5978
spec 5972 137 5979
subst 5970 5962 5946 5980 5968
subst 5949 5962 5951 5969 5981
subst 5949 5951 5939 5961 5982
* 122 2618
* 353 17
* 137 5985
= 5986 1055
spec 5935 5 5936
refl 5984
law 5989
subst 5987 2618 5945 5988 5990
* 5942 1
* 137 1447
= 5992 5993
spec 5977 137 5978
spec 5994 5 5995
subst 5944 5984 5946 5991 5996
subst 5944 5946 5939 5983 5997
= 5932 1542
spec 5935 122 5936
refl 5929
law 6001
subst 5999 5928 3048 6000 6002
subst 5933 5941 5939 5998 6003
subst 5940 5929 5939 6004 6002
subst 5927 5951 5939 5961 5969
subst 5927 5939 5929 6005 6006
subst 5927 5929 5930 5938 6007
subst 5925 137 203 2010 6008
mp 5911 5924 6009
mp 5909 2010 6010
intro 6011
gen 6012
mp 5906 5908 6013
intro 6014
dne 6015
mp 1176 5903 6016
intro 6017
mp 435 2010 6018
intro 6019
gen 6020
mp 1403 2010 6021
intro 6022
dne 6023
intro 6024
intro 6025
gen 6026
gen 6027
gen 6028
mp 1409 5902 6029
intro 6030
spec 5320 1 5321
= 1055 122
imp 6033 89
all 6034
imp 6035 89
= 2895 1462
imp 6037 89
all 6038
imp 6039 89
+ 1467 353
= 17 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6040 6046
imp 6047 89
imp 6048 89
imp 1682 6049
imp 6050 89
imp 6051 89
imp 333 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
* 670 122
s 6061
+ 6062 1
= 6063 1462
imp 6064 89
all 6065
imp 6066 89
+ 1467 6061
= 17 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6067 6073
imp 6074 89
imp 6075 89
imp 1682 6076
imp 6077 89
imp 6078 89
imp 333 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
* 677 137
s 6088
+ 6089 1
= 6090 3639
imp 6091 89
all 6092
imp 6093 89
+ 3644 6088
= 17 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6094 6100
imp 6101 89
imp 6102 89
imp 3636 6103
imp 6104 89
imp 6105 89
imp 333 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
= 2618 1
imp 3664 6115
imp 6114 6116
= 391 3735
imp 6118 89
all 6119
imp 6120 89
+ 3740 137
= 17 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6121 6127
imp 6128 89
imp 6129 89
imp 3732 6130
imp 6131 89
imp 6132 89
imp 333 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 3760 114
imp 6141 6142
all 6143
imp 3504 1279
imp 6145 89
imp 6146 89
imp 333 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 3515 114
imp 6155 6156
all 6157
all 6158
spec 1295 670 2010
spec 6159 137 6160
spec 6144 431 6161
spec 6117 17 6162
imp 669 3163
all 6164
all 6165
* 469 5
s 6167
= 6090 6168
imp 6169 89
all 6170
imp 6171 89
* 1 6168
+ 6173 6088
= 17 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 6172 6179
imp 6180 89
imp 6181 89
imp 6166 6182
imp 6183 89
imp 6184 89
imp 333 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
+ 1663 677
= 179 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 3163
all 6199
all 6200
* 677 122
s 6202
+ 6203 1
+ 876 353
s 6205
* 6206 5
s 6207
= 6204 6208
imp 6209 89
all 6210
imp 6211 89
* 1 6208
+ 6213 6202
= 17 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6212 6219
imp 6220 89
imp 6221 89
imp 6201 6222
imp 6223 89
imp 6224 89
imp 333 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 3177 6233
+ 3147 670
= 179 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 3357
all 6240
all 6241
* 843 122
s 6243
+ 6244 1
+ 1414 137
s 6246
* 6247 5
s 6248
= 6245 6249
imp 6250 89
all 6251
imp 6252 89
* 1 6249
+ 6254 6243
= 17 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6253 6260
imp 6261 89
imp 6262 89
imp 6242 6263
imp 6264 89
imp 6265 89
imp 333 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 5659 6274
all 6275
= 5484 3639
imp 6277 89
all 6278
imp 6279 89
+ 3644 670
= 17 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6280 6286
imp 6287 89
imp 6288 89
imp 4859 6289
imp 6290 89
imp 6291 89
imp 333 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 836 3457
all 6301
all 6302
imp 6303 930
imp 6304 89
imp 6305 89
imp 333 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
+ 3341 670
= 179 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 3457
all 6320
all 6321
+ 1663 137
s 6323
* 6324 5
s 6325
= 1321 6326
imp 6327 89
all 6328
imp 6329 89
* 1 6326
+ 6331 1319
= 17 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6330 6337
imp 6338 89
imp 6339 89
imp 6322 6340
imp 6341 89
imp 6342 89
imp 333 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6314 6351
all 6352
all 6353
imp 4897 6354
imp 836 3919
all 6356
all 6357
imp 6358 930
imp 6359 89
imp 6360 89
imp 333 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 1315 3919
all 6370
all 6371
imp 6372 1339
imp 6373 89
imp 6374 89
imp 333 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6369 6383
all 6384
all 6385
imp 5659 6386
all 6387
spec 1356 670 2010
spec 6388 353 6389
spec 6355 122 6390
mp 6300 6391 2010
spec 6276 5 6392
spec 6234 1 6393
mp 5296 6394 2010
subst 6193 637 137 2010 6395
mp 6087 6163 6396
mp 6060 6397 2010
= 431 431
= 1055 2618
imp 6400 89
spec 6401 1 2010
refl 431
law 6403
mp 6399 6402 6404
intro 6405
subst 1451 431 17 6398 6406
mp 6036 2010 6407
intro 6408
gen 6409
mp 5298 6032 6410
intro 6411
dne 6412
mp 435 2010 6413
intro 6414
gen 6415
mp 141 2010 6416
intro 6417
dne 6418
intro 6419
intro 6420
intro 6421
gen 6422
gen 6423
gen 6424
gen 6425
gen 6426
mp 1399 6031 6427
intro 6428
imp 946 1012
all 6430
all 6431
imp 6432 1243
imp 6433 89
imp 6434 89
imp 333 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
+ 843 942
= 179 6444
imp 6445 89
all 6446
imp 6447 89
imp 6448 1012
all 6449
all 6450
+ 670 390
s 6452
* 6453 5
s 6454
= 1321 6455
imp 6456 89
all 6457
imp 6458 89
* 1 6455
+ 6460 1319
= 17 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6459 6466
imp 6467 89
imp 6468 89
imp 6451 6469
imp 6470 89
imp 6471 89
imp 333 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6443 6480
all 6481
imp 1352 6482
all 6483
imp 337 1114
all 6485
all 6486
imp 6487 1216
imp 6488 89
imp 6489 89
imp 333 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
+ 677 0
= 179 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 1114
all 6504
all 6505
s 5928
+ 6507 1
+ 353 0
s 6509
* 6510 5
s 6511
= 6508 6512
imp 6513 89
all 6514
imp 6515 89
* 1 6512
+ 6517 5928
= 17 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6516 6523
imp 6524 89
imp 6525 89
imp 6506 6526
imp 6527 89
imp 6528 89
imp 333 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6498 6537
all 6538
ind 1352
+ 843 0
= 179 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 1012
all 6546
all 6547
+ 670 0
s 6549
* 6550 5
s 6551
= 818 6552
imp 6553 89
all 6554
imp 6555 89
* 1 6552
+ 6557 122
= 17 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6556 6563
imp 6564 89
imp 6565 89
imp 6548 6566
imp 6567 89
imp 6568 89
imp 333 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
= 1 69
= 70 17
imp 337 1012
all 6580
all 6581
imp 6582 1216
imp 6583 89
imp 6584 89
imp 333 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 308
spec 1229 122 2010
spec 6594 1 6595
mp 6498 6596 2010
subst 1896 1 51 6597 2259
spec 53 5 2010
subst 6579 51 1 6598 6599
refl 59
law 6601
subst 6578 59 5 6600 6602
imp 669 1012
all 6604
all 6605
= 2895 6168
imp 6607 89
all 6608
imp 6609 89
+ 6173 353
= 17 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6610 6616
imp 6617 89
imp 6618 89
imp 6606 6619
imp 6620 89
imp 6621 89
imp 333 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
+ 17 0
+ 122 0
= 1 6632
add0 17
law 6634
refl 6631
law 6636
subst 6633 6631 17 6635 6637
subst 6630 17 6631 6638 2010
subst 6577 5 59 6603 6639
intro 6640
gen 6641
mp 6539 6540 6642
= 5 5934
imp 6644 89
imp 1444 6645
imp 6646 89
imp 6647 89
all 6648
= 179 1460
imp 6650 89
all 6651
imp 6652 89
imp 6653 1430
all 6654
all 6655
s 716
* 6657 5
s 6658
= 818 6659
imp 6660 89
all 6661
imp 6662 89
* 1 6659
+ 6664 122
= 17 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6663 6670
imp 6671 89
imp 6672 89
imp 6656 6673
imp 6674 89
imp 6675 89
imp 333 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
* 1 670
= 5 6685
imp 6686 89
imp 3264 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6684 6692
imp 946 1679
all 6694
all 6695
imp 6696 1243
imp 6697 89
imp 6698 89
imp 333 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
* 1 677
= 5 6708
imp 6709 89
imp 3177 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6707 6715
all 6716
spec 1265 137 2010
spec 6717 5 6718
spec 6693 1 6719
mp 6443 6720 2010
+ 876 1460
= 179 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 1430
all 6727
all 6728
* 670 137
s 6730
+ 6731 1
+ 677 716
s 6733
* 6734 5
s 6735
= 6732 6736
imp 6737 89
all 6738
imp 6739 89
* 1 6736
+ 6741 6730
= 17 6742
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 6740 6747
imp 6748 89
imp 6749 89
imp 6729 6750
imp 6751 89
imp 6752 89
imp 333 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
+ 1414 3637
= 179 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 1679
all 6767
all 6768
s 6444
* 6770 5
s 6771
= 818 6772
imp 6773 89
all 6774
imp 6775 89
* 1 6772
+ 6777 122
= 17 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6776 6783
imp 6784 89
imp 6785 89
imp 6769 6786
imp 6787 89
imp 6788 89
imp 333 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
* 431 353
* 2618 670
= 6799 1
* 122 5934
* 137 1185
= 6802 1055
subst 1085 5 5934 2010 2510
refl 6801
law 6805
subst 6803 5934 5 6804 6806
* 1 950
= 1 6802
= 6802 1
* 1255 353
* 5945 1
* 5 1055
= 6812 6813
spec 86 1 2010
spec 85 122 6815
spec 6814 353 6816
= 6799 6685
spec 5964 1 5965
refl 6798
law 6820
subst 6818 431 1255 6819 6821
= 1 6799
* 2618 1
* 137 59
= 6824 6825
spec 5977 1 5978
spec 6826 353 6827
subst 6823 6798 6801 6828 6821
subst 6810 6798 6811 6822 6829
subst 6810 6811 6808 6817 6830
subst 6809 6801 6808 6831 6806
subst 6800 6811 6808 6817 6822
subst 6800 6808 6801 6832 6833
subst 6800 6801 158 6807 6834
imp 669 1679
all 6836
all 6837
* 6088 876
s 6839
+ 6840 1
= 6841 6168
imp 6842 89
all 6843
imp 6844 89
+ 6173 6839
= 17 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6845 6851
imp 6852 89
imp 6853 89
imp 6838 6854
imp 6855 89
imp 6856 89
imp 333 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
s 143
+ 137 178
+ 353 122
s 6868
= 6869 1
+ 17 137
+ 51 6871
+ 353 469
= 1 6873
= 6873 1
+ 51 17
+ 137 6876
+ 51 122
+ 353 6878
= 6879 1
+ 51 143
+ 51 6868
= 6882 396
+ 1 353
= 1508 6884
spec 15 137 2010
spec 6885 17 6886
refl 6881
law 6888
subst 6883 143 6871 6887 6889
+ 353 396
+ 51 1508
= 6891 6892
+ 670 8
+ 5 1655
= 6894 6895
all 6896
spec 34 137 2010
spec 6897 51 6898
spec 6893 17 6899
subst 6880 6881 6872 6890 6900
= 6873 1508
= 469 1
+ 17 51
+ 1 122
= 123 6905
spec 15 17 2010
spec 6906 51 6907
+ 122 51
= 1 6909
= 6909 1
s 6631
s 6632
= 6913 203
refl 6912
law 6915
subst 6914 6631 17 6635 6916
addS 17 0
law 6918
subst 6911 6912 178 6917 6919
refl 6904
law 6921
subst 6910 6904 178 6920 6922
subst 6903 6904 6876 6908 6923
refl 6867
law 6925
subst 6902 178 6876 6924 6926
subst 6875 6877 6872 6901 6927
subst 6874 6867 6872 6928 6926
+ 6871 51
+ 122 353
+ 6931 51
= 6932 1
+ 51 137
+ 17 6934
+ 122 396
+ 51 123
= 6936 6937
+ 137 8
+ 5 138
= 6939 6940
all 6941
spec 34 17 2010
spec 6942 51 6943
spec 6938 137 6944
+ 137 51
+ 17 6946
+ 353 51
+ 122 6948
= 6949 123
spec 6885 51 6886
refl 6947
law 6952
subst 6950 6946 6934 6951 6953
+ 6931 1
+ 122 1508
= 6955 6956
+ 137 5
+ 6958 1
= 6959 6939
all 6960
spec 23 17 2010
spec 6961 137 6962
spec 6957 51 6963
subst 6933 6947 6935 6954 6964
subst 6933 6935 6872 6945 6965
s 6871
= 1 6932
+ 6871 0
s 6969
+ 6931 0
s 6971
= 6972 203
add0 6871
law 6974
refl 6970
law 6976
subst 6973 6969 6871 6975 6977
addS 6871 0
law 6979
subst 6933 6970 6967 6978 6980
refl 6930
law 6982
subst 6968 6930 6967 6981 6983
= 6869 203
refl 6866
law 6986
subst 6985 143 6871 6887 6987
subst 6870 6967 6930 6984 6988
subst 6870 6930 6872 6966 6989
subst 6870 6872 6867 6929 6990
+ 876 677
= 179 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 1430
all 6997
all 6998
+ 677 353
s 7000
* 7001 5
s 7002
= 6063 7003
imp 7004 89
all 7005
imp 7006 89
* 1 7003
+ 7008 6061
= 17 7009
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 7007 7014
imp 7015 89
imp 7016 89
imp 6999 7017
imp 7018 89
imp 7019 89
imp 333 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
+ 1414 843
= 179 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 1679
all 7034
all 7035
s 1311
* 7037 5
s 7038
= 818 7039
imp 7040 89
all 7041
imp 7042 89
* 1 7039
+ 7044 122
= 17 7045
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 7043 7050
imp 7051 89
imp 7052 89
imp 7036 7053
imp 7054 89
imp 7055 89
imp 333 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
s 7029
= 179 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 1679
all 7070
all 7071
* 122 876
s 7073
+ 7074 1
s 7037
* 7076 5
s 7077
= 7075 7078
imp 7079 89
all 7080
imp 7081 89
* 1 7078
+ 7083 7073
= 17 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 7082 7089
imp 7090 89
imp 7091 89
imp 7072 7092
imp 7093 89
imp 7094 89
imp 333 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7064 7103
imp 946 3163
all 7105
all 7106
= 5620 955
imp 7108 89
all 7109
imp 7110 89
+ 960 5618
= 17 7112
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 7111 7117
imp 7118 89
imp 7119 89
imp 7107 7120
imp 7121 89
imp 7122 89
imp 333 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 5317 7131
all 7132
spec 983 353 2010
spec 7133 143 7134
spec 7104 431 7135
= 6204 7039
imp 7137 89
all 7138
imp 7139 89
+ 7044 6202
= 17 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7140 7146
imp 7147 89
imp 7148 89
imp 7036 7149
imp 7150 89
imp 7151 89
imp 333 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 3264 7160
spec 7161 1 2010
mp 1444 7162 2010
mp 7028 7136 7163
subst 6865 6866 6867 6991 7164
subst 6797 6798 158 6835 7165
intro 7166
mp 6644 2010 2010
intro 7168
intro 7169
mp 6646 2010 7170
intro 7171
dne 7172
mp 6644 7167 7173
intro 7174
mp 1444 2010 2010
intro 7176
intro 7177
mp 6646 2010 7178
intro 7179
dne 7180
mp 1444 7175 7181
intro 7182
mp 6647 7183 2010
mp 6761 2010 7184
intro 7185
gen 7186
mp 6649 6721 7187
intro 7188
dne 7189
intro 7190
gen 7191
intro 7192
gen 7193
mp 6484 6643 7194
intro 7195
gen 7196
gen 7197
gen 7198
mp 1357 6429 7199
intro 7200
imp 6653 1114
all 7202
all 7203
= 391 6659
imp 7205 89
all 7206
imp 7207 89
+ 6664 137
= 17 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 7208 7214
imp 7215 89
imp 7216 89
imp 7204 7217
imp 7218 89
imp 7219 89
imp 333 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7204 6673
imp 7229 89
imp 7230 89
imp 333 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 114
imp 7228 7240
all 7241
all 7242
imp 1294 7243
all 7244
imp 337 926
all 7246
all 7247
= 391 320
imp 7249 89
all 7250
imp 7251 89
+ 325 137
= 17 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7252 7258
imp 7259 89
imp 7260 89
imp 7248 7261
imp 7262 89
imp 7263 89
imp 333 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7248 1216
imp 7273 89
imp 7274 89
imp 333 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 114
imp 7272 7284
all 7285
all 7286
ind 1294
imp 6498 308
spec 1229 17 2010
spec 7289 1 7290
mp 7283 7291 2010
subst 1896 1 51 7292 2259
spec 7289 5 7290
mp 7272 7294 2010
subst 2638 51 1 7293 7295
intro 7296
intro 7297
gen 7298
gen 7299
mp 7287 7288 7300
= 17 3761
imp 7302 89
imp 3127 7303
imp 7304 89
imp 7305 89
all 7306
imp 5401 1012
all 7308
all 7309
= 818 5409
imp 7311 89
all 7312
imp 7313 89
+ 5414 122
= 17 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7314 7320
imp 7321 89
imp 7322 89
imp 7310 7323
imp 7324 89
imp 7325 89
imp 333 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 1487 6645
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7334 7339
imp 946 1430
all 7341
all 7342
imp 7343 1243
imp 7344 89
imp 7345 89
imp 333 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 1738 6687
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7354 7359
all 7360
spec 1265 122 2010
spec 7361 17 7362
spec 7340 5 7363
mp 7228 7364 2010
= 17 5934
imp 7366 89
imp 1487 7367
imp 7368 89
imp 7369 89
all 7370
= 391 5409
imp 7372 89
all 7373
imp 7374 89
+ 5414 137
= 17 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 7375 7381
imp 7382 89
imp 7383 89
imp 7310 7384
imp 7385 89
imp 7386 89
imp 333 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 5446 1430
all 7396
all 7397
= 818 5455
imp 7399 89
all 7400
imp 7401 89
+ 5460 122
= 17 7403
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 7402 7408
imp 7409 89
imp 7410 89
imp 7398 7411
imp 7412 89
imp 7413 89
imp 333 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 4870 6687
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7422 7427
spec 6717 122 6718
spec 7428 5 7429
mp 7395 7430 2010
* 17 670
= 7432 1
mp 7366 2010 2010
intro 7434
intro 7435
mp 7368 2010 7436
intro 7437
dne 7438
subst 1812 17 5934 7439 2212
= 7432 6685
imp 1459 5135
imp 7442 89
imp 7443 89
imp 333 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
= 2895 3639
imp 7453 89
all 7454
imp 7455 89
+ 3644 353
= 17 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 7456 7462
imp 7463 89
imp 7464 89
imp 4859 7465
imp 7466 89
imp 7467 89
imp 333 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 4870 2638
imp 7476 7477
imp 4886 6130
imp 7479 89
imp 7480 89
imp 333 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 4897 114
imp 7489 7490
all 7491
spec 7492 5 2010
spec 7478 1 7493
= 122 354
imp 7495 89
imp 7452 7496
mp 7452 2010 2010
intro 7498
intro 7499
mp 7497 2010 7500
intro 7501
dne 7502
mp 7452 7494 7503
mp 1487 2010 2010
intro 7505
intro 7506
mp 7368 2010 7507
intro 7508
dne 7509
mp 1487 7504 7510
refl 354
law 7512
subst 7441 5 1 7511 7513
subst 7433 5934 17 7440 7514
mp 7495 2010 2010
intro 7516
intro 7517
mp 7497 2010 7518
intro 7519
dne 7520
subst 4149 354 17 7515 7521
mp 3604 2010 7522
intro 7523
gen 7524
mp 7371 7431 7525
intro 7526
dne 7527
mp 37 2010 7528
intro 7529
gen 7530
mp 7307 7365 7531
intro 7532
dne 7533
intro 7534
intro 7535
gen 7536
gen 7537
intro 7538
gen 7539
mp 7245 7301 7540
gen 7541
mp 1296 7201 7542
intro 7543
imp 7307 89
= 122 5934
imp 7546 89
imp 1487 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
* 716 17
s 7553
= 7 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 5
= 122 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
imp 7567 89
all 7568
= 353 345
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 343 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
all 7579
spec 506 5 2010
spec 7580 1 7581
spec 504 122 7582
= 137 6685
imp 7584 89
imp 4870 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
spec 7588 1 2010
= 137 326
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 324 7596
imp 7597 89
= 670 345
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 343 7603
imp 7604 89
= 670 1004
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 1003 7610
imp 7611 89
imp 7605 7612
imp 1361 7613
all 7614
all 7615
= 179 1366
imp 7617 89
all 7618
imp 7619 89
+ 1371 17
= 137 7621
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7620 7626
imp 7627 89
imp 7628 89
imp 7616 7629
imp 7630 89
imp 7631 89
imp 7598 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
spec 1485 17 2010
* 51 17
s 7639
= 256 7640
imp 7641 89
all 7642
imp 7643 89
* 1 7640
+ 7645 51
= 122 7646
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 7644 7651
imp 7652 89
* 357 137
s 7654
= 1101 7655
imp 7656 89
all 7657
imp 7658 89
* 1 7655
+ 7660 1099
= 353 7661
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
imp 7659 7666
imp 7667 89
imp 900 7668
imp 996 7669
all 7670
all 7671
imp 7672 7568
imp 7673 89
imp 7674 89
imp 7653 7675
imp 7676 89
spec 7635 5 2010
mp 7653 2010 2010
= 818 3637
imp 7680 89
all 7681
imp 7682 89
= 7 550
imp 7684 89
all 7685
imp 7686 89
* 1 550
+ 7688 5
= 670 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 7687 7694
imp 7695 89
s 469
* 7697 353
s 7698
= 999 7699
imp 7700 89
all 7701
imp 7702 89
* 1 7699
+ 7704 997
= 670 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7703 7710
imp 7711 89
imp 7696 7712
imp 7683 7713
* 357 670
s 7715
= 1417 7716
imp 7717 89
all 7718
imp 7719 89
* 1 7716
+ 7721 1415
= 677 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7720 7727
imp 7728 89
imp 686 7729
imp 5446 7730
all 7731
spec 7732 5 2010
spec 7714 1 7733
= 3141 1460
imp 7735 89
all 7736
imp 7737 89
= 818 843
imp 7739 89
all 7740
imp 7741 89
= 3334 5
imp 7743 89
all 7744
imp 7745 89
imp 7746 2743
imp 7742 7747
= 391 17
imp 7749 89
all 7750
imp 7751 89
= 391 5
imp 7753 89
all 7754
imp 7755 89
imp 118 7756
imp 7752 7757
all 7758
spec 135 6 2010
spec 7759 670 7760
spec 7748 942 7761
mp 996 7762 2010
spec 112 670 2010
mp 7738 7763 7764
mp 6653 7734 7765
mp 900 7766 2010
intro 7767
intro 7768
gen 7769
gen 7770
mp 7672 2010 7771
mp 7567 7772 2010
intro 7773
mp 7674 7679 7774
intro 7775
mp 7677 7678 7776
intro 7777
mp 7637 7638 7778
intro 7779
mp 1487 2010 7780
* 6657 17
s 7782
= 1187 7783
imp 7784 89
all 7785
imp 7786 89
* 1 7783
+ 7788 1185
= 122 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7787 7794
imp 7795 89
= 391 7783
imp 7797 89
all 7798
imp 7799 89
+ 7788 137
= 122 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7800 7806
imp 7807 89
* 5407 122
s 7809
= 2895 7810
imp 7811 89
all 7812
imp 7813 89
* 1 7810
+ 7815 353
= 137 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 7814 7821
imp 7822 89
= 7 7810
imp 7824 89
all 7825
imp 7826 89
+ 7815 5
= 137 7828
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
imp 7827 7833
imp 7834 89
imp 7835 4149
imp 7823 7836
* 5453 137
s 7838
= 179 7839
imp 7840 89
all 7841
imp 7842 89
* 1 7839
+ 7844 17
= 353 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7843 7850
imp 7851 89
= 7 7839
imp 7853 89
all 7854
imp 7855 89
+ 7844 5
= 353 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 7856 7862
imp 7863 89
imp 7864 114
imp 7852 7865
all 7866
= 179 550
imp 7868 89
all 7869
imp 7870 89
+ 7688 17
= 670 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7871 7877
imp 7878 89
imp 7696 114
imp 7879 7880
all 7881
all 7882
= 677 624
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 622 7888
imp 7889 89
= 677 770
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 769 7895
imp 7896 89
imp 7897 114
imp 7890 7898
all 7899
all 7900
all 7901
spec 783 17 2010
spec 7902 5 7903
spec 7883 390 7904
spec 7867 122 7905
spec 7837 5934 7906
mp 7808 7907 2010
= 2895 716
imp 7909 89
all 7910
imp 7911 89
= 5484 942
imp 7913 89
all 7914
imp 7915 89
* 942 122
s 7917
= 7 7918
imp 7919 89
all 7920
imp 7921 89
* 1 7918
+ 7923 5
= 137 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7922 7929
imp 7930 89
= 913 7810
imp 7932 89
all 7933
imp 7934 89
+ 7815 911
= 137 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7935 7941
imp 7942 89
imp 7931 7943
imp 7916 7944
imp 6653 7669
all 7946
spec 7947 137 2010
spec 7945 1 7948
spec 102 390 2010
mp 7912 7949 7950
mp 7567 7951 2010
mp 7796 7908 7952
mp 7546 7781 7953
intro 7954
mp 7549 7591 7955
intro 7956
mp 7590 2010 7957
intro 7958
gen 7959
mp 7569 7583 7960
intro 7961
dne 7962
intro 7963
mp 1242 2010 2010
intro 7965
intro 7966
mp 1244 2010 7967
intro 7968
dne 7969
mp 1242 7964 7970
intro 7971
mp 949 2010 2010
intro 7973
intro 7974
mp 1244 2010 7975
intro 7976
dne 7977
mp 949 7972 7978
intro 7979
mp 1245 2010 2010
intro 7981
intro 7982
mp 1247 2010 7983
intro 7984
dne 7985
mp 1245 7980 7986
intro 7987
mp 333 2010 2010
intro 7989
intro 7990
mp 1247 2010 7991
intro 7992
dne 7993
mp 333 7988 7994
intro 7995
mp 1248 7996 2010
mp 7552 2010 7997
intro 7998
gen 7999
mp 1250 2010 8000
intro 8001
dne 8002
mp 7545 2010 8003
intro 8004
gen 8005
mp 1253 2010 8006
intro 8007
dne 8008
intro 8009
gen 8010
gen 8011
gen 8012
mp 1266 7544 8013
intro 8014
= 391 7640
imp 8016 89
all 8017
imp 8018 89
+ 7645 137
= 122 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8019 8025
imp 8026 89
= 7 7640
imp 8028 89
all 8029
imp 8030 89
+ 7645 5
= 122 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8031 8037
imp 8038 89
= 122 1
imp 8039 8040
imp 8027 8041
* 51 122
s 8043
= 179 8044
imp 8045 89
all 8046
imp 8047 89
* 1 8044
+ 8049 17
= 137 8050
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 8048 8055
imp 8056 89
= 7 8044
imp 8058 89
all 8059
imp 8060 89
+ 8049 5
= 137 8062
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 8061 8067
imp 8068 89
imp 8069 114
imp 8057 8070
all 8071
= 670 624
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 622 8077
imp 8078 89
= 670 770
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 769 8084
imp 8085 89
imp 8086 114
imp 8079 8087
all 8088
all 8089
all 8090
spec 783 5 2010
spec 8091 1 8092
spec 781 0 8093
spec 8072 17 8094
spec 8042 51 8095
mp 1215 8096 2010
mp 333 8097 2010
intro 8098
mp 1215 2010 2010
intro 8100
intro 8101
mp 1217 2010 8102
intro 8103
dne 8104
mp 1215 8099 8105
intro 8106
mp 1203 2010 2010
intro 8108
intro 8109
mp 1217 2010 8110
intro 8111
dne 8112
mp 1203 8107 8113
intro 8114
mp 1218 2010 2010
intro 8116
intro 8117
mp 1220 2010 8118
intro 8119
dne 8120
mp 1218 8115 8121
intro 8122
mp 1220 2010 7991
intro 8124
dne 8125
mp 333 8123 8126
intro 8127
mp 1221 8128 2010
mp 1984 2010 8129
intro 8130
gen 8131
mp 1223 2010 8132
intro 8133
dne 8134
mp 307 2010 8135
intro 8136
gen 8137
mp 1226 2010 8138
intro 8139
dne 8140
intro 8141
gen 8142
gen 8143
mp 1230 8015 8144
intro 8145
= 1447 122
imp 8147 89
all 8148
imp 8149 89
= 6825 17
spec 8148 59 2010
* 353 69
= 8153 1
* 5985 5
= 8155 1
= 8155 64
refl 6824
law 8158
subst 8157 2618 122 2010 8159
subst 8156 431 17 2010 8160
= 1 8155
* 5985 1
* 353 70
= 8163 8164
* 670 5
* 8166 1
* 670 59
= 8167 8168
all 8169
spec 86 137 2010
spec 8170 5 8171
spec 8165 1 8172
subst 8162 6824 6825 8173 8159
subst 8154 6824 17 8161 8174
mp 8151 8152 8175
intro 8176
mp 8150 2010 8177
intro 8178
gen 8179
mp 434 2010 8180
intro 8181
dne 8182
mp 5730 2010 8183
intro 8184
gen 8185
mp 434 2010 8186
intro 8187
dne 8188
intro 8189
intro 8190
gen 8191
gen 8192
gen 8193
mp 1184 8146 8194
intro 8195
imp 1254 89
all 8197
imp 8198 89
imp 1173 8199
all 8200
imp 1227 89
all 8202
imp 8203 89
ind 1173
spec 8202 51 2010
mp 388 8206 3079
intro 8207
mp 8204 8205 8208
imp 7239 89
all 8210
imp 8211 89
spec 8210 1542 2010
* 122 670
s 8214
+ 8215 1
= 8216 6659
imp 8217 89
all 8218
imp 8219 89
+ 6664 8214
= 17 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8220 8226
imp 8227 89
imp 8228 89
imp 7204 8229
imp 8230 89
imp 8231 89
imp 333 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 1128 8240
* 122 677
s 8242
+ 8243 1
= 8244 955
imp 8245 89
all 8246
imp 8247 89
+ 960 8242
= 17 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 8248 8254
imp 8255 89
imp 8256 89
imp 6432 8257
imp 8258 89
imp 8259 89
imp 333 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 1310 8268
all 8269
spec 983 17 2010
spec 8270 5 8271
spec 8241 1 8272
mp 941 8273 2010
mp 980 8213 8274
intro 8275
mp 8212 2010 8276
intro 8277
gen 8278
mp 1172 2010 8279
intro 8280
dne 8281
intro 8282
gen 8283
mp 8201 8209 8284
gen 8285
mp 1175 8196 8286
intro 8287
= 25 51
imp 8289 89
all 8290
imp 8291 89
imp 8292 1625
imp 991 1625
imp 7283 1044
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 1179 89
imp 1054 8300
imp 1083 8301
imp 8302 89
imp 8299 8303
imp 8304 89
imp 8305 89
imp 8294 8306
imp 8307 89
imp 8308 89
imp 8293 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 1902 8314
imp 1911 1625
imp 8316 89
imp 8315 8317
imp 8318 89
spec 1166 0 2010
mp 1902 2010 2010
intro 8321
dne 8322
intro 8323
mp 8315 2010 8324
intro 2516
mp 8316 8325 8326
intro 8327
mp 8319 8320 8328
intro 8329
mp 1168 2010 8330
intro 8331
imp 1159 89
all 8333
spec 1078 1 2010
spec 1077 5 8335
imp 2085 89
all 8337
imp 8338 89
spec 8337 1 2010
intro 2010
mp 1160 2010 8341
mp 1091 2010 2010
intro 8343
dne 8344
intro 8345
mp 1162 8342 8346
intro 8347
mp 1165 8340 8348
intro 8349
mp 8339 2010 8350
intro 8351
gen 8352
mp 8334 8336 8353
intro 8354
dne 8355
mp 1168 2010 8356
intro 8357
mp 1911 8332 8358
intro 8359
dne 8360
gen 8361
gen 8362
mp 1170 8288 8363
intro 8364
imp 5033 89
spec 1078 5 2010
spec 8366 1 8367
imp 1805 89
all 8369
imp 8370 89
imp 1761 89
all 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
spec 8375 5 2010
spec 1787 1 2010
mp 1071 8379 2010
intro 8380
mp 1789 8378 8381
intro 8382
mp 8377 2010 8383
intro 8384
gen 8385
mp 1073 2010 8386
intro 8387
dne 8388
mp 8371 2010 8389
intro 8390
gen 8391
mp 1076 8368 8392
intro 8393
dne 8394
gen 8395
gen 8396
mp 1079 8365 8397
intro 8398
imp 247 8366
all 8400
all 8401
= 7 6
imp 8403 89
all 8404
imp 8405 89
= 7 178
imp 8407 89
all 8408
imp 8409 89
imp 8410 8366
imp 247 5036
all 8412
spec 8413 203 2010
spec 8411 1 8414
spec 102 203 2010
mp 8406 8415 8416
gen 8417
intro 8418
all 8411
imp 8401 8420
all 8421
= 7 0
imp 8423 89
all 8424
imp 8425 89
imp 8426 1077
all 8427
ind 8401
spec 191 1 2010
imp 107 196
imp 337 8431
= 818 17
imp 8433 89
all 8434
imp 8435 89
imp 118 2743
imp 8436 8437
all 8438
spec 135 203 2010
spec 8439 0 8440
spec 8432 1 8441
mp 8426 8442 2010
mp 107 8443 2497
mp 190 8430 8444
intro 8445
dne 8446
intro 8447
gen 8448
mp 8428 8429 8449
imp 1095 89
imp 988 1625
imp 989 1625
= 64 17
imp 8454 89
imp 6593 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 1903 1060
imp 1053 8461
imp 8462 89
imp 8460 8463
imp 8464 89
imp 8465 89
imp 8453 8466
imp 8467 89
imp 8468 89
imp 8452 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
spec 5032 0 2010
imp 1095 1625
imp 201 1625
= 64 5
imp 8478 89
imp 6498 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 202 1145
imp 1139 8485
imp 8486 89
imp 8484 8487
imp 8488 89
imp 8489 89
imp 8477 8490
imp 8491 89
imp 8492 89
imp 8476 8493
imp 8494 89
spec 8472 1 2010
mp 8476 2010 8326
mp 8477 2010 8326
imp 7248 377
imp 8499 89
imp 8500 89
imp 333 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 56 89
imp 8509 8510
imp 8511 89
spec 8482 51 2010
spec 388 17 2010
mp 8509 2010 8514
mp 56 8515 3047
intro 8516
mp 8512 8513 8517
intro 8518
mp 8484 2010 8519
intro 8341
mp 8486 8520 8521
intro 8522
mp 8489 8498 8523
intro 8524
mp 8492 8497 8525
intro 8526
mp 8495 8496 8527
intro 8528
mp 8474 8475 8529
intro 8530
mp 8366 2010 8531
intro 8532
imp 3103 89
all 8534
imp 8535 89
imp 3206 89
all 8537
imp 8538 89
imp 585 8539
spec 8540 1 2010
+ 320 1
= 8542 17
imp 8543 89
all 8544
imp 8545 89
= 7 320
imp 8547 89
all 8548
imp 8549 89
= 179 7640
imp 8551 89
all 8552
imp 8553 89
+ 7640 1
= 8555 5
imp 8556 89
all 8557
imp 8558 89
imp 8559 196
imp 8554 8560
s 55
spec 8439 8562 8440
spec 8561 5 8563
= 203 8562
= 6 1
imp 8566 196
spec 120 203 2010
spec 8567 8562 8568
= 1 320
= 320 1
+ 1 51
spec 15 1 2010
spec 14 51 8573
+ 5 51
= 1 8575
= 8575 1
+ 1 0
s 8578
+ 5 0
s 8580
= 8581 203
add0 1
law 8583
refl 8579
law 8585
subst 8582 8578 1 8584 8586
addS 1 0
law 8588
subst 8577 8579 203 8587 8589
refl 8572
law 8591
subst 8576 8572 203 8590 8592
= 320 203
refl 8562
law 8595
subst 8594 55 1 3047 8596
subst 8571 203 8572 8593 8597
subst 8571 8572 396 8574 8598
subst 8570 8562 396 8599 8596
subst 8566 8572 396 8574 8593
subst 8566 396 8562 8600 8601
mp 8565 8569 8602
mp 8550 8564 8603
+ 2618 1
= 8605 17
imp 8606 89
all 8607
imp 8608 89
= 8542 2618
imp 8610 89
all 8611
imp 8612 89
= 8555 5985
imp 8614 89
all 8615
imp 8616 89
+ 5985 1
= 8618 5
imp 8619 89
all 8620
imp 8621 89
imp 8622 8559
imp 8617 8623
+ 8044 1
= 8625 17
imp 8626 89
all 8627
imp 8628 89
= 8625 5
imp 8630 89
all 8631
imp 8632 89
imp 118 8633
imp 8629 8634
all 8635
spec 135 8562 2010
spec 8636 431 8637
spec 8624 5 8638
= 8555 5973
imp 8640 89
all 8641
imp 8642 89
imp 118 8643
imp 400 8644
imp 1413 8645
= 8555 8166
imp 8647 89
all 8648
imp 8649 89
imp 118 8650
imp 400 8651
imp 1704 8652
all 8653
= 8555 158
imp 8655 89
all 8656
imp 8657 89
imp 118 8658
imp 400 8659
imp 1139 8660
all 8661
all 8662
spec 412 51 2010
spec 8663 122 8664
spec 8654 1 8665
spec 8646 1 8666
imp 988 89
imp 2611 89
= 7 353
imp 8670 89
all 8671
imp 8672 89
imp 8669 8673
spec 249 122 2010
spec 8674 51 8675
mp 8668 8676 2010
mp 1053 8667 8677
= 1055 0
mul0 122
law 8680
subst 8679 0 1 2260 8681
= 1 2618
subst 8683 431 5 2010 6404
subst 2638 431 0 8682 8684
mp 989 2010 8685
intro 8686
mp 201 8687 2517
intro 8688
mp 2176 2498 8689
mp 422 8678 8690
spec 102 1 2010
mp 102 8691 8692
mp 8613 8639 8693
imp 6115 8622
spec 120 431 2010
spec 8695 5 8696
mp 1141 8697 2010
mp 8609 8694 8698
mp 8546 8604 8699
mp 247 8541 8700
imp 3331 89
all 8702
imp 8703 89
imp 3431 89
all 8705
imp 8706 89
imp 3515 3788
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 3769 3486
imp 3480 8713
imp 8714 89
imp 8712 8715
imp 8716 89
imp 8717 89
imp 3786 8718
imp 8719 89
imp 8720 89
imp 3501 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
= 469 0
imp 3338 8730
imp 2113 8730
imp 5446 3357
all 8733
all 8734
imp 8735 7411
imp 8736 89
imp 8737 89
imp 333 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 2116
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 3389
imp 8752 89
imp 8753 89
imp 8732 8754
imp 8755 89
imp 8756 89
imp 8731 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
spec 8727 178 2010
= 178 0
imp 3145 8764
imp 1661 8764
imp 5401 3163
all 8767
all 8768
imp 8769 7323
imp 8770 89
imp 8771 89
imp 333 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 3606
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 1705 4524
imp 3186 8786
imp 8787 89
imp 8785 8788
imp 8789 89
imp 8790 89
imp 8766 8791
imp 8792 89
imp 8793 89
imp 8765 8794
imp 8795 89
spec 8760 5 2010
mp 3145 2010 2010
intro 8798
dne 8799
intro 8800
mp 8765 2010 8801
mp 1661 2010 2010
intro 8803
dne 8804
intro 8805
mp 8766 2010 8806
imp 6653 1679
all 8808
all 8809
= 7075 6659
imp 8811 89
all 8812
imp 8813 89
+ 6664 7073
= 17 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8814 8820
imp 8821 89
imp 8822 89
imp 8810 8823
imp 8824 89
imp 8825 89
imp 333 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
* 6685 5
= 8835 137
imp 8836 89
imp 8834 8837
imp 8838 89
spec 8783 6685 2010
= 5620 5409
imp 8841 89
all 8842
imp 8843 89
+ 5414 5618
= 17 8845
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 8844 8850
imp 8851 89
imp 8852 89
imp 8769 8853
imp 8854 89
imp 8855 89
imp 333 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 3296 8864
spec 5691 17 5692
spec 8865 1 8866
mp 1738 8867 2010
mp 8834 2010 8868
* 911 17
= 8870 1
* 670 64
* 677 5110
= 8873 1
= 8873 3187
refl 8872
law 8876
subst 8875 64 122 2010 8877
subst 8874 6061 137 2010 8878
* 1 1185
= 1 8873
* 1 8166
* 677 17
* 5 8883
= 8884 59
= 3187 6708
spec 66 670 2010
spec 8886 5 8887
refl 8882
law 8889
subst 8885 8166 1185 8888 8890
* 911 1
* 5 3187
= 8892 8893
spec 85 670 6815
spec 8894 5 8895
* 1706 5
* 677 5
* 8898 17
= 8899 1542
spec 8886 1 8887
refl 8897
law 8902
subst 8900 1706 6685 8901 8903
= 1 8899
* 8898 1
* 677 59
= 8906 8907
* 843 5
* 8909 1
* 843 59
= 8910 8911
all 8912
spec 86 670 2010
spec 8913 1 8914
spec 8908 5 8915
subst 8905 8897 8872 8916 8903
subst 8874 8897 8835 8904 8917
subst 8874 8835 8882 8896 8918
subst 8874 8882 8880 8891 8919
subst 8881 8872 8880 8920 8877
subst 8871 8882 8880 8891 8896
subst 8871 8880 8872 8921 8922
subst 8871 8872 137 8879 8923
mp 8836 8869 8924
intro 8925
mp 8839 8840 8926
intro 8927
mp 8785 2010 8928
mp 3186 2010 2010
= 3187 0
refl 122
law 8932
subst 1819 122 0 2010 8933
mul0 670
law 8935
subst 8931 0 122 8934 8936
= 1 6088
refl 6061
law 8939
subst 8938 6061 137 2010 8940
subst 5353 6061 0 8937 8941
mp 1661 2010 8942
intro 8943
mp 1140 8930 8944
intro 8945
intro 8946
mp 8787 8929 8947
intro 8948
mp 8790 8807 8949
intro 8950
mp 8793 8802 8951
intro 8952
mp 8796 8797 8953
intro 8954
mp 8762 8763 8955
intro 8956
intro 8957
mp 1043 2010 2010
intro 8959
intro 8960
mp 2849 2010 8961
intro 8962
dne 8963
mp 1043 8958 8964
intro 8965
mp 1738 2010 2010
intro 8967
intro 8968
mp 2849 2010 8969
intro 8970
dne 8971
mp 1738 8966 8972
intro 8973
mp 2850 8974 2010
mp 8729 2010 8975
intro 8976
gen 8977
mp 2852 2010 8978
intro 8979
dne 8980
intro 8981
mp 2855 2010 2010
intro 8983
intro 8984
mp 2857 2010 8985
intro 8986
dne 8987
mp 2855 8982 8988
intro 8989
mp 2853 2010 2010
intro 8991
intro 8992
mp 2857 2010 8993
intro 8994
dne 8995
mp 2853 8990 8996
intro 8997
mp 2858 2010 2010
intro 8999
intro 9000
mp 2860 2010 9001
intro 9002
dne 9003
mp 2858 8998 9004
intro 9005
mp 2860 2010 4671
intro 9007
dne 9008
mp 992 9006 9009
intro 9010
mp 2861 2010 2010
intro 9012
intro 9013
mp 2863 2010 9014
intro 9015
dne 9016
mp 2861 9011 9017
intro 9018
mp 1723 2010 2010
intro 9020
intro 9021
mp 2863 2010 9022
intro 9023
dne 9024
mp 1723 9019 9025
intro 9026
mp 2864 9027 2010
mp 8707 2010 9028
intro 9029
gen 9030
mp 2866 2010 9031
intro 9032
dne 9033
mp 8704 2010 9034
intro 9035
gen 9036
mp 5035 8701 9037
intro 9038
dne 9039
mp 8536 2010 9040
intro 9041
gen 9042
mp 1143 2010 9043
intro 9044
dne 9045
mp 8366 2010 9046
intro 9047
mp 1145 8533 9048
intro 9049
dne 9050
mp 8366 2010 9051
intro 9052
mp 201 2010 2010
intro 9054
dne 9055
intro 9056
intro 9057
mp 8486 8520 9058
intro 9059
mp 8489 8498 9060
intro 9061
mp 8492 8497 9062
intro 9063
mp 8495 8496 9064
intro 9065
mp 8474 8475 9066
intro 9067
mp 8366 2010 9068
intro 9069
mp 202 9053 9070
intro 9071
dne 9072
mp 8366 2010 9073
intro 9074
= 256 51
imp 9076 89
all 9077
imp 9078 89
spec 191 51 2010
imp 788 260
imp 1053 9081
imp 118 260
imp 1083 9083
all 9084
spec 135 255 2010
spec 9085 17 9086
spec 9082 51 9087
mp 1139 9088 2010
mp 1095 9089 2010
mp 9079 9080 9090
intro 9091
dne 9092
intro 9093
intro 9094
mp 8486 8520 9095
intro 9096
mp 8489 8498 9097
intro 9098
mp 8492 8497 9099
intro 9100
mp 8495 8496 9101
intro 9102
mp 8474 8475 9103
intro 9104
mp 8366 2010 9105
intro 9106
mp 8451 9075 9107
intro 9108
dne 9109
intro 9110
imp 2049 8539
spec 9112 1 2010
imp 131 196
imp 893 9114
spec 8439 5 8440
spec 9115 17 9116
mp 247 9117 2010
= 818 6
imp 9119 89
all 9120
imp 9121 89
imp 9122 131
spec 242 5 2010
spec 9123 17 9124
mp 739 9125 2010
mp 545 9118 9126
mp 585 9113 9127
intro 9128
gen 9129
mp 8413 9111 9130
intro 9131
gen 9132
intro 9133
gen 9134
mp 8422 8450 9135
mp 8402 8419 9136
gen 9137
mp 1079 8399 9138
intro 9139
* 137 670
s 9141
+ 9142 1
= 9143 6659
imp 9144 89
all 9145
imp 9146 89
+ 6664 9141
= 17 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 9147 9153
imp 9154 89
imp 9155 89
imp 7204 9156
imp 9157 89
imp 9158 89
imp 333 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
* 353 677
s 9168
+ 9169 1
= 9170 5409
imp 9171 89
all 9172
imp 9173 89
+ 5414 9168
= 17 9175
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
imp 9174 9180
imp 9181 89
imp 9182 89
imp 7310 9183
imp 9184 89
imp 9185 89
imp 333 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
= 7 547
imp 9195 89
all 9196
imp 9197 89
* 1 547
+ 9199 5
= 670 9200
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 9198 9205
imp 9206 89
imp 9207 352
imp 5401 9208
all 9209
all 9210
imp 9211 89
imp 9182 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 686 352
imp 5446 9220
all 9221
all 9222
imp 9223 89
imp 7410 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
= 876 845
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
imp 842 9237
imp 9238 89
imp 9239 352
imp 836 9240
all 9241
all 9242
imp 9243 89
imp 832 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
all 9252
all 9253
spec 868 5 2010
spec 9254 1 9255
spec 866 469 9256
spec 9232 5930 9257
* 670 843
s 9259
+ 9260 1
= 9261 5455
imp 9262 89
all 9263
imp 9264 89
+ 5460 9259
= 17 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 9265 9271
imp 9272 89
imp 9273 89
imp 7398 9274
imp 9275 89
imp 9276 89
imp 333 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 5492 1679
all 9286
all 9287
* 677 876
s 9289
+ 9290 1
= 9291 5498
imp 9292 89
all 9293
imp 9294 89
+ 5503 9289
= 17 9296
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
imp 9295 9301
imp 9302 89
imp 9303 89
imp 9288 9304
imp 9305 89
imp 9306 89
imp 333 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
= 122 326
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 324 9320
imp 9321 89
= 353 1422
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 1421 9327
imp 9328 89
imp 7576 9329
imp 5446 9330
all 9331
all 9332
= 122 9266
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 9265 9338
imp 9339 89
imp 9340 89
imp 9333 9341
imp 9342 89
imp 9343 89
imp 9322 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
spec 9313 5 2010
spec 9347 1 2010
= 256 8044
imp 9352 89
all 9353
imp 9354 89
+ 8049 51
= 137 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 9355 9361
imp 9362 89
= 396 942
imp 9364 89
all 9365
imp 9366 89
= 396 1460
imp 9368 89
all 9369
imp 9370 89
* 51 137
s 9372
= 7 9373
imp 9374 89
all 9375
imp 9376 89
* 1 9373
+ 9378 5
= 353 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 9377 9384
imp 9385 89
imp 9386 8039
imp 9371 9387
spec 9210 0 2010
spec 9388 51 9389
spec 417 353 2010
mp 9367 9390 9391
mp 9363 9392 2010
mp 333 2010 9393
= 5 677
imp 9395 89
* 357 353
s 9397
= 999 9398
imp 9399 89
all 9400
imp 9401 89
* 1 9398
+ 9403 997
= 670 9404
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 9402 9409
imp 9410 89
+ 357 1
= 9412 3637
imp 9413 89
all 9414
imp 9415 89
+ 7697 1
= 9417 3733
imp 9418 89
all 9419
imp 9420 89
* 7697 670
s 9422
= 7 9423
imp 9424 89
all 9425
imp 9426 89
* 1 9423
+ 9428 5
= 677 9429
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 9427 9434
imp 9435 89
* 7697 137
s 9437
= 7 9438
imp 9439 89
all 9440
imp 9441 89
* 1 9438
+ 9443 5
= 353 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9442 9449
imp 9450 89
imp 9436 9451
imp 9421 9452
* 1 843
imp 852 9207
imp 5492 9455
all 9456
spec 9457 6 2010
spec 9453 9454 9458
= 9417 6
imp 9460 89
all 9461
imp 9462 89
imp 2743 9463
spec 185 6 2010
spec 9464 677 9465
mp 1361 9466 2010
mp 9416 9459 9467
= 818 876
imp 9469 89
all 9470
imp 9471 89
* 469 670
s 9473
= 7 9474
imp 9475 89
all 9476
imp 9477 89
* 1 9474
+ 9479 5
= 677 9480
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 9478 9485
imp 9486 89
= 1417 9423
imp 9488 89
all 9489
imp 9490 89
+ 9428 1415
= 677 9492
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
imp 9491 9497
imp 9498 89
imp 9487 9499
imp 9472 9500
* 357 677
s 9502
= 1666 9503
imp 9504 89
all 9505
imp 9506 89
* 1 9503
+ 9508 1664
= 843 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9507 9514
imp 9515 89
imp 852 9516
imp 3633 9517
all 9518
spec 9519 5 2010
spec 9501 1 9520
mp 1361 9521 2010
all 9457
imp 5537 886
all 9524
all 9525
= 818 3733
imp 9527 89
all 9528
imp 9529 89
imp 777 9487
imp 9530 9531
imp 9526 9532
s 3147
= 179 9534
imp 9535 89
all 9536
imp 9537 89
* 178 876
s 9539
= 7 9540
imp 9541 89
all 9542
imp 9543 89
* 1 9540
+ 9545 5
= 1414 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9544 9551
imp 9552 89
imp 9553 852
imp 9538 9554
all 9555
all 9556
imp 9207 852
imp 5492 9558
imp 9557 9559
all 9560
* 178 1414
s 9562
= 7 9563
imp 9564 89
all 9565
imp 9566 89
* 1 9563
+ 9568 5
= 1663 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9567 9574
imp 9575 89
imp 9576 885
imp 669 9577
all 9578
all 9579
imp 686 885
imp 893 9581
imp 9580 9582
all 9583
all 9584
* 178 1663
s 9586
= 7 9587
imp 9588 89
all 9589
imp 9590 89
* 1 9587
+ 9592 5
= 3147 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9591 9598
imp 9599 89
= 1414 679
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 676 9605
imp 9606 89
imp 9600 9607
imp 669 9608
all 9609
all 9610
= 843 796
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 794 9616
imp 9617 89
imp 9618 9553
imp 893 9619
imp 9611 9620
all 9621
all 9622
all 9623
* 178 3147
s 9625
= 7 9626
imp 9627 89
all 9628
imp 9629 89
* 1 9626
+ 9631 5
= 3341 9632
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 9630 9637
imp 9638 89
imp 9639 686
imp 669 9640
all 9641
all 9642
imp 900 9576
imp 893 9644
imp 9643 9645
all 9646
all 9647
all 9648
all 9649
= 3441 878
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 875 9655
imp 9656 89
imp 9657 686
imp 669 9658
all 9659
all 9660
= 3147 679
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 676 9666
imp 9667 89
imp 900 9668
imp 893 9669
imp 9661 9670
all 9671
all 9672
all 9673
all 9674
all 9675
spec 909 353 2010
spec 9676 137 9677
spec 9650 122 9678
spec 9624 17 9679
spec 9585 1460 9680
spec 9561 5 9681
spec 9533 1 9682
mp 9523 9683 2010
mp 5401 9684 2010
mp 352 9685 2010
mp 9207 9522 9686
mp 9411 9468 9687
intro 9688
= 25 843
imp 9690 89
all 9691
imp 9692 89
imp 2726 2743
imp 131 9694
spec 220 5 2010
spec 9695 677 9696
spec 9123 677 9124
mp 5401 9698 2010
mp 9693 9697 9699
mp 9396 9700 2010
mp 1361 9689 9701
mp 1011 2010 9702
intro 9703
* 17 1414
s 9705
+ 9706 1
s 6
* 9708 137
s 9709
= 9707 9710
imp 9711 89
all 9712
imp 9713 89
* 1 9710
+ 9715 9705
= 353 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 9714 9721
imp 9722 89
subst 1085 5 677 2010 2510
* 5541 137
s 9725
= 1417 9726
imp 9727 89
all 9728
imp 9729 89
* 1 9726
+ 9731 1415
= 353 9732
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 9730 9737
imp 9738 89
* 3637 122
s 9740
= 7 9741
imp 9742 89
all 9743
imp 9744 89
* 1 9741
+ 9746 5
= 137 9747
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
imp 9745 9752
imp 9753 89
= 5528 9741
imp 9755 89
all 9756
imp 9757 89
+ 9746 677
= 137 9759
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
imp 9758 9764
imp 9765 89
+ 3637 1
* 3733 137
s 9768
= 9767 9769
imp 9770 89
all 9771
imp 9772 89
* 1 9769
+ 9774 843
= 353 9775
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
imp 9773 9780
imp 9781 89
= 7 9769
imp 9783 89
all 9784
imp 9785 89
+ 9774 5
= 353 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9786 9792
imp 9793 89
= 677 1
imp 9794 9795
imp 9782 9796
* 3819 353
s 9798
= 179 9799
imp 9800 89
all 9801
imp 9802 89
* 1 9799
+ 9804 17
= 670 9805
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 9803 9810
imp 9811 89
= 7 9799
imp 9813 89
all 9814
imp 9815 89
+ 9804 5
= 670 9817
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 9816 9822
imp 9823 89
imp 9824 114
imp 9812 9825
all 9826
= 179 9474
imp 9828 89
all 9829
imp 9830 89
+ 9479 17
= 677 9832
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
imp 9831 9837
imp 9838 89
imp 9487 114
imp 9839 9840
all 9841
all 9842
= 843 624
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 622 9848
imp 9849 89
= 843 770
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 769 9855
imp 9856 89
imp 9857 114
imp 9850 9858
all 9859
all 9860
all 9861
spec 783 122 2010
spec 9862 17 9863
spec 9843 677 9864
spec 9827 670 9865
spec 9797 1 9866
* 3637 353
s 9868
= 5528 9869
imp 9870 89
all 9871
imp 9872 89
* 1 9869
+ 9874 677
= 670 9875
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 9873 9880
imp 9881 89
= 9767 3637
imp 9883 89
all 9884
imp 9885 89
+ 3733 1
= 9887 3733
imp 9888 89
all 9889
imp 9890 89
* 3733 670
s 9892
= 7 9893
imp 9894 89
all 9895
imp 9896 89
* 1 9893
+ 9898 5
= 677 9899
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 9897 9904
imp 9905 89
imp 9906 9794
imp 9891 9907
spec 9457 677 2010
spec 9908 670 9909
spec 102 1460 2010
mp 9886 9910 9911
mp 9882 9912 2010
mp 9766 9867 9913
= 179 587
imp 9915 89
all 9916
imp 9917 89
* 1 587
+ 9919 17
= 353 9920
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
imp 9918 9925
imp 9926 89
subst 9927 5 677 2010 2010
mp 9754 9914 9928
subst 9739 670 1 9929 2010
subst 9723 677 5 9724 9930
mp 1011 2010 9931
intro 9932
mp 9396 9704 9933
intro 9934
dne 9935
intro 9936
intro 9937
gen 9938
gen 9939
mp 7310 2010 9940
mp 9182 9941 2010
intro 9942
mp 9185 9394 9943
intro 9944
mp 9188 9351 9945
intro 9946
mp 9349 9350 9947
intro 9948
intro 9949
mp 9211 2010 2010
intro 9951
intro 9952
mp 9213 2010 9953
intro 9954
dne 9955
mp 9211 9950 9956
intro 9957
mp 9182 2010 2010
intro 9959
intro 9960
mp 9213 2010 9961
intro 9962
dne 9963
mp 9182 9958 9964
intro 9965
mp 9214 9966 2010
mp 9315 2010 9967
intro 9968
gen 9969
mp 9216 2010 9970
intro 9971
dne 9972
mp 9285 2010 9973
intro 9974
gen 9975
mp 9219 9258 9976
intro 9977
dne 9978
intro 9979
mp 832 2010 2010
intro 9981
intro 9982
mp 931 2010 9983
intro 9984
dne 9985
mp 832 9980 9986
intro 9987
mp 929 2010 2010
intro 9989
intro 9990
mp 931 2010 9991
intro 9992
dne 9993
mp 929 9988 9994
intro 9995
mp 932 2010 2010
intro 9997
intro 9998
mp 934 2010 9999
intro 10000
dne 10001
mp 932 9996 10002
intro 10003
mp 934 2010 7991
intro 10005
dne 10006
mp 333 10004 10007
intro 10008
mp 935 10009 2010
mp 9194 2010 10010
intro 10011
gen 10012
mp 937 2010 10013
intro 10014
dne 10015
mp 9167 2010 10016
intro 10017
gen 10018
mp 940 2010 10019
intro 10020
dne 10021
intro 10022
gen 10023
gen 10024
gen 10025
mp 984 9140 10026
intro 10027
* 469 677
s 10029
= 7 10030
imp 10031 89
all 10032
imp 10033 89
* 1 10030
+ 10035 5
= 843 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10034 10041
imp 10042 89
imp 10043 89
all 10044
imp 885 89
all 10046
imp 10047 89
= 1414 345
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 343 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
all 10058
spec 506 670 2010
spec 10059 353 10060
spec 10048 5 10061
= 179 10030
imp 10063 89
all 10064
imp 10065 89
+ 10035 17
= 843 10067
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
imp 10066 10072
imp 10073 89
* 390 843
s 10075
= 7 10076
imp 10077 89
all 10078
imp 10079 89
* 1 10076
+ 10081 5
= 876 10082
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 10080 10087
imp 10088 89
* 390 670
s 10090
= 179 10091
imp 10092 89
all 10093
imp 10094 89
* 1 10091
+ 10096 17
= 677 10097
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 10095 10102
imp 10103 89
= 7 10091
imp 10105 89
all 10106
imp 10107 89
+ 10096 5
= 677 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10108 10114
imp 10115 89
imp 10116 114
imp 10104 10117
* 716 677
s 10119
= 179 10120
imp 10121 89
all 10122
imp 10123 89
* 1 10120
+ 10125 17
= 843 10126
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 10124 10131
imp 10132 89
= 7 10120
imp 10134 89
all 10135
imp 10136 89
+ 10125 5
= 843 10138
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 10137 10143
imp 10144 89
imp 10145 114
imp 10133 10146
all 10147
* 469 843
s 10149
= 179 10150
imp 10151 89
all 10152
imp 10153 89
* 1 10150
+ 10155 17
= 876 10156
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10154 10161
imp 10162 89
= 7 10150
imp 10164 89
all 10165
imp 10166 89
+ 10155 5
= 876 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 10167 10173
imp 10174 89
imp 10175 114
imp 10163 10176
all 10177
all 10178
= 1414 624
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 622 10184
imp 10185 89
= 1414 770
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
imp 769 10191
imp 10192 89
imp 10193 114
imp 10186 10194
all 10195
all 10196
all 10197
spec 783 353 2010
spec 10198 137 10199
spec 10179 17 10200
spec 10148 1 10201
spec 10118 5 10202
= 818 137
imp 10204 89
all 10205
imp 10206 89
= 391 353
imp 10208 89
all 10209
imp 10210 89
imp 10089 10116
imp 10211 10212
imp 836 9554
all 10214
spec 10215 17 2010
spec 10213 1 10216
mp 10207 10217 2010
mp 10043 10218 2010
mp 7696 10203 10219
mp 7879 10220 2010
subst 10089 1 5 10221 2010
mp 10074 2010 10222
intro 10223
gen 10224
mp 10045 10062 10225
intro 10226
dne 10227
intro 10228
intro 10229
intro 10230
gen 10231
gen 10232
gen 10233
gen 10234
gen 10235
gen 10236
gen 10237
mp 910 10028 10238
intro 10239
imp 534 264
imp 422 10241
all 10242
+ 353 17
+ 10244 1
= 10245 5
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
imp 10243 10250
imp 10251 89
imp 10252 89
imp 422 10253
imp 10254 89
imp 10255 89
all 10256
+ 670 122
+ 10258 1
= 10259 5
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
imp 457 10264
imp 10265 89
imp 10266 89
imp 422 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
spec 467 123 2010
spec 10272 5 10273
imp 885 352
imp 996 10275
all 10276
all 10277
imp 10278 89
imp 1278 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 852 803
imp 836 10288
all 10289
all 10290
imp 10291 89
all 10292
imp 4148 264
imp 422 10294
all 10295
= 1655 5
imp 10297 89
all 10298
imp 10299 89
imp 885 803
imp 996 10301
all 10302
all 10303
imp 10304 89
all 10305
imp 10306 89
imp 10300 10307
imp 10296 10308
imp 422 10309
imp 9553 803
imp 669 10311
all 10312
all 10313
imp 10314 89
all 10315
imp 10316 89
imp 4244 10317
imp 457 10318
imp 422 10319
all 10320
= 1663 679
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
imp 676 10326
imp 10327 89
imp 10328 803
imp 669 10329
all 10330
all 10331
imp 10332 89
all 10333
imp 10334 89
imp 7746 10335
imp 457 10336
imp 422 10337
all 10338
all 10339
spec 816 137 2010
spec 10340 122 10341
spec 10321 17 10342
spec 10310 1 10343
mp 422 10344 2010
mp 10243 10345 2010
= 1508 10244
imp 10347 89
all 10348
imp 10349 89
= 1655 10258
imp 10351 89
all 10352
imp 10353 89
imp 10263 10300
imp 10354 10355
imp 118 4244
imp 4208 10357
all 10358
spec 135 137 2010
spec 10359 6958 10360
spec 10356 1 10361
= 6958 6958
spec 10348 5 2010
refl 6958
law 10365
mp 10363 10364 10366
intro 10367
mp 10350 10362 10368
mp 10249 10369 2010
mp 2611 10346 10370
= 2895 1366
imp 10372 89
all 10373
imp 10374 89
+ 1371 353
= 17 10376
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 10375 10381
imp 10382 89
imp 9553 352
imp 1361 10384
all 10385
all 10386
imp 10387 89
imp 10383 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
* 716 122
s 10397
= 391 10398
imp 10399 89
all 10400
imp 10401 89
* 1 10398
+ 10403 137
= 5 10404
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
imp 10402 10409
imp 10410 89
= 137 9200
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 9198 10416
imp 10417 89
= 122 9200
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 9198 10423
imp 10424 89
imp 10418 10425
imp 996 10426
all 10427
all 10428
imp 10429 89
imp 10411 10430
imp 10431 89
imp 10432 89
all 10433
imp 4148 268
imp 422 10435
all 10436
= 8 670
imp 10438 89
all 10439
imp 10440 89
imp 10441 289
imp 422 10442
all 10443
* 942 137
s 10445
= 179 10446
imp 10447 89
all 10448
imp 10449 89
* 1 10446
+ 10451 17
= 5 10452
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 10450 10457
imp 10458 89
= 353 679
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 676 10464
imp 10465 89
imp 10466 693
imp 1361 10467
all 10468
all 10469
imp 10470 89
imp 10459 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 454 10476
imp 10444 10477
imp 655 10478
imp 454 538
imp 422 10480
all 10481
= 5 7872
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 7871 10487
imp 10488 89
= 670 845
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 842 10494
imp 10495 89
= 122 845
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 842 10501
imp 10502 89
imp 10496 10503
imp 669 10504
all 10505
all 10506
imp 10507 89
imp 10489 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 534 10513
imp 10482 10514
imp 530 10515
all 10516
spec 709 1 2010
spec 708 5 10518
spec 10517 122 10519
spec 10479 17 10520
mp 400 10521 2010
mp 10437 10522 2010
= 10259 17
imp 10524 89
all 10525
imp 10526 89
= 123 10258
imp 10528 89
all 10529
imp 10530 89
+ 677 137
= 138 10532
imp 10533 89
all 10534
imp 10535 89
+ 10532 1
= 10537 5
imp 10538 89
all 10539
imp 10540 89
imp 10541 788
imp 10536 10542
spec 2614 10244 2615
spec 10543 5 10544
+ 17 353
= 10546 10244
spec 10529 353 2010
spec 6906 353 6907
mp 10547 10548 10549
intro 10550
mp 10531 10545 10551
mp 10527 10552 2010
mp 127 10523 10553
= 5484 1462
imp 10555 89
all 10556
imp 10557 89
+ 1467 670
= 17 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 10558 10564
imp 10565 89
imp 9576 352
imp 1456 10567
all 10568
all 10569
imp 10570 89
imp 10566 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
spec 10577 1 2010
imp 885 10425
imp 996 10581
all 10582
all 10583
imp 10584 89
imp 10411 10585
imp 10586 89
spec 10391 17 2010
mp 10411 2010 2010
= 353 9480
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
imp 9478 10594
imp 10595 89
= 137 9480
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 9478 10601
imp 10602 89
imp 10596 10603
imp 7742 10604
= 353 845
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 842 10610
imp 10611 89
imp 10496 10612
imp 1456 10613
all 10614
spec 10615 5 2010
spec 10605 1 10616
mp 996 10617 2010
* 469 876
s 10619
= 7 10620
imp 10621 89
all 10622
imp 10623 89
* 1 10620
+ 10625 5
= 1414 10626
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 10624 10631
imp 10632 89
imp 10633 10596
imp 7742 10634
imp 9576 10496
imp 1456 10636
all 10637
spec 10638 5 2010
spec 10635 1 10639
mp 996 10640 2010
mp 885 10641 2010
mp 10418 10618 10642
intro 10643
intro 10644
gen 10645
gen 10646
mp 10584 10589 10647
intro 10648
mp 10587 10588 10649
intro 10650
mp 10393 10580 10651
intro 10652
intro 10653
mp 10429 2010 2010
intro 10655
intro 10656
mp 10431 2010 10657
intro 10658
dne 10659
mp 10429 10654 10660
intro 10661
intro 10589
intro 10663
mp 10431 2010 10664
intro 10665
dne 10666
mp 10411 10662 10667
intro 10668
mp 10432 10669 2010
mp 10579 2010 10670
intro 10671
gen 10672
mp 10434 10554 10673
intro 10674
dne 10675
mp 10396 2010 10676
intro 10677
gen 10678
mp 10293 10371 10679
intro 10680
dne 10681
intro 10682
mp 10249 2010 2010
intro 10684
intro 10685
mp 10251 2010 10686
intro 10687
dne 10688
mp 10249 10683 10689
intro 10690
mp 10243 2010 2010
intro 10692
intro 10693
mp 10251 2010 10694
intro 10695
dne 10696
mp 10243 10691 10697
intro 10698
mp 10252 2010 2010
intro 10700
intro 10701
mp 10254 2010 10702
intro 10703
dne 10704
mp 10252 10699 10705
intro 10706
mp 422 2010 2010
intro 10708
intro 10709
mp 10254 2010 10710
intro 10711
dne 10712
mp 422 10707 10713
intro 10714
mp 10255 10715 2010
mp 10287 2010 10716
intro 10717
gen 10718
mp 10257 10274 10719
intro 10720
dne 10721
gen 10722
gen 10723
gen 10724
gen 10725
mp 869 10240 10726
intro 10727
= 179 137
imp 10729 89
all 10730
imp 10731 89
imp 852 10425
imp 10732 10733
all 10734
all 10735
imp 10736 89
all 10737
imp 10738 89
imp 454 10739
all 10740
= 25 17
imp 10742 89
all 10743
imp 10744 89
spec 10740 5 2010
spec 102 5 2010
mp 10745 10746 10747
intro 10748
= 179 390
imp 10750 89
all 10751
imp 10752 89
imp 10753 10733
all 10754
all 10755
imp 10756 89
all 10757
imp 10758 89
imp 585 10759
imp 10740 10760
all 10761
= 2 17
imp 10763 89
all 10764
imp 10765 89
imp 337 804
all 10767
all 10768
imp 10769 89
all 10770
imp 10771 89
imp 10766 10772
ind 10740
= 0 345
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 343 10779
imp 10780 89
imp 9207 10781
imp 337 10782
all 10783
all 10784
spec 10770 0 2010
= 179 17
imp 10787 89
all 10788
imp 10789 89
spec 191 5 2010
= 818 0
imp 10792 89
all 10793
imp 10794 89
imp 107 2743
imp 10795 10796
spec 7759 0 7760
spec 10797 5 10798
mp 337 10799 2010
spec 107 5 2010
mp 10766 10800 10801
mp 10790 10791 10802
intro 10803
dne 10804
intro 10805
intro 10806
gen 10807
gen 10808
mp 10785 10786 10809
intro 10810
intro 10811
mp 10773 10774 10812
mp 454 2010 2010
= 179 716
imp 10815 89
all 10816
imp 10817 89
imp 885 693
imp 10818 10819
all 10820
all 10821
imp 10822 89
all 10823
imp 10824 89
imp 9487 89
all 10826
imp 852 89
all 10828
imp 10829 89
= 876 345
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
imp 343 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
all 10840
spec 506 353 2010
spec 10841 137 10842
spec 10830 5 10843
imp 9553 10503
imp 946 10845
all 10846
all 10847
imp 10848 89
all 10849
imp 10850 89
* 390 353
s 10852
= 179 10853
imp 10854 89
all 10855
imp 10856 89
* 1 10853
+ 10858 17
= 5 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 10857 10864
imp 10865 89
imp 10612 10503
imp 836 10867
all 10868
all 10869
imp 10870 89
imp 10866 10871
imp 10872 89
imp 10873 89
all 10874
= 396 353
imp 10876 89
all 10877
imp 10878 89
imp 4148 2098
imp 422 10880
all 10881
* 716 670
s 10883
= 179 10884
imp 10885 89
all 10886
imp 10887 89
* 1 10884
+ 10889 17
= 5 10890
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 10888 10895
imp 10896 89
= 670 878
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 875 10902
imp 10903 89
= 122 878
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
imp 875 10909
imp 10910 89
imp 10904 10911
imp 996 10912
all 10913
all 10914
imp 10915 89
imp 10897 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 4148 10921
imp 10882 10922
imp 10879 10923
= 396 670
imp 10925 89
all 10926
imp 10927 89
imp 454 3552
imp 422 10929
all 10930
= 5 10067
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10066 10936
imp 10937 89
= 677 9546
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
imp 9544 10943
imp 10944 89
= 122 9546
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 9544 10950
imp 10951 89
imp 10945 10952
imp 669 10953
all 10954
all 10955
imp 10956 89
imp 10938 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10441 10962
imp 10931 10963
imp 10928 10964
all 10965
= 843 679
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
imp 676 10971
imp 10972 89
imp 10973 693
imp 669 10974
all 10975
all 10976
imp 10977 89
imp 665 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 454 10983
imp 658 10984
imp 655 10985
all 10986
all 10987
spec 709 5 2010
spec 10988 122 10989
spec 10966 17 10990
spec 10924 1 10991
mp 530 10992 2010
= 8 677
imp 10994 89
all 10995
imp 10996 89
imp 10997 2098
imp 422 10998
spec 10999 1 2010
mp 422 11000 2010
= 138 670
imp 11002 89
all 11003
imp 11004 89
= 25 353
imp 11006 89
all 11007
imp 11008 89
imp 2611 118
imp 11009 11010
spec 135 1 2010
spec 134 122 11012
spec 11011 353 11013
mp 534 11014 2010
mp 11005 11015 2010
mp 10441 11001 11016
intro 11017
intro 11018
gen 11019
mp 541 10993 11020
= 3141 137
imp 11022 89
all 11023
imp 11024 89
imp 7746 118
imp 9693 11026
spec 134 670 11012
spec 11027 122 11028
* 390 677
s 11030
= 7 11031
imp 11032 89
all 11033
imp 11034 89
* 1 11031
+ 11036 5
= 843 11037
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 11035 11042
imp 11043 89
= 8 843
imp 11045 89
all 11046
imp 11047 89
imp 11044 11048
= 8 876
imp 11050 89
all 11051
imp 11052 89
imp 885 11053
all 11054
= 8 1414
imp 11056 89
all 11057
imp 11058 89
imp 10055 11059
all 11060
all 11061
spec 714 670 2010
spec 11062 353 11063
spec 11055 17 11064
spec 11049 1 11065
mp 9487 11066 2010
mp 10997 11029 11067
mp 11025 11068 2010
mp 534 11021 11069
imp 9576 10911
imp 6653 11071
all 11072
all 11073
imp 11074 89
all 11075
imp 11076 89
spec 11075 1 2010
= 5 353
imp 11079 89
= 818 677
imp 11081 89
all 11082
imp 11083 89
= 670 10168
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 10167 11089
imp 11090 89
= 137 10168
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
imp 10167 11096
imp 11097 89
imp 11091 11098
imp 11084 11099
= 353 9546
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
imp 9544 11105
imp 11106 89
imp 10945 11107
imp 1361 11108
all 11109
spec 11110 5 2010
spec 11100 1 11111
mp 836 11112 2010
* 469 1414
s 11114
= 7 11115
imp 11116 89
all 11117
imp 11118 89
* 1 11115
+ 11120 5
= 1663 11121
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
imp 11119 11126
imp 11127 89
imp 11128 11091
imp 11084 11129
imp 9600 10945
imp 1361 11131
all 11132
spec 11133 5 2010
spec 11130 1 11134
mp 836 11135 2010
mp 9553 11136 2010
mp 10612 11113 11137
intro 11138
= 25 670
imp 11140 89
all 11141
imp 11142 89
spec 9695 353 9696
spec 9123 353 9124
mp 946 11145 2010
mp 11143 11144 11146
mp 11080 11147 2010
mp 836 11139 11148
mp 10503 2010 11149
intro 11150
* 6 843
s 11152
= 179 11153
imp 11154 89
all 11155
imp 11156 89
* 1 11153
+ 11158 17
= 137 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 11157 11164
imp 11165 89
subst 1085 5 353 2010 2510
* 942 876
s 11168
= 7 11169
imp 11170 89
all 11171
imp 11172 89
* 1 11169
+ 11174 5
= 1414 11175
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
imp 11173 11180
imp 11181 89
* 1460 843
s 11183
= 7 11184
imp 11185 89
all 11186
imp 11187 89
* 1 11184
+ 11189 5
= 137 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
imp 11188 11195
imp 11196 89
= 391 11169
imp 11198 89
all 11199
imp 11200 89
+ 11174 137
= 1414 11202
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 11201 11207
imp 11208 89
* 1460 1414
s 11210
= 2895 11211
imp 11212 89
all 11213
imp 11214 89
* 1 11211
+ 11216 353
= 1663 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 11215 11222
imp 11223 89
= 7 11211
imp 11225 89
all 11226
imp 11227 89
+ 11216 5
= 1663 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11228 11234
imp 11235 89
imp 11236 4149
imp 11224 11237
* 3637 1663
s 11239
= 179 11240
imp 11241 89
all 11242
imp 11243 89
* 1 11240
+ 11245 17
= 3147 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11244 11251
imp 11252 89
= 7 11240
imp 11254 89
all 11255
imp 11256 89
+ 11245 5
= 3147 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11257 11263
imp 11264 89
imp 11265 114
imp 11253 11266
all 11267
* 469 3147
s 11269
= 179 11270
imp 11271 89
all 11272
imp 11273 89
* 1 11270
+ 11275 17
= 3341 11276
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
imp 11274 11281
imp 11282 89
= 7 11270
imp 11284 89
all 11285
imp 11286 89
+ 11275 5
= 3341 11288
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
imp 11287 11293
imp 11294 89
imp 11295 114
imp 11283 11296
all 11297
all 11298
= 3441 624
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 622 11304
imp 11305 89
= 3441 770
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 769 11311
imp 11312 89
imp 11313 114
imp 11306 11314
all 11315
all 11316
all 11317
spec 783 876 2010
spec 11318 843 11319
spec 11299 353 11320
spec 11268 122 11321
spec 11238 1 11322
mp 11209 11323 2010
mp 11182 11324 2010
subst 11197 122 1 11325 2010
intro 11326
* 6 1414
s 11328
= 179 11329
imp 11330 89
all 11331
imp 11332 89
* 1 11329
+ 11334 17
= 1663 11335
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
imp 11333 11340
imp 11341 89
refl 353
law 11343
subst 3553 353 5 11167 11344
subst 11342 5 353 11345 2010
mp 11182 11327 11346
subst 11166 353 5 11167 11347
mp 10503 2010 11348
intro 11349
mp 11080 11151 11350
intro 11351
dne 11352
intro 11353
intro 11354
gen 11355
gen 11356
mp 10848 11078 11357
intro 11358
intro 11359
mp 10870 2010 2010
intro 11361
intro 11362
mp 10872 2010 11363
intro 11364
dne 11365
mp 10870 11360 11366
intro 11367
mp 10866 2010 2010
intro 11369
intro 11370
mp 10872 2010 11371
intro 11372
dne 11373
mp 10866 11368 11374
intro 11375
mp 10873 11376 2010
mp 11077 2010 11377
intro 11378
gen 11379
mp 10875 11070 11380
intro 11381
dne 11382
mp 10851 2010 11383
intro 11384
gen 11385
mp 10827 10844 11386
intro 11387
dne 11388
mp 10825 2010 11389
intro 11390
gen 11391
mp 10738 10814 11392
intro 11393
dne 11394
intro 11395
= 25 178
imp 11397 89
all 11398
imp 11399 89
imp 196 118
imp 11400 11401
spec 134 203 11012
spec 11402 17 11403
spec 112 1 2010
mp 112 11404 11405
mp 585 11406 2010
mp 454 11396 11407
intro 11408
intro 11409
gen 11410
mp 10762 10813 11411
mp 10741 10749 11412
intro 11413
intro 11414
intro 11415
gen 11416
gen 11417
gen 11418
gen 11419
mp 817 10728 11420
intro 11421
+ 632 5
= 11423 353
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 769 11428
imp 11429 89
+ 632 17
= 11431 353
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 622 11436
imp 11437 89
= 818 10853
imp 11439 89
all 11440
imp 11441 89
* 10853 1
+ 11443 122
= 11444 670
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 11442 11449
imp 11450 89
= 7 10853
imp 11452 89
all 11453
imp 11454 89
+ 11443 5
= 11456 670
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11455 11461
imp 11462 89
imp 11463 2638
imp 11451 11464
* 10884 1
+ 11466 17
= 11467 677
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
imp 10888 11472
imp 11473 89
= 7 10884
imp 11475 89
all 11476
imp 11477 89
+ 11466 5
= 11479 677
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 11478 11484
imp 11485 89
imp 11486 114
imp 11474 11487
all 11488
= 740 843
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 739 11494
imp 11495 89
= 475 843
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 473 11501
imp 11502 89
imp 11503 114
imp 11496 11504
all 11505
all 11506
spec 759 137 2010
spec 11507 338 11508
spec 11489 5 11509
spec 11465 1 11510
+ 10858 5
= 670 11512
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 11455 11517
imp 11518 89
imp 11519 11463
* 672 1
+ 11521 5
= 11522 677
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 676 11527
imp 11528 89
imp 686 11529
all 11530
= 843 345
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 343 11536
imp 11537 89
= 489 843
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 343 11543
imp 11544 89
imp 11538 11545
all 11546
all 11547
spec 764 137 2010
spec 11548 122 11549
spec 11531 17 11550
spec 11520 5 11551
mp 631 11552 2010
mp 11438 11511 11553
spec 11520 1 11551
mp 777 11555 2010
mp 11430 11554 11556
intro 11557
intro 11558
gen 11559
gen 11560
gen 11561
gen 11562
gen 11563
mp 784 11422 11564
intro 11565
mp 343 2010 2010
intro 11567
intro 11568
mp 351 2010 11569
intro 11570
dne 11571
mp 343 2010 11572
mp 349 2010 2010
intro 11574
intro 11575
mp 351 2010 11576
intro 11577
dne 11578
spec 11433 1 2010
* 590 5
+ 11581 17
= 11582 1
refl 137
law 11584
subst 2842 137 345 2010 11585
= 11582 42
= 632 623
spec 66 339 2010
spec 11588 1 11589
refl 489
law 11591
subst 11587 488 344 11590 11592
subst 11583 345 137 11586 11593
mp 490 11580 11594
intro 11595
mp 11435 2010 11596
intro 11597
gen 11598
mp 348 11579 11599
intro 11600
dne 11601
mp 493 11573 11602
intro 11603
intro 11604
gen 11605
gen 11606
gen 11607
gen 11608
mp 765 11566 11609
intro 11610
imp 726 89
all 11612
+ 721 17
= 722 11614
+ 1 137
= 11616 6905
imp 11617 3720
= 6884 13
imp 11619 3805
all 11620
spec 46 122 2010
spec 11621 17 11622
spec 11618 721 11623
+ 7553 137
= 11625 1
= 670 1
* 716 1
+ 11628 122
+ 7553 122
= 11629 11630
imp 454 2638
imp 131 11632
spec 224 5 2010
spec 11633 1 11634
= 818 716
imp 11636 89
all 11637
imp 11638 89
= 391 942
imp 11640 89
all 11641
imp 11642 89
+ 1016 122
= 11644 670
+ 11628 137
= 11646 670
imp 11647 214
imp 11645 11648
imp 11643 11649
= 2895 1460
imp 11651 89
all 11652
imp 11653 89
+ 1365 137
= 11655 677
* 942 1
+ 11657 353
= 11658 677
imp 11659 214
imp 11656 11660
imp 11654 11661
all 11662
= 5484 3637
imp 11664 89
all 11665
imp 11666 89
+ 1461 353
= 11668 843
* 1460 1
+ 11670 17
= 11671 843
imp 11672 214
imp 11669 11673
imp 11667 11674
all 11675
all 11676
= 391 3733
imp 11678 89
all 11679
imp 11680 89
+ 3638 122
= 11682 876
* 3637 1
+ 11684 17
= 11685 876
imp 11686 214
imp 11683 11687
imp 11681 11688
all 11689
all 11690
all 11691
= 722 1414
= 725 1414
imp 11694 214
imp 11693 11695
imp 720 11696
all 11697
all 11698
all 11699
all 11700
spec 734 353 2010
spec 11701 137 11702
spec 11692 17 11703
spec 11677 122 11704
spec 11663 1 11705
spec 11650 5 11706
mp 11639 11707 2010
mp 726 11708 2010
mp 723 11709 2010
mp 118 11635 11710
= 2895 942
imp 11712 89
all 11713
imp 11714 89
= 11625 670
= 11629 670
imp 11717 454
imp 11716 11718
imp 11715 11719
= 5484 1460
imp 11721 89
all 11722
imp 11723 89
+ 1365 353
= 11725 677
+ 11657 137
= 11727 677
imp 11728 214
imp 11726 11729
imp 11724 11730
all 11731
= 5528 3637
imp 11733 89
all 11734
imp 11735 89
+ 1461 670
= 11737 843
imp 11738 11673
imp 11736 11739
all 11740
all 11741
spec 11692 122 11703
spec 11742 17 11743
spec 11732 5 11744
spec 11720 1 11745
mp 720 11746 2010
mp 723 11747 2010
mp 726 11748 2010
mp 214 11711 11749
subst 1085 5 1 11750 2510
subst 1896 1 5 11751 2259
refl 11614
law 11753
subst 11631 5 1 11752 11754
= 1 11644
refl 725
law 11757
subst 11756 725 353 2010 11758
subst 11627 725 11614 11755 11759
subst 11626 353 11614 11760 2010
mp 11615 11624 11761
mp 3604 2010 11762
intro 11763
gen 11764
mp 11613 2010 11765
intro 11766
dne 11767
mp 37 2010 11768
intro 11769
gen 11770
mp 743 2010 11771
intro 11772
dne 11773
intro 11774
mp 751 2010 2010
intro 11776
intro 11777
mp 753 2010 11778
intro 11779
dne 11780
mp 751 11775 11781
intro 11782
mp 473 2010 2010
intro 11784
intro 11785
mp 753 2010 11786
intro 11787
dne 11788
mp 473 11783 11789
intro 11790
mp 754 11791 2010
intro 11792
mp 744 2010 2010
intro 11794
intro 11795
mp 746 2010 11796
intro 11797
dne 11798
mp 744 11793 11799
intro 11800
mp 739 2010 2010
intro 11802
intro 11803
mp 746 2010 11804
intro 11805
dne 11806
mp 739 11801 11807
intro 11808
mp 747 11809 2010
intro 11810
intro 11811
gen 11812
gen 11813
gen 11814
gen 11815
mp 760 11611 11816
intro 11817
s 11625
+ 11819 1
= 11820 11625
imp 11821 89
all 11822
imp 11823 89
spec 191 722 2010
+ 11644 1
= 11826 11625
imp 11827 89
all 11828
imp 11829 89
= 11820 11644
imp 11831 89
all 11832
imp 11833 89
+ 7917 353
s 11835
+ 11836 1
* 942 17
+ 11838 137
= 11837 11839
imp 11840 89
all 11841
imp 11842 89
+ 11839 1
= 11844 5
imp 11845 89
all 11846
imp 11847 89
= 11837 5
imp 11849 89
all 11850
imp 11851 89
imp 11848 11852
imp 11843 11853
* 1460 137
+ 11855 670
s 11856
+ 11857 1
= 11858 17
imp 11859 89
all 11860
imp 11861 89
= 11858 5
imp 11863 89
all 11864
imp 11865 89
imp 118 11866
imp 11862 11867
all 11868
s 722
spec 135 11870 2010
spec 11869 725 11871
spec 11854 722 11872
+ 7553 716
+ 11874 1
= 11875 11644
imp 11876 89
all 11877
imp 11878 89
= 11820 11874
imp 11880 89
all 11881
imp 11882 89
+ 7917 942
= 11837 11884
imp 11885 89
all 11886
imp 11887 89
+ 11884 1
= 11889 5
imp 11890 89
all 11891
imp 11892 89
imp 11893 11852
imp 11888 11894
+ 721 390
spec 11869 11896 11871
spec 11895 725 11897
+ 7553 390
+ 11899 1
= 11900 11874
imp 11901 89
all 11902
imp 11903 89
= 11820 11899
imp 11905 89
all 11906
imp 11907 89
+ 7917 716
= 11837 11909
imp 11910 89
all 11911
imp 11912 89
+ 11909 1
= 11914 5
imp 11915 89
all 11916
imp 11917 89
imp 11918 11852
imp 11913 11919
+ 721 469
spec 11869 11921 11871
spec 11920 11896 11922
= 11870 11921
= 11819 1
imp 11925 11852
spec 120 11870 2010
spec 11926 11921 11927
= 1 11899
addS 721 122
law 11930
refl 11921
law 11932
subst 11929 11921 11870 11931 11933
mp 11924 11928 11934
mp 11908 11923 11935
+ 7553 1
= 11937 7553
imp 11938 89
all 11939
imp 11940 89
+ 7917 1
= 11942 7917
imp 11943 89
all 11944
imp 11945 89
= 2895 5
imp 11947 89
all 11948
imp 11949 89
+ 7917 5
= 11914 11951
imp 11952 89
all 11953
imp 11954 89
imp 11950 11955
imp 11946 11956
+ 11855 1
= 11958 11855
imp 11959 89
all 11960
imp 11961 89
+ 11855 17
+ 11963 1
+ 11855 5
= 11964 11965
imp 11966 89
all 11967
imp 11968 89
imp 118 11969
imp 11962 11970
all 11971
+ 9868 1
= 11973 122
imp 11974 89
all 11975
imp 11976 89
+ 9868 17
+ 11978 1
= 11979 145
imp 11980 89
all 11981
imp 11982 89
imp 118 11983
imp 11977 11984
all 11985
all 11986
spec 154 721 2010
spec 11987 721 11988
spec 11972 469 11989
spec 11957 390 11990
spec 102 721 2010
mp 11941 11991 11992
mp 720 11993 2010
mp 11904 11936 11994
mp 11883 11898 11995
+ 1016 1
= 11997 11644
imp 11998 89
all 11999
imp 12000 89
= 11875 1016
imp 12002 89
all 12003
imp 12004 89
= 11889 11838
imp 12006 89
all 12007
imp 12008 89
+ 11838 1
= 12010 5
imp 12011 89
all 12012
imp 12013 89
imp 12014 11893
imp 12009 12015
+ 11855 1460
+ 12017 1
= 12018 17
imp 12019 89
all 12020
imp 12021 89
= 12018 5
imp 12023 89
all 12024
imp 12025 89
imp 118 12026
imp 12022 12027
all 12028
spec 135 11896 2010
spec 12029 724 12030
spec 12016 725 12031
* 716 178
+ 12033 1
= 12034 1016
imp 12035 89
all 12036
imp 12037 89
= 11875 12033
imp 12039 89
all 12040
imp 12041 89
* 942 469
= 11889 12043
imp 12044 89
all 12045
imp 12046 89
+ 12043 1
= 12048 5
imp 12049 89
all 12050
imp 12051 89
imp 12052 11893
imp 12047 12053
* 390 6
spec 12029 12055 12030
spec 12054 724 12056
= 11896 12055
= 11874 1
imp 12059 11893
spec 120 11896 2010
spec 12060 12055 12061
= 1 12033
mulS 390 5
law 12064
refl 12055
law 12066
subst 12063 12055 11896 12065 12067
mp 12058 12062 12068
mp 12042 12057 12069
= 12048 1365
imp 12071 89
all 12072
imp 12073 89
imp 2743 12074
imp 7916 12075
= 5528 1460
imp 12077 89
all 12078
imp 12079 89
* 1460 17
+ 12081 1
= 12082 1461
imp 12083 89
all 12084
imp 12085 89
imp 118 12086
imp 12080 12087
all 12088
= 9767 122
imp 12090 89
all 12091
imp 12092 89
* 3637 17
+ 12094 1
= 12095 158
imp 12096 89
all 12097
imp 12098 89
imp 118 12099
imp 12093 12100
all 12101
all 12102
spec 167 390 2010
spec 12103 390 12104
spec 12089 6 12105
spec 12076 1 12106
mp 7912 12107 7950
mp 196 12108 2010
mp 12038 12070 12109
mp 12005 12032 12110
= 725 725
spec 11999 17 2010
mp 12112 12113 11758
intro 12114
mp 12001 12111 12115
mp 11879 11996 12116
mp 11834 11873 12117
= 725 722
= 11644 1
imp 12120 11848
spec 120 725 2010
spec 12121 722 12122
= 1 11625
refl 722
law 12125
subst 12124 722 353 2010 12126
subst 12120 353 722 12127 2010
mp 12119 12123 12128
mp 11830 12118 12129
mp 11824 11825 12130
intro 12131
imp 214 89
spec 249 1 2010
spec 248 5 12134
mp 12133 12135 2010
mp 196 12132 12136
intro 12137
dne 12138
intro 12139
intro 12140
intro 12141
gen 12142
gen 12143
gen 12144
gen 12145
gen 12146
gen 12147
mp 735 11818 12148
intro 12149
+ 5 344
= 12151 137
spec 11007 344 2010
* 5 590
+ 17 12154
= 12155 1
= 25 42
spec 15 5 2010
spec 12157 344 12158
subst 12156 345 137 11586 12159
mp 12152 12153 12160
intro 12161
mp 11009 2010 12162
intro 12163
gen 12164
mp 348 11579 12165
intro 12166
dne 12167
intro 12168
gen 12169
gen 12170
gen 12171
gen 12172
mp 715 12150 12173
intro 12174
* 6 353
s 12176
* 12177 1
* 10853 17
s 12179
= 12178 12180
imp 12181 89
all 12182
imp 12183 89
imp 2049 12184
all 12185
imp 12186 89
all 12187
imp 214 538
imp 422 12189
all 12190
* 6 670
s 12192
* 12193 1
* 9474 17
s 12195
= 12194 12196
imp 12197 89
all 12198
imp 12199 89
imp 585 12200
all 12201
imp 12202 89
all 12203
imp 12204 89
imp 12191 12205
imp 530 12206
spec 604 17 2010
spec 12207 5 12208
mp 655 12209 2010
mp 658 12210 2010
+ 10858 122
= 5 12212
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 11442 12217
imp 12218 89
imp 852 10503
imp 836 12220
all 12221
all 12222
imp 12223 89
imp 12219 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
s 11581
* 589 353
+ 12231 17
* 12230 12232
+ 353 12233
= 12234 624
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
imp 622 12239
imp 12240 89
* 10884 122
s 12242
* 10883 677
+ 12244 137
* 12243 12245
+ 677 12246
= 12247 679
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
imp 676 12252
imp 12253 89
imp 686 12254
imp 669 12255
all 12256
all 12257
imp 12258 89
imp 12241 12259
imp 12260 89
s 488
* 338 137
+ 12263 5
* 12262 12264
+ 137 12265
spec 12227 12266 2010
= 25 589
imp 12268 89
all 12269
imp 12270 89
imp 131 9122
spec 185 5 2010
spec 12272 338 12273
= 138 589
imp 12275 89
all 12276
imp 12277 89
imp 2611 131
imp 4362 12279
imp 118 788
imp 1493 12281
all 12282
spec 135 5 2010
spec 12283 122 12284
spec 12280 338 12285
mp 4144 12286 2010
+ 9372 1
= 12288 589
imp 12289 89
all 12290
imp 12291 89
= 138 9372
imp 12293 89
all 12294
imp 12295 89
* 51 353
= 1508 12297
imp 12298 89
all 12299
imp 12300 89
+ 12297 1
= 12302 5
imp 12303 89
all 12304
imp 12305 89
imp 12306 2611
imp 12301 12307
imp 118 10300
imp 4190 12309
all 12310
spec 135 122 2010
spec 12311 8043 12312
spec 12308 338 12313
= 122 8043
imp 4149 2611
spec 120 122 2010
spec 12316 8043 12317
= 1 9372
spec 56 122 2010
refl 8043
law 12321
subst 12319 8043 122 12320 12322
mp 12315 12318 12323
mp 12296 12314 12324
= 138 137
imp 12326 89
all 12327
imp 12328 89
= 396 469
imp 12330 89
all 12331
imp 12332 89
= 396 390
imp 12334 89
all 12335
imp 12336 89
= 12302 721
imp 12338 89
all 12339
imp 12340 89
imp 2611 12341
imp 12337 12342
= 396 716
imp 12344 89
all 12345
imp 12346 89
+ 7639 1
= 12348 1016
imp 12349 89
all 12350
imp 12351 89
imp 118 12352
imp 12347 12353
all 12354
= 12348 158
imp 12356 89
all 12357
imp 12358 89
imp 118 12359
imp 655 12360
all 12361
all 12362
spec 167 51 2010
spec 12363 178 12364
spec 12355 122 12365
spec 12343 122 12366
spec 417 17 2010
mp 12333 12367 12368
spec 102 122 2010
mp 12329 12369 12370
mp 12292 12325 12371
mp 12278 12287 12372
mp 12271 12274 12373
mp 622 2010 12374
* 1 12264
+ 12376 137
* 12377 339
+ 12378 5
= 12266 12379
spec 12236 12377 2010
s 632
* 12382 12232
+ 353 12383
* 1 12232
+ 12385 353
* 12386 590
+ 12387 17
= 12384 12388
s 11443
* 10852 670
+ 12391 5
* 12390 12392
+ 670 12393
* 1 12392
+ 12395 670
* 12396 10853
+ 12397 5
= 12394 12398
all 12399
s 11466
* 10883 17
+ 12402 5
* 12401 12403
+ 17 12404
* 1 12403
+ 12406 17
* 12407 10884
+ 12408 5
= 12405 12409
all 12410
all 12411
spec 617 338 2010
spec 12412 137 12413
spec 12400 5 12414
spec 12389 1 12415
mp 12380 12381 12416
intro 12417
mp 12238 12375 12418
intro 12419
mp 12241 2010 12420
= 11521 12246
imp 12422 89
all 12423
imp 12424 89
* 10030 1
= 12426 5
imp 12427 89
all 12428
imp 12429 89
+ 843 5
= 12431 10067
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 10066 12436
imp 12437 89
imp 12430 12438
imp 10074 12439
+ 12391 122
* 12180 12441
= 179 10076
imp 12443 89
all 12444
imp 12445 89
+ 10081 17
= 876 12447
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
imp 12446 12452
imp 12453 89
* 10076 1
= 12455 5
imp 12456 89
all 12457
imp 12458 89
+ 876 5
= 12460 12447
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 12446 12465
imp 12466 89
imp 12459 12467
imp 12454 12468
all 12469
= 179 10620
imp 12471 89
all 12472
imp 12473 89
+ 10625 17
= 1414 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12474 12480
imp 12481 89
* 10620 1
= 12483 5
imp 12484 89
all 12485
imp 12486 89
+ 1414 5
= 12488 12475
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 12474 12493
imp 12494 89
imp 12487 12495
imp 12482 12496
all 12497
all 12498
= 1663 624
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
imp 622 12504
imp 12505 89
+ 1663 5
= 12507 624
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
imp 622 12512
imp 12513 89
imp 636 12514
imp 12506 12515
all 12516
all 12517
all 12518
spec 650 670 2010
spec 12519 353 12520
spec 12499 5 12521
spec 12470 1 12522
spec 12440 12442 12523
mp 686 12524 2010
= 11521 12243
imp 12526 89
all 12527
imp 12528 89
* 942 677
s 12530
* 12531 137
s 12532
= 12426 12533
imp 12534 89
all 12535
imp 12536 89
* 12533 5
= 12426 12538
imp 12539 89
all 12540
imp 12541 89
imp 12537 12542
= 12455 17
imp 12544 89
all 12545
imp 12546 89
= 12455 69
imp 12548 89
all 12549
imp 12550 89
imp 12547 12551
all 12552
spec 442 12177 2010
spec 12553 12180 12554
spec 12543 12441 12555
= 7 670
imp 12557 89
all 12558
imp 12559 89
* 6 677
s 12561
* 12562 1
= 12563 12533
imp 12564 89
all 12565
imp 12566 89
imp 12560 12567
spec 12568 5 2010
mp 669 12569 2010
mp 12529 12556 12570
mp 12425 12525 12571
intro 12572
intro 12573
gen 12574
gen 12575
mp 12258 12421 12576
intro 12577
mp 12261 12267 12578
intro 12579
mp 12229 2010 12580
intro 12581
gen 12582
mp 12188 12211 12583
intro 12584
dne 12585
intro 12586
intro 12587
intro 12588
gen 12589
gen 12590
gen 12591
gen 12592
mp 710 12175 12593
intro 12594
mp 622 2010 2010
intro 12596
intro 12597
mp 630 2010 12598
intro 12599
dne 12600
mp 622 2010 12601
mp 628 2010 2010
intro 12603
intro 12604
mp 630 2010 12605
intro 12606
dne 12607
+ 670 17
= 12609 12212
imp 12610 89
all 12611
imp 12612 89
= 11443 17
imp 12614 89
all 12615
+ 677 122
+ 10889 137
= 12617 12618
imp 12619 89
all 12620
imp 12621 89
* 8 10853
+ 12623 122
= 12609 12624
spec 12620 8 2010
* 18 10884
+ 12627 137
= 6905 12628
* 5 10853
+ 12630 122
= 1 677
refl 670
law 12633
subst 12632 670 12631 2010 12634
* 17 10884
+ 12636 137
+ 12637 1
= 12638 12628
* 10884 5
= 1 12640
refl 11443
law 12642
subst 12641 11443 17 2010 12643
subst 1812 17 11443 12644 2212
+ 12637 12640
= 12646 1
* 1 5942
* 5 5942
+ 354 122
+ 12649 12650
+ 5 12651
+ 5934 12652
+ 12648 12653
+ 1 12654
= 1 12628
= 12628 1
+ 12649 354
+ 5 12658
+ 5934 12659
+ 12648 12660
+ 1 12661
+ 12662 122
* 353 670
* 5 12664
* 17 12664
+ 12666 7432
+ 17 12667
+ 1185 12668
+ 12665 12669
+ 5 12670
+ 12671 137
= 12672 1
+ 12661 122
+ 1 12674
+ 12670 137
+ 5 12676
= 12677 8
= 12676 1
+ 12660 122
+ 12648 12680
+ 12669 137
+ 12665 12682
+ 12665 1
= 12683 12684
= 12682 1
+ 12659 122
+ 5934 12687
+ 12668 137
+ 1185 12689
+ 1185 1
= 12690 12691
= 12689 1
+ 12658 122
+ 5 12694
+ 12667 137
+ 17 12696
= 12697 25
+ 12667 1
+ 7432 1
+ 12666 12700
= 12699 12701
* 670 677
* 122 12703
+ 12704 5
+ 12705 1
+ 12704 8
= 12706 12707
all 12708
spec 23 12649 2010
spec 12709 354 12710
spec 12702 122 12711
refl 12695
law 12713
subst 12698 12694 12651 12712 12714
+ 12668 1
+ 17 12699
= 12716 12717
+ 122 8
= 169 12719
all 12720
spec 23 5 2010
spec 12721 12658 12722
spec 12718 122 12723
subst 12693 12695 12652 12715 12724
refl 12688
law 12726
subst 12692 12687 12652 12725 12727
+ 12669 1
+ 1185 12716
= 12729 12730
+ 5323 5
+ 12732 1
+ 5323 8
= 12733 12734
all 12735
spec 23 5934 2010
spec 12736 12659 12737
spec 12731 122 12738
subst 12686 12688 12653 12728 12739
refl 12681
law 12741
subst 12685 12680 12653 12740 12742
+ 12670 1
+ 12665 12729
= 12744 12745
* 17 12703
+ 12747 5
+ 12748 1
+ 12747 8
= 12749 12750
all 12751
spec 23 12648 2010
spec 12752 12660 12753
spec 12746 122 12754
subst 12679 12681 12654 12743 12755
refl 12675
law 12757
subst 12678 12674 12654 12756 12758
+ 12671 1
+ 5 12744
= 12760 12761
spec 23 1 2010
spec 22 12661 12763
spec 12762 122 12764
subst 12673 12675 12655 12759 12765
= 12628 11616
= 12627 1
+ 5942 353
+ 51 12769
* 13 12770
+ 5 17
+ 12664 670
+ 51 12773
* 12772 12774
= 12775 1
+ 12648 5934
+ 1 12777
+ 12778 12659
+ 12665 1185
+ 5 12780
+ 12781 12668
= 12782 1
+ 12777 12659
+ 1 12784
+ 12780 12668
+ 5 12786
= 12787 8
+ 12780 1
+ 12665 12691
= 12789 12790
spec 12752 5934 12753
spec 12791 12659 12792
refl 12785
law 12794
subst 12788 12784 12661 12793 12795
+ 12781 1
+ 5 12789
= 12797 12798
spec 22 12777 12763
spec 12799 12659 12800
subst 12783 12785 12662 12796 12801
* 1 12770
* 5 12770
+ 12803 12804
* 5 12774
* 17 12774
+ 12806 12807
= 12808 1
+ 12778 12804
+ 12781 12807
= 12811 12797
= 12807 1
* 5 51
* 5 12769
+ 12814 12815
* 17 51
* 17 12773
+ 12817 12818
= 12819 1
+ 5 12815
+ 17 12818
= 12822 25
+ 12664 1
* 17 12824
+ 12666 70
= 12825 12826
* 122 8
+ 158 431
= 12828 12829
all 12830
spec 74 5 2010
spec 12831 5942 12832
spec 12827 353 12833
refl 12821
law 12835
subst 12823 12815 12658 12834 12836
+ 1 12818
= 12819 12838
refl 12816
law 12840
subst 12839 12814 5 6599 12841
subst 12820 12821 12659 12837 12842
* 17 396
+ 12817 70
= 12844 12845
spec 12831 51 12832
spec 12846 12769 12847
subst 12813 12816 12659 12843 12848
refl 12810
law 12850
subst 12812 12804 12659 12849 12851
+ 1 12807
= 12808 12853
= 12806 1
* 1 12769
+ 52 12856
* 5 12773
+ 12814 12858
= 12859 1
+ 1 12856
+ 5 12858
= 12862 8
* 5 12824
+ 12665 59
= 12864 12865
spec 74 1 2010
spec 73 5942 12867
spec 12866 353 12868
refl 12861
law 12870
subst 12863 12856 12777 12869 12871
+ 1 12858
= 12859 12873
spec 53 1 2010
refl 12857
law 12876
subst 12874 52 1 12875 12877
subst 12860 12861 12778 12872 12878
* 5 396
+ 12814 59
= 12880 12881
spec 73 51 12867
spec 12882 12769 12883
subst 12855 12857 12778 12879 12884
refl 12805
law 12886
subst 12854 12803 12778 12885 12887
subst 12809 12810 12779 12852 12888
* 12772 1
+ 59 70
= 12890 12891
spec 80 1 2010
spec 79 5 12893
spec 12892 12770 12894
subst 12776 12805 12779 12889 12895
subst 12776 12779 12662 12802 12896
* 13 10853
* 12772 10884
= 12899 12890
= 10884 1
+ 12769 51
+ 12773 51
= 12903 1
+ 51 353
+ 5942 12905
+ 12664 396
+ 51 12824
= 12907 12908
+ 12703 8
+ 12703 1
+ 5 12911
= 12910 12912
all 12913
spec 34 5942 2010
spec 12914 51 12915
spec 12909 353 12916
+ 5942 6948
+ 670 51
+ 12664 12919
= 12920 12824
+ 1 670
= 1655 12922
spec 15 353 2010
spec 12923 51 12924
refl 12918
law 12926
subst 12921 6948 12905 12925 12927
+ 12773 1
+ 12664 1655
= 12929 12930
+ 12703 5
+ 12932 1
= 12933 12910
all 12934
spec 23 5942 2010
spec 12935 353 12936
spec 12931 51 12937
subst 12904 12918 12906 12928 12938
subst 12904 12906 12770 12917 12939
s 12769
= 1 12903
+ 12769 0
s 12943
+ 12773 0
s 12945
= 12946 203
add0 12769
law 12948
refl 12944
law 12950
subst 12947 12943 12769 12949 12951
addS 12769 0
law 12953
subst 12904 12944 12941 12952 12954
refl 12902
law 12956
subst 12942 12902 12941 12955 12957
= 10884 203
= 10883 1
* 6934 353
* 12905 670
= 12962 1
+ 353 5942
spec 12923 5942 12924
+ 12297 5942
* 51 670
+ 12967 12664
+ 1 12664
= 12968 12969
spec 56 353 2010
refl 12966
law 12972
subst 12970 12297 353 12971 12973
* 12905 1
+ 55 1447
= 12975 12976
+ 51 5
* 12978 1
+ 55 59
= 12979 12980
all 12981
spec 80 51 2010
spec 12982 137 12983
spec 12977 353 12984
subst 12963 12966 12964 12974 12985
subst 12963 12964 12769 12965 12986
= 10883 6685
= 716 1
= 1 6948
= 6948 1
+ 137 0
s 12992
= 6510 203
add0 137
law 12995
refl 12993
law 12997
subst 12994 12992 137 12996 12998
addS 137 0
law 13000
subst 12991 12993 390 12999 13001
refl 6946
law 13003
subst 12990 6946 390 13002 13004
subst 12989 6946 6934 6951 13005
refl 10852
law 13007
subst 12988 390 6934 13006 13008
subst 12960 12961 12769 12987 13009
refl 10853
law 13011
subst 12959 10852 12769 13010 13012
subst 12901 12941 12902 12958 13013
subst 12901 12902 12770 12940 13014
refl 12898
law 13016
subst 12900 10853 12770 13015 13017
= 12627 10889
spec 12157 1 12158
refl 12623
law 13021
subst 13019 8 13 13020 13022
subst 12768 12898 12771 13018 13023
subst 12768 12771 12662 12897 13024
refl 12624
law 13026
subst 12767 12623 12662 13025 13027
subst 12657 12663 12655 12766 13028
subst 12656 12624 12655 13029 13027
+ 12652 12778
+ 7432 137
+ 12666 13032
+ 17 13033
+ 13034 12781
= 13035 1
+ 5934 12651
+ 12648 13037
+ 1 13038
+ 5 13039
+ 1185 13033
+ 12665 13041
+ 5 13042
+ 17 13043
= 13044 1
+ 5 13038
+ 1 13046
+ 17 13042
+ 5 13048
= 13049 8
= 13048 1
+ 5 13037
+ 12648 13052
+ 17 13041
+ 12665 13054
= 13055 12684
+ 17 12691
+ 1185 25
= 13057 13058
+ 5 123
= 12719 13060
all 13061
spec 34 5 2010
spec 13062 5934 13063
spec 13059 12651 13064
refl 13053
law 13066
subst 13056 13052 12653 13065 13067
+ 17 12684
+ 12665 25
= 13069 13070
spec 13062 12648 13063
spec 13071 13037 13072
subst 13051 13053 12654 13068 13073
refl 13047
law 13075
subst 13050 13046 12654 13074 13076
spec 13062 1 13063
spec 32 13038 13078
subst 13045 13047 12655 13077 13079
+ 12651 12778
+ 5 13081
+ 13033 12781
+ 17 13083
= 13084 25
= 13083 1
+ 5934 12650
+ 12648 13087
+ 1 13088
+ 12649 13089
+ 1185 13032
+ 12665 13091
+ 5 13092
+ 12666 13093
= 13094 1
+ 12649 13088
+ 1 13096
+ 12666 13092
+ 5 13098
= 13099 8
= 13098 1
+ 12649 13087
+ 12648 13102
+ 12666 13091
+ 12665 13104
= 13105 12684
+ 12666 12691
+ 12666 1
+ 1185 13108
= 13107 13109
+ 12704 1
+ 5 13111
= 12707 13112
all 13113
spec 34 12649 2010
spec 13114 5934 13115
spec 13110 12650 13116
refl 13103
law 13118
subst 13106 13102 13037 13117 13119
+ 12666 12684
+ 12665 13108
= 13121 13122
spec 13114 12648 13115
spec 13123 13087 13124
subst 13101 13103 13038 13120 13125
refl 13097
law 13127
subst 13100 13096 13038 13126 13128
+ 12666 8
+ 5 13108
= 13130 13131
spec 13114 1 13115
spec 13132 13088 13133
subst 13095 13097 13039 13129 13134
+ 12650 12778
+ 12649 13136
+ 13032 12781
+ 12666 13138
= 13139 13108
= 13138 1
+ 5934 122
+ 12648 13142
+ 1 13143
+ 354 13144
+ 1185 137
+ 12665 13146
+ 5 13147
+ 7432 13148
= 13149 1
+ 354 13143
+ 1 13151
+ 7432 13147
+ 5 13153
= 13154 8
= 13153 1
+ 354 13142
+ 12648 13157
+ 7432 13146
+ 12665 13159
= 13160 12684
+ 7432 12691
+ 1185 12700
= 13162 13163
+ 8242 8
+ 8242 1
+ 5 13166
= 13165 13167
all 13168
spec 34 354 2010
spec 13169 5934 13170
spec 13164 122 13171
refl 13158
law 13173
subst 13161 13157 13087 13172 13174
+ 7432 12684
+ 12665 12700
= 13176 13177
spec 13169 12648 13170
spec 13178 13142 13179
subst 13156 13158 13088 13175 13180
refl 13152
law 13182
subst 13155 13151 13088 13181 13183
+ 7432 8
+ 5 12700
= 13185 13186
spec 13169 1 13170
spec 13187 13143 13188
subst 13150 13152 13089 13184 13189
+ 122 12778
+ 354 13191
+ 137 12781
+ 7432 13193
= 13194 12700
= 13193 1
+ 122 12777
+ 1 13197
+ 137 12780
+ 5 13199
= 13200 8
= 13199 1
+ 122 5934
+ 12648 13203
+ 137 1185
+ 12665 13205
= 13206 12684
= 138 11616
spec 15 122 2010
spec 13208 5934 13209
refl 13204
law 13211
subst 13207 13203 13142 13210 13212
+ 137 12684
+ 12665 138
= 13214 13215
+ 353 8
+ 5 1508
= 13217 13218
all 13219
spec 34 122 2010
spec 13220 12648 13221
spec 13216 5934 13222
subst 13202 13204 13143 13213 13223
refl 13198
law 13225
subst 13201 13197 13143 13224 13226
spec 13220 1 13221
spec 6941 12777 13228
subst 13196 13198 13144 13227 13229
refl 13192
law 13231
subst 13195 13191 13144 13230 13232
+ 13032 1
+ 7432 138
= 13234 13235
+ 8242 5
+ 13237 1
= 13238 13165
all 13239
spec 23 354 2010
spec 13240 122 13241
spec 13236 12778 13242
subst 13141 13192 13145 13233 13243
subst 13141 13145 13089 13190 13244
refl 13137
law 13246
subst 13140 13136 13089 13245 13247
+ 13033 1
+ 12666 13234
= 13249 13250
spec 12709 12650 12710
spec 13251 12778 13252
subst 13086 13137 13090 13248 13253
subst 13086 13090 13039 13135 13254
refl 13082
law 13256
subst 13085 13081 13039 13255 13257
+ 13034 1
+ 17 13249
= 13259 13260
spec 12721 12651 12722
spec 13261 12778 13262
subst 13036 13082 13040 13258 13263
subst 13036 13040 12655 13080 13264
+ 12652 11443
+ 13034 12640
= 13267 13259
= 12640 1
* 12770 1
* 12774 5
= 13271 1
* 12769 1
+ 55 13273
* 12773 5
+ 319 13275
= 13276 1
+ 1 13273
+ 5 13275
= 13279 8
= 13275 1
+ 5992 1447
* 12664 5
+ 13283 8166
= 13284 1
+ 12648 1447
+ 12665 8166
= 13287 12684
= 1706 6685
spec 66 353 2010
spec 13289 1 13290
refl 13286
law 13292
subst 13288 1447 5934 13291 13293
+ 1 8166
= 13284 13295
= 13283 1
* 137 5934
* 353 1185
= 13299 1
* 3761 353
* 354 1
* 5 1447
= 13302 13303
spec 85 137 6815
spec 13304 353 13305
* 1055 353
* 5973 670
= 13308 6685
spec 5935 1 5936
refl 13307
law 13311
subst 13309 1055 3761 13310 13312
= 1 13308
spec 8170 1 8171
spec 5976 353 13315
subst 13314 13307 13298 13316 13312
subst 13300 13307 13301 13313 13317
subst 13300 13301 12648 13306 13318
* 353 8166
= 13320 1447
refl 5993
law 13322
subst 13321 1447 5934 13291 13323
* 12664 1
* 353 1706
= 13325 13326
spec 8170 353 8171
spec 13327 1 13328
subst 13297 5993 13298 13324 13329
subst 13297 13298 12648 13319 13330
refl 13282
law 13332
subst 13296 5992 12648 13331 13333
subst 13285 13286 12777 13294 13334
* 12773 1
+ 13325 1706
= 13336 13337
* 12932 1
* 12703 1
+ 13340 59
= 13339 13341
all 13342
spec 80 5942 2010
spec 13343 353 13344
spec 13338 1 13345
subst 13281 13282 12777 13335 13346
refl 13278
law 13348
subst 13280 13273 12777 13347 13349
+ 1 13275
= 13276 13351
refl 13274
law 13353
subst 13352 55 1 3047 13354
subst 13277 13278 12778 13350 13355
* 12774 1
+ 55 13336
= 13357 13358
spec 12982 12769 12983
spec 13359 1 13360
subst 13272 13274 12778 13356 13361
= 12640 64
subst 13363 10853 12770 13015 12643
subst 13269 13270 12778 13362 13364
refl 13266
law 13366
subst 13268 11443 12778 13365 13367
+ 1 12640
= 12646 13369
= 12637 1
= 12637 11616
= 12636 1
= 12636 70
refl 12630
law 13375
subst 13374 10853 12770 13015 13376
subst 13373 12804 12659 12849 13377
refl 12631
law 13379
subst 13372 12630 12659 13378 13380
subst 13371 12687 12652 12725 13381
+ 12631 11443
refl 13383
law 13384
subst 13370 12631 12652 13382 13385
subst 12647 13266 13031 13368 13386
subst 12647 13031 12655 13265 13387
subst 12647 12655 12624 13030 13388
subst 12639 11443 17 12645 13389
subst 12629 12631 670 12635 13390
mp 12625 12626 13391
intro 13392
mp 12622 2010 13393
intro 13394
gen 13395
mp 12616 2010 13396
intro 13397
dne 13398
mp 12613 2010 13399
intro 13400
gen 13401
mp 627 12608 13402
intro 13403
dne 13404
mp 641 12602 13405
intro 13406
intro 13407
intro 13408
gen 13409
gen 13410
gen 13411
gen 13412
gen 13413
mp 651 12595 13414
intro 13415
+ 5928 17
* 819 13417
+ 122 13418
= 13419 1
* 1 5950
* 1 5329
* 122 122
* 17 13423
* 1 13424
+ 17 5329
+ 5 13426
+ 13425 13427
+ 13422 13428
+ 13421 13429
+ 64 13430
* 5 13417
+ 13432 122
* 13433 390
+ 13434 17
= 1 13435
= 13435 1
+ 13425 13426
+ 13422 13438
+ 13421 13439
+ 64 13440
+ 13441 5
* 5 5930
* 137 137
* 122 13444
* 5 13445
+ 122 3048
+ 13446 13447
+ 5939 13448
+ 13443 13449
+ 5110 13450
+ 13451 17
= 13452 1
+ 13440 5
+ 64 13454
+ 13450 17
+ 5110 13456
+ 5110 1
= 13457 13458
= 13456 1
+ 13439 5
+ 13421 13461
+ 13449 17
+ 13443 13463
+ 13443 1
= 13464 13465
= 13463 1
+ 13438 5
+ 13422 13468
+ 13448 17
+ 5939 13470
+ 5939 1
= 13471 13472
= 13470 1
+ 13426 5
+ 13425 13475
+ 13447 17
+ 13446 13477
+ 13446 1
= 13478 13479
= 13477 1
+ 5 5329
+ 17 13482
+ 122 25
+ 17 123
= 13484 13485
spec 6942 5 6943
spec 13486 5329 13487
+ 5329 5
+ 17 13489
+ 3048 17
+ 122 13491
= 13492 123
+ 3048 1
+ 1 3048
= 13494 13495
spec 15 5329 2010
spec 13496 5 13497
refl 13490
law 13499
subst 13493 13489 13482 13498 13500
+ 13447 1
+ 122 13494
= 13502 13503
spec 6961 5329 6962
spec 13504 5 13505
subst 13481 13490 13483 13501 13506
subst 13481 13483 13427 13488 13507
refl 13476
law 13509
subst 13480 13475 13427 13508 13510
+ 13448 1
+ 13446 13502
= 13512 13513
* 353 353
* 137 13515
* 17 13516
+ 13517 5
+ 13518 1
+ 13517 8
= 13519 13520
all 13521
spec 23 13425 2010
spec 13522 13426 13523
spec 13514 5 13524
subst 13474 13476 13428 13511 13525
refl 13469
law 13527
subst 13473 13468 13428 13526 13528
+ 13449 1
+ 5939 13512
= 13530 13531
* 17 5942
+ 13533 5
+ 13534 1
+ 13533 8
= 13535 13536
all 13537
spec 23 13422 2010
spec 13538 13438 13539
spec 13532 5 13540
subst 13467 13469 13429 13529 13541
refl 13462
law 13543
subst 13466 13461 13429 13542 13544
+ 13450 1
+ 13443 13530
= 13546 13547
* 17 950
+ 13549 5
+ 13550 1
+ 13549 8
= 13551 13552
all 13553
spec 23 13421 2010
spec 13554 13439 13555
spec 13548 5 13556
subst 13460 13462 13430 13545 13557
refl 13455
law 13559
subst 13459 13454 13430 13558 13560
+ 13451 1
+ 5110 13546
= 13562 13563
+ 13489 1
+ 5329 8
= 13565 13566
all 13567
spec 23 64 2010
spec 13568 13440 13569
spec 13564 5 13570
subst 13453 13455 13431 13561 13571
= 13435 42
= 13434 1
+ 13422 17
+ 64 13575
* 13576 6878
+ 5939 122
+ 5110 13578
* 13579 6934
= 13580 1
+ 64 13421
+ 13582 13439
+ 5110 13443
+ 13584 1
+ 5110 13465
= 13585 13586
spec 13568 13421 13569
spec 13587 13439 13588
* 64 6878
* 13575 6878
+ 13590 13591
* 5110 6934
* 13578 6934
+ 13593 13594
= 13595 1
+ 13582 13591
+ 13584 13594
= 13598 13585
= 13594 1
+ 13422 13425
+ 13601 13426
+ 5939 13446
+ 13603 1
+ 5939 13479
= 13604 13605
spec 13538 13425 13539
spec 13606 13426 13607
* 13422 6878
* 17 6878
+ 13609 13610
* 5939 6934
* 122 6934
+ 13612 13613
= 13614 1
+ 13601 13610
+ 13603 13613
= 13617 13604
= 13613 1
+ 12817 5329
* 122 51
+ 13621 3048
= 13622 13495
spec 53 17 2010
refl 13620
law 13625
subst 13623 12817 17 13624 13626
* 122 396
+ 13621 431
= 13628 13629
* 137 8
+ 2618 1055
= 13631 13632
all 13633
spec 74 17 2010
spec 13634 51 13635
spec 13630 122 13636
subst 13619 13620 13426 13627 13637
refl 13616
law 13639
subst 13618 13610 13426 13638 13640
+ 1 13613
= 13614 13642
= 13612 1
* 13422 51
* 13422 122
+ 13645 13646
* 5939 51
* 5939 137
+ 13648 13649
= 13650 1
+ 13422 13646
+ 5939 13649
= 13653 13472
= 13649 1
* 5329 122
* 1 13656
* 3048 137
* 5 13658
= 13659 59
* 3048 1
* 122 1055
= 13661 13662
all 6826
spec 86 17 2010
spec 13664 122 13665
spec 13663 122 13666
refl 13657
law 13668
subst 13660 13656 13424 13667 13669
* 5939 1
* 5 13661
= 13671 13672
spec 85 5329 6815
spec 13673 122 13674
subst 13655 13657 13425 13670 13675
refl 13652
law 13677
subst 13654 13646 13425 13676 13678
+ 1 13649
= 13650 13680
spec 53 13422 2010
refl 13647
law 13683
subst 13681 13645 13422 13682 13684
subst 13651 13652 13601 13679 13685
* 5939 396
+ 13648 13671
= 13687 13688
* 13533 8
* 13533 5
* 13533 1
+ 13691 13692
= 13690 13693
all 13694
spec 74 13422 2010
spec 13695 51 13696
spec 13689 122 13697
subst 13644 13647 13601 13686 13698
refl 13611
law 13700
subst 13643 13609 13601 13699 13701
subst 13615 13616 13602 13641 13702
* 13578 1
+ 13671 431
= 13704 13705
* 13534 1
+ 13692 59
= 13707 13708
all 13709
spec 80 13422 2010
spec 13710 17 13711
spec 13706 6878 13712
subst 13600 13611 13602 13703 13713
subst 13600 13602 13439 13608 13714
refl 13597
law 13716
subst 13599 13591 13439 13715 13717
+ 1 13594
= 13595 13719
= 13593 1
* 64 51
* 64 122
+ 13722 13723
* 5110 51
* 5110 137
+ 13725 13726
= 13727 1
+ 64 13723
+ 5110 13726
= 13730 13458
* 5110 1
* 5 70
= 13732 13733
spec 85 5 6815
spec 13734 122 13735
refl 13729
law 13737
subst 13731 13723 13421 13736 13738
+ 1 13726
= 13727 13740
spec 53 64 2010
refl 13724
law 13743
subst 13741 13722 64 13742 13744
subst 13728 13729 13582 13739 13745
* 5110 396
+ 13725 13732
= 13747 13748
* 5329 8
* 5329 5
* 5329 1
+ 13751 13752
= 13750 13753
all 13754
spec 74 64 2010
spec 13755 51 13756
spec 13749 122 13757
subst 13721 13724 13582 13746 13758
refl 13592
law 13760
subst 13720 13590 13582 13759 13761
subst 13596 13597 13583 13718 13762
* 13579 1
+ 13732 13704
= 13764 13765
* 13489 1
+ 13752 59
= 13767 13768
all 13769
spec 80 64 2010
spec 13770 13575 13771
spec 13766 6878 13772
subst 13581 13592 13583 13763 13773
subst 13581 13583 13441 13589 13774
* 13576 469
* 13579 390
= 13777 13764
= 390 1
spec 13208 51 13209
= 1 6946
= 6946 1
= 12993 203
add0 122
law 13784
refl 6913
law 13786
subst 13783 6632 122 13785 13787
addS 122 0
law 13789
subst 13782 6913 469 13788 13790
refl 6909
law 13792
subst 13781 6909 469 13791 13793
subst 13779 6909 6878 13780 13794
refl 13776
law 13796
subst 13778 469 6878 13795 13797
* 1 390
= 13434 13799
= 13433 1
+ 64 13422
+ 13802 17
+ 5110 5939
+ 13804 1
+ 5110 13472
= 13805 13806
spec 13568 13422 13569
spec 13807 17 13808
= 13433 6905
= 13432 1
* 1 13482
* 5 25
+ 5110 59
= 13813 13814
spec 73 5 12867
spec 13815 5329 13816
= 13432 59
= 13417 1
= 13417 42
spec 5964 17 5965
refl 607
law 13822
subst 13820 519 5329 13821 13823
subst 13819 13489 13482 13498 13824
refl 610
law 13826
subst 13818 607 13482 13825 13827
subst 13811 13812 13802 13817 13828
refl 611
law 13830
subst 13810 610 13802 13829 13831
subst 13801 13803 13576 13809 13832
refl 612
law 13834
subst 13800 611 13576 13833 13835
subst 13574 13776 13577 13798 13836
subst 13574 13577 13441 13775 13837
refl 613
law 13839
subst 13573 612 13441 13838 13840
subst 13437 13442 13431 13572 13841
subst 13436 613 13431 13842 13840
+ 13425 13482
+ 13422 13844
+ 13421 13845
+ 64 13846
+ 17 13847
+ 17 3048
+ 13446 13849
+ 5939 13850
+ 13443 13851
+ 5110 13852
+ 122 13853
= 13854 1
+ 17 13846
+ 64 13856
+ 122 13852
+ 5110 13858
= 13859 13458
= 13858 1
+ 17 13845
+ 13421 13862
+ 122 13851
+ 13443 13864
= 13865 13465
= 13864 1
+ 17 13844
+ 13422 13868
+ 122 13850
+ 5939 13870
= 13871 13472
= 13870 1
+ 13425 13483
+ 122 13849
+ 13446 13875
= 13876 13479
refl 13874
law 13878
subst 13877 13483 13427 13488 13879
+ 122 13479
+ 13446 123
= 13881 13882
spec 6942 13425 6943
spec 13883 13482 13884
subst 13873 13874 13428 13880 13885
refl 13869
law 13887
subst 13872 13868 13428 13886 13888
+ 122 13472
+ 5939 123
= 13890 13891
spec 6942 13422 6943
spec 13892 13844 13893
subst 13867 13869 13429 13889 13894
refl 13863
law 13896
subst 13866 13862 13429 13895 13897
+ 122 13465
+ 13443 123
= 13899 13900
spec 6942 13421 6943
spec 13901 13845 13902
subst 13861 13863 13430 13898 13903
refl 13857
law 13905
subst 13860 13856 13430 13904 13906
+ 122 13458
+ 5110 123
= 13908 13909
spec 6942 64 6943
spec 13910 13846 13911
subst 13855 13857 13431 13907 13912
= 13419 123
= 13418 1
+ 1 1255
+ 51 13916
* 13917 13482
+ 5 5945
+ 51 13919
* 13920 13849
= 13921 1
+ 13421 13601
+ 64 13923
+ 13482 13924
+ 13443 13603
+ 5110 13926
+ 13849 13927
= 13928 1
+ 13425 5329
+ 13422 13930
+ 13421 13931
+ 64 13932
+ 5 13933
+ 13446 3048
+ 5939 13935
+ 13443 13936
+ 5110 13937
+ 17 13938
= 13939 1
+ 5 13932
+ 64 13941
+ 17 13937
+ 5110 13943
= 13944 13458
= 13943 1
+ 5 13931
+ 13421 13947
+ 17 13936
+ 13443 13949
= 13950 13465
= 13949 1
+ 5 13930
+ 13422 13953
+ 17 13935
+ 5939 13955
= 13956 13472
+ 17 13479
+ 13446 25
= 13958 13959
spec 13062 13425 13063
spec 13960 5329 13961
refl 13954
law 13963
subst 13957 13953 13844 13962 13964
+ 17 13472
+ 5939 25
= 13966 13967
spec 13062 13422 13063
spec 13968 13930 13969
subst 13952 13954 13845 13965 13970
refl 13948
law 13972
subst 13951 13947 13845 13971 13973
+ 17 13465
+ 13443 25
= 13975 13976
spec 13062 13421 13063
spec 13977 13931 13978
subst 13946 13948 13846 13974 13979
refl 13942
law 13981
subst 13945 13941 13846 13980 13982
+ 17 13458
+ 5110 25
= 13984 13985
spec 13062 64 13063
spec 13986 13932 13987
subst 13940 13942 13847 13983 13988
+ 5329 13924
+ 5 13990
+ 3048 13927
+ 17 13992
= 13993 25
= 13992 1
+ 5329 13923
+ 64 13996
+ 3048 13926
+ 5110 13998
= 13999 13458
= 13998 1
+ 5329 13601
+ 13421 14002
+ 3048 13603
+ 13443 14004
= 14005 13465
= 14004 1
+ 5329 13425
+ 13422 14008
+ 3048 13446
+ 5939 14010
= 14011 13472
spec 13496 13425 13497
refl 14009
law 14014
subst 14012 14008 13930 14013 14015
+ 3048 13472
+ 5939 13494
= 14017 14018
+ 5942 8
+ 5942 1
+ 5 14021
= 14020 14022
all 14023
spec 34 5329 2010
spec 14024 13422 14025
spec 14019 13425 14026
subst 14007 14009 13931 14016 14027
refl 14003
law 14029
subst 14006 14002 13931 14028 14030
+ 3048 13465
+ 13443 13494
= 14032 14033
spec 14024 13421 14025
spec 14034 13601 14035
subst 14001 14003 13932 14031 14036
refl 13997
law 14038
subst 14000 13996 13932 14037 14039
+ 3048 13458
+ 5110 13494
= 14041 14042
spec 14024 64 14025
spec 14043 13923 14044
subst 13995 13997 13933 14040 14045
refl 13991
law 14047
subst 13994 13990 13933 14046 14048
+ 13849 1
+ 17 13494
= 14050 14051
spec 12721 5329 12722
spec 14052 13924 14053
subst 13929 13991 13934 14049 14054
subst 13929 13934 13847 13989 14055
* 51 13482
* 13916 13482
+ 14057 14058
* 51 13849
* 13919 13849
+ 14060 14061
= 14062 1
+ 13482 14058
+ 13849 14061
= 14065 14050
= 14061 1
+ 13421 13425
+ 13802 14068
+ 13443 13446
+ 13804 14070
= 14071 1
+ 13422 14068
+ 64 14073
+ 5939 14070
+ 5110 14075
= 14076 13458
+ 5939 13465
+ 13443 13472
= 14078 14079
+ 13533 1
+ 5 14081
= 13536 14082
all 14083
spec 34 13422 2010
spec 14084 13421 14085
spec 14080 13425 14086
refl 14074
law 14088
subst 14077 14073 13923 14087 14089
spec 13807 14068 13808
subst 14072 14074 13924 14090 14091
* 1255 13482
+ 13812 14093
* 5 13849
* 5945 13849
+ 14095 14096
= 14097 1
+ 13802 14093
+ 13804 14096
= 14100 13805
= 14096 1
* 1255 5
* 1255 5329
+ 14103 14104
* 5945 17
* 5945 3048
+ 14106 14107
= 14108 1
+ 13421 14104
+ 13443 14107
= 14111 13465
= 14107 1
* 122 5329
* 1 14114
* 137 3048
* 5 14116
= 14117 59
= 14116 1
* 519 122
* 5928 137
= 14121 3761
refl 14120
law 14123
subst 14122 519 5329 13821 14124
= 1 14121
* 5928 1
* 137 431
= 14127 14128
spec 5977 17 5978
spec 14129 122 14130
subst 14126 14120 14114 14131 14124
subst 14119 14120 13656 14125 14132
subst 14119 13656 13424 13667 14133
refl 14115
law 14135
subst 14118 14114 13424 14134 14136
spec 6814 5329 6816
subst 14113 14115 13425 14137 14138
refl 14110
law 14140
subst 14112 14104 13425 14139 14141
+ 1 14107
= 14108 14143
= 14106 1
* 1 158
* 5 156
= 14147 59
refl 14146
law 14149
subst 14148 158 5950 5966 14150
spec 6814 5 6816
subst 14145 14146 13421 14151 14152
refl 14105
law 14154
subst 14144 14103 13421 14153 14155
subst 14109 14110 14068 14142 14156
* 5945 25
+ 14106 6812
= 14158 14159
* 5947 8
* 5947 5
* 5947 1
+ 14162 14163
= 14161 14164
all 14165
spec 74 1255 2010
spec 14166 5 14167
spec 14160 5329 14168
subst 14102 14105 14068 14157 14169
refl 14099
law 14171
subst 14101 14093 14068 14170 14172
+ 1 14096
= 14097 14174
refl 14094
law 14176
subst 14175 13812 13802 13817 14177
subst 14098 14099 14069 14173 14178
* 13919 1
+ 59 6812
= 14180 14181
spec 79 1255 12893
spec 14182 13482 14183
subst 14067 14094 14069 14179 14184
subst 14067 14069 13924 14092 14185
refl 14064
law 14187
subst 14066 14058 13924 14186 14188
+ 1 14061
= 14062 14190
= 14060 1
* 51 5329
+ 319 14193
* 51 3048
+ 7639 14195
= 14196 1
+ 5 14193
+ 17 14195
= 14199 25
spec 56 5329 2010
refl 14198
law 14202
subst 14200 14193 5329 14201 14203
+ 1 14195
= 14196 14205
spec 56 5 2010
refl 14194
law 14208
subst 14206 319 5 14207 14209
subst 14197 14198 13482 14204 14210
* 51 25
+ 7639 55
= 14212 14213
* 51 8
+ 319 55
= 14215 14216
all 14217
spec 74 51 2010
spec 14218 5 14219
spec 14214 5329 14220
subst 14192 14194 13482 14211 14221
refl 14059
law 14223
subst 14191 14057 13482 14222 14224
subst 14063 14064 13925 14189 14225
* 13920 1
+ 55 14180
= 14227 14228
spec 12982 13916 12983
spec 14229 13482 14230
subst 13922 14059 13925 14226 14231
subst 13922 13925 13847 14056 14232
* 13917 607
* 13920 13417
= 14235 14227
refl 14234
law 14237
subst 14236 607 13482 13825 14238
* 1 13417
= 13418 14240
= 819 1
+ 13916 51
+ 13919 51
= 14244 1
+ 51 1255
+ 1 14246
+ 5 396
+ 51 8
= 14248 14249
spec 34 1 2010
spec 33 51 14251
spec 14250 1255 14252
+ 1255 51
+ 1 14254
+ 5945 51
+ 5 14256
= 14257 8
+ 5945 1
+ 1 5945
= 14259 14260
spec 15 1255 2010
spec 14261 51 14262
refl 14255
law 14264
subst 14258 14254 14246 14263 14265
+ 13919 1
+ 5 14259
= 14267 14268
spec 22 1255 12763
spec 14269 51 14270
subst 14245 14255 14247 14266 14271
subst 14245 14247 13917 14253 14272
s 13916
= 1 14244
+ 13916 0
s 14276
+ 13919 0
s 14278
= 14279 203
add0 13916
law 14281
refl 14277
law 14283
subst 14280 14276 13916 14282 14284
addS 13916 0
law 14286
subst 14245 14277 14274 14285 14287
refl 14243
law 14289
subst 14275 14243 14274 14288 14290
= 819 203
= 721 1
* 6878 1
* 6934 5
= 14295 1
+ 55 431
+ 319 2618
= 14298 1
+ 1 431
+ 5 2618
= 14301 8
refl 14300
law 14303
subst 14302 431 1255 6819 14304
+ 1 2618
= 14298 14306
refl 14297
law 14308
subst 14307 55 1 3047 14309
subst 14299 14300 13916 14305 14310
* 6934 1
+ 55 1055
= 14312 14313
spec 12982 122 12983
spec 14314 1 14315
subst 14296 14297 13916 14311 14316
= 721 64
refl 474
law 14319
subst 14318 469 6878 13795 14320
subst 14293 14294 13916 14317 14321
refl 606
law 14323
subst 14292 474 13916 14322 14324
subst 14242 14274 14243 14291 14325
subst 14242 14243 13917 14273 14326
refl 608
law 14328
subst 14241 606 13917 14327 14329
subst 13915 14234 13918 14239 14330
subst 13915 13918 13847 14233 14331
refl 609
law 14333
subst 13914 608 13847 14332 14334
subst 13420 13848 13431 13913 14335
subst 13420 13431 613 13843 14336
gen 14337
gen 14338
gen 14339
gen 14340
mp 618 13416 14341
intro 14342
imp 585 12184
all 14344
imp 14345 89
all 14346
imp 14347 89
imp 214 14348
all 14349
spec 14349 1 2010
mp 102 14351 8692
intro 14352
imp 473 12184
all 14354
imp 14355 89
all 14356
imp 14357 89
imp 247 14358
imp 14349 14359
all 14360
imp 8426 596
all 14362
imp 14363 89
all 14364
imp 14365 89
imp 107 14366
ind 14349
* 6 122
s 14369
* 14370 1
* 339 0
s 14372
= 14371 14373
imp 14374 89
all 14375
imp 14376 89
imp 8426 14377
all 14378
spec 14364 0 2010
mp 14379 14380 8449
intro 14381
intro 14382
mp 14367 14368 14383
spec 11402 5 11403
mp 112 14385 11405
mp 247 14386 2010
mp 214 2010 14387
= 7 390
imp 14389 89
all 14390
imp 14391 89
* 10884 17
s 14393
= 12194 14394
imp 14395 89
all 14396
imp 14397 89
imp 14392 14398
all 14399
imp 14400 89
all 14401
imp 14402 89
* 550 5
= 14404 12390
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
all 14409
= 123 122
imp 14411 89
all 14412
imp 14413 89
* 672 5
= 14415 12401
imp 14416 89
all 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
imp 2049 14422
imp 12329 14423
imp 10882 14424
imp 10879 14425
imp 10441 3552
imp 422 14427
all 14428
* 838 5
s 12426
= 14430 14431
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
imp 247 14438
imp 11009 14439
imp 14429 14440
imp 10928 14441
all 14442
= 396 677
imp 14444 89
all 14445
imp 14446 89
imp 534 4184
imp 422 14448
all 14449
* 871 5
* 10150 1
s 14452
= 14451 14453
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
imp 247 14460
imp 545 14461
imp 14450 14462
imp 14447 14463
all 14464
all 14465
spec 566 122 2010
spec 14466 17 14467
spec 14443 17 14468
spec 14426 5 14469
mp 530 14470 2010
mp 541 14471 2010
spec 102 17 2010
mp 14414 14472 14473
mp 893 14474 2010
= 7 716
imp 14476 89
all 14477
imp 14478 89
* 12531 17
s 14480
= 12563 14481
imp 14482 89
all 14483
imp 14484 89
imp 14479 14485
all 14486
imp 14487 89
all 14488
imp 14489 89
= 7 942
imp 14491 89
all 14492
imp 14493 89
* 11153 1
* 11184 17
s 14496
= 14495 14497
imp 14498 89
all 14499
imp 14500 89
imp 14494 14501
all 14502
imp 14503 89
all 14504
imp 14505 89
* 137 14481
+ 14507 17
* 12531 14508
s 14509
= 12563 14510
imp 14511 89
all 14512
imp 14513 89
imp 14479 14514
all 14515
* 17 12390
+ 14517 1
spec 14504 14518 2010
* 871 1
= 14520 5
imp 14521 89
all 14522
imp 14523 89
s 12640
* 12243 14525
* 122 14525
+ 14527 5
* 10884 14528
s 14529
= 1 14510
* 12531 1
s 14532
* 137 14533
+ 14534 1
* 12531 14535
s 14536
* 12533 14533
= 14537 14538
* 11184 1
s 14540
* 5 14541
+ 14542 1
* 11184 14543
s 14544
* 11184 5
s 14546
* 14547 14541
= 14545 14548
all 14549
spec 577 10884 2010
spec 14550 122 14551
spec 14539 5 14552
refl 14530
law 14554
subst 14531 14530 14526 14553 14555
imp 1819 89
* 12533 14481
= 12563 14558
imp 14559 89
all 14560
imp 14561 89
* 11184 353
s 14563
= 14520 14564
imp 14565 89
all 14566
imp 14567 89
* 14564 5
= 14520 14569
imp 14570 89
all 14571
imp 14572 89
imp 14568 14573
= 12483 17
imp 14575 89
all 14576
imp 14577 89
= 12483 69
imp 14579 89
all 14580
imp 14581 89
imp 14578 14582
all 14583
* 203 670
s 14585
spec 442 14586 2010
spec 14584 12243 14587
spec 14574 14525 14588
= 14495 14564
imp 14590 89
all 14591
imp 14592 89
imp 12560 14593
spec 14594 1 2010
spec 219 137 2529
spec 242 1 2010
spec 241 137 14597
mp 14479 14598 2010
mp 4148 14596 14599
mp 14557 14600 2010
mp 8673 14595 14601
mp 12567 14589 14602
mp 14562 2010 14603
intro 14604
* 11184 122
s 14606
* 14564 14607
= 14495 14608
imp 14609 89
all 14610
imp 14611 89
subst 1896 1 137 2010 2259
* 942 843
s 14614
* 14615 1
= 14616 5
imp 14617 89
all 14618
imp 14619 89
* 14525 12243
= 1 14558
* 12533 1
* 1 12533
= 14623 14624
spec 66 12243 2010
spec 14625 14525 14626
refl 14526
law 14628
subst 14622 14526 14621 14627 14629
* 10120 1
= 14631 14481
imp 14632 89
all 14633
imp 14634 89
= 14616 14607
imp 14636 89
all 14637
imp 14638 89
* 14607 5
= 14616 14640
imp 14641 89
all 14642
imp 14643 89
imp 14639 14644
* 1460 876
s 14646
* 14647 1
= 14648 17
imp 14649 89
all 14650
imp 14651 89
= 14648 69
imp 14653 89
all 14654
imp 14655 89
imp 14652 14656
all 14657
spec 442 10091 2010
spec 14658 14525 14659
spec 14645 12243 14660
* 10091 17
= 14662 14525
spec 14633 17 2010
mp 14663 14664 2010
intro 14665
mp 14635 14661 14666
subst 14620 14621 14526 14630 14667
subst 14612 137 1 14613 14668
mp 14562 2010 14669
intro 14670
mp 14557 14605 14671
intro 14672
dne 14673
subst 14524 14526 14530 14556 14674
intro 14675
gen 14676
mp 14516 14519 14677
intro 14678
mp 14506 2010 14679
intro 14680
gen 14681
mp 14407 2010 14682
intro 14683
dne 14684
mp 14490 2010 14685
intro 14686
gen 14687
mp 14410 14475 14688
intro 14689
dne 14690
mp 14403 2010 14691
intro 14692
gen 14693
mp 14347 14388 14694
intro 14695
dne 14696
intro 14697
intro 14698
gen 14699
mp 14361 14384 14700
mp 14350 14353 14701
intro 14702
intro 14703
gen 14704
gen 14705
mp 605 14343 14706
intro 14707
s 158
* 17 14709
+ 14710 5
* 122 14711
s 14712
= 14713 1
* 17 17
* 5 14715
* 1 14716
+ 1542 5110
+ 14717 14718
+ 51 14719
s 519
* 14721 14709
= 1 14722
= 14722 1
+ 51 5110
+ 51 1542
* 14725 14726
+ 51 5329
+ 51 5950
* 14728 14729
= 14730 1
+ 14717 5110
+ 14726 14732
* 5 13424
+ 14734 5329
+ 14729 14735
= 14736 1
+ 1542 14732
+ 51 14738
+ 5950 14735
+ 51 14740
= 14741 396
+ 14734 1
+ 5950 14743
+ 5950 1
+ 14734 14745
= 14744 14746
+ 5930 8
+ 5930 1
+ 5 14749
= 14748 14750
all 14751
spec 34 1542 2010
spec 14752 14717 14753
spec 14747 5110 14754
refl 14739
law 14756
subst 14742 14738 14719 14755 14757
+ 14729 1
+ 51 14745
= 14759 14760
+ 12978 1
= 14762 14249
all 14763
spec 23 51 2010
spec 14764 1542 14765
spec 14761 14732 14766
subst 14737 14739 14720 14758 14767
* 51 14726
* 5110 14726
+ 14769 14770
* 51 14729
* 5329 14729
+ 14772 14773
= 14774 1
+ 14726 14770
+ 14729 14773
= 14777 14759
= 14773 1
+ 5110 14717
+ 5329 1
+ 1 5329
= 14781 14782
spec 15 5110 2010
spec 14783 14717 14784
* 5110 1542
+ 13725 14786
* 5329 51
* 5329 5950
+ 14788 14789
= 14790 1
+ 5110 14786
+ 5329 14789
= 14793 14781
= 14789 1
* 1 14715
* 5 14796
* 5 13423
* 17 14798
= 14799 1
* 64 14715
spec 13734 14715 13735
* 59 14715
* 69 13423
* 1 13423
= 14804 14805
= 70 1542
spec 66 5 2010
spec 14807 1 14808
refl 14803
law 14810
subst 14806 59 64 14809 14811
= 1 14804
spec 5958 1 5959
spec 84 14715 14814
subst 14813 14803 14797 14815 14811
subst 14800 14803 14801 14812 14816
subst 14800 14801 14717 14802 14817
* 17 1542
* 5 14819
* 122 5950
* 17 14821
= 14822 70
= 14821 1
* 1542 17
* 5950 1
* 5 431
= 14826 14827
spec 85 17 6815
spec 14828 17 14829
* 70 17
* 158 122
= 14832 1255
= 431 1255
spec 66 17 2010
spec 14834 1 14835
refl 14831
law 14837
subst 14833 70 1542 14836 14838
= 1 14832
spec 13664 1 13665
spec 5957 17 14841
subst 14840 14831 14819 14842 14838
subst 14824 14831 14825 14839 14843
subst 14824 14825 14796 14830 14844
refl 14820
law 14846
subst 14823 14819 14796 14845 14847
* 17 431
= 13752 14849
spec 5958 17 5959
spec 14850 1542 14851
subst 14795 14820 14797 14848 14852
subst 14795 14797 14717 14818 14853
refl 14792
law 14855
subst 14794 14786 14717 14854 14856
+ 1 14789
= 14790 14858
spec 53 5110 2010
refl 14787
law 14861
subst 14859 13725 5110 14860 14862
subst 14791 14792 14780 14857 14863
* 5329 396
+ 14788 13752
= 14865 14866
* 3048 8
+ 5941 13661
= 14868 14869
all 14870
spec 74 5110 2010
spec 14871 51 14872
spec 14867 1542 14873
subst 14779 14787 14780 14864 14874
subst 14779 14780 14732 14785 14875
refl 14776
law 14877
subst 14778 14770 14732 14876 14878
+ 1 14773
= 14774 14880
= 14772 1
* 51 51
* 51 1542
+ 14883 14884
* 51 5950
+ 14883 14886
= 14887 1
+ 51 14884
+ 51 14886
= 14890 396
spec 56 1542 2010
refl 14889
law 14893
subst 14891 14884 1542 14892 14894
+ 1 14886
= 14887 14896
spec 56 51 2010
refl 14885
law 14899
subst 14897 14883 51 14898 14900
subst 14888 14889 14726 14895 14901
* 51 396
+ 14883 55
= 14903 14904
spec 14218 51 14219
spec 14905 1542 14906
subst 14882 14885 14726 14902 14907
refl 14771
law 14909
subst 14881 14769 14726 14908 14910
subst 14775 14776 14733 14879 14911
* 14728 1
+ 55 13752
= 14913 14914
spec 12982 5110 12983
spec 14915 14726 14916
subst 14731 14771 14733 14912 14917
subst 14731 14733 14720 14768 14918
* 14725 568
* 14728 14709
= 14921 14913
= 14709 1
+ 1542 51
+ 1 5950
= 14745 14925
spec 15 1542 2010
spec 14926 51 14927
s 1542
+ 5950 51
= 1 14930
= 14930 1
+ 1542 0
s 14933
+ 5950 0
s 14935
= 14936 203
add0 1542
law 14938
refl 14934
law 14940
subst 14937 14933 1542 14939 14941
addS 1542 0
law 14943
subst 14932 14934 14929 14942 14944
refl 14924
law 14946
subst 14931 14924 14929 14945 14947
= 14709 203
refl 568
law 14950
subst 14949 70 1542 14836 14951
subst 14923 14929 14924 14948 14952
subst 14923 14924 14726 14928 14953
refl 14920
law 14955
subst 14922 568 14726 14954 14956
* 1 14709
= 14722 14958
= 14721 1
+ 5110 51
spec 14783 51 14784
s 5110
+ 5329 51
= 1 14964
= 14964 1
+ 5110 0
s 14967
+ 5329 0
s 14969
= 14970 203
add0 5110
law 14972
refl 14968
law 14974
subst 14971 14967 5110 14973 14975
addS 5110 0
law 14977
subst 14966 14968 14963 14976 14978
refl 14961
law 14980
subst 14965 14961 14963 14979 14981
= 14721 203
spec 14834 5 14835
refl 573
law 14985
subst 14983 69 5110 14984 14986
subst 14960 14963 14961 14982 14987
subst 14960 14961 14725 14962 14988
refl 574
law 14990
subst 14959 573 14725 14989 14991
subst 14724 14920 14727 14957 14992
subst 14724 14727 14720 14919 14993
subst 14723 574 14720 14994 14991
+ 14719 51
+ 5950 5329
+ 14734 14997
+ 14998 51
= 14999 1
+ 51 14718
+ 14717 15001
+ 14734 396
+ 51 14743
= 15003 15004
* 17 13445
+ 15006 8
+ 15006 1
+ 5 15008
= 15007 15009
all 15010
spec 34 14717 2010
spec 15011 51 15012
spec 15005 14718 15013
+ 14718 51
+ 14717 15015
+ 14997 51
+ 14734 15017
= 15018 14743
= 15017 1
+ 1542 14725
+ 5950 396
= 15022 14760
spec 14752 51 14753
spec 15023 5110 15024
+ 1542 14961
+ 5950 14964
= 15027 14745
refl 15026
law 15029
subst 15028 14961 14725 14962 15030
+ 14997 1
+ 5950 14781
= 15032 15033
+ 5930 5
+ 15035 1
= 15036 14748
all 15037
spec 23 1542 2010
spec 15038 5110 15039
spec 15034 51 15040
subst 15020 15026 15021 15031 15041
subst 15020 15021 15001 15025 15042
refl 15016
law 15044
subst 15019 15015 15001 15043 15045
+ 14998 1
+ 14734 15032
= 15047 15048
+ 15006 5
+ 15050 1
= 15051 15007
all 15052
spec 23 14717 2010
spec 15053 14718 15054
spec 15049 51 15055
subst 15000 15016 15002 15046 15056
subst 15000 15002 14720 15014 15057
s 14719
= 1 14999
+ 14719 0
s 15061
+ 14998 0
s 15063
= 15064 203
add0 14719
law 15066
refl 15062
law 15068
subst 15065 15061 14719 15067 15069
addS 14719 0
law 15071
subst 15000 15062 15059 15070 15072
refl 14996
law 15074
subst 15060 14996 15059 15073 15075
= 14713 203
= 14712 1
* 1 5110
+ 15079 5
+ 1 15080
* 17 15081
* 5 5329
+ 15083 17
+ 5 15084
* 122 15085
= 15086 1
* 17 15080
+ 70 15088
* 122 15084
+ 158 15090
= 15091 1
+ 1542 15088
+ 5950 15090
= 15094 14745
= 15090 1
* 17 15079
+ 15097 69
* 122 15083
+ 15099 519
= 15100 1
+ 14717 69
+ 14734 519
= 15103 14743
refl 15102
law 15105
subst 15104 69 5110 14984 15106
+ 1 519
= 15100 15108
= 15099 1
* 17 5110
* 1 15111
* 5 14114
= 15113 59
= 14114 1
* 5110 17
spec 14850 17 14851
* 69 17
= 14120 1255
refl 15118
law 15120
subst 15119 69 5110 14984 15121
= 1 14120
* 122 70
= 1400 15124
spec 13664 5 13665
spec 15125 17 15126
subst 15123 15118 15111 15127 15121
subst 15115 15118 15116 15122 15128
subst 15115 15116 14716 15117 15129
refl 15112
law 15131
subst 15114 15111 14716 15130 15132
* 1542 5110
spec 14828 5110 14829
* 70 5110
* 158 5329
= 15137 13422
refl 15136
law 15139
subst 15138 70 1542 14836 15140
= 1 15137
spec 5957 5110 14841
subst 15142 15136 15097 15143 15140
subst 15110 15136 15134 15141 15144
subst 15110 15134 15112 15135 15145
subst 15110 15112 14717 15133 15146
refl 15098
law 15148
subst 15109 15097 14717 15147 15149
subst 15101 15102 14732 15107 15150
+ 15083 1
* 122 15152
+ 15099 431
= 15153 15154
spec 13634 15079 13635
spec 15155 5 15156
subst 15096 15098 14732 15151 15157
refl 15093
law 15159
subst 15095 15088 14732 15158 15160
+ 1 15090
= 15091 15162
refl 15089
law 15164
subst 15163 70 1542 14836 15165
subst 15092 15093 14738 15161 15166
spec 13634 1 13635
spec 12830 15080 15168
subst 15087 15089 14738 15167 15169
subst 15087 14738 14719 14755 15170
= 14712 431
= 14711 1
+ 15080 1
+ 15084 5
= 15175 1
+ 15079 13
+ 15083 8
+ 5 15152
= 15178 15179
* 17 3048
+ 15181 8
+ 15181 1
+ 5 15183
= 15182 15184
all 15185
spec 34 15079 2010
spec 15186 1 15187
spec 15180 5 15188
+ 15079 8
+ 15083 18
= 15191 15152
refl 15190
law 15193
subst 15192 8 13 13020 15194
+ 15084 1
+ 15083 25
= 15196 15197
+ 15181 5
+ 15199 1
= 15200 15182
all 15201
spec 23 15079 2010
spec 15202 5 15203
spec 15198 1 15204
subst 15176 15190 15177 15195 15205
subst 15176 15177 15081 15189 15206
= 14711 13
= 14710 1
* 5 14726
* 17 14729
= 15211 1
+ 5 15079
spec 12157 15079 12158
* 5 1542
+ 12814 15215
* 17 5950
+ 12817 15217
= 15218 1
+ 5 15215
+ 17 15217
= 15221 25
= 15217 1
* 64 17
spec 13734 17 13735
* 59 17
* 69 122
= 15227 1255
refl 15226
law 15229
subst 15228 59 64 14809 15230
= 1 15227
spec 84 17 14814
subst 15232 15226 15215 15233 15230
subst 15223 15226 15224 15231 15234
subst 15223 15224 15079 15225 15235
refl 15220
law 15237
subst 15222 15215 15079 15236 15238
+ 1 15217
= 15218 15240
refl 15216
law 15242
subst 15241 12814 5 6599 15243
subst 15219 15220 15213 15239 15244
spec 12846 1542 12847
subst 15212 15216 15213 15245 15246
subst 15212 15213 15080 15214 15247
= 14710 70
refl 569
law 15250
subst 15249 568 14726 14954 15251
subst 15209 15210 15080 15248 15252
refl 570
law 15254
subst 15208 569 15080 15253 15255
subst 15173 15174 15081 15207 15256
refl 571
law 15258
subst 15172 570 15081 15257 15259
subst 15078 15082 14719 15171 15260
refl 572
law 15262
subst 15077 571 14719 15261 15263
subst 14714 15059 14996 15076 15264
subst 14714 14996 14720 15058 15265
subst 14714 14720 574 14995 15266
gen 15267
gen 15268
gen 15269
mp 578 14708 15270
intro 15271
* 9474 5
* 10091 1
s 15274
= 15273 15275
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
= 58 353
imp 15283 89
all 15284
spec 10881 203 2010
spec 417 1 2010
mp 417 15286 15287
= 123 137
imp 15289 89
all 15290
imp 15291 89
imp 788 196
imp 10732 15293
spec 8439 17 8440
spec 15294 122 15295
+ 203 5
= 15297 17
spec 583 5 2010
+ 6 17
= 15300 1
+ 51 13
+ 178 5
= 1 15303
= 15303 1
+ 6876 5
= 15306 1
+ 51 18
= 15308 396
refl 14249
law 15310
subst 15309 8 13 13020 15311
+ 6876 1
+ 51 25
= 15313 15314
spec 14764 5 14765
spec 15315 1 15316
subst 15307 14249 15302 15312 15317
= 15303 13
= 178 1
spec 12157 51 12158
= 1 6904
= 6904 1
= 6912 203
add0 5
law 15325
refl 8581
law 15327
subst 15324 8580 5 15326 15328
addS 5 0
law 15330
subst 15323 8581 6 15329 15331
refl 8575
law 15333
subst 15322 8575 6 15332 15334
subst 15320 8575 12978 15321 15335
refl 7
law 15337
subst 15319 6 12978 15336 15338
subst 15305 14762 15302 15318 15339
subst 15304 7 15302 15340 15338
+ 396 5
spec 14764 1 14765
spec 14763 5 15343
= 15300 42
refl 15297
law 15346
subst 15345 203 396 8601 15347
subst 15301 15342 15302 15344 15348
subst 15301 15302 7 15341 15349
subst 15301 7 17 2010 15350
mp 15298 15299 15351
intro 15352
mp 585 15296 15353
mp 15292 15354 2010
mp 2049 15288 15355
* 11031 5
s 14631
= 15357 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
* 9474 1
* 9473 9473
* 9473 15367
s 15368
= 15366 15369
imp 15370 89
all 15371
= 396 9473
imp 15373 89
all 15374
imp 15375 89
spec 517 546 2010
= 396 721
imp 15378 89
all 15379
imp 15380 89
imp 422 15381
imp 12337 15382
spec 429 178 2010
spec 15383 353 15384
mp 12333 15385 12368
mp 10928 15386 2010
mp 15376 15377 15387
* 716 843
s 15389
* 15390 5
s 14616
= 15391 15392
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
* 390 17
* 390 11030
* 15400 15401
+ 15402 5
* 11031 15403
= 15404 15358
imp 15405 89
all 15406
imp 15407 89
* 469 9473
* 6167 15409
+ 15410 1
spec 15397 15411 2010
* 9474 15411
* 10091 15410
s 15414
= 15413 15415
spec 15406 15410 2010
= 15404 1
* 9474 15410
+ 15419 15366
* 11031 15402
+ 15421 15357
= 15422 1
+ 15419 15369
* 11030 11030
* 11030 15425
s 15426
+ 15421 15427
= 15428 1
* 671 15410
s 15430
+ 15419 15431
* 10029 15402
s 15433
+ 15421 15434
= 15435 1
+ 9474 671
* 15437 15410
s 15438
+ 11031 10029
* 15440 15402
s 15441
* 1 15402
s 15443
= 15442 15444
= 1 10120
= 10120 1
+ 469 178
* 15448 670
s 15449
+ 390 469
* 15451 677
s 15452
= 15453 1
+ 9473 671
s 15455
= 1 15440
+ 11031 1
+ 11030 1
s 15459
= 15458 15460
spec 11 9473 2010
spec 15461 671 15462
refl 15437
law 15464
subst 15457 15437 15456 15463 15465
= 15453 203
* 15451 1
+ 724 474
= 15468 15469
+ 716 5
* 15471 1
+ 11628 59
= 15472 15473
all 15474
spec 80 469 2010
spec 15475 178 15476
spec 15470 670 15477
refl 15450
law 15479
subst 15467 15449 15455 15478 15480
subst 15454 15456 15437 15466 15481
s 6708
= 10120 15483
+ 469 17
s 15485
= 1 15451
addS 469 17
law 15488
refl 15448
law 15490
subst 15487 15448 15486 15489 15491
= 716 203
+ 390 122
= 1 15494
refl 15485
law 15496
subst 15495 15485 137 2010 15497
refl 390
law 15499
subst 15493 137 15485 15498 15500
subst 12989 15486 15448 15492 15501
refl 10091
law 15503
subst 15484 390 15448 15502 15504
subst 15447 15450 15437 15482 15505
subst 15446 10091 15437 15506 15504
refl 15439
law 15508
subst 15445 15437 10091 15507 15509
+ 15419 15430
s 15511
+ 15421 15433
s 15513
= 15514 203
= 1 15441
* 15440 1
* 11031 1
* 10029 1
+ 15518 15519
= 15517 15520
+ 15390 5
* 15522 1
* 15390 1
+ 15524 59
= 15523 15525
all 15526
spec 80 9474 2010
spec 15527 671 15528
spec 15521 15410 15529
refl 15438
law 15531
subst 15516 15438 15511 15530 15532
refl 15512
law 15534
subst 15515 15511 15438 15533 15535
addS 15419 15430
law 15537
subst 15436 15512 15439 15536 15538
subst 15436 15439 15415 15510 15539
+ 15421 203
= 15428 15541
= 1 15433
= 15433 1
* 178 6167
* 670 15409
* 15545 15546
* 677 15401
* 1 15548
= 15549 15426
* 469 15400
= 1 15551
= 15551 1
* 178 5
* 469 15554
* 469 17
* 390 15556
= 15557 724
refl 15555
law 15559
subst 15558 15554 670 2010 15560
+ 15083 5950
+ 5110 15562
+ 5 15563
= 1 15557
= 15557 1
+ 5 5110
* 6878 15567
* 6934 13426
= 15569 1
+ 15567 15562
+ 13426 1
+ 17 14781
= 15572 15573
spec 12721 5110 12722
spec 15574 15562 15575
* 51 15567
* 122 15567
+ 15577 15578
* 51 13426
* 137 13426
+ 15580 15581
= 15582 1
+ 15567 15578
+ 13426 15581
= 15585 15572
= 15581 1
+ 5950 15083
+ 1 5930
= 14749 15589
spec 15 5950 2010
spec 15590 15083 15591
* 122 5110
+ 158 15593
* 137 5329
+ 156 15595
= 15596 1
+ 5950 15593
+ 5930 15595
= 15599 14749
= 15595 1
* 5 519
* 17 5928
= 15603 70
refl 15602
law 15605
subst 15604 519 5329 13821 15606
* 5950 17
spec 5954 17 5960
* 158 17
* 156 122
= 15611 1255
refl 15610
law 15613
subst 15612 158 5950 5966 15614
= 1 15611
spec 5972 17 5979
subst 15616 15610 15593 15617 15614
subst 15601 15610 15608 15615 15618
subst 15601 15608 15602 15609 15619
subst 15601 15602 15083 15607 15620
refl 15598
law 15622
subst 15600 15593 15083 15621 15623
+ 1 15595
= 15596 15625
refl 15594
law 15627
subst 15626 158 5950 5966 15628
subst 15597 15598 15588 15624 15629
* 137 25
+ 156 1055
= 15631 15632
* 353 8
+ 5973 1447
= 15634 15635
all 15636
spec 74 122 2010
spec 15637 5 15638
spec 15633 5110 15639
subst 15587 15594 15588 15630 15640
subst 15587 15588 15562 15592 15641
refl 15584
law 15643
subst 15586 15578 15562 15642 15644
+ 1 15581
= 15582 15646
= 15580 1
* 51 5110
+ 319 15649
+ 7639 14193
= 15651 1
+ 5 15649
+ 17 14193
= 15654 25
spec 56 5110 2010
refl 15653
law 15657
subst 15655 15649 5110 15656 15658
+ 1 14193
= 15651 15660
refl 15650
law 15662
subst 15661 319 5 14207 15663
subst 15652 15653 15567 15659 15664
spec 14214 5110 14220
subst 15648 15650 15567 15665 15666
refl 15579
law 15668
subst 15647 15577 15567 15667 15669
subst 15583 15584 15571 15645 15670
spec 14314 15567 14315
subst 15570 15579 15571 15671 15672
subst 15570 15571 15564 15576 15673
* 6878 15554
* 6934 15556
= 15676 14312
= 15556 1
* 6876 5
* 6878 17
= 15680 1
+ 319 69
+ 7639 519
= 15683 1
+ 5 69
+ 17 519
= 15686 25
refl 15685
law 15688
subst 15687 69 5110 14984 15689
= 15683 15108
refl 15682
law 15692
subst 15691 319 5 14207 15693
subst 15684 15685 15567 15690 15694
= 14294 14297
spec 12982 17 12983
spec 15696 5 15697
subst 15681 15682 15567 15695 15698
= 15556 1542
refl 15554
law 15701
subst 15700 178 6876 6924 15702
subst 15678 15679 15567 15699 15703
refl 15675
law 15705
subst 15677 15554 15567 15704 15706
* 1 15556
= 15557 15708
subst 15709 469 6878 13795 15560
subst 15566 15675 15568 15707 15710
subst 15566 15568 15564 15674 15711
subst 15565 15555 15564 15712 15560
+ 5 5950
* 6876 15714
+ 17 5930
* 6878 15716
= 15717 1
+ 5110 15083
+ 15714 15719
+ 5329 15181
+ 15716 15721
= 15722 1
+ 5950 15719
+ 5 15724
+ 5930 15721
+ 17 15726
= 15727 25
= 15726 1
+ 5110 15588
+ 5930 15181
+ 5329 15731
= 15732 14781
refl 15730
law 15734
subst 15733 15588 15562 15592 15735
+ 5930 14781
+ 5329 14749
= 15737 15738
+ 950 8
+ 950 1
+ 5 15741
= 15740 15742
all 15743
spec 34 5950 2010
spec 15744 5110 15745
spec 15739 15083 15746
subst 15729 15730 15563 15736 15747
refl 15725
law 15749
subst 15728 15724 15563 15748 15750
+ 15716 1
+ 17 14749
= 15752 15753
spec 12721 5950 12722
spec 15754 15719 15755
subst 15723 15725 15564 15751 15756
* 51 15714
* 17 15714
+ 15758 15759
* 51 15716
* 122 15716
+ 15761 15762
= 15763 1
+ 15714 15759
+ 15716 15762
= 15766 15752
= 15762 1
+ 69 15217
* 122 5930
+ 519 15770
= 15771 1
+ 5110 15217
+ 5329 15770
= 15774 14781
= 15770 1
* 5110 122
spec 14850 122 14851
* 519 137
= 15779 3761
refl 15227
law 15781
subst 15780 69 5110 14984 15782
= 1 15779
spec 15125 122 15126
subst 15784 15227 15217 15785 15782
subst 15776 15227 15777 15783 15786
subst 15776 15777 15083 15778 15787
refl 15773
law 15789
subst 15775 15217 15083 15788 15790
+ 1 15770
= 15771 15792
refl 15769
law 15794
subst 15793 69 5110 14984 15795
subst 15772 15773 15719 15791 15796
* 122 25
+ 519 431
= 15798 15799
spec 13634 5 13635
spec 15800 5950 15801
subst 15768 15769 15719 15797 15802
refl 15765
law 15804
subst 15767 15759 15719 15803 15805
+ 1 15762
= 15763 15807
= 15761 1
+ 319 14886
* 51 5930
+ 7639 15811
= 15812 1
+ 5 14886
+ 17 15811
= 15815 25
spec 56 5950 2010
refl 15814
law 15818
subst 15816 14886 5950 15817 15819
+ 1 15811
= 15812 15821
refl 15810
law 15823
subst 15822 319 5 14207 15824
subst 15813 15814 15714 15820 15825
spec 14214 5950 14220
subst 15809 15810 15714 15826 15827
refl 15760
law 15829
subst 15808 15758 15714 15828 15830
subst 15764 15765 15720 15806 15831
spec 15696 15714 15697
subst 15718 15760 15720 15832 15833
subst 15718 15720 15564 15757 15834
* 6876 6167
* 6878 15400
= 15837 14294
= 15400 1
* 6878 5
* 6934 17
= 15841 1
+ 319 158
+ 7639 156
= 15844 1
+ 5 158
+ 17 156
= 15847 25
refl 15846
law 15849
subst 15848 158 5950 5966 15850
+ 1 156
= 15844 15852
refl 15843
law 15854
subst 15853 319 5 14207 15855
subst 15845 15846 15714 15851 15856
spec 14314 5 14315
subst 15842 15843 15714 15857 15858
= 15400 1542
refl 6167
law 15861
subst 15860 469 6878 13795 15862
subst 15839 15840 15714 15859 15863
refl 15836
law 15865
subst 15838 6167 15714 15864 15866
* 1 15400
= 15551 15868
refl 15545
law 15870
subst 15869 178 6876 6924 15871
subst 15553 15836 15715 15867 15872
subst 15553 15715 15564 15835 15873
subst 15553 15564 15555 15713 15874
subst 15553 15555 9473 15561 15875
subst 15552 15545 9473 15876 15871
* 11030 1
= 15878 15426
= 1 15548
= 15548 1
* 670 469
* 15882 9473
* 677 390
* 15884 11030
* 1 11030
= 15885 15886
spec 8886 469 8887
refl 15883
law 15889
subst 15887 15882 9473 15888 15890
= 1 15885
* 15884 1
* 677 724
= 15893 15894
spec 8913 469 8914
spec 15895 9473 15896
subst 15892 15883 15546 15897 15890
subst 15881 15883 15367 15891 15898
refl 15546
law 15900
subst 15880 15546 15367 15899 15901
refl 15368
law 15903
subst 15879 15367 15546 15902 15904
subst 15550 9473 15545 15877 15905
* 15400 1
* 10029 15907
* 15551 3187
= 15908 15909
* 10075 59
* 721 3381
= 15911 15912
all 15913
* 7553 59
* 1016 70
= 15915 15916
all 15917
all 15918
spec 525 178 2010
spec 15919 670 15920
spec 15914 6167 15921
spec 15910 15409 15922
subst 15544 15547 15368 15906 15923
refl 15430
law 15925
subst 15543 15430 15368 15924 15926
refl 15424
law 15928
subst 15542 15368 15430 15927 15929
subst 15429 15432 15415 15540 15930
+ 15421 1
= 15422 15932
refl 15420
law 15934
subst 15933 15366 15369 2010 15935
subst 15423 15424 15415 15931 15936
+ 15402 1
* 11031 15938
+ 15421 15518
= 15939 15940
* 15390 8
+ 15391 15524
= 15942 15943
all 15944
spec 74 9474 2010
spec 15945 15410 15946
spec 15941 1 15947
subst 15418 15420 15415 15937 15948
mp 15416 15417 15949
intro 15950
mp 15408 15412 15951
intro 15952
mp 15399 2010 15953
intro 15954
gen 15955
mp 15372 15388 15956
intro 15957
dne 15958
mp 15365 2010 15959
intro 15960
gen 15961
mp 15285 15356 15962
intro 15963
dne 15964
mp 15282 2010 15965
intro 15966
gen 15967
mp 246 2010 15968
intro 15969
dne 15970
intro 15971
intro 15972
intro 15973
intro 15974
gen 15975
gen 15976
gen 15977
gen 15978
mp 567 15272 15979
intro 15980
* 5928 69
= 15982 1
* 122 83
* 122 69
* 137 15985
= 15986 1
* 122 13733
* 156 158
= 1 15989
spec 5972 70 5979
refl 521
law 15992
subst 15990 521 15988 15991 15993
= 15986 1055
= 15985 1
* 17 158
= 1 15997
= 15997 1
= 15997 70
refl 13733
law 16001
subst 16000 70 1542 14836 16002
subst 15999 15215 15079 15236 16003
subst 15998 13733 15079 16004 16002
* 17 64
= 15593 1
* 1 69
= 15602 59
refl 16008
law 16010
subst 16009 69 5110 14984 16011
* 1542 5
spec 14828 5 14829
* 70 5
= 15610 1542
refl 16015
law 16017
subst 16016 70 1542 14836 16018
= 1 15610
spec 5957 5 14841
subst 16020 16015 16006 16021 16018
subst 16007 16015 16013 16019 16022
subst 16007 16013 16008 16014 16023
subst 16007 16008 15079 16012 16024
= 15985 431
refl 83
law 16027
subst 16026 59 64 14809 16028
subst 15996 16006 15079 16025 16029
subst 15996 15079 13733 16005 16030
refl 15984
law 16032
subst 15995 83 13733 16031 16033
subst 15987 15988 521 15994 16034
spec 14129 59 14130
subst 15983 15984 521 16035 16036
gen 16037
gen 16038
gen 16039
gen 16040
mp 526 15981 16041
intro 16042
spec 508 1 2010
mp 422 16044 2010
* 178 1
* 17 14715
s 16047
= 16046 16048
imp 16049 89
all 16050
imp 16051 89
s 59
* 6 16053
= 16054 512
spec 16050 16053 2010
s 64
* 203 16057
* 1 1
* 1 16059
s 16060
= 16058 16061
subst 1085 5 203 2010 2510
* 6 5
s 16064
* 9708 16065
= 16066 1
+ 16059 16060
+ 16059 16068
+ 16059 16069
+ 1 16070
+ 1 16071
+ 1 16072
+ 51 16073
+ 51 16074
* 203 203
* 203 16076
s 16077
* 6 6
* 6 16079
s 16080
= 1 16081
= 16081 1
+ 16074 51
+ 510 511
+ 510 16085
+ 510 16086
+ 5 16087
+ 5 16088
+ 5 16089
+ 51 16090
+ 16091 51
= 16092 1
+ 16073 51
+ 51 16094
+ 16090 51
+ 51 16096
= 16097 396
= 16096 1
+ 51 16072
+ 1 16100
spec 14250 16072 14252
+ 16072 51
+ 1 16103
+ 16089 51
+ 5 16105
= 16106 8
= 16105 1
+ 51 16071
+ 1 16109
spec 14250 16071 14252
+ 16071 51
+ 1 16112
+ 16088 51
+ 5 16114
= 16115 8
= 16114 1
+ 51 16070
+ 1 16118
spec 14250 16070 14252
+ 16070 51
+ 1 16121
+ 16087 51
+ 5 16123
= 16124 8
= 16123 1
+ 51 16069
+ 16059 16127
+ 510 396
+ 510 1
+ 51 16130
= 16129 16131
+ 14715 8
+ 14715 1
+ 5 16134
= 16133 16135
all 16136
spec 34 16059 2010
spec 16137 51 16138
spec 16132 16069 16139
+ 16069 51
+ 16059 16141
+ 16086 51
+ 510 16143
= 16144 16130
= 16143 1
+ 51 16068
+ 16059 16147
spec 16132 16068 16139
+ 16068 51
+ 16059 16150
+ 16085 51
+ 510 16152
= 16153 16130
= 16152 1
+ 51 16060
+ 16059 16156
spec 16132 16060 16139
+ 16060 51
+ 16059 16159
+ 511 51
+ 510 16161
= 16162 16130
+ 511 1
+ 1 511
= 16164 16165
spec 15 16060 2010
spec 16166 51 16167
refl 16160
law 16169
subst 16163 16159 16156 16168 16170
+ 16085 1
+ 510 16164
= 16172 16173
+ 14715 5
+ 16175 1
= 16176 16133
all 16177
spec 23 16059 2010
spec 16178 16060 16179
spec 16174 51 16180
subst 16155 16160 16157 16171 16181
subst 16155 16157 16147 16158 16182
refl 16151
law 16184
subst 16154 16150 16147 16183 16185
+ 16086 1
+ 510 16172
= 16187 16188
spec 16178 16068 16179
spec 16189 51 16190
subst 16146 16151 16148 16186 16191
subst 16146 16148 16127 16149 16192
refl 16142
law 16194
subst 16145 16141 16127 16193 16195
+ 16087 1
+ 510 16187
= 16197 16198
spec 16178 16069 16179
spec 16199 51 16200
subst 16126 16142 16128 16196 16201
subst 16126 16128 16118 16140 16202
refl 16122
law 16204
subst 16125 16121 16118 16203 16205
+ 16088 1
+ 5 16197
= 16207 16208
spec 22 16070 12763
spec 16209 51 16210
subst 16117 16122 16119 16206 16211
subst 16117 16119 16109 16120 16212
refl 16113
law 16214
subst 16116 16112 16109 16213 16215
+ 16089 1
+ 5 16207
= 16217 16218
spec 22 16071 12763
spec 16219 51 16220
subst 16108 16113 16110 16216 16221
subst 16108 16110 16100 16111 16222
refl 16104
law 16224
subst 16107 16103 16100 16223 16225
+ 16090 1
+ 5 16217
= 16227 16228
spec 22 16072 12763
spec 16229 51 16230
subst 16099 16104 16101 16226 16231
subst 16099 16101 16074 16102 16232
refl 16095
law 16234
subst 16098 16094 16074 16233 16235
+ 16091 1
+ 51 16227
= 16237 16238
spec 14764 16073 14765
spec 16239 51 16240
subst 16093 16095 16075 16236 16241
s 16074
= 1 16092
+ 16074 0
s 16245
+ 16091 0
s 16247
= 16248 203
add0 16074
law 16250
refl 16246
law 16252
subst 16249 16245 16074 16251 16253
addS 16074 0
law 16255
subst 16093 16246 16243 16254 16256
refl 16084
law 16258
subst 16244 16084 16243 16257 16259
= 16081 203
= 16080 1
+ 1 16059
+ 1 16263
+ 51 16264
* 396 16265
+ 5 510
+ 5 16267
+ 51 16268
* 12978 16269
= 16270 1
+ 1 16069
+ 16265 16272
+ 5 16086
+ 16269 16274
= 16275 1
+ 16264 16272
+ 51 16277
+ 16268 16274
+ 51 16279
= 16280 396
= 16279 1
+ 16263 16272
+ 1 16283
+ 16267 16274
+ 5 16285
= 16286 8
= 16285 1
+ 16059 16272
+ 1 16289
+ 510 16274
+ 5 16291
= 16292 8
+ 510 8
+ 5 16130
= 16294 16295
spec 16137 1 16138
spec 16296 16069 16297
refl 16290
law 16299
subst 16293 16289 16071 16298 16300
+ 16267 1
= 16302 16295
spec 22 16059 12763
spec 16303 16272 16304
subst 16288 16290 16072 16301 16305
refl 16284
law 16307
subst 16287 16283 16072 16306 16308
+ 16268 1
+ 5 16302
= 16310 16311
spec 22 16263 12763
spec 16312 16272 16313
subst 16282 16284 16073 16309 16314
refl 16278
law 16316
subst 16281 16277 16073 16315 16317
+ 16269 1
+ 51 16310
= 16319 16320
spec 14764 16264 14765
spec 16321 16272 16322
subst 16276 16278 16074 16318 16323
* 51 16265
* 1 16265
+ 16325 16326
* 51 16269
* 5 16269
+ 16328 16329
= 16330 1
+ 16265 16326
+ 16269 16329
= 16333 16319
= 16329 1
* 1 16264
+ 52 16336
* 5 16268
+ 12814 16338
= 16339 1
+ 1 16336
+ 5 16338
= 16342 8
= 16338 1
* 1 16263
+ 16059 16345
* 5 16267
+ 510 16347
= 16348 16130
* 5 8
+ 510 59
= 16350 16351
spec 73 1 12867
spec 16352 16059 16353
refl 16346
law 16355
subst 16349 16345 16068 16354 16356
spec 16352 16263 16353
subst 16344 16346 16069 16357 16358
refl 16341
law 16360
subst 16343 16336 16069 16359 16361
+ 1 16338
= 16339 16363
refl 16337
law 16365
subst 16364 52 1 12875 16366
subst 16340 16341 16272 16362 16367
spec 12882 16264 12883
subst 16335 16337 16272 16368 16369
refl 16332
law 16371
subst 16334 16326 16272 16370 16372
+ 1 16329
= 16330 16374
= 16328 1
* 51 16264
+ 14883 16377
* 51 16268
+ 14883 16379
= 16380 1
+ 51 16377
+ 51 16379
= 16383 396
= 16379 1
* 51 16263
+ 55 16386
* 51 16267
+ 319 16388
= 16389 1
+ 1 16386
+ 5 16388
= 16392 8
= 16388 1
* 51 16059
+ 55 16395
* 51 510
+ 319 16397
= 16398 1
+ 1 16395
+ 5 16397
= 16401 8
spec 56 16059 2010
refl 16400
law 16404
subst 16402 16395 16059 16403 16405
+ 1 16397
= 16398 16407
refl 16396
law 16409
subst 16408 55 1 3047 16410
subst 16399 16400 16263 16406 16411
spec 14218 1 14219
spec 14217 16059 16413
subst 16394 16396 16263 16412 16414
refl 16391
law 16416
subst 16393 16386 16263 16415 16417
+ 1 16388
= 16389 16419
refl 16387
law 16421
subst 16420 55 1 3047 16422
subst 16390 16391 16264 16418 16423
spec 14217 16263 16413
subst 16385 16387 16264 16424 16425
refl 16382
law 16427
subst 16384 16377 16264 16426 16428
+ 1 16379
= 16380 16430
refl 16378
law 16432
subst 16431 14883 51 14898 16433
subst 16381 16382 16265 16429 16434
spec 14905 16264 14906
subst 16376 16378 16265 16435 16436
refl 16327
law 16438
subst 16375 16325 16265 16437 16439
subst 16331 16332 16273 16373 16440
spec 12982 1 12983
spec 12981 16265 16442
subst 16271 16327 16273 16441 16443
subst 16271 16273 16074 16324 16444
* 396 16076
* 12978 16079
= 16447 12979
= 16079 1
* 396 396
* 12978 12978
= 16451 1
+ 396 16263
spec 14763 16263 15343
* 1 396
+ 14903 16455
* 51 12978
* 5 12978
+ 16457 16458
= 16459 1
+ 396 16455
+ 12978 16458
= 16462 14762
= 16458 1
+ 52 16059
+ 12814 510
+ 1 510
= 16466 16467
refl 16465
law 16469
subst 16468 52 1 12875 16470
spec 12882 1 12883
subst 16464 16465 16263 16471 16472
refl 16461
law 16474
subst 16463 16455 16263 16473 16475
+ 1 16458
= 16459 16477
= 16457 1
+ 14883 319
= 16480 1
+ 51 55
+ 51 319
= 16483 396
refl 16482
law 16485
subst 16484 55 1 3047 16486
+ 1 319
= 16480 16488
refl 14904
law 16490
subst 16489 14883 51 14898 16491
subst 16481 16482 396 16487 16492
spec 14905 1 14906
subst 16479 14904 396 16493 16494
refl 16456
law 16496
subst 16478 14903 396 16495 16497
subst 16460 16461 16453 16476 16498
spec 12981 396 16442
subst 16452 16456 16453 16499 16500
subst 16452 16453 16265 16454 16501
* 396 203
* 12978 6
= 16504 12979
refl 16503
law 16506
subst 16505 203 396 8601 16507
* 1 6
= 16079 16509
refl 16076
law 16511
subst 16510 203 396 8601 16512
subst 16449 16503 16450 16508 16513
subst 16449 16450 16265 16502 16514
refl 16446
law 16516
subst 16448 16076 16265 16515 16517
* 1 16079
= 16080 16519
refl 16077
law 16521
subst 16520 203 396 8601 16522
subst 16262 16446 16266 16518 16523
subst 16262 16266 16074 16445 16524
refl 16078
law 16526
subst 16261 16077 16074 16525 16527
subst 16083 16243 16084 16260 16528
subst 16083 16084 16075 16242 16529
subst 16082 16078 16075 16530 16527
+ 51 396
+ 51 16263
* 16532 16533
+ 51 12978
+ 51 16267
* 16535 16536
= 16537 1
+ 1 16272
+ 51 16539
+ 16533 16540
+ 5 16274
+ 51 16542
+ 16536 16543
= 16544 1
+ 16263 16540
+ 51 16546
+ 16267 16543
+ 51 16548
= 16549 396
= 16548 1
+ 16059 16540
+ 1 16552
+ 510 16543
+ 5 16554
= 16555 8
= 16554 1
+ 16059 16539
+ 51 16558
+ 510 16542
+ 51 16560
= 16561 396
= 16560 1
spec 16296 16272 16297
subst 16563 16290 16072 16301 16564
refl 16559
law 16566
subst 16562 16558 16072 16565 16567
spec 16132 16539 16139
subst 16557 16559 16100 16568 16569
refl 16553
law 16571
subst 16556 16552 16100 16570 16572
spec 16303 16540 16304
subst 16551 16553 16101 16573 16574
subst 16551 16101 16074 16102 16575
refl 16547
law 16577
subst 16550 16546 16074 16576 16578
+ 16536 1
+ 51 16302
= 16580 16581
spec 14764 16263 14765
spec 16582 16540 16583
subst 16545 16547 16075 16579 16584
* 51 16533
* 396 16533
+ 16586 16587
* 51 16536
* 12978 16536
+ 16589 16590
= 16591 1
+ 16533 16587
+ 16536 16590
= 16594 16580
= 16590 1
+ 1 16068
+ 16533 16597
+ 5 16085
+ 16536 16599
= 16600 1
+ 16263 16597
+ 51 16602
+ 16267 16599
+ 51 16604
= 16605 396
= 16604 1
+ 16059 16597
+ 1 16608
+ 510 16599
+ 5 16610
= 16611 8
spec 16296 16068 16297
refl 16609
law 16614
subst 16612 16608 16272 16613 16615
spec 16303 16597 16304
subst 16607 16609 16539 16616 16617
refl 16603
law 16619
subst 16606 16602 16539 16618 16620
spec 16582 16597 16583
subst 16601 16603 16540 16621 16622
* 1 16533
+ 16586 16624
* 5 16536
+ 16589 16626
= 16627 1
+ 16533 16624
+ 16536 16626
= 16630 16580
= 16626 1
+ 52 16345
+ 12814 16347
= 16634 1
+ 1 16345
+ 5 16347
= 16637 8
refl 16636
law 16639
subst 16638 16345 16068 16354 16640
+ 1 16347
= 16634 16642
refl 16633
law 16644
subst 16643 52 1 12875 16645
subst 16635 16636 16597 16641 16646
spec 12882 16263 12883
subst 16632 16633 16597 16647 16648
refl 16629
law 16650
subst 16631 16624 16597 16649 16651
+ 1 16626
= 16627 16653
= 16589 1
+ 14883 16386
+ 14883 16388
= 16657 1
+ 51 16386
+ 51 16388
= 16660 396
refl 16659
law 16662
subst 16661 16386 16263 16415 16663
= 16657 16419
refl 16656
law 16666
subst 16665 14883 51 14898 16667
subst 16658 16659 16533 16664 16668
spec 14905 16263 14906
subst 16655 16656 16533 16669 16670
refl 16625
law 16672
subst 16654 16586 16533 16671 16673
subst 16628 16629 16598 16652 16674
spec 12981 16533 16442
subst 16596 16625 16598 16675 16676
subst 16596 16598 16540 16623 16677
refl 16593
law 16679
subst 16595 16587 16540 16678 16680
+ 1 16590
= 16591 16682
refl 16588
law 16684
subst 16683 16586 16533 16671 16685
subst 16592 16593 16541 16681 16686
* 16535 1
+ 55 12979
= 16688 16689
spec 12982 396 12983
spec 16690 16533 16691
subst 16538 16588 16541 16687 16692
subst 16538 16541 16075 16585 16693
* 203 1
s 16695
* 16532 16696
* 16535 16065
= 16698 16688
= 16065 1
+ 16263 51
+ 16267 51
= 16702 1
+ 51 16059
+ 1 16704
spec 14250 16059 14252
+ 16059 51
+ 1 16707
+ 510 51
+ 5 16709
= 16710 8
= 16130 16467
spec 15 16059 2010
spec 16712 51 16713
refl 16708
law 16715
subst 16711 16707 16704 16714 16716
spec 16303 51 16304
subst 16703 16708 16705 16717 16718
subst 16703 16705 16533 16706 16719
s 16263
= 1 16702
+ 16263 0
s 16723
+ 16267 0
s 16725
= 16726 203
add0 16263
law 16728
refl 16724
law 16730
subst 16727 16723 16263 16729 16731
addS 16263 0
law 16733
subst 16703 16724 16721 16732 16734
refl 16701
law 16736
subst 16722 16701 16721 16735 16737
= 16065 203
= 16064 1
* 396 1
* 12978 5
= 16742 1
+ 55 16059
+ 319 510
= 16745 16467
refl 16744
law 16747
subst 16746 55 1 3047 16748
spec 12981 1 16442
subst 16743 16744 16263 16749 16750
= 16064 64
refl 16695
law 16753
subst 16752 203 396 8601 16754
subst 16740 16741 16263 16751 16755
refl 16696
law 16757
subst 16739 16695 16263 16756 16758
subst 16700 16721 16701 16738 16759
subst 16700 16701 16533 16720 16760
refl 16697
law 16762
subst 16699 16696 16533 16761 16763
* 1 16065
= 16066 16765
s 203
= 9708 1
+ 396 51
+ 12978 51
= 16770 1
+ 51 8572
+ 51 8575
= 16773 396
refl 16772
law 16775
subst 16774 8572 396 8574 16776
spec 14763 51 15343
subst 16771 16772 16532 16777 16778
s 396
= 1 16770
+ 396 0
s 16782
+ 12978 0
s 16784
= 16785 203
add0 396
law 16787
refl 16783
law 16789
subst 16786 16782 396 16788 16790
addS 396 0
law 16792
subst 16771 16783 16780 16791 16793
refl 16769
law 16795
subst 16781 16769 16780 16794 16796
= 9708 203
refl 16767
law 16799
subst 16798 203 396 8601 16800
subst 16768 16780 16769 16797 16801
subst 16768 16769 16532 16779 16802
* 16767 16696
refl 16804
law 16805
subst 16766 16767 16532 16803 16806
subst 16067 16697 16534 16764 16807
subst 16067 16534 16075 16694 16808
subst 16067 16075 16078 16531 16809
subst 16062 203 5 16063 16810
mp 16055 16056 16811
intro 16812
mp 16052 2010 16813
intro 16814
gen 16815
mp 206 16045 16816
intro 16817
dne 16818
intro 16819
gen 16820
mp 518 16043 16821
intro 16822
spec 208 1 2010
mp 422 2179 2010
mp 2175 16825 2260
intro 16826
mp 202 16824 16827
intro 16828
gen 16829
mp 509 16823 16830
intro 16831
imp 496 89
all 16833
= 11423 17
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
imp 769 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
* 203 5
spec 486 16845 2010
spec 16844 17 16846
imp 777 89
all 16848
imp 16849 89
spec 16848 1 2010
imp 11430 777
* 547 1
+ 16853 5
= 16854 670
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 9198 16859
imp 16860 89
imp 16861 9207
all 16862
= 489 677
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
imp 343 16868
imp 16869 89
= 677 345
imp 16871 89
all 16872
imp 16873 89
imp 16874 89
imp 343 16875
imp 16876 89
imp 16870 16877
all 16878
all 16879
spec 500 122 2010
spec 16880 17 16881
spec 16863 5 16882
spec 16852 1 16883
mp 496 16884 2010
mp 352 16851 16885
intro 16886
mp 16850 2010 16887
intro 16888
gen 16889
mp 16834 16847 16890
intro 16891
dne 16892
gen 16893
gen 16894
gen 16895
mp 507 16832 16896
intro 16897
mp 495 2010 11569
intro 16899
dne 16900
mp 343 2010 16901
mp 493 2010 2010
intro 16903
intro 16904
mp 495 2010 16905
intro 16906
dne 16907
spec 626 1 2010
= 1 11582
subst 16910 489 137 2010 11592
subst 5353 489 345 11593 16911
mp 346 16909 16912
intro 16913
mp 628 2010 16914
intro 16915
gen 16916
mp 492 16908 16917
intro 16918
dne 16919
mp 349 16902 16920
intro 16921
intro 16922
gen 16923
gen 16924
gen 16925
gen 16926
mp 501 16898 16927
intro 16928
= 475 178
imp 16930 89
all 16931
imp 16932 89
imp 16933 89
imp 473 16934
imp 16935 89
imp 16936 89
all 16937
imp 16938 89
imp 485 16939
all 16940
+ 16046 5
= 16942 0
imp 16943 89
all 16944
imp 16945 89
imp 16946 89
imp 8410 16947
imp 16948 89
imp 16949 89
all 16950
imp 16951 89
ind 485
+ 58 0
= 16954 0
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
imp 417 16959
imp 16960 89
spec 16950 0 2010
mp 417 2010 15287
* 203 0
+ 16964 0
= 16965 0
spec 16956 0 2010
* 6 0
+ 16968 0
= 16969 1
mul0 203
law 16971
add0 16964
law 16973
subst 16970 16964 0 16972 16974
mp 16966 16967 16975
intro 16976
mp 16958 16963 16977
intro 16978
mp 16961 16962 16979
intro 16980
mp 16952 16953 16981
+ 724 5
= 16983 469
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
imp 14392 16988
imp 16989 89
imp 16990 89
all 16991
imp 16992 89
mp 479 2010 2010
intro 16994
intro 16995
mp 481 2010 16996
intro 16997
dne 16998
+ 11628 5
= 17000 390
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 14479 17005
imp 17006 89
imp 17007 89
all 17008
imp 17009 89
= 6 469
imp 17011 89
= 9412 390
imp 17013 89
all 17014
imp 17015 89
+ 724 178
= 17017 469
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 17016 17022
imp 17023 89
spec 17008 6 2010
imp 15320 89
= 9417 5
imp 17027 89
all 17028
imp 17029 89
imp 17026 17030
imp 2743 17031
spec 220 6 2010
spec 17032 469 17033
mp 10753 17034 2010
mp 17012 17035 2010
mp 17016 2010 17036
+ 474 6
= 17038 178
spec 17019 1 2010
+ 721 178
= 17041 1
s 475
s 11614
= 17044 203
refl 17043
law 17046
subst 17045 475 17 2010 17047
addS 474 5
law 17049
subst 17042 17043 178 17048 17050
mp 17039 17040 17051
intro 17052
mp 17021 17037 17053
intro 17054
mp 17024 17025 17055
intro 17056
mp 17010 2010 17057
intro 17058
+ 724 0
= 17060 469
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
imp 12337 17065
imp 17066 89
spec 17008 0 2010
spec 417 122 2010
mp 12337 2010 17069
* 469 203
+ 17071 0
= 17072 178
spec 17062 203 2010
+ 12055 0
= 17075 1
+ 474 469
= 11896 1
+ 64 1
+ 64 178
= 17079 17080
= 1 390
= 1 178
refl 6
law 17084
subst 17083 6 469 2010 17085
refl 469
law 17087
subst 17082 469 6 17086 17088
+ 58 6
refl 17090
law 17091
subst 17081 6 469 17089 17092
subst 17078 17038 178 17051 17093
mulS 469 1
law 17095
add0 17071
law 17097
subst 17076 17071 17077 17096 17098
subst 17076 17077 178 17094 17099
mp 17073 17074 17100
intro 17101
mp 17064 17070 17102
intro 17103
mp 17067 17068 17104
intro 17105
mp 17010 2010 17106
intro 17107
mp 17012 17059 17108
intro 17109
dne 17110
mp 17010 2010 17111
intro 17112
gen 17113
mp 478 16999 17114
intro 17115
dne 17116
intro 17117
mp 481 2010 11786
intro 17119
dne 17120
mp 473 17118 17121
mp 16993 2010 17122
intro 17123
gen 17124
mp 484 2010 17125
intro 17126
dne 17127
intro 17128
gen 17129
mp 16941 16982 17130
gen 17131
mp 487 16929 17132
intro 17133
= 8 469
imp 17135 89
all 17136
imp 17137 89
imp 17138 264
imp 422 17139
all 17140
imp 17141 458
imp 17142 89
imp 17143 89
imp 422 17144
imp 17145 89
imp 17146 89
all 17147
imp 17148 89
imp 466 17149
all 17150
imp 226 89
all 17152
imp 17153 89
imp 17154 264
imp 422 17155
all 17156
imp 17157 210
imp 17158 89
imp 17159 89
imp 422 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
ind 466
= 59 178
imp 17167 89
all 17168
imp 17169 89
imp 17154 17170
imp 422 17171
all 17172
imp 112 89
imp 17173 17174
imp 17175 89
imp 17176 89
imp 417 17177
imp 17178 89
spec 17163 203 2010
= 396 0
imp 17181 89
all 17182
imp 17183 89
spec 191 0 2010
spec 2230 1 2231
spec 2229 0 17186
mp 422 17187 2010
mp 17154 17188 2010
mp 17184 17185 17189
intro 17190
dne 17191
intro 17192
intro 17193
gen 17194
mp 17173 2010 17195
mp 112 17196 11405
intro 17197
mp 17176 16963 17198
intro 17199
mp 17179 17180 17200
intro 17201
mp 17165 17166 17202
= 8 390
imp 17204 89
all 17205
imp 17206 89
imp 17207 264
imp 422 17208
all 17209
imp 788 89
imp 17210 17211
imp 17212 89
imp 17213 89
imp 422 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
* 5 178
= 396 17220
imp 17221 89
all 17222
imp 17223 89
* 17 469
= 59 17225
imp 17226 89
all 17227
imp 17228 89
imp 17138 17229
imp 422 17230
all 17231
= 123 17220
imp 17233 89
all 17234
imp 17235 89
imp 17236 89
imp 17232 17237
imp 17238 89
imp 17239 89
imp 17224 17240
imp 17241 89
spec 17217 16509 2010
= 396 178
imp 17244 89
all 17245
imp 17246 89
spec 429 1 2010
spec 428 6 17248
mp 422 17249 2010
spec 417 5 2010
mp 17247 17250 17251
mp 17224 2010 17252
imp 17083 89
= 70 158
imp 17255 89
all 17256
imp 17257 89
imp 1990 17258
spec 442 1 2010
spec 441 5 17260
spec 17259 178 17261
imp 534 268
imp 422 17263
spec 17264 1 2010
mp 422 17265 2010
spec 241 17 14597
spec 219 178 2529
mp 17138 17268 2010
mp 17254 17269 2010
mp 473 17267 17270
mp 454 17266 17271
mp 264 17262 17272
mp 17229 2010 17273
intro 17274
= 64 17220
spec 17227 5 2010
= 1542 17225
subst 1896 1 178 2010 2259
* 1 469
= 474 17280
spec 66 178 2010
spec 17281 5 17282
subst 17278 178 1 17279 17283
mp 17276 17277 17284
intro 17285
mp 17229 2010 17286
intro 17287
mp 17254 17275 17288
intro 17289
dne 17290
intro 17291
intro 17292
gen 17293
mp 17232 2010 17294
= 8 17220
imp 17296 89
all 17297
imp 17298 89
spec 2614 1 2615
spec 12282 16509 17300
mp 131 17301 2010
spec 449 1 2010
spec 448 6 17303
mp 17247 17304 17251
mp 17299 17302 17305
mp 17236 17295 17306
intro 17307
mp 17239 17253 17308
intro 17309
mp 17242 17243 17310
intro 17311
intro 17312
mp 131 2010 2010
intro 17314
intro 17315
mp 459 2010 17316
intro 17317
dne 17318
mp 131 17313 17319
intro 17320
mp 457 2010 2010
intro 17322
intro 17323
mp 459 2010 17324
intro 17325
dne 17326
mp 457 17321 17327
intro 17328
mp 460 2010 2010
intro 17330
intro 17331
mp 462 2010 17332
intro 17333
dne 17334
mp 460 17329 17335
intro 17336
mp 462 2010 10710
intro 17338
dne 17339
mp 422 17337 17340
intro 17341
mp 463 17342 2010
mp 17219 2010 17343
intro 17344
gen 17345
mp 465 2010 17346
intro 17347
dne 17348
intro 17349
gen 17350
mp 17151 17203 17351
gen 17352
mp 468 17134 17353
intro 17354
+ 12817 1
= 17356 69
imp 17357 89
all 17358
imp 17359 89
= 25 12817
imp 17361 89
all 17362
imp 17363 89
= 123 13621
imp 17365 89
all 17366
imp 17367 89
+ 13621 1
= 17369 5
imp 17370 89
all 17371
imp 17372 89
imp 17373 131
imp 17368 17374
spec 12283 12814 12284
spec 17375 59 17376
= 5 12814
imp 2638 131
spec 120 5 2010
spec 17379 12814 17380
= 1 12817
refl 12814
law 17383
subst 17382 12814 5 6599 17384
mp 17378 17381 17385
mp 17364 17377 17386
= 17369 158
imp 17388 89
all 17389
imp 17390 89
imp 422 17391
imp 14414 17392
= 157 2618
imp 17394 89
all 17395
imp 17396 89
imp 118 17397
imp 12329 17398
all 17399
= 8618 158
imp 17401 89
all 17402
imp 17403 89
imp 118 17404
imp 4169 17405
all 17406
all 17407
spec 167 5 2010
spec 17408 5 17409
spec 17400 51 17410
spec 17393 1 17411
mp 10745 17412 10747
mp 422 17413 2010
mp 17360 17387 17414
intro 17415
gen 17416
gen 17417
mp 450 17355 17418
intro 17419
= 1055 519
imp 17421 89
all 17422
imp 17423 89
* 122 64
= 17425 69
spec 17422 64 2010
* 137 5110
= 17428 1
* 431 5
* 2618 17
= 17431 1542
refl 17430
law 17433
subst 17432 431 17 2010 17434
= 1 17431
spec 6826 5 6827
subst 17436 17430 17425 17437 17434
subst 17429 17430 69 17435 17438
mp 17426 17427 17439
intro 17440
mp 17424 2010 17441
intro 17442
gen 17443
mp 434 2010 17444
intro 17445
dne 17446
intro 17447
gen 17448
gen 17449
gen 17450
mp 443 17420 17451
intro 17452
+ 14883 1
= 17454 69
imp 17455 89
all 17456
imp 17457 89
= 396 14883
imp 17459 89
all 17460
imp 17461 89
= 17454 5
imp 17463 89
all 17464
imp 17465 89
imp 17466 422
imp 17462 17467
spec 2230 14883 2231
spec 17468 59 17469
= 51 14883
imp 2205 422
spec 120 51 2010
spec 17472 14883 17473
= 1 14883
refl 14883
law 17476
subst 17475 14883 51 14898 17477
mp 17471 17474 17478
mp 17462 17470 17479
= 17454 158
imp 17481 89
all 17482
imp 17483 89
imp 422 17484
imp 655 17485
= 12348 2618
imp 17487 89
all 17488
imp 17489 89
imp 118 17490
imp 530 17491
all 17492
spec 12363 5 12364
spec 17493 51 17494
spec 17486 1 17495
mp 400 17496 2010
mp 422 17497 2010
mp 17458 17480 17498
intro 17499
intro 17500
gen 17501
gen 17502
mp 430 17453 17503
intro 17504
spec 2238 1 2239
mp 107 17506 2497
gen 17507
mp 418 17505 17508
intro 17509
+ 15400 1
= 17511 158
imp 17512 89
all 17513
imp 17514 89
= 402 15400
imp 17516 89
all 17517
imp 17518 89
= 1321 10397
imp 17520 89
all 17521
imp 17522 89
+ 10397 1
= 17524 5
imp 17525 89
all 17526
imp 17527 89
= 1321 5
imp 17529 89
all 17530
imp 17531 89
imp 17528 17532
imp 17523 17533
= 6732 17
imp 17535 89
all 17536
imp 17537 89
= 6732 5
imp 17539 89
all 17540
imp 17541 89
imp 118 17542
imp 17538 17543
all 17544
spec 135 14709 2010
spec 17545 6167 17546
spec 17534 70 17547
+ 156 51
+ 17549 1
= 17550 15400
imp 17551 89
all 17552
imp 17553 89
= 402 17549
imp 17555 89
all 17556
imp 17557 89
+ 1319 51
= 1321 17559
imp 17560 89
all 17561
imp 17562 89
+ 17559 1
= 17564 5
imp 17565 89
all 17566
imp 17567 89
imp 17568 17532
imp 17563 17569
+ 158 51
spec 17545 17571 17546
spec 17570 6167 17572
= 14709 17571
= 401 1
imp 17575 17532
spec 120 14709 2010
spec 17576 17571 17577
= 1 17549
= 17549 1
spec 15590 51 15591
= 17549 8572
refl 17571
law 17583
subst 17582 158 5950 5966 17584
subst 17580 14930 14729 17581 17585
subst 17579 17571 14729 17586 17584
s 5950
+ 5930 51
= 1 17589
= 17589 1
+ 5930 0
s 17592
= 17593 203
add0 5950
law 17595
refl 14936
law 17597
subst 17594 14935 5950 17596 17598
addS 5950 0
law 17600
subst 17591 14936 17588 17599 17601
refl 14930
law 17603
subst 17590 14930 17588 17602 17604
= 401 203
refl 14709
law 17607
subst 17606 158 5950 5966 17608
subst 17575 17588 14930 17605 17609
subst 17575 14930 14729 17581 17610
subst 17575 14729 17571 17587 17611
mp 17574 17578 17612
mp 17558 17573 17613
+ 156 17
+ 17615 1
= 17616 15400
imp 17617 89
all 17618
imp 17619 89
= 17550 17615
imp 17621 89
all 17622
imp 17623 89
+ 1319 122
= 17564 17625
imp 17626 89
all 17627
imp 17628 89
+ 17625 1
= 17630 5
imp 17631 89
all 17632
imp 17633 89
imp 17634 17568
imp 17629 17635
+ 6730 51
+ 17637 1
= 17638 17
imp 17639 89
all 17640
imp 17641 89
= 17638 5
imp 17643 89
all 17644
imp 17645 89
imp 118 17646
imp 17642 17647
all 17648
+ 158 5
spec 135 17571 2010
spec 17649 17650 17651
spec 17636 6167 17652
= 157 156
imp 17654 89
all 17655
imp 17656 89
+ 1319 1
= 17658 1319
imp 17659 89
all 17660
imp 17661 89
+ 1319 5
= 17564 17663
imp 17664 89
all 17665
imp 17666 89
imp 422 17667
imp 17662 17668
+ 6730 1
= 17670 6730
imp 17671 89
all 17672
imp 17673 89
+ 6730 17
+ 17675 1
+ 6730 5
= 17676 17677
imp 17678 89
all 17679
imp 17680 89
imp 118 17681
imp 17674 17682
all 17683
* 677 353
+ 17685 1
= 17686 122
imp 17687 89
all 17688
imp 17689 89
+ 17685 17
+ 17691 1
= 17692 145
imp 17693 89
all 17694
imp 17695 89
imp 118 17696
imp 17690 17697
all 17698
all 17699
spec 154 158 2010
spec 17700 158 17701
spec 17684 51 17702
spec 17669 5 17703
spec 102 158 2010
mp 17657 17704 17705
mp 400 17706 2010
mp 17624 17653 17707
= 17650 6167
= 17615 1
imp 17710 17634
spec 120 17650 2010
spec 17711 6167 17712
= 1 15400
subst 17714 6167 15714 15864 15862
+ 5950 5
spec 15590 5 15591
= 17615 42
refl 17650
law 17719
subst 17718 158 5950 5966 17720
subst 17710 17716 15714 17717 17721
subst 17710 15714 6167 17715 17722
mp 17709 17713 17723
mp 17620 17708 17724
mp 17554 17614 17725
mp 17519 17548 17726
= 2895 137
imp 17728 89
all 17729
imp 17730 89
= 17524 2618
imp 17732 89
all 17733
imp 17734 89
imp 131 17735
imp 17731 17736
= 5484 353
imp 17738 89
all 17739
imp 17740 89
= 12010 5973
imp 17742 89
all 17743
imp 17744 89
imp 118 17745
imp 17741 17746
all 17747
= 12082 158
imp 17749 89
all 17750
imp 17751 89
imp 118 17752
imp 5532 17753
all 17754
all 17755
spec 167 469 2010
spec 17756 17 17757
spec 17748 5 17758
spec 17737 1 17759
mp 395 17760 2010
mp 118 17761 2010
mp 17515 17727 17762
intro 17763
intro 17764
intro 17765
gen 17766
gen 17767
gen 17768
gen 17769
mp 413 17510 17770
intro 17771
= 51 326
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
imp 324 17777
imp 17778 89
= 51 345
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
imp 343 17784
imp 17785 89
s 5945
+ 17787 1
= 17788 359
imp 17789 89
all 17790
imp 17791 89
+ 364 5945
= 51 17793
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
imp 17792 17798
imp 17799 89
imp 17786 17800
imp 337 17801
all 17802
all 17803
imp 17779 89
imp 17804 17805
imp 17806 89
imp 17807 89
imp 17779 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
spec 386 51 2010
s 14883
= 256 17815
imp 17816 89
all 17817
imp 17818 89
* 1 17815
+ 17820 51
= 51 17821
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
imp 17819 17826
imp 17827 89
* 178 51
s 17829
= 7 17830
imp 17831 89
all 17832
imp 17833 89
* 1 17830
+ 17835 5
= 51 17836
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
imp 17834 17841
imp 17842 89
+ 17588 1
* 357 51
s 17845
= 17844 17846
imp 17847 89
all 17848
imp 17849 89
* 1 17846
+ 17851 5950
= 51 17852
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
imp 17850 17857
imp 17858 89
imp 17843 17859
imp 337 17860
all 17861
all 17862
imp 17828 89
imp 17863 17864
imp 17865 89
imp 17866 89
imp 17828 17867
imp 17868 89
spec 17811 51 2010
+ 255 0
= 17871 17815
spec 17817 0 2010
= 17871 1
+ 51 51
= 1 17815
= 17815 1
= 1 17875
= 17875 1
+ 51 0
s 17880
= 17881 203
add0 51
law 17883
refl 17881
law 17885
subst 17882 17880 51 17884 17886
addS 51 0
law 17888
subst 17879 17881 255 17887 17889
refl 17875
law 17891
subst 17878 17875 255 17890 17892
= 17815 203
refl 17815
law 17895
subst 17894 14883 51 14898 17896
subst 17877 255 17875 17893 17897
subst 17876 17815 17875 17898 17896
+ 17875 0
add0 17875
law 17901
= 17871 8578
refl 17871
law 17904
subst 17903 255 17875 17893 17905
subst 17874 17900 17875 17902 17906
subst 17874 17875 17815 17899 17907
mp 17872 17873 17908
intro 17909
mp 17819 2010 17910
* 0 17815
+ 17912 51
= 51 17913
spec 17823 0 2010
= 1 17913
= 17913 1
+ 0 51
spec 3 51 2010
= 17913 8572
= 17912 1
* 0 17875
spec 49 17875 2010
= 17912 48
refl 17912
law 17925
subst 17924 17815 17875 17898 17926
subst 17921 17922 0 17923 17927
refl 17913
law 17929
subst 17920 17912 0 17928 17930
subst 17917 17918 51 17919 17931
subst 17916 17913 51 17932 17930
mp 17914 17915 17933
intro 17934
mp 17825 17911 17935
intro 17936
mp 17828 2010 17937
mp 17863 2010 10809
mp 17828 17939 17937
intro 17940
mp 17866 17938 17941
intro 17942
mp 17869 17870 17943
intro 17944
mp 17813 17814 17945
intro 17946
gen 17947
mp 389 17772 17948
intro 17949
spec 305 1 2010
spec 304 1 17951
mp 422 2492 2628
mp 2206 17953 2526
mp 260 17952 17954
spec 92 1 2010
mp 92 17955 17956
imp 1984 308
imp 1986 299
imp 17959 89
imp 17958 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
spec 17963 1 2010
mp 307 2010 2010
intro 17967
dne 17968
intro 17969
mp 309 2010 17970
mp 311 17971 8341
intro 17972
mp 314 17966 17973
intro 17974
mp 17965 2010 17975
intro 17976
gen 17977
mp 280 17957 17978
intro 17979
dne 17980
mp 317 2010 17981
intro 17982
* 255 1
= 17984 5
imp 17985 89
all 17986
imp 17987 89
= 256 255
imp 17989 89
all 17990
imp 17991 89
spec 304 255 17951
spec 102 255 2010
mp 17992 17993 17994
* 255 0
= 17996 0
= 17984 0
imp 17998 89
spec 17999 0 2010
= 17996 1
* 17875 0
mul0 17875
law 18003
* 1 0
= 17996 18005
refl 17996
law 18007
subst 18006 255 17875 17893 18008
subst 18001 18002 0 18004 18009
mp 17997 18000 18010
intro 18011
subst 17988 0 1 2260 18012
mp 17988 17995 18013
mp 280 18014 17978
intro 18015
dne 18016
mp 317 2010 18017
intro 18018
mp 202 17983 18019
intro 18020
dne 18021
mp 317 2010 18022
intro 18023
= 51 51
imp 308 18025
= 7 51
imp 18027 89
all 18028
imp 18029 89
imp 18030 1961
imp 260 18031
all 18032
imp 18033 89
imp 97 18034
imp 18035 89
imp 18036 89
imp 9079 18037
imp 18038 89
imp 1084 18039
imp 18040 89
imp 18026 18041
imp 18042 89
spec 315 51 2010
intro 2523
mp 18026 2010 18045
mp 308 2010 2010
intro 18047
dne 18048
intro 18049
mp 18040 18046 18050
intro 18051
mp 18043 18044 18052
intro 18053
mp 317 2010 18054
intro 18055
mp 1084 18024 18056
intro 18057
dne 18058
gen 18059
mp 318 17950 18060
intro 18061
imp 8410 269
imp 260 18063
imp 302 89
spec 284 5 2010
mp 18065 18066 2010
spec 293 203 18067
spec 18064 1 18068
mp 260 18069 2010
mp 8406 18070 8416
mp 264 18071 2010
intro 18072
dne 18073
intro 18074
intro 18075
gen 18076
gen 18077
mp 306 18062 18078
intro 18079
all 18064
imp 272 18081
all 18082
imp 8426 1961
imp 260 18084
all 18085
ind 272
intro 8446
intro 18088
gen 18089
mp 18086 18087 18090
imp 2197 89
all 18092
imp 18093 89
spec 18092 5 2010
spec 224 1 2010
spec 223 5 18096
spec 241 5 14597
mp 8410 18098 2010
mp 214 18097 18099
spec 253 1 2010
spec 252 5 18101
mp 1949 18102 2010
mp 118 18100 18103
subst 260 1 5 18104 2010
mp 1083 2010 18105
subst 289 1 5 18104 2010
mp 1990 2010 18107
mp 1993 18108 2010
intro 18109
mp 1996 18106 18110
intro 18111
mp 1999 18095 18112
intro 18113
mp 18094 2010 18114
mp 89 2010 18115
intro 18116
spec 1992 1 2010
mp 260 18118 2010
mp 247 18119 2010
mp 268 18120 2010
mp 89 2010 18121
intro 18122
mp 1949 18117 18123
intro 18124
dne 18125
intro 18126
intro 18127
intro 18128
gen 18129
intro 18130
gen 18131
mp 18083 18091 18132
intro 18133
gen 18134
mp 285 18080 18135
intro 18136
mp 196 2010 12136
intro 18138
dne 18139
intro 18140
gen 18141
gen 18142
mp 254 18137 18143
intro 18144
imp 458 454
spec 216 5 2010
spec 18146 1 18147
mp 210 18148 2010
mp 214 2530 18149
spec 17379 1 17380
subst 1896 1 5 2010 2259
mp 114 18151 18152
mp 118 2010 18153
intro 18154
mp 1922 18150 18155
intro 18156
gen 18157
gen 18158
mp 250 18145 18159
intro 18160
+ 6904 1
= 18162 8575
imp 18163 89
all 18164
imp 18165 89
= 6959 18
imp 18167 89
all 18168
imp 18169 89
imp 18170 1493
all 18171
spec 176 5 2010
spec 18172 1 18173
spec 174 51 18174
= 179 8575
imp 18176 89
all 18177
imp 18178 89
= 18162 178
imp 18180 89
all 18181
imp 18182 89
+ 6909 1
= 18184 469
imp 18185 89
all 18186
imp 18187 89
= 18184 5
imp 18189 89
all 18190
imp 18191 89
imp 2743 18192
imp 18188 18193
+ 6946 1
= 18195 17
imp 18196 89
all 18197
imp 18198 89
= 18195 5
imp 18200 89
all 18201
imp 18202 89
imp 118 18203
imp 18199 18204
all 18205
spec 135 8575 2010
spec 18206 6 18207
spec 18194 8572 18208
= 8575 6
imp 15323 18192
spec 120 8575 2010
spec 18211 6 18212
subst 17083 6 12978 15336 17085
subst 15323 12978 6 18214 15321
mp 18210 18213 18215
mp 18183 18209 18216
= 7 8575
imp 18218 89
all 18219
imp 18220 89
= 818 178
imp 18222 89
all 18223
imp 18224 89
imp 196 2743
imp 18225 18226
spec 7759 203 7760
spec 18227 8572 18228
mp 183 18229 2010
= 203 8572
spec 8567 8572 8568
subst 8576 8572 396 8574 8592
subst 8566 396 8572 18233 8601
mp 18231 18232 18234
mp 18221 18230 18235
mp 18179 18217 18236
mp 18166 18175 18237
intro 18238
gen 18239
gen 18240
mp 243 18161 18241
intro 18242
imp 127 89
= 231 230
= 230 5913
= 17 122
imp 18246 18247
imp 15292 18248
= 5913 231
imp 18250 1762
imp 1493 18251
all 18252
spec 236 5 2010
spec 18253 17 18254
spec 18249 1 18255
imp 17211 534
spec 216 17 2010
spec 18257 5 18258
mp 18244 18259 2010
mp 545 18256 18260
* 122 6
= 1 18262
refl 230
law 18264
subst 18263 230 231 2010 18265
mp 18245 18261 18266
subst 1085 5 17 18267 2510
mp 37 2010 18268
intro 18269
= 5913 230
imp 18271 3604
imp 142 18272
* 137 203
= 18274 231
= 137 5
imp 18275 18276
imp 2607 18277
all 18278
spec 236 17 2010
spec 18279 5 18280
spec 18273 1 18281
mp 127 18282 2010
mp 232 18283 2010
mp 37 2010 18284
intro 18285
mp 18244 18270 18286
intro 18287
dne 18288
intro 18289
gen 18290
gen 18291
gen 18292
mp 240 18243 18293
intro 18294
= 16509 0
= 137 138
= 1 12992
refl 6632
law 18299
subst 18298 6632 122 13785 18300
subst 18297 0 1 2260 18301
subst 4149 123 17 2010 18302
intro 18303
= 17079 0
= 13458 0
imp 18306 201
spec 228 64 2010
spec 18307 1 18308
+ 5110 5
= 18310 1
= 1 17220
mulS 1 5
law 18313
refl 16509
law 18315
subst 18312 16509 17079 18314 18316
subst 18311 16509 0 2010 18317
mp 18305 18309 18318
mp 201 18304 18319
intro 18320
+ 18262 16509
+ 18262 0
= 18322 18323
+ 1 17220
= 18325 8578
= 17220 0
imp 18326 18327
+ 1 17225
= 18329 13
= 17225 5
imp 18330 18331
all 18332
spec 46 16509 2010
spec 18333 0 18334
spec 18328 18262 18335
* 137 178
+ 18337 17220
= 18338 1
* 123 6
* 6958 178
= 18341 1
* 17 6
* 122 178
= 18344 1
+ 18337 0
= 1 18346
add0 18262
law 18348
refl 18323
law 18350
subst 18347 18323 18262 18349 18351
= 1 18337
refl 18262
law 18354
subst 18353 18262 18343 2010 18355
subst 18345 18262 18323 18352 18356
* 1 178
= 18341 18358
refl 18340
law 18360
subst 18359 123 17 2010 18361
subst 18342 18343 18323 18357 18362
+ 5950 122
+ 64 18364
+ 1 18365
= 1 18341
* 6905 12978
+ 5 137
* 18369 6876
= 18370 1
+ 1 64
+ 18372 18364
+ 15567 1
+ 5 13458
= 18374 18375
spec 22 64 12763
spec 18376 18364 18377
* 1 12978
* 122 12978
+ 18379 18380
* 5 6876
* 137 6876
+ 18382 18383
= 18384 1
+ 18372 18380
+ 15567 18383
= 18387 18374
= 18383 1
+ 122 5950
spec 13208 5950 13209
+ 13621 158
* 137 51
+ 18393 156
= 18394 1
+ 122 158
+ 137 156
= 18397 138
refl 18396
law 18399
subst 18398 158 5950 5966 18400
= 18394 15852
spec 53 122 2010
refl 18392
law 18404
subst 18402 13621 122 18403 18405
subst 18395 18396 18390 18401 18406
* 137 396
+ 18393 1055
= 18408 18409
spec 15637 51 15638
spec 18410 5 18411
subst 18389 18392 18390 18407 18412
subst 18389 18390 18364 18391 18413
refl 18386
law 18415
subst 18388 18380 18364 18414 18416
+ 1 18383
= 18384 18418
= 18382 1
+ 52 64
+ 12814 5110
+ 1 5110
= 18422 18423
refl 18421
law 18425
subst 18424 52 1 12875 18426
spec 12882 5 12883
subst 18420 18421 18372 18427 18428
refl 18381
law 18430
subst 18419 18379 18372 18429 18431
subst 18385 18386 18373 18417 18432
* 18369 1
+ 59 1055
= 18434 18435
spec 79 122 12893
spec 18436 12978 18437
subst 18371 18381 18373 18433 18438
subst 18371 18373 18366 18378 18439
* 6905 6
* 18369 178
= 18442 18434
refl 18441
law 18444
subst 18443 6 12978 15336 18445
spec 13208 1 13209
subst 18359 123 6905 18447 18361
subst 18342 18441 18368 18446 18448
subst 18342 18368 18366 18440 18449
subst 18367 18340 18366 18450 18361
+ 18364 18372
+ 5930 137
+ 18453 15567
= 18454 1
+ 64 122
+ 1 18456
+ 5950 18457
+ 5110 137
+ 5 18459
+ 5930 18460
= 18461 1
+ 5950 18456
+ 1 18463
+ 5930 18459
+ 5 18465
= 18466 8
+ 5930 13458
+ 5110 14749
= 18468 18469
spec 15744 64 15745
spec 18470 122 18471
refl 18464
law 18473
subst 18467 18463 18365 18472 18474
spec 15744 1 15745
spec 14751 18456 18476
subst 18462 18464 18366 18475 18477
+ 122 18372
+ 5950 18479
+ 137 15567
+ 5930 18481
= 18482 14749
= 18481 1
+ 122 64
+ 1 18485
+ 137 5110
+ 5 18487
= 18488 8
spec 13208 64 13209
refl 18486
law 18491
subst 18489 18485 18456 18490 18492
spec 6941 64 13228
subst 18484 18486 18457 18493 18494
refl 18480
law 18496
subst 18483 18479 18457 18495 18497
+ 18453 1
+ 5930 138
= 18499 18500
+ 950 5
+ 18502 1
= 18503 15740
all 18504
spec 23 5950 2010
spec 18505 122 18506
spec 18501 18372 18507
subst 18455 18480 18458 18498 18508
subst 18455 18458 18366 18478 18509
+ 18364 16509
+ 18453 17220
= 18512 18499
= 17220 1
= 17220 59
subst 18515 6 12978 15336 18316
subst 18514 18379 18372 18429 18516
refl 18511
law 18518
subst 18513 16509 18372 18517 18519
= 18338 18325
= 18337 1
= 18337 1055
subst 18523 6 12978 15336 18355
subst 18522 18380 18364 18414 18524
refl 18322
law 18526
subst 18521 18262 18364 18525 18527
subst 18339 18511 18452 18520 18528
subst 18339 18452 18366 18510 18529
subst 18339 18366 18340 18451 18530
subst 18339 18340 18323 18363 18531
mp 18324 18336 18532
mp 18296 18321 18533
mp 3604 2010 18534
intro 18535
gen 18536
mp 126 2010 18537
intro 18538
dne 18539
intro 18540
intro 18541
gen 18542
gen 18543
gen 18544
mp 237 18295 18545
intro 18546
+ 5 203
= 18548 0
= 203 0
imp 18549 18550
imp 227 18551
all 18552
= 8578 0
imp 18554 1625
ind 227
mp 18555 18556 8326
= 9 0
nz 8
law 18559
s 18
= 18561 1
+ 17 6
= 1 18563
addS 5 1
law 18565
refl 18548
law 18567
subst 18564 18548 9 18566 18568
subst 18562 18548 0 2010 18569
mp 18558 18560 18570
intro 18571
dne 18572
intro 18573
intro 18574
gen 18575
mp 18553 18557 18576
gen 18577
mp 229 18547 18578
intro 18579
spec 7759 1 7760
spec 8438 5 18581
spec 9695 1 9696
mp 118 18583 2010
mp 197 18584 2010
mp 196 18582 18585
mp 214 18586 2010
mp 10790 10791 18587
intro 18588
dne 18589
intro 18590
intro 18591
gen 18592
gen 18593
mp 225 18580 18594
intro 18595
mp 202 16824 2010
spec 393 1 2010
+ 390 5
= 18599 1
= 1 143
refl 145
law 18602
subst 18601 145 17 2010 18603
subst 1812 17 145 18604 2212
= 18599 138
+ 51 6905
+ 122 203
+ 137 6
= 1 18609
= 18609 1
+ 137 12978
= 18612 1
+ 51 6958
= 18614 396
refl 6937
law 18616
subst 18615 123 6905 18447 18617
+ 137 396
+ 51 138
= 18619 18620
spec 13220 51 13221
spec 18621 1 18622
subst 18613 6937 18607 18618 18623
= 18609 138
refl 18608
law 18626
subst 18625 203 396 8601 18627
subst 18611 6936 18607 18624 18628
subst 18610 18608 18607 18629 18627
+ 6878 1
+ 6934 5
= 18632 1
+ 6934 1
= 18634 18620
spec 14764 122 14765
spec 18635 1 18636
subst 18633 6937 18607 18618 18637
= 18599 13
refl 818
law 18640
subst 18639 469 6878 13795 18641
subst 18600 18631 18607 18638 18642
subst 18600 18607 18608 18630 18643
subst 18606 203 5 16063 18644
subst 18600 145 17 18605 18645
mp 8433 18598 18646
intro 18647
mp 395 2010 18648
intro 18649
gen 18650
mp 206 18597 18651
intro 18652
dne 18653
mp 8436 2010 18654
intro 18655
= 122 123
subst 18657 0 1 2260 6638
subst 8040 25 5 2010 18658
mp 37 2010 18659
intro 18660
dne 18661
mp 8436 2010 18662
intro 18663
mp 202 18656 18664
intro 18665
dne 18666
mp 8436 2010 18667
intro 18668
gen 18669
mp 117 2010 18670
intro 18671
dne 18672
intro 18673
intro 18674
gen 18675
gen 18676
mp 221 18596 18677
intro 18678
= 8 178
imp 18680 89
all 18681
imp 18682 89
imp 251 18683
all 18684
imp 216 18685
all 18686
imp 107 89
imp 18688 17154
all 18689
ind 216
mp 107 2010 2497
intro 18692
dne 18693
intro 18694
gen 18695
mp 18690 18691 18696
= 25 469
imp 18698 89
all 18699
imp 18700 89
spec 185 1 2010
spec 184 17 18702
spec 18257 1 2010
= 391 6
imp 18705 89
all 18706
imp 18707 89
imp 788 18708
spec 185 17 2010
spec 18709 1 18710
mp 131 18711 2010
subst 7756 203 5 16063 18712
mp 8436 2010 18713
intro 18714
mp 458 18704 18715
mp 454 18703 18716
subst 17207 203 5 16063 18717
mp 18701 2010 18718
intro 18719
gen 18720
mp 206 18597 18721
intro 18722
dne 18723
mp 18683 2010 18724
intro 18725
spec 107 6 2010
subst 17138 0 1 2260 18727
mp 18683 2010 18728
intro 18729
mp 202 18726 18730
intro 18731
dne 18732
intro 18733
gen 18734
intro 18735
gen 18736
mp 18687 18697 18737
mp 217 18679 18738
intro 18739
imp 18550 89
= 6 203
imp 18742 89
all 18743
imp 18744 89
imp 18741 18745
imp 208 18746
all 18747
= 0 203
imp 18749 89
all 18750
imp 18751 89
imp 1634 18752
ind 208
dne 4703
intro 18755
mp 18753 18754 18756
= 203 203
spec 18743 1 2010
refl 203
law 18760
mp 18758 18759 18761
intro 18762
intro 18763
intro 18764
gen 18765
mp 18748 18757 18766
mp 209 18740 18767
intro 18768
mp 196 18582 2010
spec 120 1 2010
spec 119 5 18771
subst 1085 5 1 2010 2510
mp 1896 18772 18773
mp 214 18770 18774
mp 10790 10791 18775
intro 18776
intro 18777
gen 18778
gen 18779
mp 200 18769 18780
intro 18781
nz 1
law 18783
= 18548 8580
+ 1 6
= 18786 8578
= 6 0
imp 18787 18788
+ 1 178
= 18790 13
= 178 5
imp 18791 18792
all 18793
spec 46 203 2010
spec 18794 0 18795
spec 18789 5 18796
= 18563 1
= 1 6631
refl 8580
law 18800
subst 18799 8580 5 15326 18801
subst 15305 5 8580 18802 2010
+ 17 12978
= 18804 1
+ 17 396
= 18806 15314
spec 13062 51 13063
spec 18807 1 18808
subst 18805 14249 15302 15312 18809
= 18563 25
subst 18811 203 396 8601 18568
subst 18798 14248 15302 18810 18812
subst 18798 15302 7 15341 18813
subst 18798 7 8580 18803 18814
mp 18785 18797 18815
mp 18550 18784 18816
mp 89 2010 18817
intro 18818
gen 18819
mp 189 2010 18820
intro 18821
dne 18822
intro 18823
gen 18824
mp 192 18782 18825
intro 18826
spec 18223 1 2010
+ 469 5
= 18829 203
= 1 145
refl 25
law 18832
subst 18831 25 5 2010 18833
subst 1085 5 25 18834 2510
= 18829 1
+ 51 42
s 25
s 145
= 1 18839
= 18839 1
+ 42 51
+ 5 122
+ 18843 51
= 18844 1
+ 1 6876
spec 14250 17 14252
+ 1 6904
+ 5 6909
= 18849 8
refl 18848
law 18851
subst 18850 6904 6876 6908 18852
+ 18843 1
= 18854 13060
spec 22 17 12763
spec 18855 51 18856
subst 18845 18848 18846 18853 18857
subst 18845 18846 18837 18847 18858
s 42
= 1 18844
+ 42 0
s 18862
+ 18843 0
s 18864
= 18865 203
add0 42
law 18867
refl 18863
law 18869
subst 18866 18862 42 18868 18870
addS 42 0
law 18872
subst 18845 18863 18860 18871 18873
refl 18842
law 18875
subst 18861 18842 18860 18874 18876
= 18839 203
spec 6906 1 6907
refl 18838
law 18880
subst 18878 25 42 18879 18881
subst 18841 18860 18842 18877 18882
subst 18841 18842 18837 18859 18883
subst 18840 18838 18837 18884 18881
+ 6878 5
= 18886 1
+ 51 145
= 18888 396
refl 15314
law 18890
subst 18889 25 42 18879 18891
= 18631 6937
spec 14764 17 14765
spec 18893 1 18894
subst 18887 15314 18837 18892 18895
= 18829 13
refl 179
law 18898
subst 18897 178 6876 6924 18899
subst 18836 15313 18837 18896 18900
subst 18836 18837 18838 18885 18901
subst 18830 25 5 18835 18902
mp 180 18828 18903
intro 18904
mp 18225 2010 18905
intro 18906
gen 18907
mp 117 2010 18908
intro 18909
dne 18910
intro 18911
gen 18912
gen 18913
mp 186 18827 18914
intro 18915
spec 140 1 2010
+ 123 5
= 18918 18
= 6959 123
= 6958 122
imp 18920 18921
= 10245 8
= 10244 5
imp 18923 18924
all 18925
spec 40 123 2010
spec 18926 17 18927
spec 18922 5 18928
+ 6958 17
= 18930 1
+ 1 18843
+ 143 5
= 1 18933
= 18933 1
+ 6871 5
= 18936 1
+ 5 6905
spec 32 122 13078
+ 17 6958
= 18940 25
refl 13060
law 18942
subst 18941 123 6905 18447 18943
+ 6871 1
+ 17 138
= 18945 18946
spec 12721 122 12722
spec 18947 1 18948
subst 18937 13060 18938 18944 18949
subst 18937 18938 18932 18939 18950
= 18933 13
spec 13208 5 13209
refl 169
law 18954
subst 18952 145 18843 18953 18955
subst 18935 18854 18932 18951 18956
subst 18934 169 18932 18957 18955
+ 6905 5
+ 18369 17
= 18960 1
+ 1 145
+ 5 143
= 18963 8
refl 18962
law 18965
subst 18964 145 18843 18953 18966
+ 18369 1
= 18968 6940
spec 22 122 12763
spec 18969 5 18970
subst 18961 18962 18932 18967 18971
= 18930 42
refl 18918
law 18974
subst 18973 123 6905 18447 18975
subst 18931 18959 18932 18972 18976
subst 18931 18932 169 18958 18977
subst 18931 169 18 2010 18978
mp 18919 18929 18979
mp 124 18917 18980
intro 18981
mp 142 2010 18982
intro 18983
gen 18984
mp 172 2010 18985
intro 18986
dne 18987
intro 18988
gen 18989
gen 18990
gen 18991
mp 177 18916 18992
intro 18993
= 17658 156
imp 18995 89
all 18996
imp 18997 89
= 17670 1319
imp 18999 89
all 19000
imp 19001 89
+ 5950 1055
+ 1319 19003
= 19004 156
spec 19000 19003 2010
+ 5930 64
+ 6730 19007
= 19008 1255
= 1 12609
refl 637
law 19011
subst 19010 637 137 2010 19012
subst 2842 137 637 19013 11585
* 12609 5
+ 5930 19015
+ 6730 19016
* 12609 1
= 19017 19018
= 1 6958
refl 123
law 19021
subst 19020 123 17 2010 19022
subst 1812 17 123 19023 2212
= 19017 1
+ 5950 950
+ 5934 19026
+ 64 19027
* 637 123
* 12609 6958
= 1 19030
= 19030 1
+ 5 353
* 19033 6905
+ 17 670
* 19035 18369
= 19036 1
+ 64 5950
+ 5934 950
+ 19038 19039
+ 5110 5930
+ 1185 9141
+ 19041 19042
= 19043 1
+ 5950 19039
+ 64 19045
+ 5930 19042
+ 5110 19047
= 19048 13458
+ 5930 12691
+ 1185 14749
= 19050 19051
spec 15744 5934 15745
spec 19052 950 19053
refl 19046
law 19055
subst 19049 19045 19027 19054 19056
+ 19041 1
= 19058 18469
spec 13568 5950 13569
spec 19059 19039 19060
subst 19044 19046 19028 19057 19061
* 5 6905
* 353 6905
+ 19063 19064
* 17 18369
* 670 18369
+ 19066 19067
= 19068 1
+ 19038 19064
+ 19041 19067
= 19071 19058
= 19067 1
+ 1447 1319
+ 8166 6730
= 19075 1
+ 5934 1319
+ 1185 6730
= 19078 12691
spec 13289 122 13290
refl 19077
law 19081
subst 19079 1319 950 19080 19082
+ 1 6730
= 19075 19084
refl 19074
law 19086
subst 19085 1447 5934 13291 19087
subst 19076 19077 19039 19083 19088
* 670 8
+ 8166 1706
= 19090 19091
* 677 8
+ 8898 3187
= 19093 19094
all 19095
spec 74 353 2010
spec 19096 1 19097
spec 19092 122 19098
subst 19073 19074 19039 19089 19099
refl 19070
law 19101
subst 19072 19064 19039 19100 19102
+ 1 19067
= 19068 19104
= 19066 1
+ 59 5950
+ 69 5930
= 19108 15589
refl 19107
law 19110
subst 19109 59 64 14809 19111
spec 12831 1 12832
spec 72 122 19113
subst 19106 19107 19038 19112 19114
refl 19065
law 19116
subst 19105 19063 19038 19115 19117
subst 19069 19070 19040 19103 19118
* 19035 1
+ 70 1706
= 19120 19121
* 145 1
+ 431 59
= 19123 19124
all 19125
spec 80 5 2010
spec 19126 353 19127
spec 19122 6905 19128
subst 19037 19065 19040 19119 19129
subst 19037 19040 19028 19062 19130
* 19033 123
* 19035 6958
= 19133 19120
refl 19132
law 19135
subst 19134 123 6905 18447 19136
* 1 6958
= 19030 19138
spec 12923 5 12924
refl 19029
law 19141
subst 19139 637 19033 19140 19142
subst 19032 19132 19034 19137 19143
subst 19032 19034 19028 19131 19144
subst 19031 19029 19028 19145 19142
+ 5934 5950
+ 64 19147
+ 950 19148
+ 1185 5930
+ 5110 19150
+ 9141 19151
= 19152 1
+ 950 19147
+ 64 19154
+ 9141 19150
+ 5110 19156
= 19157 13458
= 19156 1
+ 950 5950
+ 5934 19160
+ 9141 5930
+ 1185 19162
= 19163 12691
+ 9141 1
+ 1 9141
= 19165 19166
spec 15 950 2010
spec 19167 5950 19168
refl 19161
law 19170
subst 19164 19160 19026 19169 19171
+ 9141 12691
+ 1185 19165
= 19173 19174
+ 9168 8
+ 9168 1
+ 5 19177
= 19176 19178
all 19179
spec 34 950 2010
spec 19180 5934 19181
spec 19175 5950 19182
subst 19159 19161 19027 19172 19183
refl 19155
law 19185
subst 19158 19154 19027 19184 19186
+ 9141 13458
+ 5110 19165
= 19188 19189
spec 19180 64 19181
spec 19190 19147 19191
subst 19153 19155 19028 19187 19192
* 637 1
+ 5950 19194
+ 950 19195
+ 9141 19016
= 19197 19165
= 19016 1
+ 64 5934
+ 5950 19200
+ 5110 1185
+ 5930 19202
= 19203 1
+ 5950 5934
+ 64 19205
+ 5930 1185
+ 5110 19207
= 19208 13458
spec 15590 5934 15591
refl 19206
law 19211
subst 19209 19205 19147 19210 19212
spec 18470 5934 18471
subst 19204 19206 19148 19213 19214
= 19016 14749
= 19015 1
* 19033 1
* 19035 5
= 19219 1
+ 59 1447
+ 69 8166
= 19222 1
+ 64 1447
+ 5110 8166
= 19225 13458
refl 19224
law 19227
subst 19226 1447 5934 13291 19228
= 19222 13295
refl 19221
law 19231
subst 19230 59 64 14809 19232
subst 19223 19224 19200 19229 19233
spec 19122 1 19128
subst 19220 19221 19200 19234 19235
= 19015 64
refl 19194
law 19238
subst 19237 637 19033 19140 19239
subst 19217 19218 19200 19236 19240
refl 19195
law 19242
subst 19216 19194 19200 19241 19243
subst 19199 19201 19148 19215 19244
refl 19196
law 19246
subst 19198 19195 19148 19245 19247
+ 1 19016
= 19017 19249
+ 1319 19195
refl 19251
law 19252
subst 19250 1319 950 19080 19253
subst 19025 19196 19149 19248 19254
subst 19025 19149 19028 19193 19255
subst 19025 19028 19029 19146 19256
subst 19019 123 17 19024 19257
subst 19009 637 137 19014 19258
mp 19005 19006 19259
intro 19260
mp 19002 2010 19261
intro 19262
gen 19263
mp 126 2010 19264
intro 19265
dne 19266
mp 18998 2010 19267
intro 19268
gen 19269
mp 141 2010 19270
intro 19271
dne 19272
intro 19273
intro 19274
gen 19275
gen 19276
gen 19277
gen 19278
mp 168 18994 19279
intro 19280
+ 6868 1
= 19282 143
imp 19283 89
all 19284
imp 19285 89
+ 1322 1
= 19287 6868
imp 19288 89
all 19289
imp 19290 89
+ 6868 8
= 19292 143
spec 19289 8 2010
+ 1322 18
= 19295 6905
+ 12609 1
= 19295 19297
= 19295 1
+ 5 6931
+ 1 19300
+ 637 123
+ 12609 6958
= 1 19303
= 19303 1
+ 19033 6905
+ 19035 18369
= 19307 1
+ 1 6931
+ 5 19309
spec 32 6931 13078
+ 353 6905
+ 5 19312
+ 670 18369
+ 17 19314
= 19315 25
= 19314 1
+ 1 6868
+ 5 1322
= 19319 8
spec 12923 122 12924
refl 19318
law 19322
subst 19320 6868 6931 19321 19323
+ 677 8
+ 5 3141
= 19325 19326
all 19327
spec 34 353 2010
spec 19328 1 19329
spec 6896 122 19330
subst 19317 19318 19309 19324 19331
refl 19313
law 19333
subst 19316 19312 19309 19332 19334
+ 19035 1
+ 17 1655
= 19336 19337
spec 12721 353 12722
spec 19338 6905 19339
subst 19308 19313 19310 19335 19340
subst 19308 19310 19301 19311 19341
+ 19033 123
+ 19035 6958
= 19344 19336
refl 19343
law 19346
subst 19345 123 6905 18447 19347
+ 1 6958
= 19303 19349
refl 19302
law 19351
subst 19350 637 19033 19140 19352
subst 19305 19343 19306 19348 19353
subst 19305 19306 19301 19342 19354
subst 19304 19302 19301 19355 19352
+ 6931 13
+ 137 670
+ 19358 12772
= 19359 1
+ 1 19033
+ 122 19361
+ 5 19035
+ 137 19363
= 19364 1
+ 122 19033
+ 1 19366
+ 137 19035
+ 5 19368
= 19369 8
+ 137 25
= 19371 18946
spec 13220 5 13221
spec 19372 353 19373
refl 19367
law 19375
subst 19370 19366 19300 19374 19376
spec 6941 19033 13228
subst 19365 19367 19301 19377 19378
+ 353 13
+ 122 19380
+ 670 12772
+ 137 19382
= 19383 138
= 19382 1
+ 1 637
+ 5 12609
= 19387 8
refl 19386
law 19389
subst 19388 637 19033 19140 19390
spec 6896 5 19330
subst 19385 19386 19361 19391 19392
refl 19381
law 19394
subst 19384 19380 19361 19393 19395
+ 19358 1
+ 137 1655
= 19397 19398
+ 637 1
= 19400 13217
all 19401
spec 23 122 2010
spec 19402 353 19403
spec 19399 13 19404
subst 19360 19381 19362 19396 19405
subst 19360 19362 19301 19379 19406
+ 6931 8
+ 19358 18
= 19409 19397
refl 19408
law 19411
subst 19410 8 13 13020 19412
+ 1 18
= 19295 19414
refl 19292
law 19416
subst 19415 6868 6931 19321 19417
subst 19299 19408 19357 19413 19418
subst 19299 19357 19301 19407 19419
subst 19299 19301 19302 19356 19420
subst 19298 123 17 19024 19421
subst 19296 637 137 19014 19422
mp 19293 19294 19423
intro 19424
mp 19291 2010 19425
intro 19426
gen 19427
mp 126 2010 19428
intro 19429
dne 19430
mp 19286 2010 19431
intro 19432
gen 19433
mp 141 2010 19434
intro 19435
dne 19436
intro 19437
intro 19438
gen 19439
gen 19440
gen 19441
gen 19442
mp 155 19281 19443
intro 19444
= 6939 17
spec 4167 8 2010
+ 353 18
= 19448 1
= 19448 13
= 1 10244
subst 19451 6958 122 2010 10366
subst 1819 122 6958 19452 8933
+ 1 18369
+ 10244 5
= 1 19455
= 19455 1
+ 10546 5
= 19458 1
+ 5 11616
spec 32 137 13078
+ 17 637
= 19462 25
spec 6885 1 6886
refl 6940
law 19465
subst 19463 138 11616 19464 19466
+ 10546 1
+ 17 1508
= 19468 19469
spec 12721 137 12722
spec 19470 1 19471
subst 19459 6940 19460 19467 19472
subst 19459 19460 19454 19461 19473
= 19455 13
spec 6885 5 6886
refl 6959
law 19477
subst 19475 6958 18369 19476 19478
subst 19457 18968 19454 19474 19479
subst 19456 6959 19454 19480 19478
+ 137 13
+ 353 12772
= 19483 1
+ 5 10244
= 19485 8
refl 19349
law 19487
subst 19486 6958 18369 19476 19488
spec 6897 1 6898
spec 13219 5 19490
subst 19484 19349 19454 19489 19491
= 19448 1508
refl 6939
law 19494
subst 19493 8 13 13020 19495
subst 19449 19482 19454 19492 19496
subst 19449 19454 6959 19481 19497
subst 19450 6958 122 19453 19498
subst 19449 123 17 19024 19499
mp 19446 19447 19500
intro 19501
mp 4169 2010 19502
intro 19503
gen 19504
mp 126 2010 19505
intro 19506
dne 19507
mp 1493 2010 19508
intro 19509
gen 19510
mp 126 2010 19511
intro 19512
dne 19513
intro 19514
intro 19515
gen 19516
gen 19517
gen 19518
mp 136 19445 19519
intro 19520
= 8580 1
spec 116 0 2010
= 6631 1
subst 19524 5 1 2010 15326
mp 19522 19523 19525
intro 19526
intro 19527
gen 19528
gen 19529
mp 121 19521 19530
intro 19531
= 8572 203
spec 110 51 2010
= 1 6
subst 19535 203 396 8601 18761
subst 8577 396 203 19536 8574
mp 19533 19534 19537
intro 19538
gen 19539
mp 113 19532 19540
intro 19541
spec 105 1 2010
spec 3 1 2010
mp 3 19543 19544
intro 19545
gen 19546
mp 108 19542 19547
intro 19548
= 8578 1
spec 100 0 2010
mp 19550 19551 8584
intro 19552
gen 19553
mp 103 19549 19554
intro 19555
spec 95 1 2010
mp 56 19557 3047
intro 19558
gen 19559
mp 98 19556 19560
intro 19561
spec 90 51 2010
mp 53 19563 12875
intro 19564
gen 19565
mp 93 19562 19566
intro 19567
* 69 203
* 17 231
= 19569 19570
imp 84 19571
all 19572
* 59 0
* 5 18005
= 19574 19575
ind 84
* 69 0
= 19578 1
* 5 0
= 2639 70
= 1 19580
mul0 1
law 19583
refl 18005
law 19585
subst 19582 18005 0 19584 19586
refl 19580
law 19588
subst 19581 0 18005 19587 19589
= 1 2639
mul0 5
law 19592
subst 19591 19580 0 19593 19589
subst 2175 19580 19575 19590 19594
mul0 59
law 19596
subst 19579 0 19575 19595 19597
mp 19576 19577 19598
* 519 6
= 19600 1
+ 82 69
* 519 5
+ 19603 519
= 19604 1
+ 83 69
+ 15985 519
= 19607 1
+ 59 5
* 17 19609
+ 69 17
* 122 19611
= 19612 431
= 1 18343
mulS 5 1
law 19615
refl 231
law 19617
subst 19614 231 19609 19616 19618
refl 19610
law 19620
subst 19613 19609 231 19619 19621
= 1 19612
+ 69 1
* 122 19624
+ 15985 431
= 19625 19626
spec 13634 59 13635
spec 19627 5 19628
subst 19623 19610 19606 19629 19621
subst 19608 19610 19570 19622 19630
= 19604 15108
refl 19602
law 19633
subst 19632 82 83 2010 19634
subst 19605 19606 19570 19631 19635
mulS 69 1
law 19637
subst 19601 19602 19570 19636 19638
intro 19639
gen 19640
mp 19573 19599 19641
gen 19642
gen 19643
mp 87 19568 19644
intro 19645
+ 122 17
* 19647 5
= 19648 1
* 1 18
* 5 19647
= 19651 1
+ 1542 64
+ 5950 5110
= 19654 1
+ 70 64
+ 158 5110
= 19657 2585
spec 66 1 2010
spec 65 5 19659
refl 19656
law 19661
subst 19658 64 59 19660 19662
= 19654 18423
spec 65 17 19659
refl 19653
law 19666
subst 19664 1542 70 19665 19667
subst 19655 19656 77 19663 19668
* 5 123
+ 5950 59
= 19670 19671
spec 73 17 12867
spec 19672 5 19673
subst 19652 19653 77 19669 19674
* 19647 1
* 1 19647
= 19676 19677
spec 66 18 2010
spec 19678 1 19679
subst 19649 19650 77 19675 19680
gen 19681
gen 19682
gen 19683
mp 81 19646 19684
intro 19685
* 17 18548
+ 69 230
= 19687 19688
imp 72 19689
all 19690
* 5 8578
+ 59 19580
= 19692 19693
ind 72
* 17 8580
= 19696 1
= 69 1
+ 59 0
+ 69 0
= 19700 19624
refl 19699
law 19702
subst 19701 0 19580 19594 19703
= 1 19700
add0 59
law 19706
subst 19705 19699 59 19707 19703
subst 19698 19699 19693 19704 19708
= 19696 70
refl 19692
law 19711
subst 19710 8578 1 8584 19712
subst 19697 59 19693 19709 19713
mp 19694 19695 19714
* 122 18563
= 19716 1
* 17 9
* 122 18561
= 19719 1
+ 68 17
* 122 18
+ 19722 122
= 19723 1
+ 71 17
+ 519 158
+ 19726 122
= 19727 1
+ 70 17
+ 69 19729
+ 158 122
+ 519 19731
+ 519 1
= 19732 19733
mulS 17 1
law 19735
subst 18263 230 19729 19736 18265
refl 19730
law 19738
subst 19734 19729 230 19737 19739
+ 19726 1
+ 519 2585
= 19741 19742
+ 5928 5
+ 19744 1
+ 5928 8
= 19745 19746
all 19747
spec 23 69 2010
spec 19748 70 19749
spec 19743 17 19750
subst 19728 19730 19688 19740 19751
= 19723 6905
refl 19721
law 19754
subst 19753 68 71 2010 19755
subst 19724 19725 19688 19752 19756
mulS 17 8
law 19758
subst 19720 19721 19688 19757 19759
= 19716 431
refl 19687
law 19762
subst 19761 18548 9 18566 19763
subst 19717 19718 19688 19760 19764
intro 19765
gen 19766
mp 19691 19715 19767
gen 19768
gen 19769
mp 75 19686 19770
intro 19771
= 231 16845
imp 65 19773
all 19774
= 18005 48
ind 65
= 19580 1
subst 2678 48 0 2676 2680
subst 19778 0 48 19779 19584
mp 19776 19777 19780
= 18343 1
= 19611 1
+ 64 5
* 6 17
= 1 19785
spec 62 1 2010
spec 61 5 19787
refl 16845
law 19789
subst 19786 16845 19784 19788 19790
= 19611 42
refl 19609
law 19793
subst 19792 59 64 2010 19794
subst 19783 19784 16845 19791 19795
subst 19782 19609 16845 19796 19616
intro 19797
gen 19798
mp 19775 19781 19799
gen 19800
mp 67 19772 19801
intro 19802
* 6 203
+ 231 203
= 19804 19805
imp 61 19806
all 19807
+ 18005 0
= 16964 19809
ind 61
= 16968 1
+ 19580 0
= 1 19813
add0 18005
law 19815
refl 19809
law 19817
subst 19814 19809 18005 19816 19818
subst 2175 18005 19809 19819 19587
subst 19812 0 19809 19820 16972
mp 19810 19811 19821
* 178 6
= 19823 1
+ 15554 178
= 19825 1
+ 60 6
+ 69 5
+ 19828 178
= 19829 1
+ 60 5
s 19831
+ 19828 17
s 19833
= 19834 1
+ 19609 1
s 19836
+ 19611 5
s 19838
= 19839 1
+ 19609 203
+ 19611 6
= 19842 18786
refl 19841
law 19844
subst 19843 19609 231 19619 19845
= 1 19842
addS 19609 1
law 19848
subst 19847 19841 19837 19849 19845
subst 19840 19841 19805 19846 19850
= 19834 203
+ 19828 1
+ 19624 5
= 19853 19854
+ 607 1
+ 19733 5
= 19856 19857
all 19858
spec 29 59 2010
spec 19859 1 19860
spec 19855 5 19861
refl 19832
law 19863
subst 19852 19831 19836 19862 19864
subst 19835 19837 19805 19851 19865
addS 60 5
law 19867
subst 19830 19832 19805 19866 19868
= 19825 18790
subst 19870 58 60 2010 17092
subst 19826 19827 19805 19869 19871
mulS 6 1
law 19873
subst 19824 17090 19805 19872 19874
intro 19875
gen 19876
mp 19808 19822 19877
gen 19878
mp 63 19803 19879
intro 19880
* 51 203
= 19882 203
imp 56 19883
all 19884
* 51 0
= 19886 0
ind 56
mul0 51
law 19889
mp 19887 19888 19890
* 51 6
= 19892 1
+ 55 51
+ 319 51
= 19895 1
+ 55 0
s 19897
+ 319 0
s 19899
= 19900 1
subst 8594 55 1 2010 8596
= 19900 203
add0 55
law 19904
refl 19898
law 19906
subst 19903 19897 55 19905 19907
subst 19901 8562 203 19902 19908
addS 55 0
law 19910
subst 19896 19898 203 19909 19911
mulS 51 1
law 19913
subst 19893 19894 203 19912 19914
intro 19915
gen 19916
mp 19885 19891 19917
mp 57 19881 19918
intro 19919
= 12814 1
+ 18005 1
+ 19580 5
= 19923 1
= 19923 13
refl 19922
law 19926
subst 19925 18005 0 19584 19927
subst 19924 2 1 19544 19928
mulS 1 0
law 19930
subst 19921 19922 1 19929 19931
gen 19932
mp 54 19920 19933
intro 19934
* 0 203
= 19936 0
imp 49 19937
all 19938
* 0 0
= 19940 0
ind 49
mul0 0
law 19943
mp 19941 19942 19944
* 0 6
= 19946 1
+ 48 0
+ 2677 0
= 19949 1
add0 48
law 19951
subst 19950 48 0 2010 19952
mulS 0 1
law 19954
subst 19947 19948 0 19953 19955
intro 19956
gen 19957
mp 19939 19945 19958
mp 50 19935 19959
intro 19960
= 123 25
imp 19962 3604
= 138 8
imp 19964 18276
all 19965
spec 40 17 2010
spec 19966 5 19967
spec 19963 1 19968
= 145 1
= 18843 1
spec 14 5 8573
subst 19971 13 8 19972 2010
subst 19970 42 8 19973 18879
mp 36 19969 19974
intro 19975
gen 19976
gen 19977
gen 19978
mp 47 19961 19979
intro 19980
+ 17 203
= 19982 18548
imp 19983 37
imp 38 19984
all 19985
= 8580 8578
imp 19987 114
ind 38
subst 19524 8578 1 8584 2010
subst 2638 8580 1 19990 18802
intro 19991
mp 19988 19989 19992
= 18838 9
inj 25 8
law 19995
+ 122 6
= 19997 1
subst 19998 18548 9 18566 2010
= 1 19997
addS 17 1
law 20001
refl 19982
law 20003
subst 20000 19982 18838 20002 20004
subst 18841 19982 9 19999 20005
mp 19994 19996 20006
mp 36 2010 20007
intro 20008
intro 20009
gen 20010
mp 19986 19993 20011
gen 20012
gen 20013
mp 41 19981 20014
intro 20015
+ 122 18
= 20017 1
+ 19647 5
= 20019 1
+ 12772 1
+ 17 122
+ 20022 1
= 20023 13485
spec 12721 17 12722
spec 20024 1 20025
= 20019 13
spec 6906 5 6907
refl 19
law 20029
subst 20027 18 12772 20028 20030
subst 20020 20021 31 20026 20031
= 1 20019
+ 19647 1
= 20034 13484
spec 6961 5 6962
spec 20035 1 20036
subst 20033 19 20 20037 20030
subst 20018 19 31 20032 20038
gen 20039
gen 20040
gen 20041
mp 35 20016 20042
intro 20043
+ 17 13
+ 145 17
= 1 20046
spec 6961 1 6962
spec 12720 5 20048
refl 26
law 20050
subst 20047 26 20045 20049 20051
= 20017 123
refl 20
law 20054
subst 20053 8 13 13020 20055
subst 20018 20045 26 20052 20056
subst 20020 20 26 20057 20037
gen 20058
gen 20059
gen 20060
mp 30 20044 20061
intro 20062
+ 18 203
+ 17 18548
= 20064 20065
imp 21 20066
all 20067
+ 8 0
+ 5 8578
= 20069 20070
ind 21
+ 18 0
= 20073 1
= 18 25
= 1 8580
refl 8578
law 20077
subst 20076 8578 1 8584 20078
refl 8
law 20080
subst 20075 1 8578 20079 20081
add0 8
law 20083
subst 20074 8 20070 20082 20084
mp 20071 20072 20085
+ 19647 6
= 20087 1
s 19
s 20019
= 20090 1
s 20
s 20017
= 20093 1
+ 17 9
+ 122 18561
= 20096 123
refl 20095
law 20098
subst 20097 9 18548 18569 20099
= 1 20096
addS 17 8
law 20102
subst 20101 20095 20092 20103 20099
subst 20094 20095 20065 20100 20104
= 20090 203
refl 20089
law 20107
subst 20106 19 20 2010 20108
subst 20091 20092 20065 20105 20109
addS 18 1
law 20111
subst 20088 20089 20065 20110 20112
intro 20113
gen 20114
mp 20068 20086 20115
gen 20116
gen 20117
mp 24 20063 20118
intro 20119
= 18548 15297
imp 14 20121
all 20122
= 8578 2
ind 14
+ 0 5
= 1 20126
refl 2
law 20128
subst 20127 2 1 19544 20129
subst 19522 1 2 20130 8584
mp 20124 20125 20131
s 13
= 1 15300
spec 11 1 2010
spec 10 5 20135
subst 20134 15297 20133 20136 15347
= 18561 203
refl 9
law 20139
subst 20138 8 13 2010 20140
subst 18562 20133 15297 20137 20141
subst 18798 9 15297 20142 18566
intro 20143
gen 20144
mp 20123 20132 20145
gen 20146
mp 16 20120 20147
intro 20148
+ 6 203
s 18548
= 20150 20151
imp 10 20152
all 20153
+ 203 0
= 20155 8579
ind 10
+ 6 0
= 20158 1
subst 18742 1 8578 20079 18761
add0 203
law 20161
subst 20159 203 8579 20160 20162
mp 20156 20157 20163
+ 178 6
= 20165 1
s 7
s 15303
= 20168 1
s 9
s 18561
= 20171 203
refl 20170
law 20173
subst 20172 9 18548 18569 20174
= 20168 203
refl 20167
law 20177
subst 20176 7 9 2010 20178
subst 20169 20170 20151 20175 20179
addS 6 1
law 20181
subst 20166 20167 20151 20180 20182
intro 20183
gen 20184
mp 20154 20164 20185
gen 20186
mp 12 20149 20187
intro 20188
+ 0 203
= 20190 203
imp 3 20191
all 20192
+ 0 0
= 20194 0
ind 3
add0 0
law 20197
mp 20195 20196 20198
+ 0 6
= 20200 1
s 2
s 20126
= 20203 203
refl 20202
law 20205
subst 20204 2 1 2010 20206
addS 0 1
law 20208
subst 20201 20202 203 20207 20209
intro 20210
gen 20211
mp 20193 20199 20212
mp 4 20189 20213"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 5 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (n2 = 0))))) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → ((∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ ((∃ n3 : Nat, ((n1 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (n2 = 0))))) → False))) :=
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
