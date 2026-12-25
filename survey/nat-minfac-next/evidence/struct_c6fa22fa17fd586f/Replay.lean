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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
s 5
+ 6 0
v n1
* 5 8
s 9
= 7 10
imp 11 3
all 12
imp 13 3
v n2
* 0 10
+ 16 5
= 15 17
imp 18 3
all 19
imp 20 3
imp 21 3
imp 14 22
imp 23 3
s 15
+ 25 0
v n8
= 26 27
imp 28 3
all 29
imp 30 3
s 8
+ 32 0
v n3
* 25 34
s 35
= 33 36
imp 37 3
all 38
imp 39 3
v n4
* 0 36
+ 42 8
= 41 43
imp 44 3
all 45
imp 46 3
imp 47 3
imp 40 48
imp 49 3
v n9
* 8 51
s 52
+ 53 0
s 25
* 55 34
s 56
= 54 57
imp 58 3
all 59
imp 60 3
* 0 57
+ 62 52
= 41 63
imp 64 3
all 65
imp 66 3
imp 67 3
imp 61 68
imp 69 3
imp 50 70
imp 31 71
all 72
all 73
v n5
s 75
+ 76 0
v n6
s 78
* 79 8
s 80
= 77 81
imp 82 3
all 83
imp 84 3
* 0 81
+ 86 75
= 15 87
imp 88 3
all 89
imp 90 3
imp 91 3
imp 85 92
imp 93 3
imp 94 3
imp 74 95
imp 96 3
imp 97 3
imp 24 98
imp 99 3
imp 100 3
all 101
imp 102 3
imp 103 3
all 104
imp 105 3
= 15 5
= 8 5
imp 107 108
imp 107 3
= 7 15
imp 111 3
all 112
imp 113 3
* 15 0
= 115 34
imp 116 3
all 117
imp 118 3
= 7 8
imp 120 3
all 121
imp 122 3
= 33 34
imp 124 3
all 125
imp 126 3
* 8 0
= 128 41
imp 129 3
all 130
imp 131 3
imp 132 3
imp 127 133
imp 123 134
all 135
imp 136 3
imp 119 137
imp 138 3
imp 139 3
imp 114 140
imp 141 3
imp 110 142
imp 143 3
imp 109 144
imp 145 3
= 41 5
= 0 5
imp 147 148
imp 147 3
= 128 75
imp 151 3
all 152
imp 153 3
= 33 15
imp 155 3
all 156
imp 157 3
= 128 78
imp 159 3
all 160
imp 161 3
imp 162 3
imp 158 163
imp 123 164
all 165
imp 166 3
imp 154 167
imp 168 3
imp 169 3
imp 123 170
imp 171 3
imp 150 172
imp 173 3
imp 149 174
imp 175 3
= 8 0
imp 176 177
imp 146 178
imp 106 179
all 180
all 181
all 182
imp 4 183
all 184
all 185"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
imp 201 89
imp 253 219
all 254
all 255
s 51
+ 257 1
= 258 5
imp 259 89
all 260
imp 261 89
= 59 17
imp 263 89
all 264
imp 265 89
= 17 51
= 1 51
imp 267 268
imp 267 89
= 59 127
imp 271 89
all 272
imp 273 89
= 59 142
imp 275 89
all 276
imp 277 89
imp 278 89
imp 249 279
imp 262 280
all 281
imp 282 89
imp 274 283
imp 284 89
imp 285 89
imp 262 286
imp 287 89
imp 270 288
imp 289 89
imp 269 290
imp 291 89
imp 292 219
all 293
imp 266 294
imp 262 295
all 296
all 297
= 70 5
imp 299 89
all 300
imp 301 89
= 5 51
imp 303 89
imp 268 89
= 1 5
imp 305 306
imp 266 307
all 308
imp 309 89
imp 262 310
imp 311 89
imp 312 89
imp 202 313
imp 304 314
imp 302 315
all 316
all 317
= 258 17
imp 319 89
all 320
imp 321 89
imp 201 313
imp 322 323
imp 302 324
all 325
all 326
imp 306 89
imp 328 89
imp 305 329
imp 330 89
imp 331 89
imp 266 332
imp 333 89
imp 334 89
all 335
imp 336 89
imp 313 337
imp 262 338
all 339
= 48 5
imp 341 89
all 342
imp 343 89
imp 344 206
all 345
= 5 0
imp 347 89
imp 207 348
imp 302 349
all 350
all 351
+ 51 1
= 353 5
imp 354 89
all 355
imp 356 89
= 25 69
imp 358 89
all 359
imp 360 89
imp 357 361
all 362
all 363
imp 207 123
imp 302 365
all 366
all 367
imp 249 89
imp 262 369
imp 370 89
imp 371 89
imp 266 372
imp 373 89
imp 374 89
all 375
imp 376 89
imp 313 377
imp 262 378
all 379
imp 266 89
imp 249 381
imp 262 382
all 383
imp 384 89
imp 262 385
imp 386 89
imp 312 387
imp 387 312
imp 389 89
imp 388 390
imp 391 89
all 392
* 127 1
= 394 17
imp 395 89
all 396
imp 397 89
= 394 5
imp 399 89
all 400
imp 401 89
imp 302 402
imp 398 403
all 404
all 405
all 406
imp 274 89
imp 249 408
imp 262 409
all 410
imp 411 89
imp 266 412
imp 413 89
imp 414 89
imp 262 415
imp 416 89
imp 417 312
all 418
all 419
imp 303 268
imp 304 417
imp 422 89
imp 421 423
imp 424 89
imp 425 312
all 426
imp 305 427
all 428
imp 425 266
all 430
all 431
* 51 5
s 433
= 258 434
imp 435 89
all 436
imp 437 89
* 1 434
+ 439 51
= 17 440
imp 441 89
all 442
imp 443 89
imp 444 89
imp 438 445
imp 446 89
= 184 0
imp 448 89
all 449
imp 450 89
* 183 127
s 452
= 7 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 5
= 142 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
v n5
* 5 467
s 468
+ 469 1
s 183
* 471 127
s 472
= 470 473
imp 474 89
all 475
imp 476 89
* 1 473
+ 478 468
= 142 479
imp 480 89
all 481
imp 482 89
imp 483 89
imp 477 484
imp 485 89
imp 466 486
imp 451 487
all 488
all 489
imp 447 89
imp 490 491
imp 492 89
imp 493 89
imp 447 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
all 502
= 353 6
imp 504 89
all 505
imp 506 89
all 507
= 353 17
imp 509 89
all 510
imp 511 89
= 353 69
imp 513 89
all 514
imp 515 89
imp 357 516
imp 512 517
all 518
all 519
= 394 69
imp 521 89
all 522
imp 523 89
imp 398 524
all 525
all 526
all 527
imp 188 123
all 529
all 530
= 8 127
imp 532 89
all 533
imp 534 89
imp 535 266
imp 357 536
all 537
imp 136 89
imp 538 539
imp 540 89
imp 541 89
imp 357 542
imp 543 89
imp 544 89
all 545
imp 546 89
all 547
all 548
s 127
= 7 550
imp 551 89
all 552
imp 553 89
* 550 1
+ 555 5
= 556 17
imp 557 89
all 558
imp 559 89
imp 560 89
imp 554 561
imp 562 89
imp 563 89
all 564
imp 565 89
all 566
all 567
* 453 1
+ 569 5
= 570 142
imp 571 89
all 572
imp 573 89
imp 574 89
imp 457 575
imp 576 89
imp 577 466
all 578
all 579
all 580
all 581
imp 466 89
all 583
imp 584 89
all 585
all 586
all 587
imp 357 212
all 589
* 5 5
* 5 591
s 592
= 58 593
imp 594 89
all 595
imp 596 89
imp 357 597
all 598
* 127 17
* 600 59
* 163 70
= 601 602
all 603
all 604
all 605
all 606
= 353 142
imp 608 89
all 609
imp 610 89
= 8 142
imp 612 89
all 613
imp 614 89
= 59 467
imp 616 89
all 617
imp 618 89
imp 615 619
imp 357 620
all 621
= 25 127
imp 623 89
all 624
imp 625 89
* 183 467
s 627
* 628 5
* 550 467
s 630
* 631 1
s 632
= 629 633
imp 634 89
all 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 249 640
imp 626 641
imp 622 642
imp 611 643
all 644
all 645
all 646
all 647
s 70
* 5 649
+ 650 1
* 17 651
s 652
s 69
* 654 649
= 653 655
all 656
all 657
all 658
imp 219 274
imp 357 660
all 661
= 7 127
imp 663 89
all 664
imp 665 89
* 6 142
s 667
* 668 1
* 550 142
s 670
* 671 17
s 672
= 669 673
imp 674 89
all 675
imp 676 89
imp 666 677
all 678
imp 679 89
all 680
imp 681 89
imp 662 682
imp 512 683
all 684
all 685
s 555
+ 600 5
* 687 688
+ 17 689
* 1 688
+ 691 17
* 692 550
+ 693 5
= 690 694
all 695
all 696
all 697
all 698
= 184 671
imp 700 89
all 701
imp 702 89
* 1 671
+ 704 17
= 467 705
imp 706 89
all 707
imp 708 89
imp 709 89
imp 703 710
imp 711 89
* 671 1
= 713 5
imp 714 89
all 715
imp 716 89
+ 467 5
= 718 705
imp 719 89
all 720
imp 721 89
imp 722 89
imp 703 723
imp 724 89
imp 717 725
imp 712 726
all 727
all 728
all 729
all 730
all 731
= 353 127
imp 733 89
all 734
imp 735 89
imp 535 278
imp 357 737
all 738
= 5 705
imp 740 89
all 741
imp 742 89
imp 743 89
imp 703 744
imp 745 89
= 184 467
imp 747 89
all 748
imp 749 89
v n6
* 183 751
s 752
= 7 753
imp 754 89
all 755
imp 756 89
v n7
* 1 753
+ 759 5
= 758 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 757 765
imp 766 89
= 127 760
imp 768 89
all 769
imp 770 89
imp 771 89
imp 757 772
imp 773 89
imp 767 774
imp 750 775
all 776
all 777
imp 778 89
imp 746 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 535 784
imp 739 785
imp 736 786
all 787
all 788
all 789
all 790
imp 466 615
all 792
all 793
all 794
all 795
s 142
+ 797 1
s 467
= 798 799
imp 800 89
all 801
imp 802 89
* 797 5
+ 804 127
= 805 467
* 797 1
+ 807 17
= 808 467
imp 809 219
imp 806 810
imp 803 811
all 812
all 813
all 814
all 815
all 816
all 817
= 184 550
imp 819 89
all 820
imp 821 89
+ 555 17
= 823 142
imp 824 89
all 825
imp 826 89
imp 827 89
imp 822 828
imp 829 89
= 556 142
imp 831 89
all 832
imp 833 89
imp 834 89
imp 554 835
imp 836 89
imp 837 119
imp 830 838
all 839
all 840
all 841
all 842
imp 466 577
all 844
all 845
all 846
all 847
= 7 671
imp 849 89
all 850
imp 851 89
+ 704 5
= 467 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 852 858
imp 859 89
imp 860 119
imp 712 861
all 862
all 863
all 864
all 865
all 866
= 143 5
imp 868 89
all 869
imp 870 89
* 183 142
s 872
= 7 873
imp 874 89
all 875
imp 876 89
* 1 873
+ 878 5
= 127 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 877 884
imp 885 89
imp 767 886
imp 750 887
all 888
all 889
imp 890 89
all 891
imp 892 89
imp 871 893
imp 538 894
imp 357 895
all 896
all 897
all 898
all 899
+ 550 1
s 804
= 901 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 127
= 17 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
= 184 751
imp 916 89
all 917
imp 918 89
* 183 758
s 920
= 7 921
imp 922 89
all 923
imp 924 89
v n8
* 1 921
+ 927 5
= 926 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 925 933
imp 934 89
imp 935 466
imp 919 936
all 937
all 938
imp 939 89
imp 915 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
all 948
all 949
all 950
all 951
* 183 926
s 953
= 7 954
imp 955 89
all 956
imp 957 89
v n9
* 1 954
+ 960 5
= 959 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 958 966
imp 967 89
imp 968 767
imp 750 969
all 970
all 971
= 184 127
imp 973 89
all 974
imp 975 89
= 467 879
imp 977 89
all 978
imp 979 89
imp 980 89
imp 877 981
imp 982 89
imp 983 767
imp 976 984
imp 972 985
all 986
all 987
all 988
all 989
all 990
all 991
all 992
* 5 758
s 994
+ 995 1
= 996 473
imp 997 89
all 998
imp 999 89
+ 478 994
= 142 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 1000 1006
imp 1007 89
imp 466 1008
imp 919 1009
all 1010
all 1011
imp 915 89
imp 1012 1013
imp 1014 89
imp 1015 89
imp 447 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
s 751
= 184 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 1009
all 1030
all 1031
* 127 467
s 1033
+ 1034 1
s 797
* 1036 5
s 1037
= 1035 1038
imp 1039 89
all 1040
imp 1041 89
* 1 1038
+ 1043 1033
= 17 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1042 1049
imp 1050 89
imp 1051 89
imp 1032 1052
imp 1053 89
imp 1054 89
imp 447 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1024 1063
all 1064
all 1065
all 1066
imp 1024 89
all 1068
imp 1069 89
all 1070
all 1071
* 5 751
s 1073
+ 1074 1
= 1075 473
imp 1076 89
all 1077
imp 1078 89
+ 478 1073
= 142 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1079 1085
imp 1086 89
imp 466 1087
imp 451 1088
all 1089
all 1090
= 901 434
imp 1092 89
all 1093
imp 1094 89
+ 439 127
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1095 1101
imp 1102 89
imp 1103 89
imp 1091 1104
imp 1105 89
imp 1106 89
imp 447 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 268
all 1116
all 1117
= 901 1038
imp 1119 89
all 1120
imp 1121 89
+ 1043 127
= 17 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1122 1128
imp 1129 89
imp 1130 89
imp 1032 1131
imp 1132 89
imp 1133 89
imp 447 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
= 184 758
imp 1143 89
all 1144
imp 1145 89
* 5 926
s 1147
+ 1148 1
= 1149 473
imp 1150 89
all 1151
imp 1152 89
+ 478 1147
= 142 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1153 1159
imp 1160 89
imp 466 1161
imp 1146 1162
all 1163
all 1164
* 799 5
s 1166
= 901 1167
imp 1168 89
all 1169
imp 1170 89
* 1 1167
+ 1172 127
= 17 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1171 1178
imp 1179 89
imp 1180 89
imp 1165 1181
imp 1182 89
imp 1183 89
imp 447 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
* 1 127
= 5 1193
imp 1194 89
imp 1192 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1142 1200
all 1201
all 1202
all 1203
= 798 1167
imp 1205 89
all 1206
imp 1207 89
+ 1172 142
= 17 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1208 1214
imp 1215 89
imp 1216 89
imp 1165 1217
imp 1218 89
imp 1219 89
imp 447 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1192 119
imp 1228 1229
all 1230
all 1231
all 1232
all 1233
* 5 959
s 1235
+ 1236 1
= 1237 473
imp 1238 89
all 1239
imp 1240 89
+ 478 1235
= 142 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 466 1249
imp 919 1250
all 1251
all 1252
imp 1253 1013
imp 1254 89
imp 1255 89
imp 447 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
+ 926 751
= 184 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 1250
all 1270
all 1271
* 467 127
s 1273
+ 1274 1
+ 751 142
s 1276
* 1277 5
s 1278
= 1275 1279
imp 1280 89
all 1281
imp 1282 89
* 1 1279
+ 1284 1273
= 17 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1283 1290
imp 1291 89
imp 1292 89
imp 1272 1293
imp 1294 89
imp 1295 89
imp 447 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1264 1304
all 1305
all 1306
imp 1024 1307
all 1308
all 1309
all 1310
= 184 926
imp 1312 89
all 1313
imp 1314 89
imp 1315 1250
all 1316
all 1317
* 1025 5
s 1319
= 798 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 142
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
imp 1333 89
imp 1318 1334
imp 1335 89
imp 1336 89
imp 447 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1146 1250
all 1346
all 1347
imp 1348 1181
imp 1349 89
imp 1350 89
imp 447 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 302
imp 1345 1360
imp 147 1361
all 1362
all 1363
all 1364
all 1365
all 1366
= 184 51
imp 1368 89
all 1369
imp 1370 89
imp 1371 487
all 1372
all 1373
* 257 5
s 1375
= 901 1376
imp 1377 89
all 1378
imp 1379 89
* 1 1376
+ 1381 127
= 17 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1380 1387
imp 1388 89
imp 1389 89
imp 1374 1390
imp 1391 89
imp 1392 89
imp 447 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
all 1401
imp 266 119
imp 302 1403
all 1404
all 1405
= 59 51
imp 1407 89
all 1408
imp 1409 89
imp 1410 268
all 1411
imp 231 89
all 1413
imp 1414 89
imp 1415 206
all 1416
imp 266 266
imp 102 1418
all 1419
imp 1420 89
imp 92 1421
imp 1422 89
imp 1423 89
imp 102 1424
imp 1425 89
all 1426
+ 69 1
= 1428 127
imp 1429 89
imp 666 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 357 1438
all 1439
all 1440
= 17 0
= 1 127
imp 1442 1443
+ 394 5
= 1445 142
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 666 1450
imp 1451 89
imp 736 1452
imp 1453 89
imp 1444 1454
imp 1455 89
imp 1432 1456
all 1457
all 1458
all 1459
all 1460
= 1 17
imp 347 1462
+ 70 5
= 1464 127
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 249 1469
imp 1470 89
imp 512 1471
imp 1472 89
imp 1463 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
all 1478
all 1479
imp 274 266
imp 278 1481
all 1482
imp 1483 89
imp 266 1484
imp 1485 89
imp 1486 89
imp 274 1487
imp 1488 89
imp 278 266
imp 274 1490
all 1491
imp 1492 89
imp 274 1493
imp 1494 89
imp 1495 89
imp 266 1496
imp 1497 89
imp 1489 1498
all 1499
all 1500
all 1501
= 394 18
imp 1503 89
all 1504
imp 1505 89
imp 1506 402
imp 398 1507
all 1508
all 1509
all 1510
imp 1506 398
imp 402 1512
all 1513
all 1514
all 1515
+ 17 163
+ 0 394
= 1517 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 302
all 1526
all 1527
* 467 5
+ 142 1529
* 467 1
+ 127 1531
= 1530 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
+ 127 1529
+ 17 1531
= 1540 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 1530 1541
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1548 1555
imp 1539 1556
all 1557
all 1558
all 1559
all 1560
* 142 5
+ 127 1562
* 142 1
+ 17 1564
= 1563 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
+ 17 1562
+ 127 1564
= 1573 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1572 1581
all 1582
all 1583
all 1584
= 1564 127
imp 1586 89
all 1587
imp 1588 89
imp 1572 1548
imp 1589 1590
all 1591
all 1592
all 1593
all 1594
imp 302 1525
all 1596
all 1597
imp 619 266
imp 278 1599
all 1600
imp 1601 89
imp 278 1602
imp 1603 89
imp 1604 89
imp 274 1605
imp 1606 89
imp 274 1599
all 1608
imp 1609 89
imp 278 1610
imp 1611 89
imp 1612 89
imp 266 1613
imp 1614 89
imp 1607 1615
imp 1539 1616
all 1617
all 1618
all 1619
all 1620
imp 1442 347
= 7 142
imp 1623 89
all 1624
imp 1625 89
+ 600 1
= 1627 142
imp 1628 89
imp 1626 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 736 1634
imp 1635 89
imp 1622 1636
imp 1637 89
imp 1432 1638
all 1639
all 1640
all 1641
all 1642
imp 347 206
imp 512 1435
imp 1645 89
imp 1644 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
all 1651
all 1652
= 901 467
imp 1654 89
all 1655
imp 1656 89
* 142 127
+ 1658 17
= 1659 467
imp 1660 89
imp 1657 1661
imp 1662 89
= 7 467
imp 1664 89
all 1665
imp 1666 89
+ 1562 1
= 1668 467
imp 1669 89
imp 1667 1670
imp 1671 89
= 127 5
= 17 1
imp 1674 89
imp 1673 1675
imp 1676 89
imp 1672 1677
imp 1663 1678
all 1679
all 1680
all 1681
all 1682
all 1683
all 1684
imp 1456 1432
imp 1638 1686
imp 736 1687
all 1688
all 1689
all 1690
all 1691
imp 1456 1429
imp 1638 1693
all 1694
all 1695
all 1696
all 1697
+ 142 394
= 1517 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1475 1706
all 1707
all 1708
all 1709
= 127 0
= 5 17
imp 1711 1712
= 184 142
imp 1714 89
all 1715
imp 1716 89
+ 1564 17
= 1718 127
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 611 1725
imp 1726 89
imp 1713 1727
imp 1728 89
imp 619 1490
all 1730
imp 1731 89
imp 274 1732
imp 1733 89
imp 1734 89
imp 278 1735
imp 1736 89
imp 1615 1737
imp 1729 1738
all 1739
all 1740
all 1741
all 1742
imp 1489 89
all 1744
imp 1745 89
imp 626 1746
all 1747
all 1748
all 1749
all 1746
all 1751
* 600 1
= 1753 163
imp 1754 89
all 1755
imp 1756 89
imp 302 1757
all 1758
all 1759
all 1760
imp 1442 89
imp 1757 302
imp 1762 1763
all 1764
all 1765
all 1766
= 394 467
imp 1768 89
all 1769
imp 1770 89
= 394 142
imp 1772 89
all 1773
imp 1774 89
= 59 751
imp 1776 89
all 1777
imp 1778 89
imp 619 278
imp 1779 1780
all 1781
imp 1782 89
imp 1775 1783
imp 1784 89
imp 1785 89
imp 1771 1786
imp 1787 89
* 17 467
= 59 1789
imp 1790 89
all 1791
imp 1792 89
* 17 142
= 59 1794
imp 1795 89
all 1796
imp 1797 89
* 17 127
= 59 1799
imp 1800 89
all 1801
imp 1802 89
imp 1798 1803
imp 1793 1804
imp 1788 1805
all 1806
all 1807
all 1808
all 1809
all 1810
imp 119 302
all 1812
all 1813
imp 266 268
imp 274 1815
all 1816
= 55 17
imp 1818 89
all 1819
imp 1820 89
imp 266 1410
imp 274 1822
all 1823
imp 1824 89
imp 97 1825
imp 1826 89
imp 1827 89
imp 1821 1828
imp 1829 89
imp 1817 1830
all 1831
all 1832
imp 274 268
imp 266 1834
all 1835
= 59 600
imp 1837 89
all 1838
imp 1839 89
imp 1840 274
imp 274 1840
imp 1842 89
imp 1841 1843
imp 1844 89
imp 1836 1845
all 1846
all 1847
all 1848
imp 278 268
imp 266 1850
all 1851
imp 1840 266
imp 266 1840
imp 1854 89
imp 1853 1855
imp 1856 89
imp 1852 1857
all 1858
all 1859
all 1860
= 258 127
imp 1862 89
all 1863
imp 1864 89
imp 305 1443
imp 278 1866
all 1867
imp 1868 89
imp 1865 1869
imp 1870 89
imp 398 89
imp 1872 402
imp 524 1873
imp 1873 524
imp 1875 89
imp 1874 1876
imp 1877 89
imp 1871 1878
all 1879
all 1880
all 1881
s 758
= 184 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 1162
all 1888
all 1889
s 799
* 1891 5
s 1892
= 901 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 127
= 17 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
imp 1906 89
imp 1890 1907
imp 1908 89
imp 1909 89
imp 447 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
* 5 127
= 1 1919
imp 1918 1920
imp 1228 1921
all 1922
all 1923
all 1924
all 1925
imp 305 1462
imp 274 1927
all 1928
imp 1929 89
imp 322 1930
imp 1931 89
= 1564 5
imp 1933 89
all 1934
imp 1935 89
imp 1936 1589
imp 1024 1937
all 1938
all 1939
imp 1932 1940
all 1941
all 1942
* 5 51
s 1944
+ 1945 1
= 1946 473
imp 1947 89
all 1948
imp 1949 89
+ 478 1944
= 142 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1950 1956
imp 1957 89
imp 466 1958
imp 750 1959
all 1960
all 1961
* 550 5
s 1963
= 258 1964
imp 1965 89
all 1966
imp 1967 89
* 1 1964
+ 1969 51
= 17 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1968 1975
imp 1976 89
imp 1977 89
imp 1962 1978
imp 1979 89
imp 1980 89
imp 447 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
all 1989
= 142 51
imp 1991 89
hyp
imp 535 1674
imp 136 1994
spec 229 5 1993
spec 1995 1 1996
imp 267 303
= 70 127
imp 1999 89
all 2000
imp 2001 89
imp 666 279
imp 262 2003
all 2004
imp 2005 89
imp 2002 2006
imp 2007 89
imp 2008 89
imp 322 2009
imp 2010 89
imp 270 2011
imp 2012 89
imp 1998 2013
imp 2014 89
= 127 51
imp 2016 268
imp 2016 89
imp 619 89
imp 249 2019
imp 262 2020
all 2021
imp 2022 89
imp 278 2023
imp 2024 89
imp 2025 89
imp 262 2026
imp 2027 89
imp 2018 2028
imp 2029 89
imp 2017 2030
imp 2031 89
imp 2032 219
imp 1991 268
imp 1779 89
imp 249 2035
imp 262 2036
all 2037
imp 2038 89
imp 619 2039
imp 2040 89
imp 2041 89
imp 262 2042
imp 2043 89
imp 1992 2044
imp 2045 89
imp 2034 2046
imp 2047 89
imp 2048 219
all 2049
imp 278 2050
imp 262 2051
spec 297 17 1993
spec 2052 1 2053
= 467 51
imp 2055 268
imp 2055 89
= 59 758
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 249 2062
imp 262 2063
all 2064
imp 2065 89
imp 1779 2066
imp 2067 89
imp 2068 89
imp 262 2069
imp 2070 89
imp 2057 2071
imp 2072 89
imp 2056 2073
imp 2074 89
imp 2075 312
spec 428 142 1993
mp 1992 2077 1993
spec 2076 1 2078
mp 2048 2079 1993
mp 262 1993 1993
intro 2081
intro 2082
mp 311 2080 2083
intro 2084
dne 2085
mp 262 2054 2086
= 1531 127
imp 2088 89
all 2089
imp 2090 89
= 70 751
imp 2092 89
all 2093
imp 2094 89
* 751 1
= 2096 5
imp 2097 89
all 2098
imp 2099 89
imp 2100 302
imp 2095 2101
spec 406 1 1993
spec 405 142 2103
spec 2102 17 2104
imp 2075 1779
spec 431 142 1993
spec 2106 1 2107
mp 2048 2108 1993
mp 619 2105 2109
+ 799 1
= 2111 1320
imp 2112 89
all 2113
imp 2114 89
+ 1325 467
= 17 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2115 2121
imp 2122 89
imp 2123 89
imp 1318 2124
imp 2125 89
imp 2126 89
imp 447 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 1371 1250
all 2136
all 2137
+ 1883 1
= 2139 1376
imp 2140 89
all 2141
imp 2142 89
+ 1381 758
= 17 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2143 2149
imp 2150 89
imp 2151 89
imp 2138 2152
imp 2153 89
imp 2154 89
imp 447 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
= 353 467
imp 2164 89
all 2165
imp 2166 89
v n10
* 5 2168
s 2169
+ 2170 1
= 2171 473
imp 2172 89
all 2173
imp 2174 89
+ 478 2169
= 142 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 466 2183
imp 1371 2184
all 2185
all 2186
s 926
+ 2188 1
= 2189 1376
imp 2190 89
all 2191
imp 2192 89
+ 1381 926
= 17 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2193 2199
imp 2200 89
imp 2201 89
imp 2187 2202
imp 2203 89
imp 2204 89
imp 447 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
= 184 959
imp 2214 89
all 2215
imp 2216 89
imp 2217 2184
all 2218
all 2219
* 1883 5
s 2221
= 901 2222
imp 2223 89
all 2224
imp 2225 89
* 1 2222
+ 2227 127
= 17 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2226 2233
imp 2234 89
imp 2235 89
imp 2220 2236
imp 2237 89
imp 2238 89
imp 447 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 2100
imp 2213 2248
imp 2167 2249
= 353 751
imp 2251 89
all 2252
imp 2253 89
v n11
* 5 2255
s 2256
+ 2257 1
= 2258 473
imp 2259 89
all 2260
imp 2261 89
+ 478 2256
= 142 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
imp 466 2270
imp 1371 2271
all 2272
all 2273
= 798 1376
imp 2275 89
all 2276
imp 2277 89
+ 1381 142
= 17 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
imp 2286 89
imp 2274 2287
imp 2288 89
imp 2289 89
imp 447 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
= 184 2168
imp 2299 89
all 2300
imp 2301 89
imp 2302 2271
all 2303
all 2304
* 2188 5
s 2306
= 901 2307
imp 2308 89
all 2309
imp 2310 89
* 1 2307
+ 2312 127
= 17 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2311 2318
imp 2319 89
imp 2320 89
imp 2305 2321
imp 2322 89
imp 2323 89
imp 447 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 302
imp 2298 2333
imp 2254 2334
all 2335
v n12
* 5 2337
s 2338
+ 2339 1
= 2340 473
imp 2341 89
all 2342
imp 2343 89
+ 478 2338
= 142 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2344 2350
imp 2351 89
imp 466 2352
imp 1371 2353
all 2354
all 2355
imp 2356 2287
imp 2357 89
imp 2358 89
imp 447 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 1146 2353
all 2368
all 2369
imp 2370 1181
imp 2371 89
imp 2372 89
imp 447 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 302
imp 2367 2382
imp 736 2383
all 2384
all 2385
v n13
* 5 2387
s 2388
+ 2389 1
= 2390 473
imp 2391 89
all 2392
imp 2393 89
+ 478 2388
= 142 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2394 2400
imp 2401 89
imp 466 2402
imp 1315 2403
all 2404
all 2405
imp 2406 1334
imp 2407 89
imp 2408 89
imp 447 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 1146 2403
all 2418
all 2419
imp 2420 1181
imp 2421 89
imp 2422 89
imp 447 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 302
imp 2417 2432
imp 147 2433
all 2434
all 2435
all 2436
spec 1366 142 1993
spec 2437 51 2438
spec 2386 127 2439
spec 2336 142 2440
spec 2250 17 2441
= 0 127
imp 2443 89
= 2 142
imp 2445 89
all 2446
imp 2447 89
= 0 1
imp 2449 89
imp 2450 357
imp 112 2451
spec 225 0 1993
spec 2452 127 2453
spec 112 127 1993
mp 2448 2454 2455
refl 0
law 2457
subst 206 0 127 1993 2458
mp 1711 1993 2459
intro 2460
mp 2444 2456 2461
mp 611 2442 2462
spec 1401 142 1993
mp 2163 2463 2464
mp 2135 2465 1993
mp 2091 2110 2466
mp 274 2087 2467
spec 2033 5 2468
mp 2015 2469 1993
mp 123 1997 2470
imp 2075 535
= 70 467
imp 2473 89
all 2474
imp 2475 89
= 751 51
imp 2477 268
imp 2477 89
= 59 926
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 249 2484
imp 262 2485
all 2486
imp 2487 89
imp 2061 2488
imp 2489 89
imp 2490 89
imp 262 2491
imp 2492 89
imp 2479 2493
imp 2494 89
imp 2478 2495
imp 2496 89
imp 2497 219
all 2498
imp 1779 2499
imp 262 2500
spec 297 142 1993
spec 2501 5 2502
imp 2032 312
spec 428 17 1993
= 1531 51
imp 2506 89
all 2507
imp 2508 89
spec 1411 142 1993
subst 2100 17 51 1993 2466
mp 2509 2510 2511
mp 1991 1993 2512
intro 2513
mp 270 2505 2514
spec 2504 5 2515
mp 2015 2516 1993
mp 322 1993 1993
intro 2518
intro 2519
mp 1931 2517 2520
intro 2521
dne 2522
mp 322 2503 2523
= 394 751
imp 2525 89
all 2526
imp 2527 89
imp 402 2528
imp 2247 2529
imp 919 2271
all 2531
all 2532
imp 2533 1013
imp 2534 89
imp 2535 89
imp 447 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
= 1564 758
imp 2545 89
all 2546
imp 2547 89
imp 1936 2548
imp 2544 2549
all 2550
= 1531 5
imp 2552 89
all 2553
imp 2554 89
imp 2555 2091
imp 1024 2556
all 2557
all 2558
imp 1871 2559
spec 1942 5 1993
spec 2560 142 2561
mp 1932 2562 2517
spec 2551 127 2563
spec 2530 17 2564
mp 2135 2565 1993
imp 2032 278
spec 431 17 1993
spec 2567 5 2568
mp 2015 2569 1993
mp 2002 2566 2570
mp 2476 2524 2571
spec 2472 1 2572
mp 2048 2573 1993
mp 219 2471 2574
mp 119 1993 2575
intro 2576
mp 1998 1993 1993
intro 2578
intro 2579
mp 2014 1993 2580
intro 2581
dne 2582
imp 1315 1959
all 2584
all 2585
= 258 1320
imp 2587 89
all 2588
imp 2589 89
+ 1325 51
= 17 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2590 2596
imp 2597 89
imp 2598 89
imp 2586 2599
imp 2600 89
imp 2601 89
imp 447 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2586 2124
imp 2611 89
imp 2612 89
imp 447 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2217 1959
all 2622
all 2623
+ 1025 1
= 2625 2222
imp 2626 89
all 2627
imp 2628 89
+ 2227 751
= 17 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2629 2635
imp 2636 89
imp 2637 89
imp 2624 2638
imp 2639 89
imp 2640 89
imp 447 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2624 2236
imp 2650 89
imp 2651 89
imp 447 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
= 127 1
imp 2660 2661
imp 2649 2662
imp 2302 1959
all 2664
all 2665
= 798 2307
imp 2667 89
all 2668
imp 2669 89
+ 2312 142
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2670 2676
imp 2677 89
imp 2678 89
imp 2666 2679
imp 2680 89
imp 2681 89
imp 447 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2666 2321
imp 2691 89
imp 2692 89
imp 447 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 119
imp 2690 2702
all 2703
imp 1146 1959
all 2705
all 2706
imp 2707 1217
imp 2708 89
imp 2709 89
imp 447 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2707 1181
imp 2719 89
imp 2720 89
imp 447 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 119
imp 2718 2730
all 2731
all 2732
spec 1233 51 1993
spec 2733 127 2734
spec 2704 17 2735
spec 2663 51 2736
imp 2217 487
all 2738
all 2739
imp 2740 2638
imp 2741 89
imp 2742 89
imp 447 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
subst 2751 142 51 1993 1993
mp 2621 2737 2752
spec 1989 127 1993
mp 2610 2753 2754
mp 267 2583 2755
refl 5
law 2757
subst 1462 5 51 2756 2758
mp 2034 1993 1993
intro 2760
intro 2761
mp 2047 1993 2762
intro 2763
dne 2764
mp 1991 2765 1993
subst 119 51 5 2759 2766
refl 1
law 2768
subst 306 1 5 2767 2769
mp 119 1993 2770
intro 2771
mp 1992 2577 2772
intro 2773
dne 2774
intro 2775
intro 2776
intro 2777
gen 2778
gen 2779
gen 2780
intro 2781
gen 2782
gen 2783
intro 2784
= 184 799
imp 2786 89
all 2787
imp 2788 89
imp 2789 1959
all 2790
all 2791
s 550
* 2793 5
s 2794
= 258 2795
imp 2796 89
all 2797
imp 2798 89
* 1 2795
+ 2800 51
= 17 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2799 2806
imp 2807 89
imp 2808 89
imp 2792 2809
imp 2810 89
imp 2811 89
imp 447 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 1989 2820
all 2821
imp 451 1959
all 2823
all 2824
imp 2825 491
imp 2826 89
imp 2827 89
imp 447 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
ind 1989
spec 502 51 1993
mp 2836 2837 2838
imp 1029 1959
all 2840
all 2841
imp 2842 1131
imp 2843 89
imp 2844 89
imp 447 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
* 51 51
spec 56 51 1993
imp 919 1959
all 2856
all 2857
imp 2858 1013
imp 2859 89
imp 2860 89
imp 447 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
* 127 51
s 2870
+ 2871 1
= 2872 1038
imp 2873 89
all 2874
imp 2875 89
+ 1043 2870
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 2842 2885
imp 2886 89
imp 2887 89
imp 447 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2869 2896
all 2897
spec 1066 51 1993
spec 2898 1 2899
spec 2897 51 2900
mp 1989 2901 1993
subst 2853 2854 51 2855 2902
intro 2903
gen 2904
mp 2822 2839 2905
mp 1990 2785 2906
intro 2907
imp 1142 1937
all 2909
imp 1939 2910
all 2911
imp 402 398
imp 1115 2913
all 2914
ind 1939
= 258 51
imp 2917 89
all 2918
imp 2919 89
spec 196 51 1993
mp 1865 1993 1993
intro 2922
intro 2923
mp 1870 1993 2924
intro 2925
dne 2926
subst 262 17 51 1993 2927
mp 2920 2921 2928
intro 2929
= 394 51
imp 2931 89
all 2932
imp 2933 89
spec 1411 17 1993
imp 451 1009
all 2936
all 2937
imp 2938 1104
imp 2939 89
imp 2940 89
imp 447 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 268
spec 1117 5 1993
spec 2950 1 2951
mp 1115 2952 1993
subst 1936 1 51 2953 1993
mp 2934 2935 2954
mp 267 2930 2955
intro 2956
dne 2957
intro 2958
intro 2959
gen 2960
mp 2915 2916 2961
imp 1192 89
all 2963
imp 1264 89
all 2965
imp 2966 89
spec 1071 17 1993
spec 2967 5 2968
= 1531 142
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2555 89
* 5 142
= 1531 2976
imp 2977 89
all 2978
imp 2979 89
imp 2975 2973
imp 2980 2981
imp 2981 2980
imp 2983 89
imp 2982 2984
= 258 467
imp 2986 89
all 2987
imp 2988 89
= 1 467
imp 305 2990
imp 1779 2991
all 2992
imp 2993 89
imp 2989 2994
imp 2995 89
= 258 751
imp 2997 89
all 2998
imp 2999 89
= 1 751
imp 305 3001
imp 2061 3002
all 3003
imp 3004 89
imp 3000 3005
imp 3006 89
= 2096 69
imp 3008 89
all 3009
imp 3010 89
= 2096 17
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3016 2100
imp 3011 3017
imp 3017 3011
imp 3019 89
imp 3018 3020
imp 3021 89
imp 3007 3022
= 258 758
imp 3024 89
all 3025
imp 3026 89
= 1 758
imp 305 3028
imp 2483 3029
all 3030
imp 3031 89
imp 3027 3032
imp 3033 89
* 758 1
= 3035 69
imp 3036 89
all 3037
imp 3038 89
= 3035 17
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
= 3035 5
imp 3045 89
all 3046
imp 3047 89
imp 3044 3048
imp 3039 3049
imp 3049 3039
imp 3051 89
imp 3050 3052
imp 3053 89
imp 3034 3054
all 3055
spec 1881 142 1993
spec 3056 1 3057
spec 3023 127 3058
mp 2996 3059 1993
mp 2982 1993 1993
intro 3061
intro 3062
mp 2985 3060 3063
intro 3064
dne 3065
= 798 1893
imp 3067 89
all 3068
imp 3069 89
+ 1898 142
= 17 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3070 3076
imp 3077 89
imp 3078 89
imp 1890 3079
imp 3080 89
imp 3081 89
imp 447 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
= 184 2188
imp 3091 89
all 3092
imp 3093 89
imp 3094 1250
all 3095
all 3096
s 1025
* 3098 5
s 3099
= 901 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 127
= 17 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
imp 3113 89
imp 3097 3114
imp 3115 89
imp 3116 89
imp 447 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
= 1 2976
imp 3125 3126
imp 1345 3127
= 798 2222
imp 3129 89
all 3130
imp 3131 89
+ 2227 142
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3132 3138
imp 3139 89
imp 3140 89
imp 2220 3141
imp 3142 89
imp 3143 89
imp 447 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
s 959
= 184 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 2184
all 3158
all 3159
s 1883
* 3161 5
s 3162
= 901 3163
imp 3164 89
all 3165
imp 3166 89
* 1 3163
+ 3168 127
= 17 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
imp 3167 3174
imp 3175 89
imp 3176 89
imp 3160 3177
imp 3178 89
imp 3179 89
imp 447 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
= 1 468
imp 3188 3189
imp 3152 3190
all 3191
imp 1146 2271
all 3193
all 3194
imp 3195 1217
imp 3196 89
imp 3197 89
imp 447 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 1887 2271
all 3207
all 3208
imp 3209 1907
imp 3210 89
imp 3211 89
imp 447 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
= 1 1073
imp 3220 3221
imp 3206 3222
all 3223
all 3224
spec 1925 127 1993
spec 3225 17 3226
spec 3192 1 3227
spec 3128 5 3228
mp 1192 3229 1993
mp 3090 3230 1993
subst 2100 5 1193 3231 1993
mp 2980 3066 3232
= 901 1320
imp 3234 89
all 3235
imp 3236 89
+ 1325 127
= 17 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3237 3243
imp 3244 89
imp 3245 89
imp 1318 3246
imp 3247 89
imp 3248 89
imp 447 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
= 2096 467
imp 3258 89
all 3259
imp 3260 89
imp 2100 3261
imp 3257 3262
spec 3263 1 1993
mp 1192 3264 1993
mp 2555 3265 1993
mp 2973 1993 3266
intro 3267
mp 2975 3233 3268
mp 2973 1993 3269
intro 3270
mp 2973 1993 1993
intro 3272
mp 2974 3271 3273
intro 3274
dne 3275
mp 2973 1993 3276
intro 3277
gen 3278
mp 2964 2969 3279
intro 3280
dne 3281
intro 3282
intro 3283
gen 3284
intro 3285
gen 3286
mp 2912 2962 3287
intro 3288
gen 3289
gen 3290
mp 1943 2908 3291
intro 3292
* 142 751
s 3294
+ 3295 1
= 3296 1893
imp 3297 89
all 3298
imp 3299 89
+ 1898 3294
= 17 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3300 3306
imp 3307 89
imp 3308 89
imp 1890 3309
imp 3310 89
imp 3311 89
imp 447 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
= 798 3100
imp 3321 89
all 3322
imp 3323 89
+ 3105 142
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 3332 89
imp 3097 3333
imp 3334 89
imp 3335 89
imp 447 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3125 119
imp 3344 3345
= 798 3163
imp 3347 89
all 3348
imp 3349 89
+ 3168 142
= 17 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3350 3356
imp 3357 89
imp 3358 89
imp 3160 3359
imp 3360 89
imp 3361 89
imp 447 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3188 119
imp 3370 3371
all 3372
imp 3195 1181
imp 3374 89
imp 3375 89
imp 447 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 119
imp 3206 3385
all 3386
all 3387
spec 1233 127 1993
spec 3388 183 3389
spec 3373 1 3390
spec 3346 1919 3391
mp 1918 3392 1993
* 127 758
s 3394
+ 3395 1
= 3396 3100
imp 3397 89
all 3398
imp 3399 89
+ 3105 3394
= 17 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 3400 3406
imp 3407 89
imp 3408 89
imp 3097 3409
imp 3410 89
imp 3411 89
imp 447 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3257 3420
imp 919 2184
all 3422
all 3423
imp 3424 1013
imp 3425 89
imp 3426 89
imp 447 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 1029 2184
all 3436
all 3437
* 127 926
s 3439
+ 3440 1
= 3441 1038
imp 3442 89
all 3443
imp 3444 89
+ 1043 3439
= 17 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3445 3451
imp 3452 89
imp 3453 89
imp 3438 3454
imp 3455 89
imp 3456 89
imp 447 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3435 3465
all 3466
spec 1066 127 1993
spec 3467 17 3468
spec 3421 5 3469
mp 1228 3470 1993
mp 3320 3393 3471
intro 3472
intro 3473
gen 3474
gen 3475
gen 3476
gen 3477
mp 1926 3293 3478
intro 3479
imp 524 402
imp 402 524
imp 3482 89
imp 3481 3483
imp 278 1834
all 3485
imp 619 268
imp 266 3487
all 3488
= 59 161
imp 3490 89
all 3491
imp 3492 89
imp 3493 266
imp 266 3493
imp 3495 89
imp 3494 3496
imp 3497 89
imp 3489 3498
all 3499
spec 1860 5 1993
spec 3500 1 3501
spec 1858 17 3502
= 1 142
imp 305 3504
imp 619 3505
= 258 142
imp 3507 89
all 3508
imp 3509 89
all 3506
imp 3511 89
imp 3510 3512
mp 3511 1993 1993
intro 3514
intro 3515
mp 3513 1993 3516
intro 3517
dne 3518
spec 3506 1 3519
mp 278 3520 1993
mp 305 3521 1993
subst 278 1 127 3522 1993
mp 1589 1993 3523
intro 3524
dne 3525
intro 3526
intro 3527
gen 3528
mp 3486 3503 3529
mp 3481 1993 1993
intro 3531
intro 3532
mp 3484 3530 3533
intro 3534
dne 3535
mp 524 3536 1993
intro 3537
intro 3538
mp 1874 1993 3539
= 1 69
* 1 17
= 70 3542
spec 66 5 1993
spec 3543 1 3544
refl 59
law 3546
subst 3541 59 64 3545 3547
= 1564 17
imp 3549 89
all 3550
imp 3551 89
= 1564 69
imp 3553 89
all 3554
imp 3555 89
imp 3552 3556
= 1531 17
imp 3558 89
all 3559
imp 3560 89
= 1531 69
imp 3562 89
all 3563
imp 3564 89
imp 3561 3565
all 3566
spec 527 17 1993
spec 3567 1 3568
spec 3557 5 3569
mp 1872 1993 1993
mp 402 3570 3571
subst 1936 64 59 3548 3572
mp 524 1993 3573
intro 3574
= 1564 163
imp 3576 89
all 3577
imp 3578 89
imp 1589 3579
spec 3567 5 3568
spec 3580 1 3581
mp 398 3582 1993
mp 524 1993 3583
intro 3584
mp 1872 3575 3585
intro 3586
dne 3587
intro 3588
mp 1875 3540 3589
intro 3590
intro 3591
gen 3592
gen 3593
gen 3594
mp 1882 3480 3595
intro 3596
imp 1803 266
imp 266 1803
imp 3599 89
imp 3598 3600
* 127 142
= 59 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 274
imp 274 3606
imp 3608 89
imp 3607 3609
imp 3610 89
imp 3489 3611
imp 3493 278
imp 278 3493
imp 3614 89
imp 3613 3615
imp 3616 89
imp 1836 3617
all 3618
spec 1848 5 1993
spec 3619 17 3620
spec 3612 1 3621
mp 1852 3622 1993
mp 3598 1993 1993
intro 3624
intro 3625
mp 3601 3623 3626
intro 3627
dne 3628
* 5 17
= 394 1193
spec 66 17 1993
spec 3631 5 3632
subst 302 69 3630 3633 1993
mp 1803 3629 3634
intro 3635
mp 1853 1993 3636
= 1 600
refl 69
law 3639
subst 3638 69 3630 3633 3640
= 70 163
imp 3642 89
all 3643
imp 3644 89
imp 2002 3645
spec 527 1 1993
spec 526 5 3647
spec 3646 17 3648
mp 266 3649 1993
subst 302 3630 69 3641 3650
intro 3651
mp 1854 3637 3652
intro 3653
intro 3654
gen 3655
gen 3656
gen 3657
mp 1861 3597 3658
intro 3659
* 17 51
spec 53 17 1993
= 59 163
imp 3663 89
all 3664
imp 3665 89
imp 274 1410
imp 266 3667
all 3668
imp 3669 89
imp 1821 3670
imp 3671 89
imp 3672 89
imp 97 3673
imp 3674 89
= 55 127
imp 3676 89
all 3677
imp 3678 89
imp 278 1410
imp 274 3680
all 3681
imp 3682 89
imp 3679 3683
imp 3684 89
imp 3685 89
imp 1821 3686
imp 3687 89
= 59 1658
imp 3689 89
all 3690
imp 3691 89
* 142 51
= 59 3693
imp 3694 89
all 3695
imp 3696 89
imp 3692 3697
imp 3493 3698
imp 3688 3699
= 55 142
imp 3701 89
all 3702
imp 3703 89
imp 619 1410
imp 278 3705
all 3706
imp 3707 89
imp 3704 3708
imp 3709 89
imp 3710 89
imp 3679 3711
imp 3712 89
= 59 3661
imp 3714 89
all 3715
imp 3716 89
imp 1798 3717
imp 1803 3718
imp 3713 3719
all 3720
imp 1779 278
imp 619 3722
all 3723
imp 3724 89
imp 1771 3725
imp 3726 89
imp 3727 89
imp 1775 3728
imp 3729 89
imp 1793 1803
imp 1798 3731
imp 3730 3732
all 3733
all 3734
spec 1810 1 1993
spec 1809 5 3736
spec 3735 51 3737
spec 3721 17 3738
spec 3700 1 3739
spec 1832 1 1993
spec 1831 5 3741
mp 1836 3742 1993
mp 3675 3740 3743
= 3542 70
spec 3664 17 1993
= 1 163
spec 3631 1 3632
refl 70
law 3749
subst 3747 70 3542 3748 3750
mp 3745 3746 3751
intro 3752
mp 3666 3744 3753
mp 1840 3754 1993
subst 302 3661 17 3662 3755
intro 3756
mp 1841 1993 3757
= 70 142
imp 3759 89
all 3760
imp 3761 89
= 70 1562
imp 3763 89
all 3764
imp 3765 89
imp 3762 3766
spec 526 17 3647
spec 3767 5 3768
mp 274 3769 1993
intro 3770
mp 1842 3758 3771
intro 3772
intro 3773
gen 3774
gen 3775
gen 3776
mp 1849 3660 3777
intro 3778
spec 97 5 1993
mp 1821 1993 3780
spec 97 1 1993
mp 97 1993 3782
spec 1813 1 1993
spec 1812 51 3784
spec 3485 1 1993
mp 274 3786 1993
mp 266 3787 1993
mp 268 3785 3788
intro 3789
intro 3790
gen 3791
mp 1824 3783 3792
intro 3793
mp 1827 3781 3794
intro 3795
intro 3796
gen 3797
gen 3798
mp 1833 3779 3799
intro 3800
spec 92 5 1993
subst 402 5 1 1993 3802
intro 3803
gen 3804
gen 3805
mp 1814 3801 3806
intro 3807
* 127 751
= 59 3809
imp 3810 89
all 3811
imp 3812 89
= 59 1033
imp 3814 89
all 3815
imp 3816 89
* 142 758
= 59 3818
imp 3819 89
all 3820
imp 3821 89
= 59 3294
imp 3823 89
all 3824
imp 3825 89
imp 3826 266
imp 3822 3827
all 3828
imp 3829 89
imp 3817 3830
imp 3831 89
imp 3832 89
imp 3813 3833
imp 3834 89
imp 3835 89
all 3836
* 467 926
= 59 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 1481
all 3843
imp 3844 89
imp 266 3845
imp 3846 89
imp 3847 89
imp 3822 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
spec 1751 2976 1993
spec 3853 1919 3854
= 70 3602
imp 3856 89
all 3857
imp 3858 89
= 394 1033
imp 3860 89
all 3861
imp 3862 89
= 394 3809
imp 3864 89
all 3865
imp 3866 89
mp 3832 1993 1993
intro 3868
intro 3869
mp 3834 1993 3870
intro 3871
dne 3872
mp 3829 1993 1993
intro 3874
intro 3875
mp 3831 3873 3876
intro 3877
dne 3878
spec 3828 17 3879
= 1789 1789
spec 3865 467 1993
refl 1789
law 3883
mp 3881 3882 3884
intro 3885
mp 3867 3880 3886
= 1794 1794
spec 3861 142 1993
refl 1794
law 3890
mp 3888 3889 3891
intro 3892
mp 3863 3887 3893
* 142 467
= 394 3895
imp 3896 89
all 3897
imp 3898 89
= 70 3895
imp 3900 89
all 3901
imp 3902 89
imp 402 1936
imp 1589 3904
imp 302 2555
imp 3561 3906
all 3907
spec 406 17 1993
spec 3908 5 3909
spec 3905 3602 3910
= 394 3294
imp 3912 89
all 3913
imp 3914 89
= 394 3818
imp 3916 89
all 3917
imp 3918 89
* 467 758
= 59 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 274
imp 3842 3925
= 70 3294
imp 3927 89
all 3928
imp 3929 89
all 3926
imp 3931 89
imp 3930 3932
= 70 3818
imp 3934 89
all 3935
imp 3936 89
imp 3933 89
imp 3938 89
imp 3937 3939
mp 3938 1993 1993
intro 3941
intro 3942
mp 3940 1993 3943
intro 3944
dne 3945
mp 3931 1993 1993
intro 3947
intro 3948
mp 3933 3946 3949
intro 3950
dne 3951
spec 3926 17 3952
mp 3919 3953 1993
mp 3915 3954 1993
mp 398 3911 3955
* 467 751
= 59 3957
imp 3958 89
all 3959
imp 3960 89
* 467 17
* 3962 1
= 3963 1529
imp 3964 89
all 3965
imp 3966 89
imp 302 3967
* 751 17
* 3969 1
* 751 5
= 3970 3971
imp 3972 89
all 3973
imp 3974 89
imp 302 3975
all 3976
spec 1760 127 1993
spec 3977 1 3978
spec 3968 142 3979
imp 2061 1779
imp 2483 3981
= 1531 751
imp 3983 89
all 3984
imp 3985 89
all 3982
imp 3987 89
imp 3986 3988
= 1531 758
imp 3990 89
all 3991
imp 3992 89
imp 3989 89
imp 3994 89
imp 3993 3995
mp 3994 1993 1993
intro 3997
intro 3998
mp 3996 1993 3999
intro 4000
dne 4001
mp 3987 1993 1993
intro 4003
intro 4004
mp 3989 4002 4005
intro 4006
dne 4007
spec 3982 1 4008
* 1562 1
= 4010 3818
imp 4011 89
all 4012
imp 4013 89
imp 1711 89
= 142 0
imp 4016 89
imp 3967 302
imp 4017 4018
= 467 0
imp 4020 89
imp 3975 302
imp 4021 4022
all 4023
spec 1766 127 1993
spec 4024 1 4025
spec 4019 751 4026
mp 4015 4027 1993
= 1 1562
refl 394
law 4030
subst 4029 394 5 1993 4031
mp 3937 1993 1993
intro 4033
intro 4034
mp 3940 1993 4035
intro 4036
dne 4037
subst 3842 5 394 4032 4038
mp 4014 4028 4039
mp 2061 4009 4040
= 4010 3294
imp 4042 89
all 4043
imp 4044 89
spec 4019 467 4026
mp 4015 4046 1993
mp 3930 1993 1993
intro 4048
intro 4049
mp 3933 3946 4050
intro 4051
dne 4052
subst 3924 5 394 4032 4053
mp 4045 4047 4054
mp 1779 4041 4055
mp 619 3980 4056
subst 3961 394 5 1993 4057
mp 3903 3956 4058
mp 3899 1993 4059
intro 4060
gen 4061
mp 401 3894 4062
intro 4063
dne 4064
mp 3859 1993 4065
intro 4066
gen 4067
mp 3837 3855 4068
intro 4069
dne 4070
mp 1803 1993 4071
intro 4072
= 1 1799
= 1193 0
subst 1462 5 0 1993 2758
spec 49 17 1993
subst 4075 0 5 4076 4077
refl 3630
law 4079
subst 4074 3630 0 4078 4080
spec 102 1 1993
subst 302 0 3630 4081 4082
mp 1803 1993 4083
intro 4084
mp 348 4073 4085
intro 4086
dne 4087
intro 4088
intro 4089
intro 4090
gen 4091
gen 4092
gen 4093
gen 4094
gen 4095
mp 1811 3808 4096
intro 4097
spec 396 1 1993
= 142 208
imp 4100 89
all 4101
spec 213 127 1993
mp 4015 4103 1993
= 163 17
* 163 208
= 4106 235
* 161 208
* 127 208
= 4108 4109
= 161 127
imp 4110 4111
* 1273 208
= 4113 236
= 1273 5
imp 4114 4115
all 4116
spec 244 163 1993
spec 4117 17 4118
spec 4112 1 4119
* 161 1
= 4121 394
* 161 467
= 4123 1
* 1658 5
* 467 142
* 4126 17
= 4127 1
* 1 467
= 1531 4129
spec 66 142 1993
spec 4130 17 4131
subst 4128 161 1794 4132 1993
* 5 3602
= 1 4127
* 3602 5
* 3895 17
= 4137 1
* 127 2976
* 142 1789
= 4140 1
* 1919 142
* 1794 1
* 17 1564
= 4143 4144
* 163 1
* 127 59
= 4146 4147
all 4148
spec 86 5 1993
spec 4149 127 4150
spec 4145 142 4151
* 163 142
= 4123 4129
* 1 142
= 1564 4155
spec 66 127 1993
spec 4156 5 4157
refl 4153
law 4159
subst 4154 163 1919 4158 4160
= 1 4123
* 142 70
= 4121 4163
* 1529 1
* 467 59
= 4165 4166
all 4167
spec 86 127 1993
spec 4168 5 4169
spec 4164 142 4170
subst 4162 4153 4139 4171 4160
subst 4141 4153 4142 4161 4172
subst 4141 4142 4134 4152 4173
* 127 1562
* 142 3962
= 4176 1564
spec 4130 5 4131
refl 4175
law 4179
subst 4177 1562 2976 4178 4180
* 3895 1
* 142 1531
= 4182 4183
spec 4168 142 4169
spec 4184 5 4185
subst 4138 4175 4139 4181 4186
subst 4138 4139 4134 4174 4187
= 4127 3542
spec 4130 127 4131
refl 4125
law 4191
subst 4189 1658 3602 4190 4192
subst 4128 4136 4134 4188 4193
subst 4135 4125 4134 4194 4192
subst 4124 4142 4134 4152 4161
subst 4124 4134 4125 4195 4196
subst 4124 4125 1794 4133 4197
subst 4122 142 208 1993 4198
mp 4107 4120 4199
mp 4105 1993 4200
intro 4201
gen 4202
mp 4102 4104 4203
intro 4204
dne 4205
mp 299 4099 4206
intro 4207
mp 398 1993 4208
intro 4209
gen 4210
mp 1756 1993 4211
intro 4212
dne 4213
intro 4214
intro 4215
gen 4216
gen 4217
gen 4218
mp 1767 4098 4219
intro 4220
* 1658 1
= 4222 161
imp 4223 89
all 4224
imp 4225 89
spec 4224 1 1993
= 4125 1
* 127 70
* 142 163
= 4230 1564
refl 4229
law 4232
subst 4231 70 5 1993 4233
* 1 1799
= 1 4230
= 4230 1
* 127 3542
* 142 1919
= 4239 1
* 1 600
* 5 1658
= 4242 59
spec 4156 17 4157
refl 4241
law 4245
subst 4243 600 1799 4244 4246
* 1193 17
* 2976 1
* 5 1564
= 4249 4250
spec 86 1 1993
spec 85 127 4252
spec 4251 17 4253
* 394 17
* 1562 127
= 4256 1193
spec 4156 1 4157
refl 4255
law 4259
subst 4257 394 1193 4258 4260
= 1 4256
* 142 59
= 4010 4263
spec 4168 1 4169
spec 4264 17 4265
subst 4262 4255 4238 4266 4260
subst 4240 4255 4248 4261 4267
subst 4240 4248 4241 4254 4268
subst 4240 4241 4235 4247 4269
subst 4231 70 3542 3748 4233
subst 4237 4238 4235 4270 4271
subst 4236 4229 4235 4272 4233
* 1799 1
= 4136 1
* 17 1193
= 4139 1
* 3542 127
* 1919 1
* 5 394
= 4279 4280
spec 85 17 4252
spec 4281 127 4282
* 70 127
= 4153 4155
refl 4284
law 4286
subst 4285 70 3542 3748 4287
= 1 4153
all 4264
spec 86 17 1993
spec 4290 1 4291
spec 4148 127 4292
subst 4289 4284 4276 4293 4287
subst 4277 4284 4278 4288 4294
subst 4277 4278 4235 4283 4295
* 17 394
= 4175 394
refl 4297
law 4299
subst 4298 394 1193 4258 4300
* 3602 1
* 127 1564
= 4302 4303
spec 4290 127 4291
spec 4304 1 4305
subst 4275 4297 4276 4301 4306
subst 4275 4276 4235 4296 4307
= 4125 64
refl 1753
law 4310
subst 4309 600 1799 4244 4311
subst 4228 4274 4235 4308 4312
subst 4228 4235 4229 4273 4313
subst 4228 4229 163 4234 4314
mp 1754 4227 4315
intro 4316
mp 4226 1993 4317
intro 4318
gen 4319
mp 301 1993 4320
intro 4321
dne 4322
intro 4323
gen 4324
gen 4325
gen 4326
mp 1761 4221 4327
intro 4328
= 25 17
imp 4330 89
all 4331
imp 4332 89
= 128 127
imp 4334 89
all 4335
imp 4336 89
imp 619 1481
all 4338
imp 4339 89
imp 266 4340
imp 4341 89
imp 4342 89
imp 278 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4337 4348
= 25 142
imp 4350 89
all 4351
imp 4352 89
imp 4353 1746
all 4354
spec 1749 5 1993
spec 4355 5 4356
spec 4349 1 4357
spec 107 5 1993
mp 4333 4358 4359
gen 4360
gen 4361
mp 1752 4329 4362
intro 4363
= 25 550
imp 4365 89
all 4366
imp 4367 89
imp 4368 1746
all 4369
all 4370
imp 1749 4371
all 4372
= 25 0
imp 4374 89
all 4375
imp 4376 89
imp 4377 1746
all 4378
all 4379
ind 1749
imp 274 1418
all 4382
imp 4383 89
imp 92 4384
imp 4385 89
imp 4386 89
imp 266 4387
imp 4388 89
spec 1744 1 1993
= 70 17
imp 4391 89
all 4392
imp 4393 89
imp 274 274
imp 266 4395
all 4396
imp 4397 89
imp 4394 4398
imp 4399 89
imp 4400 89
imp 302 4401
imp 4402 89
spec 1416 5 1993
mp 4377 4404 1993
subst 1462 5 0 4405 2758
spec 1426 1 1993
subst 4403 0 5 4406 4407
mp 4389 4390 4408
intro 4409
intro 4410
gen 4411
gen 4412
mp 4380 4381 4413
imp 1442 306
= 1445 17
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 666 4420
imp 4421 89
imp 736 4422
imp 4423 89
imp 4415 4424
imp 4425 89
imp 4426 89
all 4427
spec 1479 1 1993
spec 1478 5 4429
imp 1737 89
all 4431
imp 4432 89
imp 1615 89
all 4434
= 25 467
imp 4436 89
all 4437
imp 4438 89
imp 4439 1746
= 25 751
imp 4441 89
all 4442
imp 4443 89
imp 4444 1746
all 4445
spec 4446 1 1993
spec 4440 17 4447
= 7 797
imp 4449 89
all 4450
imp 4451 89
spec 530 1 1993
spec 529 127 4453
= 128 797
imp 4455 89
all 4456
imp 4457 89
imp 871 201
imp 1717 4459
= 901 17
imp 4461 89
all 4462
imp 4463 89
= 901 5
imp 4465 89
all 4466
imp 4467 89
imp 123 4468
imp 4464 4469
all 4470
spec 140 208 1993
spec 4471 17 4472
spec 4460 550 4473
mp 4423 1993 1993
intro 4475
intro 4476
mp 4425 1993 4477
intro 4478
dne 4479
= 0 17
imp 4481 89
= 2 127
imp 4483 89
all 4484
imp 4485 89
spec 2452 17 2453
spec 112 17 1993
mp 4486 4487 4488
subst 206 0 17 1993 2458
mp 1442 1993 4490
intro 4491
mp 4482 4489 4492
mp 736 4480 4493
mp 666 1993 1993
intro 4495
intro 4496
mp 4421 4494 4497
intro 4498
dne 4499
mp 666 4474 4500
mp 4458 4501 1993
mp 4452 4454 4502
mp 615 4448 4503
imp 1779 1599
all 4505
imp 4506 89
imp 278 4507
imp 4508 89
imp 4509 89
imp 619 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
spec 4513 1 1993
= 17 127
imp 4016 4517
+ 1531 127
= 4519 142
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 1657 4524
imp 4525 89
imp 2167 4526
imp 4527 89
imp 4518 4528
imp 4529 89
imp 1779 266
imp 278 4531
all 4532
imp 4533 89
imp 619 4534
imp 4535 89
imp 4536 89
imp 274 4537
imp 4538 89
imp 4539 4512
imp 4530 4540
= 5 142
imp 4020 4542
+ 2096 17
= 4544 467
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 919 4549
imp 4550 89
imp 2254 4551
imp 4552 89
imp 4543 4553
imp 4554 89
imp 2061 266
imp 274 4556
all 4557
imp 4558 89
imp 1779 4559
imp 4560 89
imp 4561 89
imp 266 4562
imp 4563 89
imp 2061 4531
all 4565
imp 4566 89
imp 619 4567
imp 4568 89
imp 4569 89
imp 1779 4570
imp 4571 89
imp 4564 4572
imp 4555 4573
all 4574
= 751 0
imp 4576 1712
= 353 758
imp 4578 89
all 4579
imp 4580 89
+ 3035 17
= 4582 127
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 1146 4587
imp 4588 89
imp 4581 4589
imp 4590 89
imp 4577 4591
imp 4592 89
imp 2483 266
imp 274 4594
all 4595
imp 4596 89
imp 2061 4597
imp 4598 89
imp 4599 89
imp 266 4600
imp 4601 89
imp 2483 1490
all 4603
imp 4604 89
imp 274 4605
imp 4606 89
imp 4607 89
imp 2061 4608
imp 4609 89
imp 4602 4610
imp 4593 4611
all 4612
all 4613
spec 1742 127 1993
spec 4614 17 4615
spec 4575 5 4616
spec 4541 1 4617
mp 1729 4618 1993
mp 1615 4619 1993
mp 1737 4516 4620
intro 4621
mp 4515 1993 4622
intro 4623
gen 4624
mp 4435 4504 4625
intro 4626
dne 4627
mp 4433 1993 4628
intro 4629
gen 4630
mp 4428 4430 4631
intro 4632
dne 4633
mp 1746 1993 4634
intro 4635
subst 4403 0 5 4076 4407
mp 4389 4390 4637
intro 4638
mp 1746 1993 4639
intro 4640
mp 348 4636 4641
intro 4642
dne 4643
intro 4644
gen 4645
gen 4646
intro 4647
gen 4648
mp 4373 4414 4649
mp 1750 4364 4650
intro 4651
imp 619 4531
all 4653
imp 4654 89
imp 619 4655
imp 4656 89
imp 4657 89
imp 278 4658
imp 4659 89
imp 4660 4512
imp 1779 1481
all 4662
imp 4663 89
imp 266 4664
imp 4665 89
imp 4666 89
imp 619 4667
imp 4668 89
imp 274 4531
all 4670
imp 4671 89
imp 619 4672
imp 4673 89
imp 4674 89
imp 266 4675
imp 4676 89
imp 4669 4677
all 4678
spec 1501 17 1993
spec 4679 127 4680
spec 4661 1 4681
+ 142 1531
= 1540 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
+ 142 3971
+ 467 2096
= 4691 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4539 4660
imp 4699 4700
* 758 5
+ 467 4702
+ 127 3035
= 4703 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 619 4556
all 4712
imp 4713 89
imp 1779 4714
imp 4715 89
imp 4716 89
imp 278 4717
imp 4718 89
imp 4719 4564
imp 4711 4720
all 4721
* 926 5
+ 142 4723
* 926 1
+ 127 4725
= 4724 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 278 4594
all 4734
imp 4735 89
imp 2061 4736
imp 4737 89
imp 4738 89
imp 274 4739
imp 4740 89
imp 4741 4602
imp 4733 4742
all 4743
all 4744
spec 1620 127 1993
spec 4745 5 4746
spec 4722 17 4747
spec 4701 1 4748
imp 4016 1443
+ 1531 5
= 4751 142
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 1667 4756
imp 4757 89
imp 2167 4758
imp 4759 89
imp 4750 4760
imp 4761 89
+ 17 3971
= 4763 4692
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4762 4770
imp 347 3504
= 1464 467
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 249 4777
imp 4778 89
imp 512 4779
imp 4780 89
imp 4772 4781
imp 4782 89
+ 751 394
= 1517 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4783 4791
all 4792
spec 1709 17 1993
spec 4793 127 4794
spec 4771 5 4795
mp 1729 4796 1993
mp 4690 4749 4797
mp 1615 4798 1993
mp 1607 4682 4799
intro 4800
intro 4801
gen 4802
gen 4803
gen 4804
gen 4805
mp 1743 4652 4806
intro 4807
imp 1442 206
+ 163 1
= 4810 142
imp 4811 89
imp 1626 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 736 4817
imp 4818 89
imp 4809 4819
imp 4820 89
imp 4821 89
all 4822
= 1428 467
imp 4824 89
imp 666 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 512 4830
imp 4831 89
imp 1644 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
spec 1652 17 1993
spec 4837 5 4838
+ 467 1564
= 1563 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
spec 4845 1 1993
+ 5 70
* 17 0
+ 127 4850
= 4849 4851
spec 1701 0 1993
= 1517 1
+ 163 17
= 4855 1
* 127 0
+ 142 4857
= 1 4858
= 4858 1
+ 127 0
add0 127
law 4862
= 4858 143
mul0 17
law 4865
refl 4851
law 4867
subst 4864 4850 0 4866 4868
subst 4860 4861 127 4863 4869
subst 4859 4851 127 4870 4868
= 5 127
imp 1442 4872
+ 394 17
= 4874 142
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 976 4879
imp 4880 89
imp 736 4881
imp 4882 89
imp 4873 4883
imp 4884 89
imp 1711 347
= 162 467
imp 4887 89
imp 1667 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 611 4893
imp 4894 89
imp 4886 4895
imp 4896 89
imp 1711 3504
+ 1564 5
= 4899 467
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 1626 4904
imp 4905 89
imp 611 4906
imp 4907 89
imp 4898 4908
imp 4909 89
imp 4910 4811
imp 4897 4911
imp 4016 347
= 7 751
imp 4914 89
all 4915
imp 4916 89
+ 3962 1
= 4918 751
imp 4919 89
imp 4917 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 2167 4925
imp 4926 89
imp 4913 4927
imp 4928 89
imp 4016 2990
= 4751 751
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 1667 4935
imp 4936 89
imp 2167 4937
imp 4938 89
imp 4930 4939
imp 4940 89
imp 4941 1669
imp 4929 4942
all 4943
= 1627 758
imp 4945 89
imp 1626 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 736 4951
imp 4952 89
imp 1622 4953
imp 4954 89
imp 1442 3001
= 1445 758
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 666 4961
imp 4962 89
imp 736 4963
imp 4964 89
imp 4956 4965
imp 4966 89
= 1428 751
imp 4967 4968
imp 4955 4969
all 4970
all 4971
spec 1697 127 1993
spec 4972 17 4973
spec 4944 1 4974
spec 4912 5 4975
mp 4821 4976 1993
mp 4885 4977 1993
subst 4856 127 4851 4871 4978
+ 3542 5
= 1 4855
= 4855 42
refl 1464
law 4983
subst 4982 70 3542 3748 4984
subst 4981 1464 4980 4985 4984
+ 5 3542
= 25 42
spec 15 5 1993
spec 4988 3542 4989
= 1517 25
refl 4849
law 4992
subst 4991 70 3542 3748 4993
subst 4854 4987 4980 4990 4994
subst 4854 4980 1464 4986 4995
subst 4854 1464 4851 4979 4996
mp 4852 4853 4997
intro 4998
mp 1703 4848 4999
intro 5000
mp 4847 1993 5001
intro 5002
gen 5003
mp 4823 4839 5004
intro 5005
dne 5006
intro 5007
gen 5008
gen 5009
gen 5010
mp 1710 4808 5011
intro 5012
imp 1711 1442
+ 1658 1
= 5015 467
imp 5016 89
imp 1667 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 611 5022
imp 5023 89
imp 5014 5024
imp 5025 89
imp 4910 1631
imp 5026 5027
imp 611 5028
imp 4941 1672
imp 4929 5030
imp 2167 5031
all 5032
imp 4968 89
imp 666 5034
imp 5035 89
imp 4967 5036
imp 4955 5037
imp 736 5038
all 5039
all 5040
spec 1691 127 1993
spec 5041 17 5042
spec 5033 5 5043
spec 5029 1 5044
mp 736 5045 4493
mp 1638 5046 1993
mp 1456 5047 1993
mp 1429 1993 1993
intro 5049
intro 5050
mp 1431 5048 5051
intro 5052
dne 5053
mp 1429 1993 5054
intro 5055
= 688 1
mp 1444 1993 1993
intro 5058
intro 5059
mp 1455 1993 5060
intro 5061
dne 5062
mp 1442 5063 1993
spec 3 1 1993
= 688 13
= 600 1
* 0 5
spec 49 5 1993
= 600 3542
subst 5070 17 0 1993 3640
subst 5067 5068 0 5069 5071
refl 1428
law 5073
subst 5066 69 0 5072 5074
subst 5057 2 1 5065 5075
subst 5057 1 127 5064 5076
mp 1429 1993 5077
intro 5078
mp 1762 5056 5079
intro 5080
dne 5081
intro 5082
intro 5083
gen 5084
gen 5085
gen 5086
gen 5087
mp 1698 5013 5088
intro 5089
mp 1635 1993 1993
intro 5091
intro 5092
mp 1637 1993 5093
intro 5094
dne 5095
mp 736 5096 1993
= 688 142
imp 5098 89
imp 1717 5099
imp 5100 89
= 1718 467
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 1717 5106
imp 5107 89
imp 1657 5103
imp 5109 89
+ 4126 1
= 5111 751
imp 5112 89
imp 4917 5113
imp 5114 89
imp 1712 89
imp 2661 5116
+ 1658 5
= 5118 467
imp 5119 89
imp 750 5120
imp 5121 89
= 901 751
imp 5123 89
all 5124
imp 5125 89
+ 4126 17
= 5127 751
imp 5128 89
imp 5126 5129
imp 5130 89
+ 1529 1
= 5132 751
imp 5133 89
imp 4917 5134
imp 5135 89
= 142 5
imp 5137 1675
imp 5138 89
imp 5136 5139
imp 5131 5140
= 798 758
imp 5142 89
all 5143
imp 5144 89
* 751 467
+ 5146 127
= 5147 758
imp 5148 89
imp 5145 5149
imp 5150 89
= 7 758
imp 5152 89
all 5153
imp 5154 89
+ 3971 1
= 5156 758
imp 5157 89
imp 5155 5158
imp 5159 89
= 467 5
imp 2661 89
imp 5161 5162
imp 5163 89
imp 5160 5164
imp 5151 5165
all 5166
= 901 926
imp 5168 89
all 5169
imp 5170 89
* 758 751
+ 5172 17
= 5173 926
imp 5174 89
imp 5171 5175
imp 5176 89
= 7 926
imp 5178 89
all 5179
imp 5180 89
+ 4702 1
= 5182 926
imp 5183 89
imp 5181 5184
imp 5185 89
= 751 5
imp 5187 1675
imp 5188 89
imp 5186 5189
imp 5177 5190
all 5191
all 5192
= 901 959
imp 5194 89
all 5195
imp 5196 89
* 926 127
+ 5198 17
= 5199 959
imp 5200 89
imp 5197 5201
imp 5202 89
= 7 959
imp 5204 89
all 5205
imp 5206 89
+ 4723 1
= 5208 959
imp 5209 89
imp 5207 5210
imp 5211 89
imp 5212 1677
imp 5203 5213
all 5214
all 5215
all 5216
= 1659 2168
imp 5218 89
imp 1657 5219
imp 5220 89
= 1668 2168
imp 5222 89
imp 1667 5223
imp 5224 89
imp 5225 1677
imp 5221 5226
all 5227
all 5228
all 5229
all 5230
spec 1684 467 1993
spec 5231 142 5232
spec 5217 127 5233
spec 5193 5 5234
spec 5167 1 5235
spec 5141 17 5236
mp 5122 5237 1993
mp 5110 5238 1993
mp 1712 1993 1993
intro 5240
intro 5241
mp 5117 5239 5242
intro 5243
dne 5244
subst 5115 5 17 5245 1993
intro 5246
mp 1657 1993 1993
mp 5102 5248 1993
intro 5249
mp 5110 5247 5250
mp 1663 1993 5251
intro 5252
gen 5253
mp 5104 1993 5254
intro 5255
dne 5256
intro 5257
mp 5105 1993 1993
intro 5259
intro 5260
mp 5107 1993 5261
intro 5262
dne 5263
mp 5105 5258 5264
intro 5265
mp 1717 1993 1993
intro 5267
intro 5268
mp 5107 1993 5269
intro 5270
dne 5271
mp 1717 5266 5272
intro 5273
imp 1711 4542
imp 611 5108
imp 5276 89
imp 5275 5277
mp 5276 1993 1993
intro 5279
intro 5280
mp 5278 1993 5281
intro 5282
dne 5283
mp 611 5284 1993
mp 5108 5274 5285
intro 5286
mp 1628 1993 1993
intro 5288
intro 5289
mp 1630 1993 5290
intro 5291
dne 5292
mp 1628 5287 5293
intro 5294
mp 1626 1993 1993
intro 5296
intro 5297
mp 1630 1993 5298
intro 5299
dne 5300
mp 1626 5295 5301
intro 5302
mp 1631 5303 1993
mp 5101 1993 5304
intro 5305
gen 5306
mp 1633 5097 5307
intro 5308
dne 5309
intro 5310
intro 5311
intro 5312
gen 5313
gen 5314
gen 5315
gen 5316
mp 1692 5090 5317
intro 5318
= 467 208
imp 5320 89
all 5321
spec 589 142 1993
= 353 550
imp 5324 89
all 5325
imp 5326 89
= 353 797
imp 5328 89
all 5329
imp 5330 89
= 798 5
imp 5332 89
all 5333
imp 5334 89
imp 5335 357
imp 5331 5336
imp 123 357
imp 512 5338
all 5339
spec 140 51 1993
spec 5340 183 5341
spec 5337 142 5342
imp 112 507
spec 190 0 1993
spec 5344 17 5345
mp 4486 5346 4488
mp 5327 5343 5347
intro 5248
intro 5349
mp 1662 1993 5350
intro 5351
dne 5352
mp 1657 5348 5353
mp 2167 5323 5354
= 142 17
imp 1673 89
imp 5356 5357
imp 5358 89
= 798 6
imp 5360 89
all 5361
imp 5362 89
* 208 142
+ 5364 127
= 5365 751
imp 5366 89
imp 5363 5367
imp 5368 89
* 208 17
+ 5370 5
= 5371 751
imp 5372 89
imp 188 5373
imp 5374 89
= 128 467
imp 5376 89
all 5377
imp 5378 89
+ 467 1
= 5380 127
imp 5381 89
all 5382
imp 5383 89
+ 751 1
= 5385 5
imp 5386 89
all 5387
imp 5388 89
= 8 751
imp 5390 89
all 5391
imp 5392 89
= 467 1
imp 5393 5394
imp 5389 5395
spec 229 142 1993
spec 5396 17 5397
= 901 183
imp 5399 89
all 5400
imp 5401 89
* 6 127
+ 5403 17
= 5404 758
+ 58 142
= 5406 758
imp 5407 615
imp 5405 5408
imp 5402 5409
= 798 550
imp 5411 89
all 5412
imp 5413 89
* 183 5
+ 5415 127
= 5416 926
* 183 1
+ 5418 467
= 5419 926
imp 5420 219
imp 5417 5421
imp 5414 5422
all 5423
= 2111 797
imp 5425 89
all 5426
imp 5427 89
+ 1963 142
= 5429 959
= 823 959
imp 5431 219
imp 5430 5432
imp 5428 5433
all 5434
all 5435
= 805 2168
= 808 2168
imp 5438 219
imp 5437 5439
imp 803 5440
all 5441
all 5442
all 5443
= 805 2255
= 808 2255
imp 5446 219
imp 5445 5447
imp 803 5448
all 5449
all 5450
all 5451
all 5452
spec 817 751 1993
spec 5453 1 5454
spec 5444 5 5455
spec 5436 127 5456
spec 5424 17 5457
spec 5410 142 5458
mp 188 5459 1993
mp 5372 5460 1993
mp 5366 5461 1993
mp 5384 5398 5462
= 2111 183
imp 5464 89
all 5465
imp 5466 89
* 6 467
+ 5468 142
= 5469 758
+ 58 17
= 5471 758
imp 5472 5393
imp 5470 5473
imp 5467 5474
= 2625 550
imp 5476 89
all 5477
imp 5478 89
+ 5415 467
= 5480 926
+ 5418 127
= 5482 926
imp 5483 219
imp 5481 5484
imp 5479 5485
all 5486
= 2139 797
imp 5488 89
all 5489
imp 5490 89
+ 1963 751
= 5492 959
imp 5493 5432
imp 5491 5494
all 5495
all 5496
spec 5444 127 5455
spec 5497 5 5498
spec 5487 142 5499
spec 5475 17 5500
mp 5363 5501 1993
mp 5366 5502 1993
mp 5372 5503 1993
mp 5379 5463 5504
mp 5356 1993 5505
+ 5364 5
= 5365 5507
+ 1 142
= 5509 42
imp 5510 5356
+ 1 467
= 5512 13
imp 5513 5161
all 5514
spec 46 127 1993
spec 5515 5 5516
spec 5511 5364 5517
= 5469 1
= 758 1
= 5404 5471
refl 142
law 5522
subst 2990 142 17 5505 5523
refl 5371
law 5525
subst 5521 17 142 5524 5526
= 1 5404
subst 5528 5371 751 1993 5526
subst 5520 5371 5507 5527 5529
subst 5519 751 5507 5530 1993
mp 5508 5518 5531
mp 1673 5506 5532
intro 5533
intro 5534
mp 5372 1993 1993
intro 5536
intro 5537
mp 5374 1993 5538
intro 5539
dne 5540
mp 5372 5535 5541
intro 5542
mp 188 1993 1993
intro 5544
intro 5545
mp 5374 1993 5546
intro 5547
dne 5548
mp 188 5543 5549
intro 5550
+ 1193 17
= 5552 758
imp 5553 89
imp 4468 5554
imp 5555 89
subst 5556 467 208 1993 1993
mp 5375 5551 5557
intro 5558
mp 5366 1993 1993
intro 5560
intro 5561
mp 5368 1993 5562
intro 5563
dne 5564
mp 5366 5559 5565
intro 5566
mp 5363 1993 1993
intro 5568
intro 5569
mp 5368 1993 5570
intro 5571
dne 5572
mp 5363 5567 5573
intro 5574
= 2111 5
imp 5576 89
all 5577
imp 5578 89
+ 4129 142
= 5580 758
imp 5581 89
imp 5579 5582
imp 5583 89
subst 5584 467 208 1993 1993
mp 5369 5575 5585
mp 5359 1993 5586
intro 5587
gen 5588
mp 5322 5355 5589
intro 5590
dne 5591
intro 5592
intro 5593
gen 5594
gen 5595
gen 5596
gen 5597
gen 5598
gen 5599
mp 1685 5319 5600
intro 5601
= 1428 142
imp 5603 89
imp 666 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 357 5612
spec 1440 5 1993
spec 5613 1 5614
spec 2452 1 2453
spec 112 1 1993
mp 112 5616 5617
subst 206 0 1 1993 2458
mp 206 1993 5619
intro 5620
mp 2450 5618 5621
mp 357 5615 5622
imp 4823 89
imp 1711 206
imp 1672 89
all 5626
imp 5627 89
imp 611 5628
imp 5629 89
imp 5625 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
spec 5633 5 1993
imp 1631 5026
imp 1672 4929
all 5638
imp 5036 4955
all 5640
all 5641
spec 1642 127 1993
spec 5642 17 5643
spec 5639 5 5644
spec 5637 1 5645
mp 1432 5646 1993
mp 1638 5636 5647
intro 5648
mp 5635 1993 5649
intro 5650
gen 5651
mp 1434 1993 5652
intro 5653
dne 5654
mp 5624 1993 5655
intro 5656
gen 5657
mp 1437 5623 5658
intro 5659
dne 5660
mp 1651 1993 5661
intro 5662
= 0 0
imp 206 5664
* 5 0
+ 5666 1
= 5667 17
imp 5668 89
imp 249 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 357 5674
imp 5675 89
imp 5665 5676
imp 5677 89
spec 1649 0 1993
intro 2458
mp 5665 1993 5680
imp 357 2450
spec 204 0 1993
spec 5682 1 5683
mp 357 5684 1993
subst 306 1 0 1993 2769
mp 2449 5685 5686
intro 5687
dne 5688
intro 5689
mp 5675 5681 5690
intro 5691
mp 5678 5679 5692
intro 5693
mp 1651 1993 5694
intro 5695
mp 207 5663 5696
intro 5697
dne 5698
gen 5699
gen 5700
mp 1653 5602 5701
intro 5702
spec 5682 17 5683
= 353 183
imp 5705 89
all 5706
imp 5707 89
imp 201 357
imp 5708 5709
spec 5340 208 5341
spec 5710 17 5711
spec 5344 1 5345
mp 112 5713 5617
mp 507 5712 5714
mp 1431 1993 4497
intro 5716
dne 5717
mp 666 5715 5718
mp 736 5704 5719
refl 17
law 5721
subst 1443 17 0 1993 5722
mp 4481 5720 5723
intro 5724
dne 5725
intro 5726
mp 1622 1993 5727
spec 1632 1 1993
mp 1432 5729 1993
intro 5730
intro 5731
mp 1635 5728 5732
intro 5733
intro 5734
gen 5735
gen 5736
gen 5737
gen 5738
mp 1643 5703 5739
intro 5740
+ 127 69
+ 0 70
= 5742 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
spec 1527 1 1993
spec 1526 5 5751
+ 142 69
= 5753 5743
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
+ 142 70
= 5742 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
+ 142 163
+ 467 394
= 5769 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
+ 467 163
+ 17 394
= 5778 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
= 5769 5779
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5786 5793
imp 5777 5794
+ 467 1562
= 5796 1574
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
= 5796 1565
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 1572 5810
imp 5803 5811
all 5812
spec 1560 1 1993
spec 1559 5 5814
spec 5813 17 5815
spec 5795 0 5816
+ 127 70
= 5753 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
= 1517 5770
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5786 5832
spec 1584 1 1993
spec 1583 17 5834
spec 5833 5 5835
+ 467 3971
+ 17 2096
= 5837 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 5786
imp 2476 5846
+ 127 4702
+ 17 3035
= 5848 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 1572
imp 2528 5857
all 5858
spec 1594 1 1993
spec 1593 127 5860
spec 5859 17 5861
spec 5847 5 5862
mp 1604 1993 1993
intro 5864
intro 5865
mp 1606 1993 5866
intro 5867
dne 5868
mp 278 1993 1993
intro 5870
intro 5871
mp 1603 5869 5872
intro 5873
dne 5874
mp 278 5863 5875
mp 1539 5876 1993
mp 5825 5836 5877
mp 5768 5817 5878
spec 1597 1 1993
spec 1596 17 5880
mp 274 1993 1993
intro 5882
intro 5883
mp 1606 1993 5884
intro 5885
dne 5886
mp 274 5881 5887
mp 5760 5879 5888
mp 5750 5752 5889
mp 266 1993 5890
mp 278 1993 5875
imp 1779 274
imp 619 5893
all 5894
imp 5895 89
imp 2476 5896
imp 5897 89
imp 5898 89
imp 3762 5899
mp 5898 1993 1993
intro 5901
intro 5902
mp 5900 1993 5903
intro 5904
dne 5905
mp 5895 1993 1993
intro 5907
intro 5908
mp 5897 5906 5909
intro 5910
dne 5911
spec 5894 1 5912
+ 467 69
= 5914 5743
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
spec 1526 127 5751
= 5914 5761
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
+ 751 163
= 5930 5770
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
= 5930 5779
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5786 5944
imp 5937 5945
+ 758 1562
= 5947 1574
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
= 5947 1565
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 1572 5961
imp 5954 5962
all 5963
spec 1559 127 5814
spec 5964 17 5965
spec 5946 0 5966
+ 467 70
= 5753 5968
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
spec 5833 127 5835
= 4703 5849
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 5786
imp 2095 5984
= 394 758
imp 5986 89
all 5987
imp 5988 89
+ 127 4723
+ 17 4725
= 5990 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 1572
imp 5989 5999
all 6000
spec 1593 142 5860
spec 6001 17 6002
spec 5985 127 6003
mp 619 6004 1993
+ 142 2096
= 5837 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
+ 751 4702
= 6014 5849
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
+ 17 4702
+ 751 3035
= 6022 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6021 6030
+ 17 4723
= 6032 4726
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 5998 6039
all 6040
spec 1584 142 1993
spec 6041 127 6042
spec 6031 17 6043
mp 6013 6044 1993
mp 4699 6005 6045
mp 5975 5976 6046
mp 5929 5967 6047
mp 274 5881 1993
mp 5760 6048 6049
mp 5921 5922 6050
mp 278 5913 6051
mp 619 6052 1993
intro 6053
intro 6054
gen 6055
mp 1609 5892 6056
intro 6057
mp 1612 5891 6058
intro 6059
intro 6060
intro 6061
gen 6062
gen 6063
gen 6064
gen 6065
mp 1621 5741 6066
intro 6067
+ 0 1564
= 1563 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
+ 17 4857
= 6077 1518
imp 6078 89
all 6079
imp 6080 89
spec 6074 0 1993
+ 5 4850
= 6083 5743
spec 6079 1 1993
= 6077 1
= 163 1
+ 0 163
= 1 6088
= 6088 1
+ 0 3542
spec 3 3542 1993
= 6088 2
refl 5743
law 6094
subst 6093 70 3542 3748 6095
subst 6090 6091 3542 6092 6096
subst 6089 5743 3542 6097 6095
subst 6087 3542 5743 6098 3748
subst 3747 70 5 1993 3750
subst 1674 70 5743 6099 6100
+ 5 0
add0 5
law 6103
= 6077 25
refl 6083
law 6106
subst 6105 4850 0 4866 6107
subst 6086 6102 5 6104 6108
subst 6086 5 5743 6101 6109
mp 6084 6085 6110
intro 6111
mp 6081 6082 6112
intro 6113
mp 6076 1993 6114
intro 6115
gen 6116
mp 301 1993 6117
intro 6118
dne 6119
intro 6120
gen 6121
gen 6122
mp 1598 6068 6123
intro 6124
+ 127 2096
= 4691 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
+ 142 3035
= 4703 6134
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
+ 751 4723
+ 467 4725
= 6142 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
* 758 600
+ 467 6151
= 6152 6134
imp 6153 89
all 6154
imp 6155 89
spec 6148 69 1993
* 751 69
+ 142 6158
* 751 70
+ 127 6160
= 6159 6161
spec 6154 70 1993
= 6152 1
* 3969 5
+ 142 6165
* 758 127
* 6167 17
+ 467 6168
= 6169 1
+ 467 3969
= 6171 1
= 4691 1
+ 127 3970
* 6167 5
+ 142 6175
= 6176 1
* 17 751
* 1 6178
+ 6179 127
* 758 163
+ 142 6181
= 1 6182
= 6182 1
+ 127 6179
= 143 5509
spec 15 127 1993
spec 6186 6179 6187
= 6182 143
= 6181 1
* 751 3542
* 758 1919
= 6192 1
* 1 3969
* 5 6167
= 6195 59
* 1 758
= 3035 6197
spec 66 751 1993
spec 6198 17 6199
refl 6194
law 6201
subst 6196 3969 6178 6200 6202
* 1 751
* 6204 17
* 994 1
* 5 3035
= 6206 6207
spec 85 751 4252
spec 6208 17 6209
* 2096 17
* 4702 127
= 6212 1193
spec 6198 1 6199
refl 6211
law 6215
subst 6213 2096 6204 6214 6216
= 1 6212
* 4702 1
* 758 59
= 6219 6220
* 4723 1
* 926 59
= 6222 6223
all 6224
spec 86 751 1993
spec 6225 1 6226
spec 6221 17 6227
subst 6218 6211 6191 6228 6216
subst 6193 6211 6205 6217 6229
subst 6193 6205 6194 6210 6230
subst 6193 6194 6179 6203 6231
= 6181 3035
refl 6160
law 6234
subst 6233 70 3542 3748 6235
subst 6190 6191 6179 6232 6236
refl 6161
law 6238
subst 6189 6160 6179 6237 6239
subst 6184 6185 6180 6188 6240
subst 6183 6161 6180 6241 6239
= 6176 143
= 6175 1
* 6178 1
* 3394 5
= 6246 1
* 17 6204
* 127 994
= 6249 1
* 3542 751
spec 4281 751 4282
* 70 751
* 163 758
= 6254 6197
refl 6253
law 6256
subst 6255 70 3542 3748 6257
= 1 6254
spec 4148 751 4292
subst 6259 6253 6248 6260 6257
subst 6250 6253 6251 6258 6261
subst 6250 6251 6179 6252 6262
* 17 2096
* 127 4702
= 6265 394
refl 6264
law 6267
subst 6266 2096 6204 6214 6268
* 3394 1
* 127 3035
= 6270 6271
spec 4290 751 4291
spec 6272 1 6273
subst 6247 6264 6248 6269 6274
subst 6247 6248 6179 6263 6275
= 6175 64
refl 3970
law 6278
subst 6277 3969 6178 6200 6279
subst 6244 6245 6179 6276 6280
refl 6174
law 6282
subst 6243 3970 6179 6281 6283
subst 6177 6185 6180 6188 6284
subst 6177 6180 6161 6242 6285
+ 142 64
= 4691 6287
= 1 6167
refl 3969
law 6290
subst 6289 3969 467 1993 6291
refl 1532
law 6293
subst 6288 467 3969 6292 6294
subst 6173 6174 6161 6286 6295
subst 6172 1532 6161 6296 1993
+ 467 3542
= 6169 6298
refl 6166
law 6300
subst 6299 3969 467 1993 6301
subst 6170 1530 6161 6297 6302
* 5 6178
+ 6304 142
= 1 6169
+ 142 6304
= 5380 5512
spec 15 142 1993
spec 6308 6304 6309
= 6169 5380
= 6168 1
* 6178 5
* 3394 17
= 6314 1
* 17 1073
* 17 758
* 127 6317
= 6318 1
* 3630 751
= 4274 4297
spec 4149 17 4150
spec 6321 751 6322
* 69 751
* 600 758
= 6325 6197
refl 6324
law 6327
subst 6326 69 3630 3633 6328
= 1 6325
= 1753 4229
spec 4290 5 4291
spec 6331 751 6332
subst 6330 6324 6316 6333 6328
subst 6319 6324 6320 6329 6334
subst 6319 6320 6304 6323 6335
* 17 3971
* 758 17
* 127 6338
= 6339 394
spec 6198 5 6199
refl 6337
law 6342
subst 6340 3971 1073 6341 6343
spec 6272 5 6273
subst 6315 6337 6316 6344 6345
subst 6315 6316 6304 6336 6346
= 6168 3542
refl 6165
law 6349
subst 6348 3969 6178 6200 6350
subst 6312 6313 6304 6347 6351
subst 6311 6165 6304 6352 6301
subst 6170 6307 6305 6310 6353
subst 6306 6166 6305 6354 6301
= 6152 5380
= 6151 1
* 751 3630
* 758 1799
= 6359 1
* 5 3969
* 17 6167
= 6362 70
refl 6361
law 6364
subst 6363 3969 6178 6200 6365
* 1073 17
* 6317 1
* 17 3035
= 6368 6369
spec 4149 751 4150
spec 6370 17 6371
* 3971 17
* 6338 127
= 6374 1193
refl 6373
law 6376
subst 6375 3971 1073 6341 6377
= 1 6374
* 6338 1
* 758 70
= 6380 6381
spec 6225 5 6226
spec 6382 17 6383
subst 6379 6373 6358 6384 6377
subst 6360 6373 6367 6378 6385
subst 6360 6367 6361 6372 6386
subst 6360 6361 6304 6366 6387
= 6151 3035
refl 6158
law 6390
subst 6389 69 3630 3633 6391
subst 6357 6358 6304 6388 6392
refl 6159
law 6394
subst 6356 6158 6304 6393 6395
subst 6164 6307 6305 6310 6396
subst 6164 6305 6166 6355 6397
subst 6164 6166 6161 6303 6398
mp 6162 6163 6399
intro 6400
mp 6156 6157 6401
intro 6402
mp 6150 1993 6403
intro 6404
gen 6405
mp 1535 1993 6406
intro 6407
dne 6408
mp 6141 1993 6409
intro 6410
gen 6411
mp 1538 1993 6412
intro 6413
dne 6414
mp 6133 1993 6415
intro 6416
gen 6417
mp 1588 1993 6418
intro 6419
dne 6420
intro 6421
intro 6422
gen 6423
gen 6424
gen 6425
gen 6426
mp 1595 6125 6427
intro 6428
spec 4697 1 1993
= 1565 1563
spec 4685 5 1993
+ 142 3962
= 1 6433
refl 1563
law 6435
subst 6434 1563 1565 1993 6436
mp 6431 6432 6437
intro 6438
mp 4687 6430 6439
intro 6440
mp 4699 1993 6441
intro 6442
gen 6443
mp 1568 1993 6444
intro 6445
dne 6446
mp 4690 1993 6447
intro 6448
gen 6449
mp 1571 1993 6450
intro 6451
dne 6452
intro 6453
gen 6454
gen 6455
gen 6456
mp 1585 6429 6457
intro 6458
= 5837 6126
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
= 6014 6134
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
+ 758 4723
= 6474 6143
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
* 959 5
+ 926 6482
* 959 1
+ 751 6484
= 6483 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
* 926 148
+ 758 6493
= 6494 6143
imp 6495 89
all 6496
imp 6497 89
spec 6490 150 1993
* 758 150
+ 751 6500
* 758 25
+ 142 6502
= 6501 6503
spec 6496 25 1993
= 6494 1
+ 751 6167
+ 6507 4702
* 926 142
+ 758 6509
* 926 17
+ 6510 6511
= 6512 1
+ 467 6338
+ 6514 4702
+ 751 5198
+ 6516 6511
= 6517 1
+ 4703 6338
+ 751 6511
+ 6520 5198
= 6521 1
+ 6134 6338
+ 467 4723
+ 6524 5198
= 6525 1
+ 6317 142
+ 6197 6527
* 926 150
+ 467 6529
= 1 6530
= 6530 1
+ 6197 6317
+ 142 6533
+ 1147 3439
+ 467 6535
= 6536 1
+ 142 6317
+ 6197 6538
+ 467 3439
+ 1147 6540
+ 1147 1
= 6541 6542
spec 6308 6317 6309
refl 6539
law 6545
subst 6543 6538 6527 6544 6546
+ 467 6542
+ 1147 5380
= 6548 6549
+ 751 8
+ 5 5385
= 6551 6552
all 6553
spec 34 142 1993
spec 6554 6197 6555
spec 6550 6317 6556
subst 6537 6539 6528 6547 6557
= 6530 5380
= 6529 1
* 758 42
+ 5 127
* 926 6562
= 6563 1
+ 3035 6338
+ 4723 5198
= 6566 1
+ 6197 6338
+ 1147 5198
= 6569 6542
* 1 926
= 4725 6571
spec 66 758 1993
spec 6572 17 6573
refl 6568
law 6575
subst 6570 6338 6317 6574 6576
+ 1 5198
= 6566 6578
spec 6572 1 6573
refl 6565
law 6581
subst 6579 3035 6197 6580 6582
subst 6567 6568 6533 6577 6583
* 926 8
+ 4723 4725
= 6585 6586
* 959 8
+ 6482 6484
= 6588 6589
all 6590
spec 74 758 1993
spec 6591 1 6592
spec 6587 17 6593
subst 6564 6565 6533 6584 6594
= 6529 4725
+ 1 127
= 128 6597
spec 15 17 1993
spec 6598 1 6599
refl 6502
law 6601
subst 6596 25 42 6600 6602
subst 6560 6561 6533 6595 6603
refl 6503
law 6605
subst 6559 6502 6533 6604 6606
subst 6532 6534 6528 6558 6607
subst 6531 6503 6528 6608 6606
+ 6197 142
+ 6610 6317
+ 1147 467
+ 6612 3439
= 6613 1
+ 6612 1
= 6615 6549
* 17 959
+ 6617 5
+ 6618 1
+ 6617 8
= 6619 6620
all 6621
spec 23 6197 1993
spec 6622 142 6623
spec 6616 6317 6624
subst 6614 6539 6528 6547 6625
+ 6610 6338
+ 6612 5198
= 6628 6615
refl 6627
law 6630
subst 6629 6338 6317 6574 6631
= 6525 6578
= 6524 1
+ 142 6197
spec 6308 6197 6309
= 6524 5380
refl 6134
law 6638
subst 6637 3035 6197 6580 6639
subst 6634 6635 6610 6636 6640
refl 6523
law 6642
subst 6633 6134 6610 6641 6643
subst 6526 6627 6611 6632 6644
subst 6526 6611 6528 6626 6645
subst 6526 6528 6503 6609 6646
= 6521 6578
refl 6519
law 6649
subst 6648 4703 6134 1993 6650
subst 6522 6523 6503 6647 6651
+ 6317 467
+ 994 6653
= 1 6521
+ 994 467
+ 6656 6317
* 17 926
+ 6658 751
+ 6659 3439
= 6660 1
+ 467 6317
+ 994 6662
+ 751 3439
+ 6658 6664
+ 6658 1
= 6665 6666
+ 1 751
= 5385 6668
spec 15 467 1993
spec 6669 6317 6670
refl 6663
law 6672
subst 6667 6662 6653 6671 6673
+ 6659 1
+ 6658 5385
= 6675 6676
* 127 959
+ 6678 5
+ 6679 1
+ 6678 8
= 6680 6681
all 6682
spec 23 994 1993
spec 6683 467 6684
spec 6677 6317 6685
subst 6661 6663 6654 6674 6686
+ 6656 6338
+ 6659 5198
= 6689 6675
refl 6688
law 6691
subst 6690 6338 6317 6574 6692
= 6520 1
+ 467 994
spec 6669 994 6670
= 6520 5385
spec 6572 5 6573
refl 4703
law 6699
subst 6697 4702 994 6698 6700
subst 6694 6695 6656 6696 6701
subst 6648 4703 6656 6702 6650
subst 6522 6688 6657 6693 6703
subst 6522 6657 6654 6687 6704
subst 6655 6519 6654 6705 6650
+ 6653 994
+ 3439 751
+ 6708 6658
= 6709 1
+ 6317 6656
+ 3439 6666
+ 3439 1
+ 6658 6713
= 6712 6714
* 142 959
+ 6716 8
+ 6716 1
+ 5 6718
= 6717 6719
all 6720
spec 34 6317 1993
spec 6721 994 6722
spec 6715 467 6723
+ 6317 6695
+ 751 6658
+ 3439 6726
= 6727 6713
refl 6725
law 6729
subst 6728 6695 6656 6696 6730
+ 6708 1
+ 3439 5385
= 6732 6733
+ 6716 5
+ 6735 1
= 6736 6717
all 6737
spec 23 6317 1993
spec 6738 467 6739
spec 6734 994 6740
subst 6710 6725 6711 6731 6741
subst 6710 6711 6654 6724 6742
+ 6653 4702
+ 6708 6511
= 6745 6732
refl 6744
law 6747
subst 6746 4702 994 6698 6748
+ 1 6511
= 6517 6750
= 6516 1
= 6516 5385
refl 6514
law 6754
subst 6753 6338 6317 6574 6755
subst 6752 6662 6653 6671 6756
refl 6515
law 6758
subst 6751 6514 6653 6757 6759
subst 6518 6744 6707 6749 6760
subst 6518 6707 6654 6743 6761
subst 6518 6654 6519 6706 6762
subst 6518 6519 6503 6652 6763
= 6512 6750
refl 6508
law 6766
subst 6765 6507 6514 1993 6767
subst 6513 6515 6503 6764 6768
+ 3394 751
+ 994 6770
= 1 6512
+ 6770 994
* 142 926
+ 6774 758
+ 6775 6658
= 6776 1
+ 994 751
+ 3394 6778
+ 6774 6666
+ 6774 1
+ 6658 6781
= 6780 6782
* 467 959
+ 6784 8
+ 6784 1
+ 5 6786
= 6785 6787
all 6788
spec 34 3394 1993
spec 6789 994 6790
spec 6783 751 6791
+ 751 994
+ 3394 6793
+ 758 6658
+ 6774 6795
= 6796 6781
+ 758 1
+ 1 758
= 6798 6799
spec 15 751 1993
spec 6800 994 6801
refl 6794
law 6803
subst 6797 6793 6778 6802 6804
+ 6775 1
+ 6774 6798
= 6806 6807
+ 6784 5
+ 6809 1
= 6810 6785
all 6811
spec 23 3394 1993
spec 6812 751 6813
spec 6808 994 6814
subst 6777 6794 6779 6805 6815
subst 6777 6779 6771 6792 6816
+ 6770 4702
+ 6775 6511
= 6819 6806
refl 6818
law 6821
subst 6820 4702 994 6698 6822
= 6510 1
+ 751 3394
spec 6800 3394 6801
= 6510 6798
spec 6572 127 6573
refl 6507
law 6829
subst 6827 6167 3394 6828 6830
subst 6824 6825 6770 6826 6831
subst 6765 6507 6770 6832 6767
subst 6513 6818 6773 6823 6833
subst 6513 6773 6771 6817 6834
subst 6772 6508 6771 6835 6767
+ 994 3394
+ 751 6837
+ 6658 6774
+ 758 6839
= 6840 1
+ 994 6825
+ 758 6774
+ 6658 6843
= 6844 6666
refl 6842
law 6846
subst 6845 6825 6770 6826 6847
+ 758 6666
+ 6658 6798
= 6849 6850
+ 926 8
+ 926 1
+ 5 6853
= 6852 6854
all 6855
spec 34 751 1993
spec 6856 994 6857
spec 6851 3394 6858
subst 6841 6842 6771 6848 6859
= 6494 6798
= 6493 1
* 758 6562
+ 17 142
* 926 6864
= 6865 1
+ 4702 6167
+ 6511 6509
= 6868 1
+ 994 6167
+ 6658 6509
= 6871 6666
refl 6870
law 6873
subst 6872 6167 3394 6828 6874
+ 1 6509
= 6868 6876
refl 6867
law 6878
subst 6877 4702 994 6698 6879
subst 6869 6870 6837 6875 6880
* 926 25
+ 6511 4725
= 6882 6883
spec 6591 5 6592
spec 6884 127 6885
subst 6866 6867 6837 6881 6886
= 6493 4725
spec 6186 5 6187
refl 6500
law 6890
subst 6888 150 6562 6889 6891
subst 6862 6863 6837 6887 6892
refl 6501
law 6894
subst 6861 6500 6837 6893 6895
subst 6506 6838 6771 6860 6896
subst 6506 6771 6508 6836 6897
subst 6506 6508 6503 6769 6898
mp 6504 6505 6899
intro 6900
mp 6498 6499 6901
intro 6902
mp 6492 1993 6903
intro 6904
gen 6905
mp 6137 1993 6906
intro 6907
dne 6908
mp 6481 1993 6909
intro 6910
gen 6911
mp 6140 1993 6912
intro 6913
dne 6914
mp 6473 1993 6915
intro 6916
gen 6917
mp 1535 1993 6918
intro 6919
dne 6920
mp 6466 1993 6921
intro 6922
gen 6923
mp 1538 1993 6924
intro 6925
dne 6926
intro 6927
intro 6928
gen 6929
gen 6930
gen 6931
gen 6932
mp 1561 6459 6933
intro 6934
+ 127 161
= 1564 6936
imp 6937 89
all 6938
imp 6939 89
= 1564 161
imp 6941 89
all 6942
imp 6943 89
+ 142 5
= 1531 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 2973
imp 2555 6950
= 2096 18
imp 6952 89
all 6953
imp 6954 89
imp 6955 3015
imp 2100 6956
all 6957
spec 1515 127 1993
spec 6958 17 6959
spec 6951 163 6960
= 163 163
spec 6942 5 1993
refl 163
law 6964
mp 6962 6963 6965
intro 6966
mp 6944 6961 6967
= 394 1517
spec 6938 1 1993
= 1562 1
= 1 6936
refl 1517
law 6973
subst 6972 1517 1518 1993 6974
+ 0 1562
= 1 6976
= 6976 1
+ 0 1193
spec 3 1193 1993
= 6976 2
refl 1518
law 6982
subst 6981 394 1193 4258 6983
subst 6978 6979 1193 6980 6984
subst 6977 1518 1193 6985 6983
subst 6971 1193 1518 6986 4258
subst 6971 1518 1517 6975 6987
mp 6969 6970 6988
intro 6989
mp 6940 6968 6990
mp 1589 1993 6991
intro 6992
gen 6993
mp 1521 1993 6994
intro 6995
dne 6996
mp 398 1993 6997
intro 6998
gen 6999
mp 1524 1993 7000
intro 7001
dne 7002
intro 7003
gen 7004
gen 7005
mp 1528 6935 7006
intro 7007
+ 5 17
= 394 7009
imp 7010 89
all 7011
imp 7012 89
= 1564 18
imp 7014 89
all 7015
imp 7016 89
imp 7017 1936
imp 3552 7018
= 1531 18
imp 7020 89
all 7021
imp 7022 89
imp 7023 2555
imp 3561 7024
all 7025
spec 1510 17 1993
spec 7026 1 7027
spec 7019 5 7028
mp 402 7029 1993
spec 4988 1 4989
subst 1936 8 13 7031 1993
mp 7013 7030 7032
intro 7033
intro 7034
gen 7035
gen 7036
gen 7037
mp 1516 7008 7038
intro 7039
+ 127 17
= 1564 7041
imp 7042 89
all 7043
+ 142 127
+ 7045 1
= 7046 142
imp 7047 89
all 7048
imp 7049 89
spec 102 142 1993
subst 2100 0 17 5723 7051
intro 7052
= 128 0
imp 7054 89
all 7055
imp 7056 89
spec 1416 17 1993
+ 127 142
+ 7059 1
+ 0 142
= 7060 7061
imp 7062 89
all 7063
imp 7064 89
+ 6945 1
+ 0 5
= 7066 7067
imp 7068 89
all 7069
imp 7070 89
= 143 0
imp 7072 89
all 7073
imp 7074 89
imp 7071 7075
+ 718 1
= 7077 18
imp 7078 89
all 7079
imp 7080 89
= 5380 17
imp 7082 89
all 7083
imp 7084 89
imp 7081 7085
all 7086
spec 181 17 1993
spec 7087 0 7088
spec 7076 127 7089
= 7046 7061
imp 7091 89
all 7092
imp 7093 89
= 7060 7045
imp 7095 89
all 7096
imp 7097 89
+ 142 467
+ 7099 1
+ 467 142
= 7100 7101
imp 7102 89
all 7103
imp 7104 89
+ 7101 1
= 7106 5
imp 7107 89
all 7108
imp 7109 89
= 7100 5
imp 7111 89
all 7112
imp 7113 89
imp 7110 7114
imp 7105 7115
+ 0 127
+ 467 751
+ 7118 1
= 7119 17
imp 7120 89
all 7121
imp 7122 89
= 7119 5
imp 7124 89
all 7125
imp 7126 89
imp 123 7127
imp 7123 7128
all 7129
+ 17 127
spec 140 7131 1993
spec 7130 7041 7132
spec 7116 7117 7133
= 7131 7041
= 7059 1
imp 7136 7114
spec 125 7131 1993
spec 7137 7041 7138
= 1 7045
spec 6186 17 6187
refl 7041
law 7142
subst 7140 7041 7131 7141 7143
mp 7135 7139 7144
mp 7098 7134 7145
= 143 7061
imp 7147 89
all 7148
imp 7149 89
= 7106 467
imp 7151 89
all 7152
imp 7153 89
= 5380 5
imp 7155 89
all 7156
imp 7157 89
imp 7158 7110
imp 7154 7159
+ 751 467
+ 7161 1
= 7162 17
imp 7163 89
all 7164
imp 7165 89
= 7162 5
imp 7167 89
all 7168
imp 7169 89
imp 123 7170
imp 7166 7171
all 7172
spec 140 7041 1993
spec 7173 127 7174
spec 7160 7117 7175
mp 7050 7176 1993
= 127 7117
= 142 1
imp 7179 7158
spec 125 127 1993
spec 7180 7117 7181
= 1 7061
spec 3 127 1993
refl 7117
law 7185
subst 7183 7117 127 7184 7186
mp 7178 7182 7187
mp 7150 7177 7188
mp 7094 7146 7189
mp 7065 7090 7190
mp 7057 7058 7191
mp 1442 7053 7192
intro 7193
= 5132 142
imp 7195 89
all 7196
imp 7197 89
= 7046 1529
imp 7199 89
all 7200
imp 7201 89
= 7106 3969
imp 7203 89
all 7204
imp 7205 89
+ 3969 1
= 7207 5
imp 7208 89
all 7209
imp 7210 89
imp 7211 7110
imp 7206 7212
spec 7173 1564 7174
spec 7213 127 7214
= 7041 1564
= 7045 1
imp 7217 7110
spec 125 7041 1993
spec 7218 1564 7219
= 1 1529
refl 1564
law 7222
subst 7221 1564 7041 1993 7223
mp 7216 7220 7224
mp 7202 7215 7225
= 4918 142
imp 7227 89
all 7228
imp 7229 89
= 5132 3962
imp 7231 89
all 7232
imp 7233 89
* 751 127
= 7207 7235
imp 7236 89
all 7237
imp 7238 89
+ 7235 1
= 7240 5
imp 7241 89
all 7242
imp 7243 89
imp 7244 7211
imp 7239 7245
+ 6167 1
= 7247 17
imp 7248 89
all 7249
imp 7250 89
= 7247 5
imp 7252 89
all 7253
imp 7254 89
imp 123 7255
imp 7251 7256
all 7257
spec 140 1564 1993
spec 7258 1562 7259
spec 7246 127 7260
= 5380 467
imp 7262 89
all 7263
imp 7264 89
= 5385 751
imp 7266 89
all 7267
imp 7268 89
= 7207 3971
imp 7270 89
all 7271
imp 7272 89
imp 123 7273
imp 7269 7274
= 6798 758
imp 7276 89
all 7277
imp 7278 89
+ 6338 1
= 7280 4702
imp 7281 89
all 7282
imp 7283 89
imp 123 7284
imp 7279 7285
all 7286
= 6853 127
imp 7288 89
all 7289
imp 7290 89
+ 6511 1
= 7292 163
imp 7293 89
all 7294
imp 7295 89
imp 123 7296
imp 7291 7297
all 7298
all 7299
spec 172 142 1993
spec 7300 142 7301
spec 7287 1 7302
spec 7275 5 7303
spec 107 142 1993
mp 7265 7304 7305
imp 539 535
spec 221 5 1993
spec 7307 1 7308
mp 215 7309 1993
mp 219 7306 7310
mp 7234 7261 7311
= 1562 127
= 3962 1
imp 7314 7244
spec 125 1562 1993
spec 7315 127 7316
mp 7313 7317 1993
mp 7230 7312 7318
mp 7198 7226 7319
mp 7050 7194 7320
mp 2091 1993 7321
intro 7322
= 2096 142
imp 7324 89
all 7325
imp 7326 89
spec 7325 1 1993
= 4683 7045
+ 1 3971
= 7330 5509
= 3971 142
imp 7331 7332
+ 1 6338
= 7334 13
= 6338 5
imp 7335 7336
all 7337
spec 46 1531 1993
spec 7338 127 7339
spec 7333 142 7340
= 5837 1
+ 3962 1531
+ 7235 3971
= 7344 1
* 467 25
* 751 150
= 7347 1
= 7347 2096
refl 7346
law 7350
subst 7349 25 5 1993 7351
subst 7348 1529 7045 1993 7352
= 1 7347
* 751 128
+ 7235 2096
= 7355 7356
* 758 8
+ 4702 3035
= 7358 7359
all 7360
spec 74 467 1993
spec 7361 17 7362
spec 7357 1 7363
subst 7354 7346 7343 7364 7351
subst 7345 7346 7045 7353 7365
= 5837 7330
= 1 7235
refl 3962
law 7369
subst 7368 3962 142 1993 7370
refl 4683
law 7372
subst 7367 142 3962 7371 7373
subst 7342 7343 7045 7366 7374
mp 7329 7341 7375
mp 2088 7328 7376
intro 7377
mp 7327 1993 7378
intro 7379
gen 7380
mp 122 1993 7381
intro 7382
dne 7383
mp 2091 1993 7384
intro 7385
mp 215 7323 7386
intro 7387
dne 7388
mp 2091 1993 7389
intro 7390
gen 7391
mp 7044 1993 7392
intro 7393
dne 7394
mp 3552 1993 7395
intro 7396
gen 7397
mp 397 1993 7398
intro 7399
dne 7400
intro 7401
intro 7402
gen 7403
gen 7404
gen 7405
mp 1511 7040 7406
intro 7407
mp 1486 1993 1993
intro 7409
intro 7410
mp 1488 1993 7411
intro 7412
dne 7413
mp 266 1993 1993
intro 7415
intro 7416
mp 1485 7414 7417
intro 7418
dne 7419
mp 266 1993 7420
mp 1488 1993 5884
intro 7422
dne 7423
mp 274 1993 7424
imp 278 274
imp 619 7426
all 7427
imp 7428 89
imp 2002 7429
imp 7430 89
imp 7431 89
imp 3762 7432
mp 7431 1993 1993
intro 7434
intro 7435
mp 7433 1993 7436
intro 7437
dne 7438
mp 7428 1993 1993
intro 7440
intro 7441
mp 7430 7439 7442
intro 7443
dne 7444
spec 7427 1 7445
mp 278 7446 1993
mp 274 7447 1993
intro 7448
intro 7449
gen 7450
mp 1492 7425 7451
intro 7452
mp 1495 7421 7453
intro 7454
intro 7455
gen 7456
gen 7457
gen 7458
mp 1502 7408 7459
intro 7460
imp 1456 89
all 7462
imp 7463 89
imp 4910 89
all 7465
imp 7466 89
spec 7465 1 1993
imp 1631 4910
imp 1672 4941
all 7470
imp 5036 4967
all 7472
all 7473
spec 1460 127 1993
spec 7474 17 7475
spec 7471 5 7476
spec 7469 1 7477
mp 1432 7478 1993
mp 1456 7468 7479
intro 7480
mp 7467 1993 7481
intro 7482
gen 7483
mp 1434 1993 7484
intro 7485
dne 7486
mp 7464 1993 7487
intro 7488
gen 7489
mp 1437 5623 7490
intro 7491
dne 7492
mp 1478 1993 7493
intro 7494
= 5 5
imp 206 7496
+ 59 17
= 7498 17
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 201 7503
imp 7504 89
imp 357 7505
imp 7506 89
imp 7497 7507
imp 7508 89
spec 1476 5 1993
intro 2758
mp 7497 1993 7511
mp 7506 7512 5690
intro 7513
mp 7509 7510 7514
intro 7515
mp 1478 1993 7516
intro 7517
mp 207 7495 7518
intro 7519
dne 7520
gen 7521
gen 7522
mp 1480 7461 7523
intro 7524
mp 1444 1993 5727
mp 666 1993 5718
spec 1447 5 1993
mp 1431 1993 5051
intro 7529
dne 7530
mp 1429 7528 7531
intro 7532
mp 1449 7527 7533
intro 7534
intro 7535
mp 1453 7526 7536
intro 7537
intro 7538
gen 7539
gen 7540
gen 7541
gen 7542
mp 1461 7525 7543
intro 7544
spec 589 1 1993
mp 357 7546 1993
imp 4817 89
all 7548
imp 7549 89
imp 4830 89
all 7551
imp 7552 89
subst 1462 5 208 1993 2758
= 7 183
imp 7555 89
all 7556
imp 7557 89
+ 5418 5
= 7559 142
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7558 7564
imp 7565 89
imp 7566 89
all 7567
spec 567 1 1993
spec 566 17 7569
+ 1963 1
= 7571 467
imp 7572 89
imp 4452 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
= 7 799
imp 7582 89
all 7583
imp 7584 89
+ 804 1
= 7586 751
imp 7587 89
imp 7585 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
spec 7594 1 1993
imp 822 7561
imp 7598 89
spec 7576 5 1993
mp 822 1993 1993
mp 7560 7601 1993
intro 7602
mp 7599 7600 7603
intro 7604
mp 7578 7597 7605
intro 7606
mp 7596 1993 7607
intro 7608
gen 7609
mp 7562 1993 7610
intro 7611
dne 7612
intro 7613
mp 7563 1993 1993
intro 7615
intro 7616
mp 7565 1993 7617
intro 7618
dne 7619
mp 7563 7614 7620
intro 7621
mp 7558 1993 1993
intro 7623
intro 7624
mp 7565 1993 7625
intro 7626
dne 7627
mp 7558 7622 7628
intro 7629
mp 7566 7630 1993
mp 7581 1993 7631
intro 7632
gen 7633
mp 7568 7570 7634
intro 7635
dne 7636
subst 7553 208 5 7554 7637
mp 7550 1993 7638
intro 7639
gen 7640
mp 211 7547 7641
intro 7642
dne 7643
intro 7644
gen 7645
gen 7646
mp 1441 7545 7647
intro 7648
mp 102 1993 4082
spec 92 1 1993
mp 92 1993 7651
intro 1993
intro 7653
gen 7654
mp 1420 7652 7655
intro 7656
mp 1423 7650 7657
intro 7658
gen 7659
mp 1427 7649 7660
intro 7661
spec 229 1 1993
spec 228 0 7663
mp 1415 7664 1993
mp 112 7665 5617
intro 7666
gen 7667
mp 1417 7662 7668
intro 7669
spec 1405 1 1993
spec 1404 51 7671
mp 1410 7672 1993
mp 97 7673 3782
intro 7674
gen 7675
mp 1412 7670 7676
intro 7677
imp 207 136
imp 402 7679
spec 367 5 1993
spec 7680 1 7681
mp 302 7682 1993
mp 207 7683 1993
mp 123 1997 7684
spec 367 1 1993
spec 366 5 7686
mp 266 7687 1993
mp 348 7688 1993
mp 219 7685 7689
mp 119 1993 7690
intro 7691
subst 119 0 5 4076 1993
intro 7693
= 48 17
imp 7695 89
all 7696
imp 7697 89
spec 345 5 1993
subst 274 1 0 1993 1993
mp 7698 7699 7700
mp 347 7694 7701
subst 306 1 5 7702 2769
mp 119 1993 7703
intro 7704
mp 207 7692 7705
intro 7706
dne 7707
mp 119 1993 7708
intro 7709
subst 1674 0 1 5686 1993
intro 7711
spec 345 1 1993
subst 266 5 0 1993 1993
mp 344 7713 7714
mp 206 7712 7715
mp 119 1993 7716
intro 7717
mp 348 7710 7718
intro 7719
dne 7720
intro 7721
intro 7722
gen 7723
gen 7724
mp 1406 7678 7725
intro 7726
imp 1371 1088
all 7728
all 7729
imp 7730 1390
imp 7731 89
imp 7732 89
imp 447 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
spec 56 1 1993
s 3602
+ 7743 1
= 7744 1376
imp 7745 89
all 7746
imp 7747 89
+ 1381 3602
= 17 7749
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 7748 7754
imp 7755 89
imp 7756 89
imp 7730 7757
imp 7758 89
imp 7759 89
imp 447 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 1115 7768
spec 1066 1 1993
spec 1065 0 7770
spec 7769 51 7771
spec 502 1 1993
mp 502 7772 7773
subst 7741 55 1 7742 7774
gen 7775
mp 1402 7727 7776
intro 7777
imp 2544 89
all 7779
imp 919 2353
all 7781
all 7782
imp 7783 1013
imp 7784 89
imp 7785 89
imp 447 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
spec 1071 467 1993
spec 7797 1 7798
imp 2217 2271
all 7800
all 7801
= 2111 2222
imp 7803 89
all 7804
imp 7805 89
+ 2227 467
= 17 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 7806 7812
imp 7813 89
imp 7814 89
imp 7802 7815
imp 7816 89
imp 7817 89
imp 447 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
s 7235
+ 7827 1
= 7828 2222
imp 7829 89
all 7830
imp 7831 89
+ 2227 7235
= 17 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7832 7838
imp 7839 89
imp 7840 89
imp 7802 7841
imp 7842 89
imp 7843 89
imp 447 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 2302 2353
all 7853
all 7854
* 758 142
s 7856
+ 7857 1
= 7858 2307
imp 7859 89
all 7860
imp 7861 89
+ 2312 7856
= 17 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7862 7868
imp 7869 89
imp 7870 89
imp 7855 7871
imp 7872 89
imp 7873 89
imp 447 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7855 2321
imp 7883 89
imp 7884 89
imp 447 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 6971
imp 7882 7894
= 184 2255
imp 7896 89
all 7897
imp 7898 89
imp 7899 2403
all 7900
all 7901
* 3153 5
s 7903
= 798 7904
imp 7905 89
all 7906
imp 7907 89
* 1 7904
+ 7909 142
= 17 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7908 7915
imp 7916 89
imp 7917 89
imp 7902 7918
imp 7919 89
imp 7920 89
imp 447 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
= 901 7904
imp 7930 89
all 7931
imp 7932 89
+ 7909 127
= 17 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 7933 7939
imp 7940 89
imp 7941 89
imp 7902 7942
imp 7943 89
imp 7944 89
imp 447 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 119
imp 7929 7954
all 7955
v n14
* 5 7957
s 7958
+ 7959 1
= 7960 473
imp 7961 89
all 7962
imp 7963 89
+ 478 7958
= 142 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7964 7970
imp 7971 89
imp 466 7972
imp 1146 7973
all 7974
all 7975
imp 7976 1217
imp 7977 89
imp 7978 89
imp 447 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7976 1181
imp 7988 89
imp 7989 89
imp 447 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 119
imp 7987 7999
all 8000
all 8001
spec 1233 751 1993
spec 8002 142 8003
spec 7956 394 8004
spec 7895 17 8005
imp 750 2353
all 8007
all 8008
= 7858 1964
imp 8010 89
all 8011
imp 8012 89
+ 1969 7856
= 17 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8013 8019
imp 8020 89
imp 8021 89
imp 8009 8022
imp 8023 89
imp 8024 89
imp 447 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
+ 2255 758
= 184 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 2353
all 8039
all 8040
s 6167
+ 8042 1
+ 959 467
s 8044
* 8045 5
s 8046
= 8043 8047
imp 8048 89
all 8049
imp 8050 89
* 1 8047
+ 8052 6167
= 17 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 8051 8058
imp 8059 89
imp 8060 89
imp 8041 8061
imp 8062 89
imp 8063 89
imp 447 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 2381 8072
imp 919 2403
all 8074
all 8075
imp 8076 1013
imp 8077 89
imp 8078 89
imp 447 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
+ 2337 751
= 184 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 2403
all 8093
all 8094
s 5198
+ 8096 1
+ 2168 142
s 8098
* 8099 5
s 8100
= 8097 8101
imp 8102 89
all 8103
imp 8104 89
* 1 8101
+ 8106 5198
= 17 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8105 8112
imp 8113 89
imp 8114 89
imp 8095 8115
imp 8116 89
imp 8117 89
imp 447 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8087 8126
all 8127
= 2625 2307
imp 8129 89
all 8130
imp 8131 89
+ 2312 751
= 17 8133
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
imp 8132 8138
imp 8139 89
imp 8140 89
imp 2305 8141
imp 8142 89
imp 8143 89
imp 447 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 7899 2353
all 8153
all 8154
imp 8155 7942
imp 8156 89
imp 8157 89
imp 447 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 919 7973
all 8167
all 8168
imp 8169 1013
imp 8170 89
imp 8171 89
imp 447 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
+ 2387 751
= 184 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 7973
all 8186
all 8187
+ 2255 142
s 8189
* 8190 5
s 8191
= 1275 8192
imp 8193 89
all 8194
imp 8195 89
* 1 8192
+ 8197 1273
= 17 8198
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8196 8203
imp 8204 89
imp 8205 89
imp 8188 8206
imp 8207 89
imp 8208 89
imp 447 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 8180 8217
all 8218
all 8219
imp 8166 8220
v n15
* 5 8222
s 8223
+ 8224 1
= 8225 473
imp 8226 89
all 8227
imp 8228 89
+ 478 8223
= 142 8230
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 8229 8235
imp 8236 89
imp 466 8237
imp 919 8238
all 8239
all 8240
imp 8241 1013
imp 8242 89
imp 8243 89
imp 447 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 1269 8238
all 8253
all 8254
imp 8255 1293
imp 8256 89
imp 8257 89
imp 447 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8252 8266
all 8267
all 8268
imp 8087 8269
all 8270
spec 1310 751 1993
spec 8271 467 8272
spec 8221 127 8273
mp 8152 8274 1993
spec 8128 5 8275
spec 8073 1 8276
mp 2544 8277 1993
subst 8033 718 142 1993 8278
mp 7852 8006 8279
mp 7826 8280 1993
= 394 394
= 1564 1562
imp 8283 89
spec 8284 1 1993
mp 8282 8285 4031
intro 8286
subst 2555 394 17 8281 8287
mp 1589 1993 8288
intro 8289
gen 8290
mp 7780 7799 8291
intro 8292
dne 8293
mp 398 1993 8294
intro 8295
gen 8296
mp 146 1993 8297
intro 8298
dne 8299
intro 8300
intro 8301
intro 8302
gen 8303
gen 8304
gen 8305
gen 8306
gen 8307
mp 1367 7778 8308
intro 8309
imp 1029 1250
all 8311
all 8312
imp 8313 1131
imp 8314 89
imp 8315 89
imp 447 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
+ 926 1025
= 184 8325
imp 8326 89
all 8327
imp 8328 89
imp 8329 1250
all 8330
all 8331
+ 751 797
s 8333
* 8334 5
s 8335
= 1275 8336
imp 8337 89
all 8338
imp 8339 89
* 1 8336
+ 8341 1273
= 17 8342
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 8340 8347
imp 8348 89
imp 8349 89
imp 8332 8350
imp 8351 89
imp 8352 89
imp 447 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8324 8361
all 8362
imp 1306 8363
all 8364
imp 451 1162
all 8366
all 8367
imp 8368 1104
imp 8369 89
imp 8370 89
imp 447 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
+ 758 0
= 184 8380
imp 8381 89
all 8382
imp 8383 89
imp 8384 1162
all 8385
all 8386
s 1658
+ 8388 1
+ 467 0
s 8390
* 8391 5
s 8392
= 8389 8393
imp 8394 89
all 8395
imp 8396 89
* 1 8393
+ 8398 1658
= 17 8399
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
imp 8397 8404
imp 8405 89
imp 8406 89
imp 8387 8407
imp 8408 89
imp 8409 89
imp 447 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8379 8418
all 8419
ind 1306
+ 926 0
= 184 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 1250
all 8427
all 8428
+ 751 0
s 8430
* 8431 5
s 8432
= 901 8433
imp 8434 89
all 8435
imp 8436 89
* 1 8433
+ 8438 127
= 17 8439
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 8437 8444
imp 8445 89
imp 8446 89
imp 8429 8447
imp 8448 89
imp 8449 89
imp 447 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 451 1250
all 8459
all 8460
imp 8461 1104
imp 8462 89
imp 8463 89
imp 447 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 268
spec 1117 127 1993
spec 8473 1 8474
mp 8379 8475 1993
subst 306 1 51 8476 2769
spec 53 5 1993
subst 4391 51 1 8477 8478
subst 3541 59 5 8479 3547
imp 750 1250
all 8481
all 8482
= 2111 1964
imp 8484 89
all 8485
imp 8486 89
+ 1969 467
= 17 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
imp 8495 89
imp 8483 8496
imp 8497 89
imp 8498 89
imp 447 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
+ 17 0
= 1 4861
add0 17
law 8510
refl 8508
law 8512
subst 8509 8508 17 8511 8513
subst 8507 17 8508 8514 1993
subst 8458 5 59 8480 8515
intro 8516
gen 8517
mp 8420 8421 8518
imp 1146 2184
all 8520
all 8521
imp 8522 1181
imp 8523 89
imp 8524 89
imp 447 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
= 5 4129
imp 8534 89
imp 8533 8535
imp 8536 89
imp 8537 89
all 8538
imp 1887 2184
all 8540
all 8541
imp 8542 1907
imp 8543 89
imp 8544 89
imp 447 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 1315 2271
all 8554
all 8555
imp 8556 3246
imp 8557 89
imp 8558 89
imp 447 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
= 5 6204
imp 8568 89
imp 8567 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8553 8574
imp 1029 2271
all 8576
all 8577
imp 8578 1131
imp 8579 89
imp 8580 89
imp 447 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
= 5 6197
imp 8590 89
imp 2381 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8589 8596
all 8597
spec 1203 142 1993
spec 8598 5 8599
spec 8575 1 8600
mp 8324 8601 1993
+ 959 1883
= 184 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 2184
all 8608
all 8609
* 751 142
s 8611
+ 8612 1
+ 758 799
s 8614
* 8615 5
s 8616
= 8613 8617
imp 8618 89
all 8619
imp 8620 89
* 1 8617
+ 8622 8611
= 17 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 8621 8628
imp 8629 89
imp 8630 89
imp 8610 8631
imp 8632 89
imp 8633 89
imp 447 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
+ 2168 2188
= 184 8643
imp 8644 89
all 8645
imp 8646 89
imp 8647 2271
all 8648
all 8649
s 8325
* 8651 5
s 8652
= 901 8653
imp 8654 89
all 8655
imp 8656 89
* 1 8653
+ 8658 127
= 17 8659
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 8657 8664
imp 8665 89
imp 8666 89
imp 8650 8667
imp 8668 89
imp 8669 89
imp 447 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
* 394 467
* 1562 751
= 8680 1
* 127 4129
* 142 1073
= 8683 1564
subst 1462 5 4129 1993 2758
refl 8682
law 8686
subst 8684 4129 5 8685 8687
* 1 1033
= 1 8683
= 8683 1
* 1193 467
spec 4251 467 4253
= 8680 6204
refl 8679
law 8695
subst 8694 394 1193 4258 8696
= 1 8680
spec 4264 467 4265
subst 8698 8679 8682 8699 8696
subst 8691 8679 8692 8697 8700
subst 8691 8692 8689 8693 8701
subst 8690 8682 8689 8702 8687
subst 8681 8692 8689 8693 8697
subst 8681 8689 8682 8703 8704
subst 8681 8682 163 8688 8705
imp 750 2271
all 8707
all 8708
* 7856 959
s 8710
+ 8711 1
= 8712 1964
imp 8713 89
all 8714
imp 8715 89
+ 1969 8710
= 17 8717
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 8716 8722
imp 8723 89
imp 8724 89
imp 8709 8725
imp 8726 89
imp 8727 89
imp 447 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
s 148
+ 142 183
+ 467 127
s 8739
= 8740 1
+ 51 6864
+ 467 550
= 1 8743
= 8743 1
+ 51 17
+ 142 8746
+ 51 127
+ 467 8748
= 8749 1
+ 51 148
+ 51 8739
= 8752 353
spec 6308 17 6309
refl 8751
law 8755
subst 8753 148 6864 8754 8756
+ 467 353
+ 51 5380
= 8758 8759
spec 6554 51 6555
spec 8760 17 8761
subst 8750 8751 8742 8757 8762
= 8743 5380
= 550 1
+ 17 51
spec 6598 51 6599
+ 127 51
= 1 8768
= 8768 1
s 8508
s 4861
= 8772 208
refl 8771
law 8774
subst 8773 8508 17 8511 8775
addS 17 0
law 8777
subst 8770 8771 183 8776 8778
refl 8766
law 8780
subst 8769 8766 183 8779 8781
subst 8765 8766 8746 8767 8782
refl 8738
law 8784
subst 8764 183 8746 8783 8785
subst 8745 8747 8742 8763 8786
subst 8744 8738 8742 8787 8785
+ 6864 51
+ 127 467
+ 8790 51
= 8791 1
+ 51 142
+ 17 8793
+ 127 353
+ 51 128
= 8795 8796
+ 142 8
+ 5 143
= 8798 8799
all 8800
spec 34 17 1993
spec 8801 51 8802
spec 8797 142 8803
+ 142 51
+ 17 8805
+ 467 51
+ 127 8807
= 8808 128
spec 6308 51 6309
refl 8806
law 8811
subst 8809 8805 8793 8810 8812
+ 8790 1
+ 127 5380
= 8814 8815
= 7066 8798
all 8817
spec 23 17 1993
spec 8818 142 8819
spec 8816 51 8820
subst 8792 8806 8794 8813 8821
subst 8792 8794 8742 8804 8822
s 6864
= 1 8791
+ 6864 0
s 8826
+ 8790 0
s 8828
= 8829 208
add0 6864
law 8831
refl 8827
law 8833
subst 8830 8826 6864 8832 8834
addS 6864 0
law 8836
subst 8792 8827 8824 8835 8837
refl 8789
law 8839
subst 8825 8789 8824 8838 8840
= 8740 208
refl 8737
law 8843
subst 8842 148 6864 8754 8844
subst 8741 8824 8789 8841 8845
subst 8741 8789 8742 8823 8846
subst 8741 8742 8738 8788 8847
+ 959 758
= 184 8849
imp 8850 89
all 8851
imp 8852 89
imp 8853 2184
all 8854
all 8855
+ 758 467
s 8857
* 8858 5
s 8859
= 7828 8860
imp 8861 89
all 8862
imp 8863 89
* 1 8860
+ 8865 7235
= 17 8866
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 8864 8871
imp 8872 89
imp 8873 89
imp 8856 8874
imp 8875 89
imp 8876 89
imp 447 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
+ 2168 926
= 184 8886
imp 8887 89
all 8888
imp 8889 89
imp 8890 2271
all 8891
all 8892
s 1265
* 8894 5
s 8895
= 901 8896
imp 8897 89
all 8898
imp 8899 89
* 1 8896
+ 8901 127
= 17 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 8900 8907
imp 8908 89
imp 8909 89
imp 8893 8910
imp 8911 89
imp 8912 89
imp 447 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
s 8886
= 184 8922
imp 8923 89
all 8924
imp 8925 89
imp 8926 2271
all 8927
all 8928
s 6678
+ 8930 1
s 8894
* 8932 5
s 8933
= 8931 8934
imp 8935 89
all 8936
imp 8937 89
* 1 8934
+ 8939 6678
= 17 8940
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8938 8945
imp 8946 89
imp 8947 89
imp 8929 8948
imp 8949 89
imp 8950 89
imp 447 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8921 8959
imp 1029 2353
all 8961
all 8962
* 127 2168
s 8964
+ 8965 1
= 8966 1038
imp 8967 89
all 8968
imp 8969 89
+ 1043 8964
= 17 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8970 8976
imp 8977 89
imp 8978 89
imp 8963 8979
imp 8980 89
imp 8981 89
imp 447 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 7794 8990
all 8991
spec 1066 467 1993
spec 8992 148 8993
spec 8960 394 8994
= 8043 8896
imp 8996 89
all 8997
imp 8998 89
+ 8901 6167
= 17 9000
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 8999 9005
imp 9006 89
imp 9007 89
imp 8893 9008
imp 9009 89
imp 9010 89
imp 447 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 8567 9019
spec 9020 1 1993
mp 8533 9021 1993
mp 8885 8995 9022
subst 8736 8737 8738 8848 9023
subst 8678 8679 163 8706 9024
intro 9025
mp 8534 1993 1993
intro 9027
intro 9028
mp 8536 1993 9029
intro 9030
dne 9031
mp 8534 9026 9032
intro 9033
mp 8533 1993 1993
intro 9035
intro 9036
mp 8536 1993 9037
intro 9038
dne 9039
mp 8533 9034 9040
intro 9041
mp 8537 9042 1993
mp 8642 1993 9043
intro 9044
gen 9045
mp 8539 8602 9046
intro 9047
dne 9048
intro 9049
gen 9050
intro 9051
gen 9052
mp 8365 8519 9053
intro 9054
gen 9055
gen 9056
gen 9057
mp 1311 8310 9058
intro 9059
imp 1918 119
imp 3090 9061
all 9062
all 9063
imp 1232 9064
all 9065
= 798 434
imp 9067 89
all 9068
imp 9069 89
+ 439 142
= 17 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9070 9076
imp 9077 89
imp 9078 89
imp 2938 9079
imp 9080 89
imp 9081 89
imp 447 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 2949 119
imp 9090 9091
all 9092
all 9093
ind 1232
imp 8379 268
spec 1117 17 1993
spec 9096 1 9097
mp 2949 9098 1993
subst 306 1 51 9099 2769
spec 9096 5 9097
mp 9090 9101 1993
subst 1674 51 1 9100 9102
intro 9103
intro 9104
gen 9105
gen 9106
mp 9094 9095 9107
= 17 4155
imp 9109 89
imp 3257 9110
imp 9111 89
imp 9112 89
all 9113
imp 2247 8535
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 3125 9119
imp 3438 1131
imp 9121 89
imp 9122 89
imp 447 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 3384 8569
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9131 9136
all 9137
spec 1203 127 1993
spec 9138 17 9139
spec 9120 5 9140
mp 3090 9141 1993
= 17 4129
imp 9143 89
imp 2247 9144
imp 9145 89
imp 9146 89
all 9147
imp 2332 8569
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 3188 9153
spec 8598 127 8599
spec 9154 5 9155
mp 3344 9156 1993
= 127 17
= 6178 1
mp 9143 1993 1993
intro 9160
intro 9161
mp 9145 1993 9162
intro 9163
dne 9164
subst 1443 17 4129 9165 5722
= 6178 6204
= 2111 2307
imp 9168 89
all 9169
imp 9170 89
+ 2312 467
= 17 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 9171 9177
imp 9178 89
imp 9179 89
imp 2305 9180
imp 9181 89
imp 9182 89
imp 447 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 2332 1674
imp 9191 9192
imp 8155 7918
imp 9194 89
imp 9195 89
imp 447 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 8166 119
imp 9204 9205
all 9206
spec 9207 5 1993
spec 9193 1 9208
= 127 468
imp 9210 89
imp 3152 9211
mp 3152 1993 1993
intro 9213
intro 9214
mp 9212 1993 9215
intro 9216
dne 9217
mp 3152 9209 9218
mp 2247 1993 1993
intro 9220
intro 9221
mp 9145 1993 9222
intro 9223
dne 9224
mp 2247 9219 9225
refl 468
law 9227
subst 9167 5 1 9226 9228
subst 9159 4129 17 9166 9229
mp 9210 1993 1993
intro 9231
intro 9232
mp 9212 1993 9233
intro 9234
dne 9235
subst 7179 468 17 9230 9236
mp 9158 1993 9237
intro 9238
gen 9239
mp 9148 9157 9240
intro 9241
dne 9242
mp 37 1993 9243
intro 9244
gen 9245
mp 9114 9142 9246
intro 9247
dne 9248
intro 9249
intro 9250
gen 9251
gen 9252
intro 9253
gen 9254
mp 9066 9108 9255
gen 9256
mp 1234 9060 9257
intro 9258
imp 9114 89
= 127 4129
imp 9261 89
imp 2247 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
* 799 17
s 9268
= 7 9269
imp 9270 89
all 9271
imp 9272 89
* 1 9269
+ 9274 5
= 127 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9273 9280
imp 9281 89
imp 9282 89
all 9283
= 467 459
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 457 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
all 9294
spec 587 5 1993
spec 9295 1 9296
spec 585 127 9297
= 142 6204
imp 9299 89
imp 2332 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
spec 9303 1 1993
= 142 440
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 438 9311
imp 9312 89
= 751 459
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 457 9318
imp 9319 89
= 751 1242
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
imp 1241 9325
imp 9326 89
imp 9320 9327
imp 1315 9328
all 9329
all 9330
= 184 1320
imp 9332 89
all 9333
imp 9334 89
+ 1325 17
= 142 9336
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 9335 9341
imp 9342 89
imp 9343 89
imp 9331 9344
imp 9345 89
imp 9346 89
imp 9313 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
spec 2245 17 1993
* 51 17
s 9354
= 258 9355
imp 9356 89
all 9357
imp 9358 89
* 1 9355
+ 9360 51
= 127 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 9359 9366
imp 9367 89
* 471 142
s 9369
= 1149 9370
imp 9371 89
all 9372
imp 9373 89
* 1 9370
+ 9375 1147
= 467 9376
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
imp 9374 9381
imp 9382 89
imp 983 9383
imp 1146 9384
all 9385
all 9386
imp 9387 9283
imp 9388 89
imp 9389 89
imp 9368 9390
imp 9391 89
spec 9350 5 1993
mp 9368 1993 1993
= 901 2188
imp 9395 89
all 9396
imp 9397 89
= 7 631
imp 9399 89
all 9400
imp 9401 89
* 1 631
+ 9403 5
= 751 9404
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 9402 9409
imp 9410 89
* 2793 467
s 9412
= 1237 9413
imp 9414 89
all 9415
imp 9416 89
* 1 9413
+ 9418 1235
= 751 9419
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 9417 9424
imp 9425 89
imp 9411 9426
imp 9398 9427
* 471 751
s 9429
= 2171 9430
imp 9431 89
all 9432
imp 9433 89
* 1 9430
+ 9435 2169
= 758 9436
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9434 9441
imp 9442 89
imp 767 9443
imp 3157 9444
all 9445
spec 9446 5 1993
spec 9428 1 9447
= 6798 1883
imp 9449 89
all 9450
imp 9451 89
= 6853 5
imp 9453 89
all 9454
imp 9455 89
imp 9456 4468
imp 5171 9457
= 798 17
imp 9459 89
all 9460
imp 9461 89
imp 123 5335
imp 9462 9463
all 9464
spec 140 6 1993
spec 9465 751 9466
spec 9458 1025 9467
mp 1146 9468 1993
spec 117 751 1993
mp 9452 9469 9470
mp 1887 9448 9471
mp 983 9472 1993
intro 9473
intro 9474
gen 9475
gen 9476
mp 9387 1993 9477
mp 9282 9478 1993
intro 9479
mp 9389 9394 9480
intro 9481
mp 9392 9393 9482
intro 9483
mp 9352 9353 9484
intro 9485
mp 2247 1993 9486
* 1891 17
s 9488
= 1075 9489
imp 9490 89
all 9491
imp 9492 89
* 1 9489
+ 9494 1073
= 127 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 9493 9500
imp 9501 89
= 798 9489
imp 9503 89
all 9504
imp 9505 89
+ 9494 142
= 127 9507
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
imp 9506 9512
imp 9513 89
* 3098 127
s 9515
= 2111 9516
imp 9517 89
all 9518
imp 9519 89
* 1 9516
+ 9521 467
= 142 9522
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 9520 9527
imp 9528 89
= 7 9516
imp 9530 89
all 9531
imp 9532 89
+ 9521 5
= 142 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
imp 9533 9539
imp 9540 89
imp 9541 7179
imp 9529 9542
* 3161 142
s 9544
= 184 9545
imp 9546 89
all 9547
imp 9548 89
* 1 9545
+ 9550 17
= 467 9551
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 9549 9556
imp 9557 89
= 7 9545
imp 9559 89
all 9560
imp 9561 89
+ 9550 5
= 467 9563
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 9562 9568
imp 9569 89
imp 9570 119
imp 9558 9571
all 9572
= 184 631
imp 9574 89
all 9575
imp 9576 89
+ 9403 17
= 751 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9577 9583
imp 9584 89
imp 9411 119
imp 9585 9586
all 9587
all 9588
= 758 705
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
imp 703 9594
imp 9595 89
= 758 853
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 852 9601
imp 9602 89
imp 9603 119
imp 9596 9604
all 9605
all 9606
all 9607
spec 866 17 1993
spec 9608 5 9609
spec 9589 797 9610
spec 9573 127 9611
spec 9543 4129 9612
mp 9514 9613 1993
= 2111 799
imp 9615 89
all 9616
imp 9617 89
= 2625 1025
imp 9619 89
all 9620
imp 9621 89
* 1025 127
s 9623
= 7 9624
imp 9625 89
all 9626
imp 9627 89
* 1 9624
+ 9629 5
= 142 9630
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 9628 9635
imp 9636 89
= 996 9516
imp 9638 89
all 9639
imp 9640 89
+ 9521 994
= 142 9642
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
imp 9641 9647
imp 9648 89
imp 9637 9649
imp 9622 9650
imp 1887 9384
all 9652
spec 9653 142 1993
spec 9651 1 9654
spec 107 797 1993
mp 9618 9655 9656
mp 9282 9657 1993
mp 9502 9614 9658
mp 9261 9487 9659
intro 9660
mp 9264 9306 9661
intro 9662
mp 9305 1993 9663
intro 9664
gen 9665
mp 9284 9298 9666
intro 9667
dne 9668
intro 9669
mp 1130 1993 1993
intro 9671
intro 9672
mp 1132 1993 9673
intro 9674
dne 9675
mp 1130 9670 9676
intro 9677
mp 1032 1993 1993
intro 9679
intro 9680
mp 1132 1993 9681
intro 9682
dne 9683
mp 1032 9678 9684
intro 9685
mp 1133 1993 1993
intro 9687
intro 9688
mp 1135 1993 9689
intro 9690
dne 9691
mp 1133 9686 9692
intro 9693
mp 447 1993 1993
intro 9695
intro 9696
mp 1135 1993 9697
intro 9698
dne 9699
mp 447 9694 9700
intro 9701
mp 1136 9702 1993
mp 9267 1993 9703
intro 9704
gen 9705
mp 1138 1993 9706
intro 9707
dne 9708
mp 9260 1993 9709
intro 9710
gen 9711
mp 1141 1993 9712
intro 9713
dne 9714
intro 9715
gen 9716
gen 9717
gen 9718
mp 1204 9259 9719
intro 9720
= 798 9355
imp 9722 89
all 9723
imp 9724 89
+ 9360 142
= 127 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9725 9731
imp 9732 89
= 7 9355
imp 9734 89
all 9735
imp 9736 89
+ 9360 5
= 127 9738
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 9737 9743
imp 9744 89
imp 9745 2661
imp 9733 9746
* 51 127
s 9748
= 184 9749
imp 9750 89
all 9751
imp 9752 89
* 1 9749
+ 9754 17
= 142 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9753 9760
imp 9761 89
= 7 9749
imp 9763 89
all 9764
imp 9765 89
+ 9754 5
= 142 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9766 9772
imp 9773 89
imp 9774 119
imp 9762 9775
all 9776
= 751 705
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
imp 703 9782
imp 9783 89
= 751 853
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 852 9789
imp 9790 89
imp 9791 119
imp 9784 9792
all 9793
all 9794
all 9795
spec 866 5 1993
spec 9796 1 9797
spec 864 0 9798
spec 9777 17 9799
spec 9747 51 9800
mp 1103 9801 1993
mp 447 9802 1993
intro 9803
mp 1103 1993 1993
intro 9805
intro 9806
mp 1105 1993 9807
intro 9808
dne 9809
mp 1103 9804 9810
intro 9811
mp 1091 1993 1993
intro 9813
intro 9814
mp 1105 1993 9815
intro 9816
dne 9817
mp 1091 9812 9818
intro 9819
mp 1106 1993 1993
intro 9821
intro 9822
mp 1108 1993 9823
intro 9824
dne 9825
mp 1106 9820 9826
intro 9827
mp 1108 1993 9697
intro 9829
dne 9830
mp 447 9828 9831
intro 9832
mp 1109 9833 1993
mp 267 1993 9834
intro 9835
gen 9836
mp 1111 1993 9837
intro 9838
dne 9839
mp 303 1993 9840
intro 9841
gen 9842
mp 1114 1993 9843
intro 9844
dne 9845
intro 9846
gen 9847
gen 9848
mp 1118 9721 9849
intro 9850
imp 1142 89
all 9852
imp 9853 89
imp 1070 9854
all 9855
imp 1115 89
all 9857
imp 9858 89
ind 1070
spec 9857 51 1993
mp 502 9861 7773
intro 9862
mp 9859 9860 9863
imp 1918 89
all 9865
imp 9866 89
spec 9865 3542 1993
s 3809
+ 9869 1
= 9870 1893
imp 9871 89
all 9872
imp 9873 89
+ 1898 3809
= 17 9875
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 9874 9880
imp 9881 89
imp 9882 89
imp 1890 9883
imp 9884 89
imp 9885 89
imp 447 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 1192 9894
= 3396 1038
imp 9896 89
all 9897
imp 9898 89
+ 1043 3394
= 17 9900
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
imp 9899 9905
imp 9906 89
imp 9907 89
imp 8313 9908
imp 9909 89
imp 9910 89
imp 447 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 1264 9919
all 9920
spec 1066 17 1993
spec 9921 5 9922
spec 9895 1 9923
mp 1024 9924 1993
mp 1063 9868 9925
intro 9926
mp 9867 1993 9927
intro 9928
gen 9929
mp 1069 1993 9930
intro 9931
dne 9932
intro 9933
gen 9934
mp 9856 9864 9935
gen 9936
mp 1072 9851 9937
intro 9938
s 3920
+ 9940 1
= 9941 3100
imp 9942 89
all 9943
imp 9944 89
+ 3105 3920
= 17 9946
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
imp 9945 9951
imp 9952 89
imp 9953 89
imp 3097 9954
imp 9955 89
imp 9956 89
imp 447 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
= 7 628
imp 9966 89
all 9967
imp 9968 89
* 1 628
+ 9970 5
= 751 9971
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 9969 9976
imp 9977 89
imp 9978 466
imp 3094 9979
all 9980
all 9981
imp 9982 89
imp 9953 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 767 466
imp 3157 9991
all 9992
all 9993
imp 9994 89
imp 3176 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
= 959 928
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
imp 925 10008
imp 10009 89
imp 10010 466
imp 919 10011
all 10012
all 10013
imp 10014 89
imp 915 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
all 10023
all 10024
spec 951 5 1993
spec 10025 1 10026
spec 949 550 10027
spec 10003 1794 10028
* 751 926
s 10030
+ 10031 1
= 10032 3163
imp 10033 89
all 10034
imp 10035 89
+ 3168 10030
= 17 10037
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 10036 10042
imp 10043 89
imp 10044 89
imp 3160 10045
imp 10046 89
imp 10047 89
imp 447 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
s 2168
= 184 10057
imp 10058 89
all 10059
imp 10060 89
imp 10061 2271
all 10062
all 10063
* 758 959
s 10065
+ 10066 1
s 2188
* 10068 5
s 10069
= 10067 10070
imp 10071 89
all 10072
imp 10073 89
* 1 10070
+ 10075 10065
= 17 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 10074 10081
imp 10082 89
imp 10083 89
imp 10064 10084
imp 10085 89
imp 10086 89
imp 447 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
= 127 440
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 438 10100
imp 10101 89
= 467 2176
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
imp 2175 10107
imp 10108 89
imp 9291 10109
imp 3157 10110
all 10111
all 10112
= 127 10037
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 10036 10118
imp 10119 89
imp 10120 89
imp 10113 10121
imp 10122 89
imp 10123 89
imp 10102 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
spec 10093 5 1993
spec 10127 1 1993
= 258 9749
imp 10132 89
all 10133
imp 10134 89
+ 9754 51
= 142 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10135 10141
imp 10142 89
= 353 1025
imp 10144 89
all 10145
imp 10146 89
= 353 1883
imp 10148 89
all 10149
imp 10150 89
* 51 142
s 10152
= 7 10153
imp 10154 89
all 10155
imp 10156 89
* 1 10153
+ 10158 5
= 467 10159
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 10157 10164
imp 10165 89
imp 10166 9745
imp 10151 10167
spec 9981 0 1993
spec 10168 51 10169
spec 507 467 1993
mp 10147 10170 10171
mp 10143 10172 1993
mp 447 1993 10173
= 5 758
imp 10175 89
* 471 467
s 10177
= 1237 10178
imp 10179 89
all 10180
imp 10181 89
* 1 10178
+ 10183 1235
= 751 10184
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 10182 10189
imp 10190 89
+ 471 1
= 10192 2188
imp 10193 89
all 10194
imp 10195 89
+ 2793 1
= 10197 3153
imp 10198 89
all 10199
imp 10200 89
* 2793 751
s 10202
= 7 10203
imp 10204 89
all 10205
imp 10206 89
* 1 10203
+ 10208 5
= 758 10209
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10207 10214
imp 10215 89
* 2793 142
s 10217
= 7 10218
imp 10219 89
all 10220
imp 10221 89
* 1 10218
+ 10223 5
= 467 10224
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 10222 10229
imp 10230 89
imp 10216 10231
imp 10201 10232
imp 935 9978
imp 10061 10234
all 10235
spec 10236 6 1993
spec 10233 6571 10237
= 10197 6
imp 10239 89
all 10240
imp 10241 89
imp 4468 10242
spec 190 6 1993
spec 10243 758 10244
mp 1315 10245 1993
mp 10196 10238 10246
* 550 751
s 10248
= 7 10249
imp 10250 89
all 10251
imp 10252 89
* 1 10249
+ 10254 5
= 758 10255
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
imp 10253 10260
imp 10261 89
= 2171 10203
imp 10263 89
all 10264
imp 10265 89
+ 10208 2169
= 758 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 10266 10272
imp 10273 89
imp 10262 10274
imp 5197 10275
* 471 758
s 10277
= 2258 10278
imp 10279 89
all 10280
imp 10281 89
* 1 10278
+ 10283 2256
= 926 10284
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
imp 10282 10289
imp 10290 89
imp 935 10291
imp 2302 10292
all 10293
spec 10294 5 1993
spec 10276 1 10295
mp 1315 10296 1993
all 10236
s 2255
= 184 10299
imp 10300 89
all 10301
imp 10302 89
imp 10303 969
all 10304
all 10305
= 901 3153
imp 10307 89
all 10308
imp 10309 89
imp 860 10262
imp 10310 10311
imp 10306 10312
s 2337
= 184 10314
imp 10315 89
all 10316
imp 10317 89
* 183 959
s 10319
= 7 10320
imp 10321 89
all 10322
imp 10323 89
* 1 10320
+ 10325 5
= 2168 10326
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 10324 10331
imp 10332 89
imp 10333 935
imp 10318 10334
all 10335
all 10336
imp 9978 935
imp 10061 10338
imp 10337 10339
all 10340
* 183 2168
s 10342
= 7 10343
imp 10344 89
all 10345
imp 10346 89
* 1 10343
+ 10348 5
= 2255 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10347 10354
imp 10355 89
imp 10356 968
imp 750 10357
all 10358
all 10359
imp 767 968
imp 976 10361
imp 10360 10362
all 10363
all 10364
* 183 2255
s 10366
= 7 10367
imp 10368 89
all 10369
imp 10370 89
* 1 10367
+ 10372 5
= 2337 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10371 10378
imp 10379 89
= 2168 760
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
imp 757 10385
imp 10386 89
imp 10380 10387
imp 750 10388
all 10389
all 10390
= 926 879
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
imp 877 10396
imp 10397 89
imp 10398 10333
imp 976 10399
imp 10391 10400
all 10401
all 10402
all 10403
* 183 2337
s 10405
= 7 10406
imp 10407 89
all 10408
imp 10409 89
* 1 10406
+ 10411 5
= 2387 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10410 10417
imp 10418 89
imp 10419 767
imp 750 10420
all 10421
all 10422
imp 983 10356
imp 976 10424
imp 10423 10425
all 10426
all 10427
all 10428
all 10429
= 7957 961
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 958 10435
imp 10436 89
imp 10437 767
imp 750 10438
all 10439
all 10440
= 2337 760
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 757 10446
imp 10447 89
imp 983 10448
imp 976 10449
imp 10441 10450
all 10451
all 10452
all 10453
all 10454
all 10455
spec 992 467 1993
spec 10456 142 10457
spec 10430 127 10458
spec 10404 17 10459
spec 10365 1883 10460
spec 10341 5 10461
spec 10313 1 10462
mp 10298 10463 1993
mp 3094 10464 1993
mp 466 10465 1993
mp 9978 10297 10466
mp 10191 10247 10467
intro 10468
= 25 926
imp 10470 89
all 10471
imp 10472 89
imp 1675 4468
imp 136 10474
spec 225 5 1993
spec 10475 758 10476
= 901 6
imp 10478 89
all 10479
imp 10480 89
imp 10481 136
spec 530 5 1993
spec 10482 758 10483
mp 3094 10484 1993
mp 10473 10477 10485
mp 10176 10486 1993
mp 1315 10469 10487
mp 1249 1993 10488
intro 10489
* 17 2168
s 10491
+ 10492 1
s 6
* 10494 142
s 10495
= 10493 10496
imp 10497 89
all 10498
imp 10499 89
* 1 10496
+ 10501 10491
= 467 10502
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
imp 10500 10507
imp 10508 89
subst 1462 5 758 1993 2758
s 3153
* 10511 142
s 10512
= 2171 10513
imp 10514 89
all 10515
imp 10516 89
* 1 10513
+ 10518 2169
= 467 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 10517 10524
imp 10525 89
* 2188 127
s 10527
= 7 10528
imp 10529 89
all 10530
imp 10531 89
* 1 10528
+ 10533 5
= 142 10534
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 10532 10539
imp 10540 89
= 2139 10528
imp 10542 89
all 10543
imp 10544 89
+ 10533 758
= 142 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10545 10551
imp 10552 89
* 3153 142
s 10554
= 2189 10555
imp 10556 89
all 10557
imp 10558 89
* 1 10555
+ 10560 926
= 467 10561
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 10559 10566
imp 10567 89
= 7 10555
imp 10569 89
all 10570
imp 10571 89
+ 10560 5
= 467 10573
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 10572 10578
imp 10579 89
imp 10580 5520
imp 10568 10581
* 10057 467
s 10583
= 184 10584
imp 10585 89
all 10586
imp 10587 89
* 1 10584
+ 10589 17
= 751 10590
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
imp 10588 10595
imp 10596 89
= 7 10584
imp 10598 89
all 10599
imp 10600 89
+ 10589 5
= 751 10602
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 10601 10607
imp 10608 89
imp 10609 119
imp 10597 10610
all 10611
= 184 10249
imp 10613 89
all 10614
imp 10615 89
+ 10254 17
= 758 10617
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 10616 10622
imp 10623 89
imp 10262 119
imp 10624 10625
all 10626
all 10627
= 926 705
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
imp 703 10633
imp 10634 89
= 926 853
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 852 10640
imp 10641 89
imp 10642 119
imp 10635 10643
all 10644
all 10645
all 10646
spec 866 127 1993
spec 10647 17 10648
spec 10628 758 10649
spec 10612 751 10650
spec 10582 1 10651
* 2188 467
s 10653
= 2139 10654
imp 10655 89
all 10656
imp 10657 89
* 1 10654
+ 10659 758
= 751 10660
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 10658 10665
imp 10666 89
= 2189 2188
imp 10668 89
all 10669
imp 10670 89
+ 3153 1
= 10672 3153
imp 10673 89
all 10674
imp 10675 89
* 3153 751
s 10677
= 7 10678
imp 10679 89
all 10680
imp 10681 89
* 1 10678
+ 10683 5
= 758 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10682 10689
imp 10690 89
imp 10691 10580
imp 10676 10692
spec 10236 758 1993
spec 10693 751 10694
spec 107 1883 1993
mp 10671 10695 10696
mp 10667 10697 1993
mp 10553 10652 10698
= 184 668
imp 10700 89
all 10701
imp 10702 89
* 1 668
+ 10704 17
= 467 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 10703 10710
imp 10711 89
subst 10712 5 758 1993 1993
mp 10541 10699 10713
subst 10526 751 1 10714 1993
subst 10509 758 5 10510 10715
mp 1249 1993 10716
intro 10717
mp 10176 10490 10718
intro 10719
dne 10720
intro 10721
intro 10722
gen 10723
gen 10724
mp 3097 1993 10725
mp 9953 10726 1993
intro 10727
mp 9956 10174 10728
intro 10729
mp 9959 10131 10730
intro 10731
mp 10129 10130 10732
intro 10733
intro 10734
mp 9982 1993 1993
intro 10736
intro 10737
mp 9984 1993 10738
intro 10739
dne 10740
mp 9982 10735 10741
intro 10742
mp 9953 1993 1993
intro 10744
intro 10745
mp 9984 1993 10746
intro 10747
dne 10748
mp 9953 10743 10749
intro 10750
mp 9985 10751 1993
mp 10095 1993 10752
intro 10753
gen 10754
mp 9987 1993 10755
intro 10756
dne 10757
mp 10056 1993 10758
intro 10759
gen 10760
mp 9990 10029 10761
intro 10762
dne 10763
intro 10764
mp 915 1993 1993
intro 10766
intro 10767
mp 1014 1993 10768
intro 10769
dne 10770
mp 915 10765 10771
intro 10772
mp 1012 1993 1993
intro 10774
intro 10775
mp 1014 1993 10776
intro 10777
dne 10778
mp 1012 10773 10779
intro 10780
mp 1015 1993 1993
intro 10782
intro 10783
mp 1017 1993 10784
intro 10785
dne 10786
mp 1015 10781 10787
intro 10788
mp 1017 1993 9697
intro 10790
dne 10791
mp 447 10789 10792
intro 10793
mp 1018 10794 1993
mp 9965 1993 10795
intro 10796
gen 10797
mp 1020 1993 10798
intro 10799
dne 10800
mp 3320 1993 10801
intro 10802
gen 10803
mp 1023 1993 10804
intro 10805
dne 10806
intro 10807
gen 10808
gen 10809
gen 10810
mp 1067 9939 10811
intro 10812
* 550 758
s 10814
= 7 10815
imp 10816 89
all 10817
imp 10818 89
* 1 10815
+ 10820 5
= 926 10821
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
imp 10819 10826
imp 10827 89
imp 10828 89
all 10829
imp 968 89
all 10831
imp 10832 89
= 2168 459
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 457 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
all 10843
spec 587 751 1993
spec 10844 467 10845
spec 10833 5 10846
= 184 10815
imp 10848 89
all 10849
imp 10850 89
+ 10820 17
= 926 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 10851 10857
imp 10858 89
* 797 926
s 10860
= 7 10861
imp 10862 89
all 10863
imp 10864 89
* 1 10861
+ 10866 5
= 959 10867
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
imp 10865 10872
imp 10873 89
* 797 751
s 10875
= 184 10876
imp 10877 89
all 10878
imp 10879 89
* 1 10876
+ 10881 17
= 758 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10880 10887
imp 10888 89
= 7 10876
imp 10890 89
all 10891
imp 10892 89
+ 10881 5
= 758 10894
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
imp 10893 10899
imp 10900 89
imp 10901 119
imp 10889 10902
* 799 758
s 10904
= 184 10905
imp 10906 89
all 10907
imp 10908 89
* 1 10905
+ 10910 17
= 926 10911
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 10909 10916
imp 10917 89
= 7 10905
imp 10919 89
all 10920
imp 10921 89
+ 10910 5
= 926 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 10922 10928
imp 10929 89
imp 10930 119
imp 10918 10931
all 10932
* 550 926
s 10934
= 184 10935
imp 10936 89
all 10937
imp 10938 89
* 1 10935
+ 10940 17
= 959 10941
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10939 10946
imp 10947 89
= 7 10935
imp 10949 89
all 10950
imp 10951 89
+ 10940 5
= 959 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 10952 10958
imp 10959 89
imp 10960 119
imp 10948 10961
all 10962
all 10963
= 2168 705
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 703 10969
imp 10970 89
= 2168 853
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 852 10976
imp 10977 89
imp 10978 119
imp 10971 10979
all 10980
all 10981
all 10982
spec 866 467 1993
spec 10983 142 10984
spec 10964 17 10985
spec 10933 1 10986
spec 10903 5 10987
= 901 142
imp 10989 89
all 10990
imp 10991 89
= 798 467
imp 10993 89
all 10994
imp 10995 89
imp 10874 10901
imp 10996 10997
imp 919 10334
all 10999
spec 11000 17 1993
spec 10998 1 11001
mp 10992 11002 1993
mp 10828 11003 1993
mp 9411 10988 11004
mp 9585 11005 1993
subst 10874 1 5 11006 1993
mp 10859 1993 11007
intro 11008
gen 11009
mp 10830 10847 11010
intro 11011
dne 11012
intro 11013
intro 11014
intro 11015
gen 11016
gen 11017
gen 11018
gen 11019
gen 11020
gen 11021
gen 11022
mp 993 10813 11023
intro 11024
imp 615 266
imp 357 11026
all 11027
+ 467 17
+ 11029 1
= 11030 5
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
imp 11028 11035
imp 11036 89
imp 11037 89
imp 357 11038
imp 11039 89
imp 11040 89
all 11041
+ 751 127
+ 11043 1
= 11044 5
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 538 11049
imp 11050 89
imp 11051 89
imp 357 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
spec 548 128 1993
spec 11057 5 11058
imp 968 466
imp 1146 11060
all 11061
all 11062
imp 11063 89
imp 1216 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 935 886
imp 919 11073
all 11074
all 11075
imp 11076 89
all 11077
= 8 467
imp 11079 89
all 11080
imp 11081 89
imp 11082 266
imp 357 11083
all 11084
imp 968 886
imp 1146 11086
all 11087
all 11088
imp 11089 89
all 11090
imp 11091 89
imp 5389 11092
imp 11085 11093
imp 357 11094
= 6798 5
imp 11096 89
all 11097
imp 11098 89
imp 10333 886
imp 750 11100
all 11101
all 11102
imp 11103 89
all 11104
imp 11105 89
imp 11099 11106
imp 538 11107
imp 357 11108
all 11109
= 2255 760
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 757 11115
imp 11116 89
imp 11117 886
imp 750 11118
all 11119
all 11120
imp 11121 89
all 11122
imp 11123 89
imp 9456 11124
imp 538 11125
imp 357 11126
all 11127
all 11128
spec 899 142 1993
spec 11129 127 11130
spec 11110 17 11131
spec 11095 1 11132
mp 357 11133 1993
mp 11028 11134 1993
= 5380 11029
imp 11136 89
all 11137
imp 11138 89
= 5385 11043
imp 11140 89
all 11141
imp 11142 89
imp 11048 5389
imp 11143 11144
= 6798 17
imp 11146 89
all 11147
imp 11148 89
imp 123 11099
imp 11149 11150
all 11151
spec 140 142 1993
spec 11152 6945 11153
spec 11145 1 11154
= 6945 6945
spec 11137 5 1993
refl 6945
law 11158
mp 11156 11157 11159
intro 11160
mp 11139 11155 11161
mp 11034 11162 1993
mp 7158 11135 11163
imp 10333 466
imp 1315 11165
all 11166
all 11167
imp 11168 89
imp 2123 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
* 799 127
s 11178
= 798 11179
imp 11180 89
all 11181
imp 11182 89
* 1 11179
+ 11184 142
= 5 11185
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 11183 11190
imp 11191 89
= 142 9971
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
imp 9969 11197
imp 11198 89
= 127 9971
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
imp 9969 11204
imp 11205 89
imp 11199 11206
imp 1146 11207
all 11208
all 11209
imp 11210 89
imp 11192 11211
imp 11212 89
imp 11213 89
all 11214
imp 11082 274
imp 357 11216
all 11217
imp 5393 278
imp 357 11219
all 11220
* 1025 142
s 11222
= 184 11223
imp 11224 89
all 11225
imp 11226 89
* 1 11223
+ 11228 17
= 5 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11227 11234
imp 11235 89
= 467 760
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 757 11241
imp 11242 89
imp 11243 774
imp 1315 11244
all 11245
all 11246
imp 11247 89
imp 11236 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 535 11253
imp 11221 11254
imp 736 11255
imp 535 619
imp 357 11257
all 11258
= 5 9578
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 9577 11264
imp 11265 89
= 751 928
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
imp 925 11271
imp 11272 89
= 127 928
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 925 11278
imp 11279 89
imp 11273 11280
imp 750 11281
all 11282
all 11283
imp 11284 89
imp 11266 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 615 11290
imp 11259 11291
imp 611 11292
all 11293
spec 790 1 1993
spec 789 5 11295
spec 11294 127 11296
spec 11256 17 11297
mp 512 11298 1993
mp 11218 11299 1993
= 11044 17
imp 11301 89
all 11302
imp 11303 89
= 128 11043
imp 11305 89
all 11306
imp 11307 89
+ 758 142
= 143 11309
imp 11310 89
all 11311
imp 11312 89
+ 11309 1
= 11314 5
imp 11315 89
all 11316
imp 11317 89
imp 11318 871
imp 11313 11319
imp 123 7158
imp 7085 11321
all 11322
spec 140 17 1993
spec 11323 11029 11324
spec 11320 5 11325
+ 17 467
= 11327 11029
spec 11306 467 1993
spec 6598 467 6599
mp 11328 11329 11330
intro 11331
mp 11308 11326 11332
mp 11304 11333 1993
mp 132 11300 11334
imp 10356 466
imp 2217 11336
all 11337
all 11338
imp 11339 89
imp 2637 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
spec 11346 1 1993
imp 968 11206
imp 1146 11350
all 11351
all 11352
imp 11353 89
imp 11192 11354
imp 11355 89
spec 11172 17 1993
mp 11192 1993 1993
= 467 10255
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
imp 10253 11363
imp 11364 89
= 142 10255
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
imp 10253 11370
imp 11371 89
imp 11365 11372
imp 5171 11373
= 467 928
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
imp 925 11379
imp 11380 89
imp 11273 11381
imp 2217 11382
all 11383
spec 11384 5 1993
spec 11374 1 11385
mp 1146 11386 1993
* 550 959
s 11388
= 7 11389
imp 11390 89
all 11391
imp 11392 89
* 1 11389
+ 11394 5
= 2168 11395
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 11393 11400
imp 11401 89
imp 11402 11365
imp 5171 11403
imp 10356 11273
imp 2217 11405
all 11406
spec 11407 5 1993
spec 11404 1 11408
mp 1146 11409 1993
mp 968 11410 1993
mp 11199 11387 11411
intro 11412
intro 11413
gen 11414
gen 11415
mp 11353 11358 11416
intro 11417
mp 11356 11357 11418
intro 11419
mp 11174 11349 11420
intro 11421
intro 11422
mp 11210 1993 1993
intro 11424
intro 11425
mp 11212 1993 11426
intro 11427
dne 11428
mp 11210 11423 11429
intro 11430
intro 11358
intro 11432
mp 11212 1993 11433
intro 11434
dne 11435
mp 11192 11431 11436
intro 11437
mp 11213 11438 1993
mp 11348 1993 11439
intro 11440
gen 11441
mp 11215 11335 11442
intro 11443
dne 11444
mp 11177 1993 11445
intro 11446
gen 11447
mp 11078 11164 11448
intro 11449
dne 11450
intro 11451
mp 11034 1993 1993
intro 11453
intro 11454
mp 11036 1993 11455
intro 11456
dne 11457
mp 11034 11452 11458
intro 11459
mp 11028 1993 1993
intro 11461
intro 11462
mp 11036 1993 11463
intro 11464
dne 11465
mp 11028 11460 11466
intro 11467
mp 11037 1993 1993
intro 11469
intro 11470
mp 11039 1993 11471
intro 11472
dne 11473
mp 11037 11468 11474
intro 11475
mp 357 1993 1993
intro 11477
intro 11478
mp 11039 1993 11479
intro 11480
dne 11481
mp 357 11476 11482
intro 11483
mp 11040 11484 1993
mp 11072 1993 11485
intro 11486
gen 11487
mp 11042 11059 11488
intro 11489
dne 11490
gen 11491
gen 11492
gen 11493
gen 11494
mp 952 11025 11495
intro 11496
imp 935 11206
imp 1717 11498
all 11499
all 11500
imp 11501 89
all 11502
imp 11503 89
imp 535 11504
all 11505
spec 11505 5 1993
mp 4333 11507 4359
intro 11508
= 184 797
imp 11510 89
all 11511
imp 11512 89
imp 11513 11498
all 11514
all 11515
imp 11516 89
all 11517
imp 11518 89
imp 666 11519
imp 11505 11520
all 11521
= 2 17
imp 11523 89
all 11524
imp 11525 89
imp 451 887
all 11527
all 11528
imp 11529 89
all 11530
imp 11531 89
imp 11526 11532
ind 11505
= 0 459
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 457 11539
imp 11540 89
imp 9978 11541
imp 451 11542
all 11543
all 11544
spec 11530 0 1993
= 184 17
imp 11547 89
all 11548
imp 11549 89
spec 196 5 1993
= 901 0
imp 11552 89
all 11553
imp 11554 89
imp 112 4468
imp 11555 11556
spec 9465 0 9466
spec 11557 5 11558
mp 451 11559 1993
spec 112 5 1993
mp 11526 11560 11561
mp 11550 11551 11562
intro 11563
dne 11564
intro 11565
intro 11566
gen 11567
gen 11568
mp 11545 11546 11569
intro 11570
intro 11571
mp 11533 11534 11572
mp 535 1993 1993
imp 968 774
imp 2789 11575
all 11576
all 11577
imp 11578 89
all 11579
imp 11580 89
imp 10262 89
all 11582
imp 935 89
all 11584
imp 11585 89
= 959 459
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 457 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
all 11596
spec 587 467 1993
spec 11597 142 11598
spec 11586 5 11599
imp 10333 11280
imp 1029 11601
all 11602
all 11603
imp 11604 89
all 11605
imp 11606 89
* 797 467
s 11608
= 184 11609
imp 11610 89
all 11611
imp 11612 89
* 1 11609
+ 11614 17
= 5 11615
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 11613 11620
imp 11621 89
imp 11381 11280
imp 919 11623
all 11624
all 11625
imp 11626 89
imp 11622 11627
imp 11628 89
imp 11629 89
all 11630
imp 11082 1779
imp 357 11632
all 11633
* 799 751
s 11635
= 184 11636
imp 11637 89
all 11638
imp 11639 89
* 1 11636
+ 11641 17
= 5 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11640 11647
imp 11648 89
= 751 961
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 958 11654
imp 11655 89
= 127 961
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
imp 958 11661
imp 11662 89
imp 11656 11663
imp 1146 11664
all 11665
all 11666
imp 11667 89
imp 11649 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11082 11673
imp 11634 11674
imp 2167 11675
imp 535 2061
imp 357 11677
all 11678
= 5 10852
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 10851 11684
imp 11685 89
= 758 10326
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 10324 11691
imp 11692 89
= 127 10326
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 10324 11698
imp 11699 89
imp 11693 11700
imp 750 11701
all 11702
all 11703
imp 11704 89
imp 11686 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 5393 11710
imp 11679 11711
imp 2254 11712
all 11713
= 926 760
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
imp 757 11719
imp 11720 89
imp 11721 774
imp 750 11722
all 11723
all 11724
imp 11725 89
imp 746 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 535 11731
imp 739 11732
imp 736 11733
all 11734
all 11735
spec 790 5 1993
spec 11736 127 11737
spec 11714 17 11738
spec 11676 1 11739
mp 611 11740 1993
= 8 758
imp 11742 89
all 11743
imp 11744 89
imp 11745 1779
imp 357 11746
spec 11747 1 1993
mp 357 11748 1993
= 143 751
imp 11750 89
all 11751
imp 11752 89
imp 7158 123
imp 4439 11754
spec 140 1 1993
spec 139 127 11756
spec 11755 467 11757
mp 615 11758 1993
mp 11753 11759 1993
mp 5393 11749 11760
intro 11761
intro 11762
gen 11763
mp 622 11741 11764
= 6798 142
imp 11766 89
all 11767
imp 11768 89
imp 9456 123
imp 10473 11770
spec 139 751 11756
spec 11771 127 11772
* 797 758
s 11774
= 7 11775
imp 11776 89
all 11777
imp 11778 89
* 1 11775
+ 11780 5
= 926 11781
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
imp 11779 11786
imp 11787 89
= 8 926
imp 11789 89
all 11790
imp 11791 89
imp 11788 11792
= 8 959
imp 11794 89
all 11795
imp 11796 89
imp 968 11797
all 11798
= 8 2168
imp 11800 89
all 11801
imp 11802 89
imp 10840 11803
all 11804
all 11805
spec 795 751 1993
spec 11806 467 11807
spec 11799 17 11808
spec 11793 1 11809
mp 10262 11810 1993
mp 11745 11773 11811
mp 11769 11812 1993
mp 615 11765 11813
imp 10356 11663
imp 1887 11815
all 11816
all 11817
imp 11818 89
all 11819
imp 11820 89
spec 11819 1 1993
= 5 467
imp 11823 89
= 901 758
imp 11825 89
all 11826
imp 11827 89
= 751 10953
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
imp 10952 11833
imp 11834 89
= 142 10953
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
imp 10952 11840
imp 11841 89
imp 11835 11842
imp 11828 11843
= 467 10326
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
imp 10324 11849
imp 11850 89
imp 11693 11851
imp 1315 11852
all 11853
spec 11854 5 1993
spec 11844 1 11855
mp 919 11856 1993
* 550 2168
s 11858
= 7 11859
imp 11860 89
all 11861
imp 11862 89
* 1 11859
+ 11864 5
= 2255 11865
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
imp 11863 11870
imp 11871 89
imp 11872 11835
imp 11828 11873
imp 10380 11693
imp 1315 11875
all 11876
spec 11877 5 1993
spec 11874 1 11878
mp 919 11879 1993
mp 10333 11880 1993
mp 11381 11857 11881
intro 11882
spec 10475 467 10476
spec 10482 467 10483
mp 1029 11885 1993
mp 4444 11884 11886
mp 11824 11887 1993
mp 919 11883 11888
mp 11280 1993 11889
intro 11890
* 6 926
s 11892
= 184 11893
imp 11894 89
all 11895
imp 11896 89
* 1 11893
+ 11898 17
= 142 11899
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
imp 11897 11904
imp 11905 89
subst 1462 5 467 1993 2758
* 1025 959
s 11908
= 7 11909
imp 11910 89
all 11911
imp 11912 89
* 1 11909
+ 11914 5
= 2168 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11913 11920
imp 11921 89
* 1883 926
s 11923
= 7 11924
imp 11925 89
all 11926
imp 11927 89
* 1 11924
+ 11929 5
= 142 11930
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 11928 11935
imp 11936 89
= 798 11909
imp 11938 89
all 11939
imp 11940 89
+ 11914 142
= 2168 11942
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 11941 11947
imp 11948 89
* 1883 2168
s 11950
= 2111 11951
imp 11952 89
all 11953
imp 11954 89
* 1 11951
+ 11956 467
= 2255 11957
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
imp 11955 11962
imp 11963 89
= 7 11951
imp 11965 89
all 11966
imp 11967 89
+ 11956 5
= 2255 11969
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11968 11974
imp 11975 89
imp 11976 7179
imp 11964 11977
* 2188 2255
s 11979
= 184 11980
imp 11981 89
all 11982
imp 11983 89
* 1 11980
+ 11985 17
= 2337 11986
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 11984 11991
imp 11992 89
= 7 11980
imp 11994 89
all 11995
imp 11996 89
+ 11985 5
= 2337 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 11997 12003
imp 12004 89
imp 12005 119
imp 11993 12006
all 12007
* 550 2337
s 12009
= 184 12010
imp 12011 89
all 12012
imp 12013 89
* 1 12010
+ 12015 17
= 2387 12016
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
imp 12014 12021
imp 12022 89
= 7 12010
imp 12024 89
all 12025
imp 12026 89
+ 12015 5
= 2387 12028
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
imp 12027 12033
imp 12034 89
imp 12035 119
imp 12023 12036
all 12037
all 12038
= 7957 705
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
imp 703 12044
imp 12045 89
= 7957 853
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
imp 852 12051
imp 12052 89
imp 12053 119
imp 12046 12054
all 12055
all 12056
all 12057
spec 866 959 1993
spec 12058 926 12059
spec 12039 467 12060
spec 12008 127 12061
spec 11978 1 12062
mp 11949 12063 1993
mp 11922 12064 1993
subst 11937 127 1 12065 1993
intro 12066
* 6 2168
s 12068
= 184 12069
imp 12070 89
all 12071
imp 12072 89
* 1 12069
+ 12074 17
= 2255 12075
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
imp 12073 12080
imp 12081 89
refl 467
law 12083
subst 3001 467 5 11907 12084
subst 12082 5 467 12085 1993
mp 11922 12067 12086
subst 11906 467 5 11907 12087
mp 11280 1993 12088
intro 12089
mp 11824 11891 12090
intro 12091
dne 12092
intro 12093
intro 12094
gen 12095
gen 12096
mp 11604 11822 12097
intro 12098
intro 12099
mp 11626 1993 1993
intro 12101
intro 12102
mp 11628 1993 12103
intro 12104
dne 12105
mp 11626 12100 12106
intro 12107
mp 11622 1993 1993
intro 12109
intro 12110
mp 11628 1993 12111
intro 12112
dne 12113
mp 11622 12108 12114
intro 12115
mp 11629 12116 1993
mp 11821 1993 12117
intro 12118
gen 12119
mp 11631 11814 12120
intro 12121
dne 12122
mp 11607 1993 12123
intro 12124
gen 12125
mp 11583 11600 12126
intro 12127
dne 12128
mp 11581 1993 12129
intro 12130
gen 12131
mp 11503 11574 12132
intro 12133
dne 12134
intro 12135
= 25 183
imp 12137 89
all 12138
imp 12139 89
imp 201 123
imp 12140 12141
spec 139 208 11756
spec 12142 17 12143
spec 117 1 1993
mp 117 12144 12145
mp 666 12146 1993
mp 535 12136 12147
intro 12148
intro 12149
gen 12150
mp 11522 11573 12151
mp 11506 11509 12152
intro 12153
intro 12154
intro 12155
gen 12156
gen 12157
gen 12158
gen 12159
mp 900 11497 12160
intro 12161
+ 713 5
= 12163 467
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 852 12168
imp 12169 89
+ 713 17
= 12171 467
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
imp 703 12176
imp 12177 89
= 901 11609
imp 12179 89
all 12180
imp 12181 89
* 11609 1
+ 12183 127
= 12184 751
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
imp 12182 12189
imp 12190 89
= 7 11609
imp 12192 89
all 12193
imp 12194 89
+ 12183 5
= 12196 751
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
imp 12195 12201
imp 12202 89
imp 12203 1674
imp 12191 12204
* 11636 1
+ 12206 17
= 12207 758
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
imp 11640 12212
imp 12213 89
= 7 11636
imp 12215 89
all 12216
imp 12217 89
+ 12206 5
= 12219 758
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 12218 12224
imp 12225 89
imp 12226 119
imp 12214 12227
all 12228
= 823 926
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 822 12234
imp 12235 89
= 556 926
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 554 12241
imp 12242 89
imp 12243 119
imp 12236 12244
all 12245
all 12246
spec 842 142 1993
spec 12247 452 12248
spec 12229 5 12249
spec 12205 1 12250
+ 11614 5
= 751 12252
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12195 12257
imp 12258 89
imp 12259 12203
* 753 1
+ 12261 5
= 12262 758
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
imp 757 12267
imp 12268 89
imp 767 12269
all 12270
= 926 459
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 457 12276
imp 12277 89
= 570 926
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
imp 457 12283
imp 12284 89
imp 12278 12285
all 12286
all 12287
spec 847 142 1993
spec 12288 127 12289
spec 12271 17 12290
spec 12260 5 12291
mp 712 12292 1993
mp 12178 12251 12293
spec 12260 1 12291
mp 860 12295 1993
mp 12170 12294 12296
intro 12297
intro 12298
gen 12299
gen 12300
gen 12301
gen 12302
gen 12303
mp 867 12162 12304
intro 12305
mp 457 1993 1993
intro 12307
intro 12308
mp 465 1993 12309
intro 12310
dne 12311
mp 457 1993 12312
mp 463 1993 1993
intro 12314
intro 12315
mp 465 1993 12316
intro 12317
dne 12318
spec 12173 1 1993
* 671 5
+ 12321 17
= 12322 1
subst 2990 142 459 1993 5523
= 12322 42
= 713 704
spec 66 453 1993
spec 12326 1 12327
refl 570
law 12329
subst 12325 569 458 12328 12330
subst 12323 459 142 12324 12331
mp 571 12320 12332
intro 12333
mp 12175 1993 12334
intro 12335
gen 12336
mp 462 12319 12337
intro 12338
dne 12339
mp 574 12313 12340
intro 12341
intro 12342
gen 12343
gen 12344
gen 12345
gen 12346
mp 848 12306 12347
intro 12348
imp 809 89
all 12350
+ 804 17
= 805 12352
= 5509 6597
= 142 127
imp 12354 12355
spec 5515 17 5516
spec 12356 804 12357
+ 9268 142
= 12359 1
= 751 1
* 799 1
+ 12362 127
+ 9268 127
= 12363 12364
= 901 799
imp 12366 89
all 12367
imp 12368 89
= 798 1025
imp 12370 89
all 12371
imp 12372 89
+ 1166 127
= 12374 751
+ 12362 142
= 12376 751
imp 12377 219
imp 12375 12378
imp 12373 12379
= 2111 1883
imp 12381 89
all 12382
imp 12383 89
+ 1319 142
= 12385 758
* 1025 1
+ 12387 467
= 12388 758
imp 12389 219
imp 12386 12390
imp 12384 12391
all 12392
= 2625 2188
imp 12394 89
all 12395
imp 12396 89
+ 2221 467
= 12398 926
* 1883 1
+ 12400 17
= 12401 926
imp 12402 219
imp 12399 12403
imp 12397 12404
all 12405
all 12406
= 798 3153
imp 12408 89
all 12409
imp 12410 89
+ 2306 127
= 12412 959
* 2188 1
+ 12414 17
= 12415 959
imp 12416 219
imp 12413 12417
imp 12411 12418
all 12419
all 12420
all 12421
all 5444
spec 817 467 1993
spec 12423 142 12424
spec 12422 17 12425
spec 12407 127 12426
spec 12393 1 12427
spec 12380 5 12428
mp 12369 12429 1993
mp 809 12430 1993
mp 806 12431 1993
mp 123 1997 12432
= 2111 1025
imp 12434 89
all 12435
imp 12436 89
= 12359 751
= 12363 751
imp 12439 535
imp 12438 12440
imp 12437 12441
= 2625 1883
imp 12443 89
all 12444
imp 12445 89
+ 1319 467
= 12447 758
+ 12387 142
= 12449 758
imp 12450 219
imp 12448 12451
imp 12446 12452
all 12453
= 2139 2188
imp 12455 89
all 12456
imp 12457 89
+ 2221 751
= 12459 926
imp 12460 12403
imp 12458 12461
all 12462
all 12463
spec 12422 127 12425
spec 12464 17 12465
spec 12454 5 12466
spec 12442 1 12467
mp 803 12468 1993
mp 806 12469 1993
mp 809 12470 1993
mp 219 12433 12471
subst 1462 5 1 12472 2758
subst 306 1 5 12473 2769
refl 12352
law 12475
subst 12365 5 1 12474 12476
= 1 12374
refl 808
law 12479
subst 12478 808 467 1993 12480
subst 12361 808 12352 12477 12481
subst 12360 467 12352 12482 1993
mp 12353 12358 12483
mp 9158 1993 12484
intro 12485
gen 12486
mp 12351 1993 12487
intro 12488
dne 12489
mp 37 1993 12490
intro 12491
gen 12492
mp 826 1993 12493
intro 12494
dne 12495
intro 12496
mp 834 1993 1993
intro 12498
intro 12499
mp 836 1993 12500
intro 12501
dne 12502
mp 834 12497 12503
intro 12504
mp 554 1993 1993
intro 12506
intro 12507
mp 836 1993 12508
intro 12509
dne 12510
mp 554 12505 12511
intro 12512
mp 837 12513 1993
intro 12514
mp 827 1993 1993
intro 12516
intro 12517
mp 829 1993 12518
intro 12519
dne 12520
mp 827 12515 12521
intro 12522
intro 7601
intro 12524
mp 829 1993 12525
intro 12526
dne 12527
mp 822 12523 12528
intro 12529
mp 830 12530 1993
intro 12531
intro 12532
gen 12533
gen 12534
gen 12535
gen 12536
mp 843 12349 12537
intro 12538
s 12359
+ 12540 1
= 12541 12359
imp 12542 89
all 12543
imp 12544 89
spec 196 805 1993
+ 12374 1
= 12547 12359
imp 12548 89
all 12549
imp 12550 89
= 12541 12374
imp 12552 89
all 12553
imp 12554 89
+ 9623 467
s 12556
+ 12557 1
* 1025 17
+ 12559 142
= 12558 12560
imp 12561 89
all 12562
imp 12563 89
+ 12560 1
= 12565 5
imp 12566 89
all 12567
imp 12568 89
= 12558 5
imp 12570 89
all 12571
imp 12572 89
imp 12569 12573
imp 12564 12574
* 1883 142
+ 12576 751
s 12577
+ 12578 1
= 12579 17
imp 12580 89
all 12581
imp 12582 89
= 12579 5
imp 12584 89
all 12585
imp 12586 89
imp 123 12587
imp 12583 12588
all 12589
s 805
spec 140 12591 1993
spec 12590 808 12592
spec 12575 805 12593
+ 9268 799
+ 12595 1
= 12596 12374
imp 12597 89
all 12598
imp 12599 89
= 12541 12595
imp 12601 89
all 12602
imp 12603 89
+ 9623 1025
= 12558 12605
imp 12606 89
all 12607
imp 12608 89
+ 12605 1
= 12610 5
imp 12611 89
all 12612
imp 12613 89
imp 12614 12573
imp 12609 12615
+ 804 797
spec 12590 12617 12592
spec 12616 808 12618
+ 9268 797
+ 12620 1
= 12621 12595
imp 12622 89
all 12623
imp 12624 89
= 12541 12620
imp 12626 89
all 12627
imp 12628 89
+ 9623 799
= 12558 12630
imp 12631 89
all 12632
imp 12633 89
+ 12630 1
= 12635 5
imp 12636 89
all 12637
imp 12638 89
imp 12639 12573
imp 12634 12640
+ 804 550
spec 12590 12642 12592
spec 12641 12617 12643
= 12591 12642
= 12540 1
imp 12646 12573
spec 125 12591 1993
spec 12647 12642 12648
= 1 12620
addS 804 127
law 12651
refl 12642
law 12653
subst 12650 12642 12591 12652 12654
mp 12645 12649 12655
mp 12629 12644 12656
+ 9268 1
= 12658 9268
imp 12659 89
all 12660
imp 12661 89
+ 9623 1
= 12663 9623
imp 12664 89
all 12665
imp 12666 89
+ 9623 5
= 12635 12668
imp 12669 89
all 12670
imp 12671 89
imp 5579 12672
imp 12667 12673
+ 12576 1
= 12675 12576
imp 12676 89
all 12677
imp 12678 89
+ 12576 17
+ 12680 1
+ 12576 5
= 12681 12682
imp 12683 89
all 12684
imp 12685 89
imp 123 12686
imp 12679 12687
all 12688
+ 10653 1
= 12690 127
imp 12691 89
all 12692
imp 12693 89
+ 10653 17
+ 12695 1
= 12696 150
imp 12697 89
all 12698
imp 12699 89
imp 123 12700
imp 12694 12701
all 12702
all 12703
spec 159 804 1993
spec 12704 804 12705
spec 12689 550 12706
spec 12674 797 12707
spec 107 804 1993
mp 12662 12708 12709
mp 803 12710 1993
mp 12625 12657 12711
mp 12604 12619 12712
+ 1166 1
= 12714 12374
imp 12715 89
all 12716
imp 12717 89
= 12596 1166
imp 12719 89
all 12720
imp 12721 89
= 12610 12559
imp 12723 89
all 12724
imp 12725 89
+ 12559 1
= 12727 5
imp 12728 89
all 12729
imp 12730 89
imp 12731 12614
imp 12726 12732
+ 12576 1883
+ 12734 1
= 12735 17
imp 12736 89
all 12737
imp 12738 89
= 12735 5
imp 12740 89
all 12741
imp 12742 89
imp 123 12743
imp 12739 12744
all 12745
spec 140 12617 1993
spec 12746 807 12747
spec 12733 808 12748
* 799 183
+ 12750 1
= 12751 1166
imp 12752 89
all 12753
imp 12754 89
= 12596 12750
imp 12756 89
all 12757
imp 12758 89
* 1025 550
= 12610 12760
imp 12761 89
all 12762
imp 12763 89
+ 12760 1
= 12765 5
imp 12766 89
all 12767
imp 12768 89
imp 12769 12614
imp 12764 12770
* 797 6
spec 12746 12772 12747
spec 12771 807 12773
= 12617 12772
= 12595 1
imp 12776 12614
spec 125 12617 1993
spec 12777 12772 12778
= 1 12750
mulS 797 5
law 12781
refl 12772
law 12783
subst 12780 12772 12617 12782 12784
mp 12775 12779 12785
mp 12759 12774 12786
= 12765 1319
imp 12788 89
all 12789
imp 12790 89
imp 4468 12791
imp 9622 12792
= 2139 1883
imp 12794 89
all 12795
imp 12796 89
* 1883 17
+ 12798 1
= 12799 2221
imp 12800 89
all 12801
imp 12802 89
imp 123 12803
imp 12797 12804
all 12805
= 2189 127
imp 12807 89
all 12808
imp 12809 89
* 2188 17
+ 12811 1
= 12812 163
imp 12813 89
all 12814
imp 12815 89
imp 123 12816
imp 12810 12817
all 12818
all 12819
spec 172 797 1993
spec 12820 797 12821
spec 12806 6 12822
spec 12793 1 12823
mp 9618 12824 9656
mp 201 12825 1993
mp 12755 12787 12826
mp 12722 12749 12827
= 808 808
spec 12716 17 1993
mp 12829 12830 12480
intro 12831
mp 12718 12828 12832
mp 12600 12713 12833
mp 12555 12594 12834
= 808 805
= 12374 1
imp 12837 12569
spec 125 808 1993
spec 12838 805 12839
= 1 12359
refl 805
law 12842
subst 12841 805 467 1993 12843
subst 12837 467 805 12844 1993
mp 12836 12840 12845
mp 12551 12835 12846
mp 12545 12546 12847
intro 12848
imp 219 89
spec 251 1 1993
spec 250 5 12851
mp 12850 12852 1993
mp 201 12849 12853
intro 12854
dne 12855
intro 12856
intro 12857
intro 12858
gen 12859
gen 12860
gen 12861
gen 12862
gen 12863
gen 12864
mp 818 12539 12865
intro 12866
+ 5 458
= 12868 142
spec 4437 458 1993
* 5 671
+ 17 12871
= 12872 1
spec 4988 458 4989
subst 12873 459 142 12324 12874
mp 12869 12870 12875
intro 12876
mp 4439 1993 12877
intro 12878
gen 12879
mp 462 12319 12880
intro 12881
dne 12882
intro 12883
gen 12884
gen 12885
gen 12886
gen 12887
mp 796 12867 12888
intro 12889
s 5468
* 12891 1
* 11609 17
s 12893
= 12892 12894
imp 12895 89
all 12896
imp 12897 89
imp 1626 12898
all 12899
imp 12900 89
all 12901
imp 219 619
imp 357 12903
all 12904
* 6 751
s 12906
* 12907 1
* 10249 17
s 12909
= 12908 12910
imp 12911 89
all 12912
imp 12913 89
imp 666 12914
all 12915
imp 12916 89
all 12917
imp 12918 89
imp 12905 12919
imp 611 12920
spec 685 17 1993
spec 12921 5 12922
mp 736 12923 1993
mp 739 12924 1993
+ 11614 127
= 5 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12182 12931
imp 12932 89
imp 935 11280
imp 919 12934
all 12935
all 12936
imp 12937 89
imp 12933 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
s 12321
* 670 467
+ 12945 17
* 12944 12946
+ 467 12947
= 12948 705
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 703 12953
imp 12954 89
* 11636 127
s 12956
* 11635 758
+ 12958 142
* 12957 12959
+ 758 12960
= 12961 760
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
imp 757 12966
imp 12967 89
imp 767 12968
imp 750 12969
all 12970
all 12971
imp 12972 89
imp 12955 12973
imp 12974 89
s 569
* 452 142
+ 12977 5
* 12976 12978
+ 142 12979
spec 12941 12980 1993
= 25 670
imp 12982 89
all 12983
imp 12984 89
imp 136 10481
spec 190 5 1993
spec 12986 452 12987
= 143 670
imp 12989 89
all 12990
imp 12991 89
imp 7158 136
imp 5379 12993
= 143 17
imp 12995 89
all 12996
imp 12997 89
imp 123 871
imp 12998 12999
all 13000
spec 140 5 1993
spec 13001 127 13002
spec 12994 452 13003
mp 4353 13004 1993
+ 10152 1
= 13006 670
imp 13007 89
all 13008
imp 13009 89
= 143 10152
imp 13011 89
all 13012
imp 13013 89
* 51 467
= 5380 13015
imp 13016 89
all 13017
imp 13018 89
+ 13015 1
= 13020 5
imp 13021 89
all 13022
imp 13023 89
imp 13024 7158
imp 13019 13025
= 5385 17
imp 13027 89
all 13028
imp 13029 89
imp 123 5389
imp 13030 13031
all 13032
spec 140 127 1993
spec 13033 9748 13034
spec 13026 452 13035
= 127 9748
spec 7180 9748 7181
= 1 10152
spec 56 127 1993
refl 9748
law 13041
subst 13039 9748 127 13040 13042
mp 13037 13038 13043
mp 13014 13036 13044
= 143 142
imp 13046 89
all 13047
imp 13048 89
= 13020 804
imp 13050 89
all 13051
imp 13052 89
imp 7158 13053
imp 5331 13054
= 353 799
imp 13056 89
all 13057
imp 13058 89
+ 9354 1
= 13060 1166
imp 13061 89
all 13062
imp 13063 89
imp 123 13064
imp 13059 13065
all 13066
= 13060 163
imp 13068 89
all 13069
imp 13070 89
imp 123 13071
imp 736 13072
all 13073
all 13074
spec 172 51 1993
spec 13075 183 13076
spec 13067 127 13077
spec 13055 127 13078
spec 507 17 1993
mp 5327 13079 13080
spec 107 127 1993
mp 13049 13081 13082
mp 13010 13045 13083
mp 12992 13005 13084
mp 12985 12988 13085
mp 703 1993 13086
* 1 12978
+ 13088 142
* 13089 453
+ 13090 5
= 12980 13091
spec 12950 13089 1993
s 713
* 13094 12946
+ 467 13095
* 1 12946
+ 13097 467
* 13098 671
+ 13099 17
= 13096 13100
s 12183
* 11608 751
+ 13103 5
* 13102 13104
+ 751 13105
* 1 13104
+ 13107 751
* 13108 11609
+ 13109 5
= 13106 13110
all 13111
s 12206
* 11635 17
+ 13114 5
* 13113 13115
+ 17 13116
* 1 13115
+ 13118 17
* 13119 11636
+ 13120 5
= 13117 13121
all 13122
all 13123
spec 698 452 1993
spec 13124 142 13125
spec 13112 5 13126
spec 13101 1 13127
mp 13092 13093 13128
intro 13129
mp 12952 13087 13130
intro 13131
mp 12955 1993 13132
= 12261 12960
imp 13134 89
all 13135
imp 13136 89
* 10815 1
= 13138 5
imp 13139 89
all 13140
imp 13141 89
+ 926 5
= 13143 10852
imp 13144 89
all 13145
imp 13146 89
imp 13147 89
imp 10851 13148
imp 13149 89
imp 13142 13150
imp 10859 13151
+ 13103 127
* 12894 13153
= 184 10861
imp 13155 89
all 13156
imp 13157 89
+ 10866 17
= 959 13159
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
imp 13158 13164
imp 13165 89
* 10861 1
= 13167 5
imp 13168 89
all 13169
imp 13170 89
+ 959 5
= 13172 13159
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
imp 13158 13177
imp 13178 89
imp 13171 13179
imp 13166 13180
all 13181
= 184 11389
imp 13183 89
all 13184
imp 13185 89
+ 11394 17
= 2168 13187
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 13186 13192
imp 13193 89
* 11389 1
= 13195 5
imp 13196 89
all 13197
imp 13198 89
+ 2168 5
= 13200 13187
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
imp 13186 13205
imp 13206 89
imp 13199 13207
imp 13194 13208
all 13209
all 13210
= 2255 705
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 703 13216
imp 13217 89
+ 2255 5
= 13219 705
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 703 13224
imp 13225 89
imp 717 13226
imp 13218 13227
all 13228
all 13229
all 13230
spec 731 751 1993
spec 13231 467 13232
spec 13211 5 13233
spec 13182 1 13234
spec 13152 13154 13235
mp 767 13236 1993
= 12261 12957
imp 13238 89
all 13239
imp 13240 89
* 1025 758
s 13242
* 13243 142
s 13244
= 13138 13245
imp 13246 89
all 13247
imp 13248 89
* 13245 5
= 13138 13250
imp 13251 89
all 13252
imp 13253 89
imp 13249 13254
= 13167 17
imp 13256 89
all 13257
imp 13258 89
= 13167 69
imp 13260 89
all 13261
imp 13262 89
imp 13259 13263
all 13264
spec 527 12891 1993
spec 13265 12894 13266
spec 13255 13153 13267
* 6 758
s 13269
* 13270 1
= 13271 13245
imp 13272 89
all 13273
imp 13274 89
imp 4917 13275
spec 13276 5 1993
mp 750 13277 1993
mp 13241 13268 13278
mp 13137 13237 13279
intro 13280
intro 13281
gen 13282
gen 13283
mp 12972 13133 13284
intro 13285
mp 12975 12981 13286
intro 13287
mp 12943 1993 13288
intro 13289
gen 13290
mp 12902 12925 13291
intro 13292
dne 13293
intro 13294
intro 13295
intro 13296
gen 13297
gen 13298
gen 13299
gen 13300
mp 791 12890 13301
intro 13302
mp 703 1993 1993
intro 13304
intro 13305
mp 711 1993 13306
intro 13307
dne 13308
mp 703 1993 13309
mp 709 1993 1993
intro 13311
intro 13312
mp 711 1993 13313
intro 13314
dne 13315
+ 751 17
= 13317 12926
imp 13318 89
all 13319
imp 13320 89
= 12183 17
imp 13322 89
all 13323
+ 758 127
+ 11641 142
= 13325 13326
imp 13327 89
all 13328
imp 13329 89
* 8 11609
+ 13331 127
= 13317 13332
spec 13328 8 1993
* 18 11636
+ 13335 142
= 6597 13336
* 5 11609
+ 13338 127
refl 751
law 13340
subst 3028 751 13339 1993 13341
* 17 11636
+ 13343 142
+ 13344 1
= 13345 13336
* 11636 5
= 1 13347
refl 12183
law 13349
subst 13348 12183 17 1993 13350
subst 1443 17 12183 13351 5722
+ 13344 13347
= 13353 1
* 1 3895
* 5 3895
+ 468 127
+ 13356 13357
+ 5 13358
+ 4129 13359
+ 13355 13360
+ 1 13361
= 1 13336
= 13336 1
+ 13356 468
+ 5 13365
+ 4129 13366
+ 13355 13367
+ 1 13368
+ 13369 127
* 5 3957
* 17 3957
+ 13372 6178
+ 17 13373
+ 1073 13374
+ 13371 13375
+ 5 13376
+ 13377 142
= 13378 1
+ 13368 127
+ 1 13380
+ 13376 142
+ 5 13382
= 13383 8
= 13382 1
+ 13367 127
+ 13355 13386
+ 13375 142
+ 13371 13388
+ 13371 1
= 13389 13390
= 13388 1
+ 13366 127
+ 4129 13393
+ 13374 142
+ 1073 13395
+ 1073 1
= 13396 13397
= 13395 1
+ 13365 127
+ 5 13400
+ 13373 142
+ 17 13402
= 13403 25
+ 13373 1
+ 6178 1
+ 13372 13406
= 13405 13407
* 751 758
* 127 13409
+ 13410 5
+ 13411 1
+ 13410 8
= 13412 13413
all 13414
spec 23 13356 1993
spec 13415 468 13416
spec 13408 127 13417
refl 13401
law 13419
subst 13404 13400 13358 13418 13420
+ 13374 1
+ 17 13405
= 13422 13423
+ 127 8
= 174 13425
all 13426
spec 23 5 1993
spec 13427 13365 13428
spec 13424 127 13429
subst 13399 13401 13359 13421 13430
refl 13394
law 13432
subst 13398 13393 13359 13431 13433
+ 13375 1
+ 1073 13422
= 13435 13436
+ 6317 5
+ 13438 1
+ 6317 8
= 13439 13440
all 13441
spec 23 4129 1993
spec 13442 13366 13443
spec 13437 127 13444
subst 13392 13394 13360 13434 13445
refl 13387
law 13447
subst 13391 13386 13360 13446 13448
+ 13376 1
+ 13371 13435
= 13450 13451
* 17 13409
+ 13453 5
+ 13454 1
+ 13453 8
= 13455 13456
all 13457
spec 23 13355 1993
spec 13458 13367 13459
spec 13452 127 13460
subst 13385 13387 13361 13449 13461
refl 13381
law 13463
subst 13384 13380 13361 13462 13464
+ 13377 1
+ 5 13450
= 13466 13467
spec 23 1 1993
spec 22 13368 13469
spec 13468 127 13470
subst 13379 13381 13362 13465 13471
= 13336 5509
= 13335 1
+ 3895 467
+ 51 13475
* 13 13476
+ 3957 751
+ 51 13478
* 7009 13479
= 13480 1
+ 13355 4129
+ 1 13482
+ 13483 13366
+ 13371 1073
+ 5 13485
+ 13486 13374
= 13487 1
+ 13482 13366
+ 1 13489
+ 13485 13374
+ 5 13491
= 13492 8
+ 13485 1
+ 13371 13397
= 13494 13495
spec 13458 4129 13459
spec 13496 13366 13497
refl 13490
law 13499
subst 13493 13489 13368 13498 13500
+ 13486 1
+ 5 13494
= 13502 13503
spec 22 13482 13469
spec 13504 13366 13505
subst 13488 13490 13369 13501 13506
* 1 13476
* 5 13476
+ 13508 13509
* 5 13479
* 17 13479
+ 13511 13512
= 13513 1
+ 13483 13509
+ 13486 13512
= 13516 13502
= 13512 1
* 5 13475
+ 1944 13519
* 17 13478
+ 3661 13521
= 13522 1
+ 5 13519
+ 17 13521
= 13525 25
+ 3957 1
* 17 13527
+ 13372 70
= 13528 13529
* 127 8
+ 163 394
= 13531 13532
all 13533
spec 74 5 1993
spec 13534 3895 13535
spec 13530 467 13536
refl 13524
law 13538
subst 13526 13519 13365 13537 13539
+ 1 13521
= 13522 13541
refl 13520
law 13543
subst 13542 1944 5 8478 13544
subst 13523 13524 13366 13540 13545
* 17 353
+ 3661 70
= 13547 13548
spec 13534 51 13535
spec 13549 13475 13550
subst 13518 13520 13366 13546 13551
refl 13515
law 13553
subst 13517 13509 13366 13552 13554
+ 1 13512
= 13513 13556
= 13511 1
* 1 13475
+ 52 13559
* 5 13478
+ 1944 13561
= 13562 1
+ 1 13559
+ 5 13561
= 13565 8
* 5 13527
+ 13371 59
= 13567 13568
spec 74 1 1993
spec 73 3895 13570
spec 13569 467 13571
refl 13564
law 13573
subst 13566 13559 13482 13572 13574
+ 1 13561
= 13562 13576
spec 53 1 1993
refl 13560
law 13579
subst 13577 52 1 13578 13580
subst 13563 13564 13483 13575 13581
* 5 353
+ 1944 59
= 13583 13584
spec 73 51 13570
spec 13585 13475 13586
subst 13558 13560 13483 13582 13587
refl 13510
law 13589
subst 13557 13508 13483 13588 13590
subst 13514 13515 13484 13555 13591
* 7009 1
+ 59 70
= 13593 13594
spec 80 1 1993
spec 79 5 13596
spec 13595 13476 13597
subst 13481 13510 13484 13592 13598
subst 13481 13484 13369 13507 13599
* 13 11609
* 7009 11636
= 13602 13593
= 11636 1
+ 13475 51
+ 13478 51
= 13606 1
+ 51 467
+ 3895 13608
+ 3957 353
+ 51 13527
= 13610 13611
+ 13409 8
+ 13409 1
+ 5 13614
= 13613 13615
all 13616
spec 34 3895 1993
spec 13617 51 13618
spec 13612 467 13619
+ 3895 8807
+ 751 51
+ 3957 13622
= 13623 13527
spec 6669 51 6670
refl 13621
law 13626
subst 13624 8807 13608 13625 13627
+ 13478 1
+ 3957 5385
= 13629 13630
+ 13409 5
+ 13632 1
= 13633 13613
all 13634
spec 23 3895 1993
spec 13635 467 13636
spec 13631 51 13637
subst 13607 13621 13609 13628 13638
subst 13607 13609 13476 13620 13639
s 13475
= 1 13606
+ 13475 0
s 13643
+ 13478 0
s 13645
= 13646 208
add0 13475
law 13648
refl 13644
law 13650
subst 13647 13643 13475 13649 13651
addS 13475 0
law 13653
subst 13607 13644 13641 13652 13654
refl 13605
law 13656
subst 13642 13605 13641 13655 13657
= 11636 208
= 11635 1
* 8793 467
* 13608 751
= 13662 1
+ 467 3895
spec 6669 3895 6670
+ 13015 3895
* 51 751
+ 13667 3957
+ 1 3957
= 13668 13669
spec 56 467 1993
refl 13666
law 13672
subst 13670 13015 467 13671 13673
* 13608 1
+ 55 1531
= 13675 13676
+ 51 5
* 13678 1
+ 55 59
= 13679 13680
all 13681
spec 80 51 1993
spec 13682 142 13683
spec 13677 467 13684
subst 13663 13666 13664 13674 13685
subst 13663 13664 13475 13665 13686
= 11635 6204
= 799 1
= 1 8807
= 8807 1
+ 142 0
s 13692
= 8391 208
add0 142
law 13695
refl 13693
law 13697
subst 13694 13692 142 13696 13698
addS 142 0
law 13700
subst 13691 13693 797 13699 13701
refl 8805
law 13703
subst 13690 8805 797 13702 13704
subst 13689 8805 8793 8810 13705
refl 11608
law 13707
subst 13688 797 8793 13706 13708
subst 13660 13661 13475 13687 13709
refl 11609
law 13711
subst 13659 11608 13475 13710 13712
subst 13604 13641 13605 13658 13713
subst 13604 13605 13476 13640 13714
refl 13601
law 13716
subst 13603 11609 13476 13715 13717
= 13335 11641
refl 13331
law 13720
subst 13719 8 13 7031 13721
subst 13474 13601 13477 13718 13722
subst 13474 13477 13369 13600 13723
refl 13332
law 13725
subst 13473 13331 13369 13724 13726
subst 13364 13370 13362 13472 13727
subst 13363 13332 13362 13728 13726
+ 13359 13483
+ 6178 142
+ 13372 13731
+ 17 13732
+ 13733 13486
= 13734 1
+ 4129 13358
+ 13355 13736
+ 1 13737
+ 5 13738
+ 1073 13732
+ 13371 13740
+ 5 13741
+ 17 13742
= 13743 1
+ 5 13737
+ 1 13745
+ 17 13741
+ 5 13747
= 13748 8
= 13747 1
+ 5 13736
+ 13355 13751
+ 17 13740
+ 13371 13753
= 13754 13390
+ 17 13397
+ 1073 25
= 13756 13757
+ 5 128
= 13425 13759
all 13760
spec 34 5 1993
spec 13761 4129 13762
spec 13758 13358 13763
refl 13752
law 13765
subst 13755 13751 13360 13764 13766
+ 17 13390
+ 13371 25
= 13768 13769
spec 13761 13355 13762
spec 13770 13736 13771
subst 13750 13752 13361 13767 13772
refl 13746
law 13774
subst 13749 13745 13361 13773 13775
spec 13761 1 13762
spec 32 13737 13777
subst 13744 13746 13362 13776 13778
+ 13358 13483
+ 5 13780
+ 13732 13486
+ 17 13782
= 13783 25
= 13782 1
+ 4129 13357
+ 13355 13786
+ 1 13787
+ 13356 13788
+ 1073 13731
+ 13371 13790
+ 5 13791
+ 13372 13792
= 13793 1
+ 13356 13787
+ 1 13795
+ 13372 13791
+ 5 13797
= 13798 8
= 13797 1
+ 13356 13786
+ 13355 13801
+ 13372 13790
+ 13371 13803
= 13804 13390
+ 13372 13397
+ 13372 1
+ 1073 13807
= 13806 13808
+ 13410 1
+ 5 13810
= 13413 13811
all 13812
spec 34 13356 1993
spec 13813 4129 13814
spec 13809 13357 13815
refl 13802
law 13817
subst 13805 13801 13736 13816 13818
+ 13372 13390
+ 13371 13807
= 13820 13821
spec 13813 13355 13814
spec 13822 13786 13823
subst 13800 13802 13737 13819 13824
refl 13796
law 13826
subst 13799 13795 13737 13825 13827
+ 13372 8
+ 5 13807
= 13829 13830
spec 13813 1 13814
spec 13831 13787 13832
subst 13794 13796 13738 13828 13833
+ 13357 13483
+ 13356 13835
+ 13731 13486
+ 13372 13837
= 13838 13807
= 13837 1
+ 4129 127
+ 13355 13841
+ 1 13842
+ 468 13843
+ 1073 142
+ 13371 13845
+ 5 13846
+ 6178 13847
= 13848 1
+ 468 13842
+ 1 13850
+ 6178 13846
+ 5 13852
= 13853 8
= 13852 1
+ 468 13841
+ 13355 13856
+ 6178 13845
+ 13371 13858
= 13859 13390
+ 6178 13397
+ 1073 13406
= 13861 13862
+ 3394 8
+ 3394 1
+ 5 13865
= 13864 13866
all 13867
spec 34 468 1993
spec 13868 4129 13869
spec 13863 127 13870
refl 13857
law 13872
subst 13860 13856 13786 13871 13873
+ 6178 13390
+ 13371 13406
= 13875 13876
spec 13868 13355 13869
spec 13877 13841 13878
subst 13855 13857 13787 13874 13879
refl 13851
law 13881
subst 13854 13850 13787 13880 13882
+ 6178 8
+ 5 13406
= 13884 13885
spec 13868 1 13869
spec 13886 13842 13887
subst 13849 13851 13788 13883 13888
+ 127 13483
+ 468 13890
+ 142 13486
+ 6178 13892
= 13893 13406
= 13892 1
+ 127 13482
+ 1 13896
+ 142 13485
+ 5 13898
= 13899 8
= 13898 1
+ 127 4129
+ 13355 13902
+ 142 1073
+ 13371 13904
= 13905 13390
spec 6186 4129 6187
refl 13903
law 13908
subst 13906 13902 13841 13907 13909
+ 142 13390
+ 13371 143
= 13911 13912
+ 467 8
+ 5 5380
= 13914 13915
all 13916
spec 34 127 1993
spec 13917 13355 13918
spec 13913 4129 13919
subst 13901 13903 13842 13910 13920
refl 13897
law 13922
subst 13900 13896 13842 13921 13923
spec 13917 1 13918
spec 8800 13482 13925
subst 13895 13897 13843 13924 13926
refl 13891
law 13928
subst 13894 13890 13843 13927 13929
+ 13731 1
+ 6178 143
= 13931 13932
+ 3394 5
+ 13934 1
= 13935 13864
all 13936
spec 23 468 1993
spec 13937 127 13938
spec 13933 13483 13939
subst 13840 13891 13844 13930 13940
subst 13840 13844 13788 13889 13941
refl 13836
law 13943
subst 13839 13835 13788 13942 13944
+ 13732 1
+ 13372 13931
= 13946 13947
spec 13415 13357 13416
spec 13948 13483 13949
subst 13785 13836 13789 13945 13950
subst 13785 13789 13738 13834 13951
refl 13781
law 13953
subst 13784 13780 13738 13952 13954
+ 13733 1
+ 17 13946
= 13956 13957
spec 13427 13358 13428
spec 13958 13483 13959
subst 13735 13781 13739 13955 13960
subst 13735 13739 13362 13779 13961
+ 13359 12183
+ 13733 13347
= 13964 13956
= 13347 1
* 13476 1
* 13479 5
= 13968 1
* 13475 1
+ 55 13970
* 13478 5
+ 433 13972
= 13973 1
+ 1 13970
+ 5 13972
= 13976 8
= 13972 1
+ 4182 1531
* 3957 5
+ 13980 3971
= 13981 1
+ 13355 1531
+ 13371 3971
= 13984 13390
= 2096 6204
spec 66 467 1993
spec 13986 1 13987
refl 13983
law 13989
subst 13985 1531 4129 13988 13990
= 13981 7330
= 13980 1
* 142 4129
* 467 1073
= 13995 1
* 4155 467
* 468 1
* 5 1531
= 13998 13999
spec 85 142 4252
spec 14000 467 14001
* 1564 467
* 1529 751
= 14004 6204
spec 4130 1 4131
refl 14003
law 14007
subst 14005 1564 4155 14006 14008
= 1 14004
* 3971 1
* 751 59
= 14011 14012
all 14013
spec 86 142 1993
spec 14014 1 14015
spec 4167 467 14016
subst 14010 14003 13994 14017 14008
subst 13996 14003 13997 14009 14018
subst 13996 13997 13355 14002 14019
* 467 3971
= 14021 1531
refl 4183
law 14023
subst 14022 1531 4129 13988 14024
* 3957 1
* 467 2096
= 14026 14027
spec 14014 467 14015
spec 14028 1 14029
subst 13993 4183 13994 14025 14030
subst 13993 13994 13355 14020 14031
refl 13979
law 14033
subst 13992 4182 13355 14032 14034
subst 13982 13983 13482 13991 14035
* 13478 1
+ 14026 2096
= 14037 14038
* 13632 1
* 13409 1
+ 14041 59
= 14040 14042
all 14043
spec 80 3895 1993
spec 14044 467 14045
spec 14039 1 14046
subst 13978 13979 13482 14036 14047
refl 13975
law 14049
subst 13977 13970 13482 14048 14050
+ 1 13972
= 13973 14052
refl 13971
law 14054
subst 14053 55 1 7742 14055
subst 13974 13975 13483 14051 14056
* 13479 1
+ 55 14037
= 14058 14059
spec 13682 13475 13683
spec 14060 1 14061
subst 13969 13971 13483 14057 14062
= 13347 64
subst 14064 11609 13476 13715 13350
subst 13966 13967 13483 14063 14065
refl 13963
law 14067
subst 13965 12183 13483 14066 14068
+ 1 13347
= 13353 14070
= 13344 1
= 13344 5509
= 13343 1
= 13343 70
refl 13338
law 14076
subst 14075 11609 13476 13715 14077
subst 14074 13509 13366 13552 14078
refl 13339
law 14080
subst 14073 13338 13366 14079 14081
subst 14072 13393 13359 13431 14082
+ 13339 12183
refl 14084
law 14085
subst 14071 13339 13359 14083 14086
subst 13354 13963 13730 14069 14087
subst 13354 13730 13362 13962 14088
subst 13354 13362 13332 13729 14089
subst 13346 12183 17 13352 14090
subst 13337 13339 751 13342 14091
mp 13333 13334 14092
intro 14093
mp 13330 1993 14094
intro 14095
gen 14096
mp 13324 1993 14097
intro 14098
dne 14099
mp 13321 1993 14100
intro 14101
gen 14102
mp 708 13316 14103
intro 14104
dne 14105
mp 722 13310 14106
intro 14107
intro 14108
intro 14109
gen 14110
gen 14111
gen 14112
gen 14113
gen 14114
mp 732 13303 14115
intro 14116
* 902 1659
+ 127 14118
= 14119 1
* 1 1919
* 127 127
* 17 14122
* 1 14123
+ 17 1799
+ 5 14125
+ 14124 14126
+ 4235 14127
+ 14121 14128
+ 64 14129
* 5 1659
+ 14131 127
* 14132 797
+ 14133 17
= 1 14134
= 14134 1
+ 14124 14125
+ 4235 14137
+ 14121 14138
+ 64 14139
+ 14140 5
* 5 1794
* 142 142
* 127 14143
* 5 14144
+ 127 3602
+ 14145 14146
+ 4134 14147
+ 14142 14148
+ 3630 14149
+ 14150 17
= 14151 1
+ 14139 5
+ 64 14153
+ 14149 17
+ 3630 14155
+ 3630 1
= 14156 14157
= 14155 1
+ 14138 5
+ 14121 14160
+ 14148 17
+ 14142 14162
+ 14142 1
= 14163 14164
= 14162 1
+ 14137 5
+ 4235 14167
+ 14147 17
+ 4134 14169
+ 4134 1
= 14170 14171
= 14169 1
+ 14125 5
+ 14124 14174
+ 14146 17
+ 14145 14176
+ 14145 1
= 14177 14178
= 14176 1
+ 5 1799
+ 17 14181
+ 127 25
+ 17 128
= 14183 14184
spec 8801 5 8802
spec 14185 1799 14186
+ 1799 5
+ 17 14188
+ 3602 17
+ 127 14190
= 14191 128
+ 3602 1
+ 1 3602
= 14193 14194
spec 15 1799 1993
spec 14195 5 14196
refl 14189
law 14198
subst 14192 14188 14181 14197 14199
+ 14146 1
+ 127 14193
= 14201 14202
spec 8818 1799 8819
spec 14203 5 14204
subst 14180 14189 14182 14200 14205
subst 14180 14182 14126 14187 14206
refl 14175
law 14208
subst 14179 14174 14126 14207 14209
+ 14147 1
+ 14145 14201
= 14211 14212
* 467 467
* 142 14214
* 17 14215
+ 14216 5
+ 14217 1
+ 14216 8
= 14218 14219
all 14220
spec 23 14124 1993
spec 14221 14125 14222
spec 14213 5 14223
subst 14173 14175 14127 14210 14224
refl 14168
law 14226
subst 14172 14167 14127 14225 14227
+ 14148 1
+ 4134 14211
= 14229 14230
* 17 3895
+ 14232 5
+ 14233 1
+ 14232 8
= 14234 14235
all 14236
spec 23 4235 1993
spec 14237 14137 14238
spec 14231 5 14239
subst 14166 14168 14128 14228 14240
refl 14161
law 14242
subst 14165 14160 14128 14241 14243
+ 14149 1
+ 14142 14229
= 14245 14246
* 17 1033
+ 14248 5
+ 14249 1
+ 14248 8
= 14250 14251
all 14252
spec 23 14121 1993
spec 14253 14138 14254
spec 14247 5 14255
subst 14159 14161 14129 14244 14256
refl 14154
law 14258
subst 14158 14153 14129 14257 14259
+ 14150 1
+ 3630 14245
= 14261 14262
+ 14188 1
+ 1799 8
= 14264 14265
all 14266
spec 23 64 1993
spec 14267 14139 14268
spec 14263 5 14269
subst 14152 14154 14130 14260 14270
= 14134 42
= 14133 1
+ 4235 17
+ 64 14274
* 14275 8748
+ 4134 127
+ 3630 14277
* 14278 8793
= 14279 1
+ 64 14121
+ 14281 14138
+ 3630 14142
+ 14283 1
+ 3630 14164
= 14284 14285
spec 14267 14121 14268
spec 14286 14138 14287
* 64 8748
* 14274 8748
+ 14289 14290
* 3630 8793
* 14277 8793
+ 14292 14293
= 14294 1
+ 14281 14290
+ 14283 14293
= 14297 14284
= 14293 1
+ 4235 14124
+ 14300 14125
+ 4134 14145
+ 14302 1
+ 4134 14178
= 14303 14304
spec 14237 14124 14238
spec 14305 14125 14306
* 4235 8748
* 17 8748
+ 14308 14309
* 4134 8793
* 127 8793
+ 14311 14312
= 14313 1
+ 14300 14309
+ 14302 14312
= 14316 14303
= 14312 1
+ 3661 1799
+ 2870 3602
= 14320 14194
refl 14319
law 14322
subst 14321 3661 17 3662 14323
* 127 353
+ 2870 394
= 14325 14326
* 142 8
+ 1562 1564
= 14328 14329
all 14330
spec 74 17 1993
spec 14331 51 14332
spec 14327 127 14333
subst 14318 14319 14125 14324 14334
refl 14315
law 14336
subst 14317 14309 14125 14335 14337
+ 1 14312
= 14313 14339
= 14311 1
* 4235 51
* 4235 127
+ 14342 14343
* 4134 51
* 4134 142
+ 14345 14346
= 14347 1
+ 4235 14343
+ 4134 14346
= 14350 14171
= 14346 1
* 1799 127
* 1 14353
* 3602 142
* 5 14355
= 14356 59
spec 4304 127 4305
refl 14354
law 14359
subst 14357 14353 14123 14358 14360
* 4134 1
* 5 4302
= 14362 14363
spec 85 1799 4252
spec 14364 127 14365
subst 14352 14354 14124 14361 14366
refl 14349
law 14368
subst 14351 14343 14124 14367 14369
+ 1 14346
= 14347 14371
spec 53 4235 1993
refl 14344
law 14374
subst 14372 14342 4235 14373 14375
subst 14348 14349 14300 14370 14376
* 4134 353
+ 14345 14362
= 14378 14379
* 14232 8
* 14232 5
* 14232 1
+ 14382 14383
= 14381 14384
all 14385
spec 74 4235 1993
spec 14386 51 14387
spec 14380 127 14388
subst 14341 14344 14300 14377 14389
refl 14310
law 14391
subst 14340 14308 14300 14390 14392
subst 14314 14315 14301 14338 14393
* 14277 1
+ 14362 394
= 14395 14396
* 14233 1
+ 14383 59
= 14398 14399
all 14400
spec 80 4235 1993
spec 14401 17 14402
spec 14397 8748 14403
subst 14299 14310 14301 14394 14404
subst 14299 14301 14138 14307 14405
refl 14296
law 14407
subst 14298 14290 14138 14406 14408
+ 1 14293
= 14294 14410
= 14292 1
* 64 51
* 64 127
+ 14413 14414
* 3630 51
* 3630 142
+ 14416 14417
= 14418 1
+ 64 14414
+ 3630 14417
= 14421 14157
* 3630 1
* 5 70
= 14423 14424
spec 85 5 4252
spec 14425 127 14426
refl 14420
law 14428
subst 14422 14414 14121 14427 14429
+ 1 14417
= 14418 14431
spec 53 64 1993
refl 14415
law 14434
subst 14432 14413 64 14433 14435
subst 14419 14420 14281 14430 14436
* 3630 353
+ 14416 14423
= 14438 14439
* 1799 8
* 1799 5
+ 14442 4274
= 14441 14443
all 14444
spec 74 64 1993
spec 14445 51 14446
spec 14440 127 14447
subst 14412 14415 14281 14437 14448
refl 14291
law 14450
subst 14411 14289 14281 14449 14451
subst 14295 14296 14282 14409 14452
* 14278 1
+ 14423 14395
= 14454 14455
* 14188 1
+ 4274 59
= 14457 14458
all 14459
spec 80 64 1993
spec 14460 14274 14461
spec 14456 8748 14462
subst 14280 14291 14282 14453 14463
subst 14280 14282 14140 14288 14464
* 14275 550
* 14278 797
= 14467 14454
= 797 1
spec 6186 51 6187
= 1 8805
= 8805 1
= 13693 208
refl 8772
law 14474
subst 14473 4861 127 4863 14475
addS 127 0
law 14477
subst 14472 8772 550 14476 14478
refl 8768
law 14480
subst 14471 8768 550 14479 14481
subst 14469 8768 8748 14470 14482
refl 14466
law 14484
subst 14468 550 8748 14483 14485
* 1 797
= 14133 14487
= 14132 1
+ 64 4235
+ 14490 17
+ 3630 4134
+ 14492 1
+ 3630 14171
= 14493 14494
spec 14267 4235 14268
spec 14495 17 14496
= 14132 6597
= 14131 1
* 1 14181
* 5 25
+ 3630 59
= 14501 14502
spec 73 5 13570
spec 14503 1799 14504
= 14131 59
= 1659 1
= 1659 42
refl 688
law 14509
subst 14508 600 1799 4244 14510
subst 14507 14188 14181 14197 14511
refl 691
law 14513
subst 14506 688 14181 14512 14514
subst 14499 14500 14490 14505 14515
refl 692
law 14517
subst 14498 691 14490 14516 14518
subst 14489 14491 14275 14497 14519
refl 693
law 14521
subst 14488 692 14275 14520 14522
subst 14273 14466 14276 14486 14523
subst 14273 14276 14140 14465 14524
refl 694
law 14526
subst 14272 693 14140 14525 14527
subst 14136 14141 14130 14271 14528
subst 14135 694 14130 14529 14527
+ 14124 14181
+ 4235 14531
+ 14121 14532
+ 64 14533
+ 17 14534
+ 17 3602
+ 14145 14536
+ 4134 14537
+ 14142 14538
+ 3630 14539
+ 127 14540
= 14541 1
+ 17 14533
+ 64 14543
+ 127 14539
+ 3630 14545
= 14546 14157
= 14545 1
+ 17 14532
+ 14121 14549
+ 127 14538
+ 14142 14551
= 14552 14164
= 14551 1
+ 17 14531
+ 4235 14555
+ 127 14537
+ 4134 14557
= 14558 14171
= 14557 1
+ 14124 14182
+ 127 14536
+ 14145 14562
= 14563 14178
refl 14561
law 14565
subst 14564 14182 14126 14187 14566
+ 127 14178
+ 14145 128
= 14568 14569
spec 8801 14124 8802
spec 14570 14181 14571
subst 14560 14561 14127 14567 14572
refl 14556
law 14574
subst 14559 14555 14127 14573 14575
+ 127 14171
+ 4134 128
= 14577 14578
spec 8801 4235 8802
spec 14579 14531 14580
subst 14554 14556 14128 14576 14581
refl 14550
law 14583
subst 14553 14549 14128 14582 14584
+ 127 14164
+ 14142 128
= 14586 14587
spec 8801 14121 8802
spec 14588 14532 14589
subst 14548 14550 14129 14585 14590
refl 14544
law 14592
subst 14547 14543 14129 14591 14593
+ 127 14157
+ 3630 128
= 14595 14596
spec 8801 64 8802
spec 14597 14533 14598
subst 14542 14544 14130 14594 14599
= 14119 128
= 14118 1
+ 1 1193
+ 51 14603
* 14604 14181
+ 5 2976
+ 51 14606
* 14607 14536
= 14608 1
+ 14121 14300
+ 64 14610
+ 14181 14611
+ 14142 14302
+ 3630 14613
+ 14536 14614
= 14615 1
+ 14124 1799
+ 4235 14617
+ 14121 14618
+ 64 14619
+ 5 14620
+ 14145 3602
+ 4134 14622
+ 14142 14623
+ 3630 14624
+ 17 14625
= 14626 1
+ 5 14619
+ 64 14628
+ 17 14624
+ 3630 14630
= 14631 14157
= 14630 1
+ 5 14618
+ 14121 14634
+ 17 14623
+ 14142 14636
= 14637 14164
= 14636 1
+ 5 14617
+ 4235 14640
+ 17 14622
+ 4134 14642
= 14643 14171
+ 17 14178
+ 14145 25
= 14645 14646
spec 13761 14124 13762
spec 14647 1799 14648
refl 14641
law 14650
subst 14644 14640 14531 14649 14651
+ 17 14171
+ 4134 25
= 14653 14654
spec 13761 4235 13762
spec 14655 14617 14656
subst 14639 14641 14532 14652 14657
refl 14635
law 14659
subst 14638 14634 14532 14658 14660
+ 17 14164
+ 14142 25
= 14662 14663
spec 13761 14121 13762
spec 14664 14618 14665
subst 14633 14635 14533 14661 14666
refl 14629
law 14668
subst 14632 14628 14533 14667 14669
+ 17 14157
+ 3630 25
= 14671 14672
spec 13761 64 13762
spec 14673 14619 14674
subst 14627 14629 14534 14670 14675
+ 1799 14611
+ 5 14677
+ 3602 14614
+ 17 14679
= 14680 25
= 14679 1
+ 1799 14610
+ 64 14683
+ 3602 14613
+ 3630 14685
= 14686 14157
= 14685 1
+ 1799 14300
+ 14121 14689
+ 3602 14302
+ 14142 14691
= 14692 14164
= 14691 1
+ 1799 14124
+ 4235 14695
+ 3602 14145
+ 4134 14697
= 14698 14171
spec 14195 14124 14196
refl 14696
law 14701
subst 14699 14695 14617 14700 14702
+ 3602 14171
+ 4134 14193
= 14704 14705
+ 3895 8
+ 3895 1
+ 5 14708
= 14707 14709
all 14710
spec 34 1799 1993
spec 14711 4235 14712
spec 14706 14124 14713
subst 14694 14696 14618 14703 14714
refl 14690
law 14716
subst 14693 14689 14618 14715 14717
+ 3602 14164
+ 14142 14193
= 14719 14720
spec 14711 14121 14712
spec 14721 14300 14722
subst 14688 14690 14619 14718 14723
refl 14684
law 14725
subst 14687 14683 14619 14724 14726
+ 3602 14157
+ 3630 14193
= 14728 14729
spec 14711 64 14712
spec 14730 14610 14731
subst 14682 14684 14620 14727 14732
refl 14678
law 14734
subst 14681 14677 14620 14733 14735
+ 14536 1
+ 17 14193
= 14737 14738
spec 13427 1799 13428
spec 14739 14611 14740
subst 14616 14678 14621 14736 14741
subst 14616 14621 14534 14676 14742
* 51 14181
* 14603 14181
+ 14744 14745
* 51 14536
* 14606 14536
+ 14747 14748
= 14749 1
+ 14181 14745
+ 14536 14748
= 14752 14737
= 14748 1
+ 14121 14124
+ 14490 14755
+ 14142 14145
+ 14492 14757
= 14758 1
+ 4235 14755
+ 64 14760
+ 4134 14757
+ 3630 14762
= 14763 14157
+ 4134 14164
+ 14142 14171
= 14765 14766
+ 14232 1
+ 5 14768
= 14235 14769
all 14770
spec 34 4235 1993
spec 14771 14121 14772
spec 14767 14124 14773
refl 14761
law 14775
subst 14764 14760 14610 14774 14776
spec 14495 14755 14496
subst 14759 14761 14611 14777 14778
* 1193 14181
+ 14500 14780
* 5 14536
* 2976 14536
+ 14782 14783
= 14784 1
+ 14490 14780
+ 14492 14783
= 14787 14493
= 14783 1
* 1193 5
* 1193 1799
+ 14790 14791
* 2976 17
* 2976 3602
+ 14793 14794
= 14795 1
+ 14121 14791
+ 14142 14794
= 14798 14164
= 14794 1
* 127 1799
* 1 14801
* 142 3602
* 5 14803
= 14804 59
= 14803 1
* 600 127
* 1658 142
= 14808 4155
refl 14807
law 14810
subst 14809 600 1799 4244 14811
= 1 14808
* 142 394
= 4222 14814
spec 4168 17 4169
spec 14815 127 14816
subst 14813 14807 14801 14817 14811
subst 14806 14807 14353 14812 14818
subst 14806 14353 14123 14358 14819
refl 14802
law 14821
subst 14805 14801 14123 14820 14822
spec 4251 1799 4253
subst 14800 14802 14124 14823 14824
refl 14797
law 14826
subst 14799 14791 14124 14825 14827
+ 1 14794
= 14795 14829
= 14793 1
* 1 163
* 5 161
= 14833 59
refl 14832
law 14835
subst 14834 163 1919 4158 14836
spec 4251 5 4253
subst 14831 14832 14121 14837 14838
refl 14792
law 14840
subst 14830 14790 14121 14839 14841
subst 14796 14797 14755 14828 14842
* 2976 25
+ 14793 4249
= 14844 14845
* 1789 8
* 1789 5
* 1789 1
+ 14848 14849
= 14847 14850
all 14851
spec 74 1193 1993
spec 14852 5 14853
spec 14846 1799 14854
subst 14789 14792 14755 14843 14855
refl 14786
law 14857
subst 14788 14780 14755 14856 14858
+ 1 14783
= 14784 14860
refl 14781
law 14862
subst 14861 14500 14490 14505 14863
subst 14785 14786 14756 14859 14864
* 14606 1
+ 59 4249
= 14866 14867
spec 79 1193 13596
spec 14868 14181 14869
subst 14754 14781 14756 14865 14870
subst 14754 14756 14611 14779 14871
refl 14751
law 14873
subst 14753 14745 14611 14872 14874
+ 1 14748
= 14749 14876
= 14747 1
* 51 1799
+ 433 14879
* 51 3602
+ 9354 14881
= 14882 1
+ 5 14879
+ 17 14881
= 14885 25
spec 56 1799 1993
refl 14884
law 14888
subst 14886 14879 1799 14887 14889
+ 1 14881
= 14882 14891
spec 56 5 1993
refl 14880
law 14894
subst 14892 433 5 14893 14895
subst 14883 14884 14181 14890 14896
* 51 25
+ 9354 55
= 14898 14899
* 51 8
+ 433 55
= 14901 14902
all 14903
spec 74 51 1993
spec 14904 5 14905
spec 14900 1799 14906
subst 14878 14880 14181 14897 14907
refl 14746
law 14909
subst 14877 14744 14181 14908 14910
subst 14750 14751 14612 14875 14911
* 14607 1
+ 55 14866
= 14913 14914
spec 13682 14603 13683
spec 14915 14181 14916
subst 14609 14746 14612 14912 14917
subst 14609 14612 14534 14743 14918
* 14604 688
* 14607 1659
= 14921 14913
refl 14920
law 14923
subst 14922 688 14181 14512 14924
* 1 1659
= 14118 14926
= 902 1
+ 14603 51
+ 14606 51
= 14930 1
+ 51 1193
+ 1 14932
+ 5 353
+ 51 8
= 14934 14935
spec 34 1 1993
spec 33 51 14937
spec 14936 1193 14938
+ 1193 51
+ 1 14940
+ 2976 51
+ 5 14942
= 14943 8
+ 2976 1
+ 1 2976
= 14945 14946
spec 15 1193 1993
spec 14947 51 14948
refl 14941
law 14950
subst 14944 14940 14932 14949 14951
+ 14606 1
+ 5 14945
= 14953 14954
spec 22 1193 13469
spec 14955 51 14956
subst 14931 14941 14933 14952 14957
subst 14931 14933 14604 14939 14958
s 14603
= 1 14930
+ 14603 0
s 14962
+ 14606 0
s 14964
= 14965 208
add0 14603
law 14967
refl 14963
law 14969
subst 14966 14962 14603 14968 14970
addS 14603 0
law 14972
subst 14931 14963 14960 14971 14973
refl 14929
law 14975
subst 14961 14929 14960 14974 14976
= 902 208
= 804 1
* 8748 1
* 8793 5
= 14981 1
+ 55 394
+ 433 1562
= 14984 1
+ 1 394
+ 5 1562
= 14987 8
refl 14986
law 14989
subst 14988 394 1193 4258 14990
+ 1 1562
= 14984 14992
refl 14983
law 14994
subst 14993 55 1 7742 14995
subst 14985 14986 14603 14991 14996
* 8793 1
+ 55 1564
= 14998 14999
spec 13682 127 13683
spec 15000 1 15001
subst 14982 14983 14603 14997 15002
= 804 64
refl 555
law 15005
subst 15004 550 8748 14483 15006
subst 14979 14980 14603 15003 15007
refl 687
law 15009
subst 14978 555 14603 15008 15010
subst 14928 14960 14929 14977 15011
subst 14928 14929 14604 14959 15012
refl 689
law 15014
subst 14927 687 14604 15013 15015
subst 14602 14920 14605 14925 15016
subst 14602 14605 14534 14919 15017
refl 690
law 15019
subst 14601 689 14534 15018 15020
subst 14120 14535 14130 14600 15021
subst 14120 14130 694 14530 15022
gen 15023
gen 15024
gen 15025
gen 15026
mp 699 14117 15027
intro 15028
imp 666 12898
all 15030
imp 15031 89
all 15032
imp 15033 89
imp 219 15034
all 15035
spec 15035 1 1993
spec 107 1 1993
mp 107 15037 15038
intro 15039
imp 554 12898
all 15041
imp 15042 89
all 15043
imp 15044 89
imp 249 15045
imp 15035 15046
all 15047
= 7 0
imp 15049 89
all 15050
imp 15051 89
imp 15052 677
all 15053
imp 15054 89
all 15055
imp 15056 89
imp 112 15057
ind 15035
s 5403
* 15060 1
* 453 0
s 15062
= 15061 15063
imp 15064 89
all 15065
imp 15066 89
imp 15052 15067
all 15068
spec 15055 0 1993
spec 196 1 1993
imp 112 201
imp 451 15072
spec 4471 0 4472
spec 15073 1 15074
mp 15052 15075 1993
mp 112 15076 5617
mp 195 15071 15077
intro 15078
dne 15079
intro 15080
gen 15081
mp 15069 15070 15082
intro 15083
intro 15084
mp 15058 15059 15085
spec 12142 5 12143
mp 117 15087 12145
mp 249 15088 1993
mp 219 1993 15089
* 11636 17
s 15091
= 12908 15092
imp 15093 89
all 15094
imp 15095 89
imp 4452 15096
all 15097
imp 15098 89
all 15099
imp 15100 89
* 631 5
= 15102 13102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
all 15107
* 753 5
= 15109 13113
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
imp 1626 15116
imp 13049 15117
imp 11634 15118
imp 2167 15119
imp 5393 2061
imp 357 15121
all 15122
* 921 5
s 13138
= 15124 15125
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 249 15132
imp 4439 15133
imp 15123 15134
imp 2254 15135
all 15136
imp 615 2483
imp 357 15138
all 15139
* 954 5
* 10935 1
s 15142
= 15141 15143
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 249 15150
imp 626 15151
imp 15140 15152
imp 4581 15153
all 15154
all 15155
spec 647 127 1993
spec 15156 17 15157
spec 15137 17 15158
spec 15120 5 15159
mp 611 15160 1993
mp 622 15161 1993
spec 107 17 1993
mp 4337 15162 15163
mp 976 15164 1993
* 13243 17
s 15166
= 13271 15167
imp 15168 89
all 15169
imp 15170 89
imp 7585 15171
all 15172
imp 15173 89
all 15174
imp 15175 89
= 7 1025
imp 15177 89
all 15178
imp 15179 89
* 11893 1
* 11924 17
s 15182
= 15181 15183
imp 15184 89
all 15185
imp 15186 89
imp 15180 15187
all 15188
imp 15189 89
all 15190
imp 15191 89
* 142 15167
+ 15193 17
* 13243 15194
s 15195
= 13271 15196
imp 15197 89
all 15198
imp 15199 89
imp 7585 15200
all 15201
* 17 13102
+ 15203 1
spec 15190 15204 1993
* 954 1
= 15206 5
imp 15207 89
all 15208
imp 15209 89
s 13347
* 12957 15211
* 127 15211
+ 15213 5
* 11636 15214
s 15215
= 1 15196
* 13243 1
s 15218
* 142 15219
+ 15220 1
* 13243 15221
s 15222
* 13245 15219
= 15223 15224
* 11924 1
s 15226
* 5 15227
+ 15228 1
* 11924 15229
s 15230
* 11924 5
s 15232
* 15233 15227
= 15231 15234
all 15235
spec 658 11636 1993
spec 15236 127 15237
spec 15225 5 15238
refl 15216
law 15240
subst 15217 15216 15212 15239 15241
imp 3504 89
* 13245 15167
= 13271 15244
imp 15245 89
all 15246
imp 15247 89
* 11924 467
s 15249
= 15206 15250
imp 15251 89
all 15252
imp 15253 89
* 15250 5
= 15206 15255
imp 15256 89
all 15257
imp 15258 89
imp 15254 15259
= 13195 17
imp 15261 89
all 15262
imp 15263 89
= 13195 69
imp 15265 89
all 15266
imp 15267 89
imp 15264 15268
all 15269
* 208 751
s 15271
spec 527 15272 1993
spec 15270 12957 15273
spec 15260 15211 15274
= 15181 15250
imp 15276 89
all 15277
imp 15278 89
imp 4917 15279
spec 15280 1 1993
spec 225 1 1993
spec 224 142 15282
spec 529 142 4453
mp 7585 15284 1993
mp 11082 15283 15285
mp 15243 15286 1993
mp 1667 15281 15287
mp 13275 15275 15288
mp 15248 1993 15289
intro 15290
* 11924 127
s 15292
* 15250 15293
= 15181 15294
imp 15295 89
all 15296
imp 15297 89
subst 306 1 142 1993 2769
* 1025 926
s 15300
* 15301 1
= 15302 5
imp 15303 89
all 15304
imp 15305 89
* 15211 12957
= 1 15244
* 13245 1
* 1 13245
= 15309 15310
spec 66 12957 1993
spec 15311 15211 15312
refl 15212
law 15314
subst 15308 15212 15307 15313 15315
* 10905 1
= 15317 15167
imp 15318 89
all 15319
imp 15320 89
= 15302 15293
imp 15322 89
all 15323
imp 15324 89
* 15293 5
= 15302 15326
imp 15327 89
all 15328
imp 15329 89
imp 15325 15330
* 1883 959
s 15332
* 15333 1
= 15334 17
imp 15335 89
all 15336
imp 15337 89
= 15334 69
imp 15339 89
all 15340
imp 15341 89
imp 15338 15342
all 15343
spec 527 10876 1993
spec 15344 15211 15345
spec 15331 12957 15346
* 10876 17
= 15348 15211
spec 15319 17 1993
mp 15349 15350 1993
intro 15351
mp 15321 15347 15352
subst 15306 15307 15212 15316 15353
subst 15298 142 1 15299 15354
mp 15248 1993 15355
intro 15356
mp 15243 15291 15357
intro 15358
dne 15359
subst 15210 15212 15216 15242 15360
intro 15361
gen 15362
mp 15202 15205 15363
intro 15364
mp 15192 1993 15365
intro 15366
gen 15367
mp 15105 1993 15368
intro 15369
dne 15370
mp 15176 1993 15371
intro 15372
gen 15373
mp 15108 15165 15374
intro 15375
dne 15376
mp 15101 1993 15377
intro 15378
gen 15379
mp 15033 15090 15380
intro 15381
dne 15382
intro 15383
intro 15384
gen 15385
mp 15048 15086 15386
mp 15036 15040 15387
intro 15388
intro 15389
gen 15390
gen 15391
mp 686 15029 15392
intro 15393
s 163
* 17 15395
+ 15396 5
* 127 15397
s 15398
= 15399 1
* 17 17
* 5 15401
* 1 15402
+ 3542 3630
+ 15403 15404
+ 51 15405
s 600
* 15407 15395
= 1 15408
= 15408 1
+ 51 3630
+ 51 3542
* 15411 15412
+ 51 1799
+ 51 1919
* 15414 15415
= 15416 1
+ 15403 3630
+ 15412 15418
* 5 14123
+ 15420 1799
+ 15415 15421
= 15422 1
+ 3542 15418
+ 51 15424
+ 1919 15421
+ 51 15426
= 15427 353
+ 15420 1
+ 1919 15429
+ 1919 1
+ 15420 15431
= 15430 15432
+ 1794 8
+ 1794 1
+ 5 15435
= 15434 15436
all 15437
spec 34 3542 1993
spec 15438 15403 15439
spec 15433 3630 15440
refl 15425
law 15442
subst 15428 15424 15405 15441 15443
+ 15415 1
+ 51 15431
= 15445 15446
+ 13678 1
= 15448 14935
all 15449
spec 23 51 1993
spec 15450 3542 15451
spec 15447 15418 15452
subst 15423 15425 15406 15444 15453
* 51 15412
* 3630 15412
+ 15455 15456
* 51 15415
* 1799 15415
+ 15458 15459
= 15460 1
+ 15412 15456
+ 15415 15459
= 15463 15445
= 15459 1
+ 3630 15403
+ 1799 1
+ 1 1799
= 15467 15468
spec 15 3630 1993
spec 15469 15403 15470
* 3630 3542
+ 14416 15472
* 1799 51
* 1799 1919
+ 15474 15475
= 15476 1
+ 3630 15472
+ 1799 15475
= 15479 15467
= 15475 1
* 1 15401
* 5 15482
* 5 14122
* 17 15484
= 15485 1
* 64 15401
spec 14425 15401 14426
* 59 15401
* 69 14122
* 1 14122
= 15490 15491
refl 15489
law 15493
subst 15492 59 64 3545 15494
= 1 15490
spec 4149 1 4150
spec 84 15401 15497
subst 15496 15489 15483 15498 15494
subst 15486 15489 15487 15495 15499
subst 15486 15487 15403 15488 15500
* 17 3542
* 5 15502
* 127 1919
* 17 15504
= 15505 70
= 15504 1
* 3542 17
spec 4281 17 4282
* 70 17
* 163 127
= 15511 1193
refl 15510
law 15513
subst 15512 70 3542 3748 15514
= 1 15511
spec 4148 17 4292
subst 15516 15510 15502 15517 15514
subst 15507 15510 15508 15515 15518
subst 15507 15508 15482 15509 15519
refl 15503
law 15521
subst 15506 15502 15482 15520 15522
spec 6321 3542 6322
subst 15481 15503 15483 15523 15524
subst 15481 15483 15403 15501 15525
refl 15478
law 15527
subst 15480 15472 15403 15526 15528
+ 1 15475
= 15476 15530
spec 53 3630 1993
refl 15473
law 15533
subst 15531 14416 3630 15532 15534
subst 15477 15478 15466 15529 15535
* 1799 353
+ 15474 4274
= 15537 15538
* 3602 8
+ 4136 4302
= 15540 15541
all 15542
spec 74 3630 1993
spec 15543 51 15544
spec 15539 3542 15545
subst 15465 15473 15466 15536 15546
subst 15465 15466 15418 15471 15547
refl 15462
law 15549
subst 15464 15456 15418 15548 15550
+ 1 15459
= 15460 15552
= 15458 1
* 51 3542
+ 2854 15555
* 51 1919
+ 2854 15557
= 15558 1
+ 51 15555
+ 51 15557
= 15561 353
spec 56 3542 1993
refl 15560
law 15564
subst 15562 15555 3542 15563 15565
+ 1 15557
= 15558 15567
refl 15556
law 15569
subst 15568 2854 51 2855 15570
subst 15559 15560 15412 15566 15571
* 51 353
+ 2854 55
= 15573 15574
spec 14904 51 14905
spec 15575 3542 15576
subst 15554 15556 15412 15572 15577
refl 15457
law 15579
subst 15553 15455 15412 15578 15580
subst 15461 15462 15419 15551 15581
* 15414 1
+ 55 4274
= 15583 15584
spec 13682 3630 13683
spec 15585 15412 15586
subst 15417 15457 15419 15582 15587
subst 15417 15419 15406 15454 15588
* 15411 649
* 15414 15395
= 15591 15583
= 15395 1
+ 3542 51
+ 1 1919
= 15431 15595
spec 15 3542 1993
spec 15596 51 15597
s 3542
+ 1919 51
= 1 15600
= 15600 1
+ 3542 0
s 15603
+ 1919 0
s 15605
= 15606 208
add0 3542
law 15608
refl 15604
law 15610
subst 15607 15603 3542 15609 15611
addS 3542 0
law 15613
subst 15602 15604 15599 15612 15614
refl 15594
law 15616
subst 15601 15594 15599 15615 15617
= 15395 208
refl 649
law 15620
subst 15619 70 3542 3748 15621
subst 15593 15599 15594 15618 15622
subst 15593 15594 15412 15598 15623
refl 15590
law 15625
subst 15592 649 15412 15624 15626
* 1 15395
= 15408 15628
= 15407 1
+ 3630 51
spec 15469 51 15470
s 3630
+ 1799 51
= 1 15634
= 15634 1
+ 3630 0
s 15637
+ 1799 0
s 15639
= 15640 208
add0 3630
law 15642
refl 15638
law 15644
subst 15641 15637 3630 15643 15645
addS 3630 0
law 15647
subst 15636 15638 15633 15646 15648
refl 15631
law 15650
subst 15635 15631 15633 15649 15651
= 15407 208
refl 654
law 15654
subst 15653 69 3630 3633 15655
subst 15630 15633 15631 15652 15656
subst 15630 15631 15411 15632 15657
refl 655
law 15659
subst 15629 654 15411 15658 15660
subst 15410 15590 15413 15627 15661
subst 15410 15413 15406 15589 15662
subst 15409 655 15406 15663 15660
+ 15405 51
+ 1919 1799
+ 15420 15666
+ 15667 51
= 15668 1
+ 51 15404
+ 15403 15670
+ 15420 353
+ 51 15429
= 15672 15673
* 17 14144
+ 15675 8
+ 15675 1
+ 5 15677
= 15676 15678
all 15679
spec 34 15403 1993
spec 15680 51 15681
spec 15674 15404 15682
+ 15404 51
+ 15403 15684
+ 15666 51
+ 15420 15686
= 15687 15429
= 15686 1
+ 3542 15411
+ 1919 353
= 15691 15446
spec 15438 51 15439
spec 15692 3630 15693
+ 3542 15631
+ 1919 15634
= 15696 15431
refl 15695
law 15698
subst 15697 15631 15411 15632 15699
+ 15666 1
+ 1919 15467
= 15701 15702
+ 1794 5
+ 15704 1
= 15705 15434
all 15706
spec 23 3542 1993
spec 15707 3630 15708
spec 15703 51 15709
subst 15689 15695 15690 15700 15710
subst 15689 15690 15670 15694 15711
refl 15685
law 15713
subst 15688 15684 15670 15712 15714
+ 15667 1
+ 15420 15701
= 15716 15717
+ 15675 5
+ 15719 1
= 15720 15676
all 15721
spec 23 15403 1993
spec 15722 15404 15723
spec 15718 51 15724
subst 15669 15685 15671 15715 15725
subst 15669 15671 15406 15683 15726
s 15405
= 1 15668
+ 15405 0
s 15730
+ 15667 0
s 15732
= 15733 208
add0 15405
law 15735
refl 15731
law 15737
subst 15734 15730 15405 15736 15738
addS 15405 0
law 15740
subst 15669 15731 15728 15739 15741
refl 15665
law 15743
subst 15729 15665 15728 15742 15744
= 15399 208
= 15398 1
* 1 3630
+ 15748 5
+ 1 15749
* 17 15750
* 5 1799
+ 15752 17
+ 5 15753
* 127 15754
= 15755 1
* 17 15749
+ 70 15757
* 127 15753
+ 163 15759
= 15760 1
+ 3542 15757
+ 1919 15759
= 15763 15431
= 15759 1
* 17 15748
+ 15766 69
* 127 15752
+ 15768 600
= 15769 1
+ 15403 69
+ 15420 600
= 15772 15429
refl 15771
law 15774
subst 15773 69 3630 3633 15775
+ 1 600
= 15769 15777
= 15768 1
* 17 3630
* 1 15780
* 5 14801
= 15782 59
= 14801 1
* 3630 17
spec 6321 17 6322
* 69 17
= 14807 1193
refl 15787
law 15789
subst 15788 69 3630 3633 15790
= 1 14807
spec 6331 17 6332
subst 15792 15787 15780 15793 15790
subst 15784 15787 15785 15791 15794
subst 15784 15785 15402 15786 15795
refl 15781
law 15797
subst 15783 15780 15402 15796 15798
* 3542 3630
spec 4281 3630 4282
* 70 3630
* 163 1799
= 15803 4235
refl 15802
law 15805
subst 15804 70 3542 3748 15806
= 1 15803
spec 4148 3630 4292
subst 15808 15802 15766 15809 15806
subst 15779 15802 15800 15807 15810
subst 15779 15800 15781 15801 15811
subst 15779 15781 15403 15799 15812
refl 15767
law 15814
subst 15778 15766 15403 15813 15815
subst 15770 15771 15418 15776 15816
+ 15752 1
* 127 15818
+ 15768 394
= 15819 15820
spec 14331 15748 14332
spec 15821 5 15822
subst 15765 15767 15418 15817 15823
refl 15762
law 15825
subst 15764 15757 15418 15824 15826
+ 1 15759
= 15760 15828
refl 15758
law 15830
subst 15829 70 3542 3748 15831
subst 15761 15762 15424 15827 15832
spec 14331 1 14332
spec 13533 15749 15834
subst 15756 15758 15424 15833 15835
subst 15756 15424 15405 15441 15836
= 15398 394
= 15397 1
+ 15749 1
+ 15753 5
= 15841 1
+ 15748 13
+ 15752 8
+ 5 15818
= 15844 15845
* 17 3602
+ 15847 8
+ 15847 1
+ 5 15849
= 15848 15850
all 15851
spec 34 15748 1993
spec 15852 1 15853
spec 15846 5 15854
+ 15748 8
+ 15752 18
= 15857 15818
refl 15856
law 15859
subst 15858 8 13 7031 15860
+ 15753 1
+ 15752 25
= 15862 15863
+ 15847 5
+ 15865 1
= 15866 15848
all 15867
spec 23 15748 1993
spec 15868 5 15869
spec 15864 1 15870
subst 15842 15856 15843 15861 15871
subst 15842 15843 15750 15855 15872
= 15397 13
= 15396 1
* 5 15412
* 17 15415
= 15877 1
+ 5 15748
spec 4988 15748 4989
* 5 3542
+ 1944 15881
* 17 1919
+ 3661 15883
= 15884 1
+ 5 15881
+ 17 15883
= 15887 25
= 15883 1
* 64 17
spec 14425 17 14426
* 59 17
* 69 127
= 15893 1193
refl 15892
law 15895
subst 15894 59 64 3545 15896
= 1 15893
spec 84 17 15497
subst 15898 15892 15881 15899 15896
subst 15889 15892 15890 15897 15900
subst 15889 15890 15748 15891 15901
refl 15886
law 15903
subst 15888 15881 15748 15902 15904
+ 1 15883
= 15884 15906
refl 15882
law 15908
subst 15907 1944 5 8478 15909
subst 15885 15886 15879 15905 15910
spec 13549 3542 13550
subst 15878 15882 15879 15911 15912
subst 15878 15879 15749 15880 15913
= 15396 70
refl 650
law 15916
subst 15915 649 15412 15624 15917
subst 15875 15876 15749 15914 15918
refl 651
law 15920
subst 15874 650 15749 15919 15921
subst 15839 15840 15750 15873 15922
refl 652
law 15924
subst 15838 651 15750 15923 15925
subst 15747 15751 15405 15837 15926
refl 653
law 15928
subst 15746 652 15405 15927 15929
subst 15400 15728 15665 15745 15930
subst 15400 15665 15406 15727 15931
subst 15400 15406 655 15664 15932
gen 15933
gen 15934
gen 15935
mp 659 15394 15936
intro 15937
* 10249 5
* 10876 1
s 15940
= 15939 15941
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
= 58 467
imp 15949 89
all 15950
spec 11633 208 1993
spec 507 1 1993
mp 507 15952 15953
= 128 142
imp 15955 89
all 15956
imp 15957 89
spec 4460 127 4473
+ 208 5
= 15960 17
spec 664 5 1993
+ 6 17
= 15963 1
+ 51 13
+ 183 5
= 1 15966
= 15966 1
+ 8746 5
= 15969 1
+ 51 18
= 15971 353
refl 14935
law 15973
subst 15972 8 13 7031 15974
+ 8746 1
+ 51 25
= 15976 15977
spec 15450 5 15451
spec 15978 1 15979
subst 15970 14935 15965 15975 15980
= 15966 13
= 183 1
+ 5 51
spec 4988 51 4989
= 1 8766
= 8766 1
s 6102
= 8771 208
refl 15988
law 15990
subst 15989 6102 5 6104 15991
addS 5 0
law 15993
subst 15987 15988 6 15992 15994
refl 15984
law 15996
subst 15986 15984 6 15995 15997
subst 15983 15984 13678 15985 15998
refl 7
law 16000
subst 15982 6 13678 15999 16001
subst 15968 15448 15965 15981 16002
subst 15967 7 15965 16003 16001
+ 353 5
spec 15450 1 15451
spec 15449 5 16006
= 15963 42
= 6 1
+ 1 51
spec 15 1 1993
spec 14 51 16011
= 1 15984
= 15984 1
+ 1 0
s 16015
= 15988 208
add0 1
law 16018
refl 16016
law 16020
subst 16017 16015 1 16019 16021
addS 1 0
law 16023
subst 16014 16016 208 16022 16024
refl 16010
law 16026
subst 16013 16010 208 16025 16027
subst 16009 16010 353 16012 16028
refl 15960
law 16030
subst 16008 208 353 16029 16031
subst 15964 16005 15965 16007 16032
subst 15964 15965 7 16004 16033
subst 15964 7 17 1993 16034
mp 15961 15962 16035
intro 16036
mp 666 15959 16037
mp 15958 16038 1993
mp 1626 15954 16039
* 11775 5
s 15317
= 16041 16042
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
* 10249 1
* 10248 10248
* 10248 16051
s 16052
= 16050 16053
imp 16054 89
all 16055
= 353 10248
imp 16057 89
all 16058
imp 16059 89
spec 598 627 1993
= 353 804
imp 16062 89
all 16063
imp 16064 89
imp 357 16065
imp 5331 16066
spec 519 183 1993
spec 16067 467 16068
mp 5327 16069 13080
mp 2254 16070 1993
mp 16060 16061 16071
* 799 926
s 16073
* 16074 5
s 15302
= 16075 16076
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
* 797 17
* 797 11774
* 16084 16085
+ 16086 5
* 11775 16087
= 16088 16042
imp 16089 89
all 16090
imp 16091 89
* 550 10248
* 1963 16093
+ 16094 1
spec 16081 16095 1993
* 10249 16095
* 10876 16094
s 16098
= 16097 16099
spec 16090 16094 1993
= 16088 1
* 10249 16094
+ 16103 16050
* 11775 16086
+ 16105 16041
= 16106 1
+ 16103 16053
* 11774 11774
* 11774 16109
s 16110
+ 16105 16111
= 16112 1
* 752 16094
s 16114
+ 16103 16115
* 10814 16086
s 16117
+ 16105 16118
= 16119 1
+ 10249 752
* 16121 16094
s 16122
+ 11775 10814
* 16124 16086
s 16125
* 1 16086
s 16127
= 16126 16128
= 1 10905
= 10905 1
+ 550 183
* 16132 751
s 16133
+ 797 550
* 16135 758
s 16136
= 16137 1
+ 10248 752
s 16139
= 1 16124
+ 11775 1
+ 11774 1
s 16143
= 16142 16144
spec 11 10248 1993
spec 16145 752 16146
refl 16121
law 16148
subst 16141 16121 16140 16147 16149
= 16137 208
* 16135 1
+ 807 555
= 16152 16153
+ 799 5
* 16155 1
+ 12362 59
= 16156 16157
all 16158
spec 80 550 1993
spec 16159 183 16160
spec 16154 751 16161
refl 16134
law 16163
subst 16151 16133 16139 16162 16164
subst 16138 16140 16121 16150 16165
s 6197
= 10905 16167
+ 550 17
s 16169
= 1 16135
addS 550 17
law 16172
refl 16132
law 16174
subst 16171 16132 16170 16173 16175
= 799 208
+ 797 127
= 1 16178
refl 16169
law 16180
subst 16179 16169 142 1993 16181
refl 797
law 16183
subst 16177 142 16169 16182 16184
subst 13689 16170 16132 16176 16185
refl 10876
law 16187
subst 16168 797 16132 16186 16188
subst 16131 16134 16121 16166 16189
subst 16130 10876 16121 16190 16188
refl 16123
law 16192
subst 16129 16121 10876 16191 16193
+ 16103 16114
s 16195
+ 16105 16117
s 16197
= 16198 208
= 1 16125
* 16124 1
* 11775 1
* 10814 1
+ 16202 16203
= 16201 16204
+ 16074 5
* 16206 1
* 16074 1
+ 16208 59
= 16207 16209
all 16210
spec 80 10249 1993
spec 16211 752 16212
spec 16205 16094 16213
refl 16122
law 16215
subst 16200 16122 16195 16214 16216
refl 16196
law 16218
subst 16199 16195 16122 16217 16219
addS 16103 16114
law 16221
subst 16120 16196 16123 16220 16222
subst 16120 16123 16099 16194 16223
+ 16105 208
= 16112 16225
= 1 16117
= 16117 1
* 183 1963
* 751 16093
* 16229 16230
* 758 16085
* 1 16232
= 16233 16110
* 550 16084
= 1 16235
= 16235 1
* 550 5415
* 550 17
* 797 16239
= 16240 807
refl 16238
law 16242
subst 16241 5415 751 1993 16243
+ 15752 1919
+ 3630 16245
+ 5 16246
= 1 16240
= 16240 1
+ 5 3630
* 8748 16250
* 8793 14125
= 16252 1
+ 16250 16245
+ 14125 1
+ 17 15467
= 16255 16256
spec 13427 3630 13428
spec 16257 16245 16258
* 51 16250
* 127 16250
+ 16260 16261
* 51 14125
* 142 14125
+ 16263 16264
= 16265 1
+ 16250 16261
+ 14125 16264
= 16268 16255
= 16264 1
+ 1919 15752
+ 1 1794
= 15435 16272
spec 15 1919 1993
spec 16273 15752 16274
* 127 3630
+ 163 16276
* 142 1799
+ 161 16278
= 16279 1
+ 1919 16276
+ 1794 16278
= 16282 15435
= 16278 1
* 5 600
* 17 1658
= 16286 70
refl 16285
law 16288
subst 16287 600 1799 4244 16289
* 1919 17
spec 4145 17 4151
* 163 17
* 161 127
= 16294 1193
refl 16293
law 16296
subst 16295 163 1919 4158 16297
= 1 16294
spec 4164 17 4170
subst 16299 16293 16276 16300 16297
subst 16284 16293 16291 16298 16301
subst 16284 16291 16285 16292 16302
subst 16284 16285 15752 16290 16303
refl 16281
law 16305
subst 16283 16276 15752 16304 16306
+ 1 16278
= 16279 16308
refl 16277
law 16310
subst 16309 163 1919 4158 16311
subst 16280 16281 16271 16307 16312
* 142 25
+ 161 1564
= 16314 16315
* 467 8
+ 1529 1531
= 16317 16318
all 16319
spec 74 127 1993
spec 16320 5 16321
spec 16316 3630 16322
subst 16270 16277 16271 16313 16323
subst 16270 16271 16245 16275 16324
refl 16267
law 16326
subst 16269 16261 16245 16325 16327
+ 1 16264
= 16265 16329
= 16263 1
* 51 3630
+ 433 16332
+ 9354 14879
= 16334 1
+ 5 16332
+ 17 14879
= 16337 25
spec 56 3630 1993
refl 16336
law 16340
subst 16338 16332 3630 16339 16341
+ 1 14879
= 16334 16343
refl 16333
law 16345
subst 16344 433 5 14893 16346
subst 16335 16336 16250 16342 16347
spec 14900 3630 14906
subst 16331 16333 16250 16348 16349
refl 16262
law 16351
subst 16330 16260 16250 16350 16352
subst 16266 16267 16254 16328 16353
spec 15000 16250 15001
subst 16253 16262 16254 16354 16355
subst 16253 16254 16247 16259 16356
* 8748 5415
* 8793 16239
= 16359 14998
= 16239 1
* 8746 5
* 8748 17
= 16363 1
+ 433 69
+ 9354 600
= 16366 1
+ 5 69
+ 17 600
= 16369 25
refl 16368
law 16371
subst 16370 69 3630 3633 16372
= 16366 15777
refl 16365
law 16375
subst 16374 433 5 14893 16376
subst 16367 16368 16250 16373 16377
= 14980 14983
spec 13682 17 13683
spec 16379 5 16380
subst 16364 16365 16250 16378 16381
= 16239 3542
refl 5415
law 16384
subst 16383 183 8746 8783 16385
subst 16361 16362 16250 16382 16386
refl 16358
law 16388
subst 16360 5415 16250 16387 16389
* 1 16239
= 16240 16391
subst 16392 550 8748 14483 16243
subst 16249 16358 16251 16390 16393
subst 16249 16251 16247 16357 16394
subst 16248 16238 16247 16395 16243
+ 5 1919
* 8746 16397
+ 17 1794
* 8748 16399
= 16400 1
+ 3630 15752
+ 16397 16402
+ 1799 15847
+ 16399 16404
= 16405 1
+ 1919 16402
+ 5 16407
+ 1794 16404
+ 17 16409
= 16410 25
= 16409 1
+ 3630 16271
+ 1794 15847
+ 1799 16414
= 16415 15467
refl 16413
law 16417
subst 16416 16271 16245 16275 16418
+ 1794 15467
+ 1799 15435
= 16420 16421
+ 1033 8
+ 1033 1
+ 5 16424
= 16423 16425
all 16426
spec 34 1919 1993
spec 16427 3630 16428
spec 16422 15752 16429
subst 16412 16413 16246 16419 16430
refl 16408
law 16432
subst 16411 16407 16246 16431 16433
+ 16399 1
+ 17 15435
= 16435 16436
spec 13427 1919 13428
spec 16437 16402 16438
subst 16406 16408 16247 16434 16439
* 51 16397
* 17 16397
+ 16441 16442
* 51 16399
* 127 16399
+ 16444 16445
= 16446 1
+ 16397 16442
+ 16399 16445
= 16449 16435
= 16445 1
+ 69 15883
* 127 1794
+ 600 16453
= 16454 1
+ 3630 15883
+ 1799 16453
= 16457 15467
= 16453 1
* 3630 127
spec 6321 127 6322
* 600 142
= 16462 4155
refl 15893
law 16464
subst 16463 69 3630 3633 16465
= 1 16462
spec 6331 127 6332
subst 16467 15893 15883 16468 16465
subst 16459 15893 16460 16466 16469
subst 16459 16460 15752 16461 16470
refl 16456
law 16472
subst 16458 15883 15752 16471 16473
+ 1 16453
= 16454 16475
refl 16452
law 16477
subst 16476 69 3630 3633 16478
subst 16455 16456 16402 16474 16479
* 127 25
+ 600 394
= 16481 16482
spec 14331 5 14332
spec 16483 1919 16484
subst 16451 16452 16402 16480 16485
refl 16448
law 16487
subst 16450 16442 16402 16486 16488
+ 1 16445
= 16446 16490
= 16444 1
+ 433 15557
* 51 1794
+ 9354 16494
= 16495 1
+ 5 15557
+ 17 16494
= 16498 25
spec 56 1919 1993
refl 16497
law 16501
subst 16499 15557 1919 16500 16502
+ 1 16494
= 16495 16504
refl 16493
law 16506
subst 16505 433 5 14893 16507
subst 16496 16497 16397 16503 16508
spec 14900 1919 14906
subst 16492 16493 16397 16509 16510
refl 16443
law 16512
subst 16491 16441 16397 16511 16513
subst 16447 16448 16403 16489 16514
spec 16379 16397 16380
subst 16401 16443 16403 16515 16516
subst 16401 16403 16247 16440 16517
* 8746 1963
* 8748 16084
= 16520 14980
= 16084 1
* 8748 5
* 8793 17
= 16524 1
+ 433 163
+ 9354 161
= 16527 1
+ 5 163
+ 17 161
= 16530 25
refl 16529
law 16532
subst 16531 163 1919 4158 16533
+ 1 161
= 16527 16535
refl 16526
law 16537
subst 16536 433 5 14893 16538
subst 16528 16529 16397 16534 16539
spec 15000 5 15001
subst 16525 16526 16397 16540 16541
= 16084 3542
refl 1963
law 16544
subst 16543 550 8748 14483 16545
subst 16522 16523 16397 16542 16546
refl 16519
law 16548
subst 16521 1963 16397 16547 16549
* 1 16084
= 16235 16551
refl 16229
law 16553
subst 16552 183 8746 8783 16554
subst 16237 16519 16398 16550 16555
subst 16237 16398 16247 16518 16556
subst 16237 16247 16238 16396 16557
subst 16237 16238 10248 16244 16558
subst 16236 16229 10248 16559 16554
* 11774 1
= 16561 16110
= 1 16232
= 16232 1
* 751 550
* 16565 10248
* 758 797
* 16567 11774
* 1 11774
= 16568 16569
spec 6198 550 6199
refl 16566
law 16572
subst 16570 16565 10248 16571 16573
= 1 16568
* 16567 1
* 758 807
= 16576 16577
spec 6225 550 6226
spec 16578 10248 16579
subst 16575 16566 16230 16580 16573
subst 16564 16566 16051 16574 16581
refl 16230
law 16583
subst 16563 16230 16051 16582 16584
refl 16052
law 16586
subst 16562 16051 16230 16585 16587
subst 16234 10248 16229 16560 16588
* 16084 1
* 10814 16590
* 16235 3035
= 16591 16592
* 10860 59
* 804 4725
= 16594 16595
all 16596
* 9268 59
* 1166 70
= 16598 16599
all 16600
all 16601
spec 606 183 1993
spec 16602 751 16603
spec 16597 1963 16604
spec 16593 16093 16605
subst 16228 16231 16052 16589 16606
refl 16114
law 16608
subst 16227 16114 16052 16607 16609
refl 16108
law 16611
subst 16226 16052 16114 16610 16612
subst 16113 16116 16099 16224 16613
+ 16105 1
= 16106 16615
refl 16104
law 16617
subst 16616 16050 16053 1993 16618
subst 16107 16108 16099 16614 16619
+ 16086 1
* 11775 16621
+ 16105 16202
= 16622 16623
* 16074 8
+ 16075 16208
= 16625 16626
all 16627
spec 74 10249 1993
spec 16628 16094 16629
spec 16624 1 16630
subst 16102 16104 16099 16620 16631
mp 16100 16101 16632
intro 16633
mp 16092 16096 16634
intro 16635
mp 16083 1993 16636
intro 16637
gen 16638
mp 16056 16072 16639
intro 16640
dne 16641
mp 16049 1993 16642
intro 16643
gen 16644
mp 15951 16040 16645
intro 16646
dne 16647
mp 15948 1993 16648
intro 16649
gen 16650
mp 248 1993 16651
intro 16652
dne 16653
intro 16654
intro 16655
intro 16656
intro 16657
gen 16658
gen 16659
gen 16660
gen 16661
mp 648 15938 16662
intro 16663
* 1658 69
= 16665 1
* 127 83
* 127 69
* 142 16668
= 16669 1
* 127 14424
* 161 163
= 1 16672
spec 4164 70 4170
refl 602
law 16675
subst 16673 602 16671 16674 16676
= 16669 1564
= 16668 1
* 17 163
= 1 16680
= 16680 1
= 16680 70
refl 14424
law 16684
subst 16683 70 3542 3748 16685
subst 16682 15881 15748 15902 16686
subst 16681 14424 15748 16687 16685
* 17 64
= 16276 1
* 1 69
= 16285 59
refl 16691
law 16693
subst 16692 69 3630 3633 16694
* 3542 5
spec 4281 5 4282
* 70 5
= 16293 3542
refl 16698
law 16700
subst 16699 70 3542 3748 16701
= 1 16293
spec 4148 5 4292
subst 16703 16698 16689 16704 16701
subst 16690 16698 16696 16702 16705
subst 16690 16696 16691 16697 16706
subst 16690 16691 15748 16695 16707
= 16668 394
refl 83
law 16710
subst 16709 59 64 3545 16711
subst 16679 16689 15748 16708 16712
subst 16679 15748 14424 16688 16713
refl 16667
law 16715
subst 16678 83 14424 16714 16716
subst 16670 16671 602 16677 16717
spec 14815 59 14816
subst 16666 16667 602 16718 16719
gen 16720
gen 16721
gen 16722
gen 16723
mp 607 16664 16724
intro 16725
* 17 15401
s 16727
= 5418 16728
imp 16729 89
all 16730
imp 16731 89
s 59
* 6 16733
= 16734 593
spec 16730 16733 1993
s 64
* 208 16737
* 1 1
* 1 16739
s 16740
= 16738 16741
* 6 5
s 16743
* 10494 16744
= 16745 1
+ 16739 16740
+ 16739 16747
+ 16739 16748
+ 1 16749
+ 1 16750
+ 1 16751
+ 51 16752
+ 51 16753
* 208 208
* 208 16755
s 16756
* 6 6
* 6 16758
s 16759
= 1 16760
= 16760 1
+ 16753 51
+ 591 592
+ 591 16764
+ 591 16765
+ 5 16766
+ 5 16767
+ 5 16768
+ 51 16769
+ 16770 51
= 16771 1
+ 16752 51
+ 51 16773
+ 16769 51
+ 51 16775
= 16776 353
= 16775 1
+ 51 16751
+ 1 16779
spec 14936 16751 14938
+ 16751 51
+ 1 16782
+ 16768 51
+ 5 16784
= 16785 8
= 16784 1
+ 51 16750
+ 1 16788
spec 14936 16750 14938
+ 16750 51
+ 1 16791
+ 16767 51
+ 5 16793
= 16794 8
= 16793 1
+ 51 16749
+ 1 16797
spec 14936 16749 14938
+ 16749 51
+ 1 16800
+ 16766 51
+ 5 16802
= 16803 8
= 16802 1
+ 51 16748
+ 16739 16806
+ 591 353
+ 591 1
+ 51 16809
= 16808 16810
+ 15401 8
+ 15401 1
+ 5 16813
= 16812 16814
all 16815
spec 34 16739 1993
spec 16816 51 16817
spec 16811 16748 16818
+ 16748 51
+ 16739 16820
+ 16765 51
+ 591 16822
= 16823 16809
= 16822 1
+ 51 16747
+ 16739 16826
spec 16811 16747 16818
+ 16747 51
+ 16739 16829
+ 16764 51
+ 591 16831
= 16832 16809
= 16831 1
+ 51 16740
+ 16739 16835
spec 16811 16740 16818
+ 16740 51
+ 16739 16838
+ 592 51
+ 591 16840
= 16841 16809
+ 592 1
+ 1 592
= 16843 16844
spec 15 16740 1993
spec 16845 51 16846
refl 16839
law 16848
subst 16842 16838 16835 16847 16849
+ 16764 1
+ 591 16843
= 16851 16852
+ 15401 5
+ 16854 1
= 16855 16812
all 16856
spec 23 16739 1993
spec 16857 16740 16858
spec 16853 51 16859
subst 16834 16839 16836 16850 16860
subst 16834 16836 16826 16837 16861
refl 16830
law 16863
subst 16833 16829 16826 16862 16864
+ 16765 1
+ 591 16851
= 16866 16867
spec 16857 16747 16858
spec 16868 51 16869
subst 16825 16830 16827 16865 16870
subst 16825 16827 16806 16828 16871
refl 16821
law 16873
subst 16824 16820 16806 16872 16874
+ 16766 1
+ 591 16866
= 16876 16877
spec 16857 16748 16858
spec 16878 51 16879
subst 16805 16821 16807 16875 16880
subst 16805 16807 16797 16819 16881
refl 16801
law 16883
subst 16804 16800 16797 16882 16884
+ 16767 1
+ 5 16876
= 16886 16887
spec 22 16749 13469
spec 16888 51 16889
subst 16796 16801 16798 16885 16890
subst 16796 16798 16788 16799 16891
refl 16792
law 16893
subst 16795 16791 16788 16892 16894
+ 16768 1
+ 5 16886
= 16896 16897
spec 22 16750 13469
spec 16898 51 16899
subst 16787 16792 16789 16895 16900
subst 16787 16789 16779 16790 16901
refl 16783
law 16903
subst 16786 16782 16779 16902 16904
+ 16769 1
+ 5 16896
= 16906 16907
spec 22 16751 13469
spec 16908 51 16909
subst 16778 16783 16780 16905 16910
subst 16778 16780 16753 16781 16911
refl 16774
law 16913
subst 16777 16773 16753 16912 16914
+ 16770 1
+ 51 16906
= 16916 16917
spec 15450 16752 15451
spec 16918 51 16919
subst 16772 16774 16754 16915 16920
s 16753
= 1 16771
+ 16753 0
s 16924
+ 16770 0
s 16926
= 16927 208
add0 16753
law 16929
refl 16925
law 16931
subst 16928 16924 16753 16930 16932
addS 16753 0
law 16934
subst 16772 16925 16922 16933 16935
refl 16763
law 16937
subst 16923 16763 16922 16936 16938
= 16760 208
= 16759 1
+ 1 16739
+ 1 16942
+ 51 16943
* 353 16944
+ 5 591
+ 5 16946
+ 51 16947
* 13678 16948
= 16949 1
+ 1 16748
+ 16944 16951
+ 5 16765
+ 16948 16953
= 16954 1
+ 16943 16951
+ 51 16956
+ 16947 16953
+ 51 16958
= 16959 353
= 16958 1
+ 16942 16951
+ 1 16962
+ 16946 16953
+ 5 16964
= 16965 8
= 16964 1
+ 16739 16951
+ 1 16968
+ 591 16953
+ 5 16970
= 16971 8
+ 591 8
+ 5 16809
= 16973 16974
spec 16816 1 16817
spec 16975 16748 16976
refl 16969
law 16978
subst 16972 16968 16750 16977 16979
+ 16946 1
= 16981 16974
spec 22 16739 13469
spec 16982 16951 16983
subst 16967 16969 16751 16980 16984
refl 16963
law 16986
subst 16966 16962 16751 16985 16987
+ 16947 1
+ 5 16981
= 16989 16990
spec 22 16942 13469
spec 16991 16951 16992
subst 16961 16963 16752 16988 16993
refl 16957
law 16995
subst 16960 16956 16752 16994 16996
+ 16948 1
+ 51 16989
= 16998 16999
spec 15450 16943 15451
spec 17000 16951 17001
subst 16955 16957 16753 16997 17002
* 51 16944
* 1 16944
+ 17004 17005
* 51 16948
* 5 16948
+ 17007 17008
= 17009 1
+ 16944 17005
+ 16948 17008
= 17012 16998
= 17008 1
* 1 16943
+ 52 17015
* 5 16947
+ 1944 17017
= 17018 1
+ 1 17015
+ 5 17017
= 17021 8
= 17017 1
* 1 16942
+ 16739 17024
* 5 16946
+ 591 17026
= 17027 16809
* 5 8
+ 591 59
= 17029 17030
spec 73 1 13570
spec 17031 16739 17032
refl 17025
law 17034
subst 17028 17024 16747 17033 17035
spec 17031 16942 17032
subst 17023 17025 16748 17036 17037
refl 17020
law 17039
subst 17022 17015 16748 17038 17040
+ 1 17017
= 17018 17042
refl 17016
law 17044
subst 17043 52 1 13578 17045
subst 17019 17020 16951 17041 17046
spec 13585 16943 13586
subst 17014 17016 16951 17047 17048
refl 17011
law 17050
subst 17013 17005 16951 17049 17051
+ 1 17008
= 17009 17053
= 17007 1
* 51 16943
+ 2854 17056
* 51 16947
+ 2854 17058
= 17059 1
+ 51 17056
+ 51 17058
= 17062 353
= 17058 1
* 51 16942
+ 55 17065
* 51 16946
+ 433 17067
= 17068 1
+ 1 17065
+ 5 17067
= 17071 8
= 17067 1
* 51 16739
+ 55 17074
* 51 591
+ 433 17076
= 17077 1
+ 1 17074
+ 5 17076
= 17080 8
spec 56 16739 1993
refl 17079
law 17083
subst 17081 17074 16739 17082 17084
+ 1 17076
= 17077 17086
refl 17075
law 17088
subst 17087 55 1 7742 17089
subst 17078 17079 16942 17085 17090
spec 14904 1 14905
spec 14903 16739 17092
subst 17073 17075 16942 17091 17093
refl 17070
law 17095
subst 17072 17065 16942 17094 17096
+ 1 17067
= 17068 17098
refl 17066
law 17100
subst 17099 55 1 7742 17101
subst 17069 17070 16943 17097 17102
spec 14903 16942 17092
subst 17064 17066 16943 17103 17104
refl 17061
law 17106
subst 17063 17056 16943 17105 17107
+ 1 17058
= 17059 17109
refl 17057
law 17111
subst 17110 2854 51 2855 17112
subst 17060 17061 16944 17108 17113
spec 15575 16943 15576
subst 17055 17057 16944 17114 17115
refl 17006
law 17117
subst 17054 17004 16944 17116 17118
subst 17010 17011 16952 17052 17119
spec 13682 1 13683
spec 13681 16944 17121
subst 16950 17006 16952 17120 17122
subst 16950 16952 16753 17003 17123
* 353 16755
* 13678 16758
= 17126 13679
= 16758 1
* 353 353
* 13678 13678
= 17130 1
+ 353 16942
spec 15449 16942 16006
* 1 353
+ 15573 17134
* 51 13678
* 5 13678
+ 17136 17137
= 17138 1
+ 353 17134
+ 13678 17137
= 17141 15448
= 17137 1
+ 52 16739
+ 1944 591
+ 1 591
= 17145 17146
refl 17144
law 17148
subst 17147 52 1 13578 17149
spec 13585 1 13586
subst 17143 17144 16942 17150 17151
refl 17140
law 17153
subst 17142 17134 16942 17152 17154
+ 1 17137
= 17138 17156
= 17136 1
+ 2854 433
= 17159 1
+ 51 55
+ 51 433
= 17162 353
refl 17161
law 17164
subst 17163 55 1 7742 17165
+ 1 433
= 17159 17167
refl 15574
law 17169
subst 17168 2854 51 2855 17170
subst 17160 17161 353 17166 17171
spec 15575 1 15576
subst 17158 15574 353 17172 17173
refl 17135
law 17175
subst 17157 15573 353 17174 17176
subst 17139 17140 17132 17155 17177
spec 13681 353 17121
subst 17131 17135 17132 17178 17179
subst 17131 17132 16944 17133 17180
* 353 208
* 13678 6
= 17183 13679
refl 17182
law 17185
subst 17184 208 353 16029 17186
* 1 6
= 16758 17188
refl 16755
law 17190
subst 17189 208 353 16029 17191
subst 17128 17182 17129 17187 17192
subst 17128 17129 16944 17181 17193
refl 17125
law 17195
subst 17127 16755 16944 17194 17196
* 1 16758
= 16759 17198
refl 16756
law 17200
subst 17199 208 353 16029 17201
subst 16941 17125 16945 17197 17202
subst 16941 16945 16753 17124 17203
refl 16757
law 17205
subst 16940 16756 16753 17204 17206
subst 16762 16922 16763 16939 17207
subst 16762 16763 16754 16921 17208
subst 16761 16757 16754 17209 17206
+ 51 353
+ 51 16942
* 17211 17212
+ 51 13678
+ 51 16946
* 17214 17215
= 17216 1
+ 1 16951
+ 51 17218
+ 17212 17219
+ 5 16953
+ 51 17221
+ 17215 17222
= 17223 1
+ 16942 17219
+ 51 17225
+ 16946 17222
+ 51 17227
= 17228 353
= 17227 1
+ 16739 17219
+ 1 17231
+ 591 17222
+ 5 17233
= 17234 8
= 17233 1
+ 16739 17218
+ 51 17237
+ 591 17221
+ 51 17239
= 17240 353
= 17239 1
spec 16975 16951 16976
subst 17242 16969 16751 16980 17243
refl 17238
law 17245
subst 17241 17237 16751 17244 17246
spec 16811 17218 16818
subst 17236 17238 16779 17247 17248
refl 17232
law 17250
subst 17235 17231 16779 17249 17251
spec 16982 17219 16983
subst 17230 17232 16780 17252 17253
subst 17230 16780 16753 16781 17254
refl 17226
law 17256
subst 17229 17225 16753 17255 17257
+ 17215 1
+ 51 16981
= 17259 17260
spec 15450 16942 15451
spec 17261 17219 17262
subst 17224 17226 16754 17258 17263
* 51 17212
* 353 17212
+ 17265 17266
* 51 17215
* 13678 17215
+ 17268 17269
= 17270 1
+ 17212 17266
+ 17215 17269
= 17273 17259
= 17269 1
+ 1 16747
+ 17212 17276
+ 5 16764
+ 17215 17278
= 17279 1
+ 16942 17276
+ 51 17281
+ 16946 17278
+ 51 17283
= 17284 353
= 17283 1
+ 16739 17276
+ 1 17287
+ 591 17278
+ 5 17289
= 17290 8
spec 16975 16747 16976
refl 17288
law 17293
subst 17291 17287 16951 17292 17294
spec 16982 17276 16983
subst 17286 17288 17218 17295 17296
refl 17282
law 17298
subst 17285 17281 17218 17297 17299
spec 17261 17276 17262
subst 17280 17282 17219 17300 17301
* 1 17212
+ 17265 17303
* 5 17215
+ 17268 17305
= 17306 1
+ 17212 17303
+ 17215 17305
= 17309 17259
= 17305 1
+ 52 17024
+ 1944 17026
= 17313 1
+ 1 17024
+ 5 17026
= 17316 8
refl 17315
law 17318
subst 17317 17024 16747 17033 17319
+ 1 17026
= 17313 17321
refl 17312
law 17323
subst 17322 52 1 13578 17324
subst 17314 17315 17276 17320 17325
spec 13585 16942 13586
subst 17311 17312 17276 17326 17327
refl 17308
law 17329
subst 17310 17303 17276 17328 17330
+ 1 17305
= 17306 17332
= 17268 1
+ 2854 17065
+ 2854 17067
= 17336 1
+ 51 17065
+ 51 17067
= 17339 353
refl 17338
law 17341
subst 17340 17065 16942 17094 17342
= 17336 17098
refl 17335
law 17345
subst 17344 2854 51 2855 17346
subst 17337 17338 17212 17343 17347
spec 15575 16942 15576
subst 17334 17335 17212 17348 17349
refl 17304
law 17351
subst 17333 17265 17212 17350 17352
subst 17307 17308 17277 17331 17353
spec 13681 17212 17121
subst 17275 17304 17277 17354 17355
subst 17275 17277 17219 17302 17356
refl 17272
law 17358
subst 17274 17266 17219 17357 17359
+ 1 17269
= 17270 17361
refl 17267
law 17363
subst 17362 17265 17212 17350 17364
subst 17271 17272 17220 17360 17365
* 17214 1
+ 55 13679
= 17367 17368
spec 13682 353 13683
spec 17369 17212 17370
subst 17217 17267 17220 17366 17371
subst 17217 17220 16754 17264 17372
* 208 1
s 17374
* 17211 17375
* 17214 16744
= 17377 17367
= 16744 1
+ 16942 51
+ 16946 51
= 17381 1
+ 51 16739
+ 1 17383
spec 14936 16739 14938
+ 16739 51
+ 1 17386
+ 591 51
+ 5 17388
= 17389 8
= 16809 17146
spec 15 16739 1993
spec 17391 51 17392
refl 17387
law 17394
subst 17390 17386 17383 17393 17395
spec 16982 51 16983
subst 17382 17387 17384 17396 17397
subst 17382 17384 17212 17385 17398
s 16942
= 1 17381
+ 16942 0
s 17402
+ 16946 0
s 17404
= 17405 208
add0 16942
law 17407
refl 17403
law 17409
subst 17406 17402 16942 17408 17410
addS 16942 0
law 17412
subst 17382 17403 17400 17411 17413
refl 17380
law 17415
subst 17401 17380 17400 17414 17416
= 16744 208
= 16743 1
* 353 1
* 13678 5
= 17421 1
+ 55 16739
+ 433 591
= 17424 17146
refl 17423
law 17426
subst 17425 55 1 7742 17427
spec 13681 1 17121
subst 17422 17423 16942 17428 17429
= 16743 64
refl 17374
law 17432
subst 17431 208 353 16029 17433
subst 17419 17420 16942 17430 17434
refl 17375
law 17436
subst 17418 17374 16942 17435 17437
subst 17379 17400 17380 17417 17438
subst 17379 17380 17212 17399 17439
refl 17376
law 17441
subst 17378 17375 17212 17440 17442
* 1 16744
= 16745 17444
s 208
= 10494 1
+ 353 51
+ 13678 51
= 17449 1
+ 51 16010
+ 51 15984
= 17452 353
refl 17451
law 17454
subst 17453 16010 353 16012 17455
spec 15449 51 16006
subst 17450 17451 17211 17456 17457
s 353
= 1 17449
+ 353 0
s 17461
+ 13678 0
s 17463
= 17464 208
add0 353
law 17466
refl 17462
law 17468
subst 17465 17461 353 17467 17469
addS 353 0
law 17471
subst 17450 17462 17459 17470 17472
refl 17448
law 17474
subst 17460 17448 17459 17473 17475
= 10494 208
refl 17446
law 17478
subst 17477 208 353 16029 17479
subst 17447 17459 17448 17476 17480
subst 17447 17448 17211 17458 17481
* 17446 17375
refl 17483
law 17484
subst 17445 17446 17211 17482 17485
subst 16746 17376 17213 17443 17486
subst 16746 17213 16754 17373 17487
subst 16746 16754 16757 17210 17488
subst 16742 208 5 7554 17489
mp 16735 16736 17490
intro 17491
mp 16732 1993 17492
intro 17493
gen 17494
mp 211 7547 17495
intro 17496
dne 17497
intro 17498
gen 17499
mp 599 16726 17500
intro 17501
spec 213 1 1993
mp 207 17503 5688
intro 17504
gen 17505
mp 590 17502 17506
intro 17507
imp 577 89
all 17509
= 12163 17
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
imp 852 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
* 208 5
spec 567 17521 1993
spec 17520 17 17522
imp 860 89
all 17524
imp 17525 89
spec 17524 1 1993
imp 12170 860
* 628 1
+ 17529 5
= 17530 751
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
imp 9969 17535
imp 17536 89
imp 17537 9978
all 17538
= 570 758
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 457 17544
imp 17545 89
= 758 459
imp 17547 89
all 17548
imp 17549 89
imp 17550 89
imp 457 17551
imp 17552 89
imp 17546 17553
all 17554
all 17555
spec 581 127 1993
spec 17556 17 17557
spec 17539 5 17558
spec 17528 1 17559
mp 577 17560 1993
mp 466 17527 17561
intro 17562
mp 17526 1993 17563
intro 17564
gen 17565
mp 17510 17523 17566
intro 17567
dne 17568
gen 17569
gen 17570
gen 17571
mp 588 17508 17572
intro 17573
mp 576 1993 12309
intro 17575
dne 17576
mp 457 1993 17577
mp 574 1993 1993
intro 17579
intro 17580
mp 576 1993 17581
intro 17582
dne 17583
spec 707 1 1993
= 1 12322
subst 17586 570 142 1993 12330
subst 5394 570 459 12331 17587
mp 460 17585 17588
intro 17589
mp 709 1993 17590
intro 17591
gen 17592
mp 573 17584 17593
intro 17594
dne 17595
mp 463 17578 17596
intro 17597
intro 17598
gen 17599
gen 17600
gen 17601
gen 17602
mp 582 17574 17603
intro 17604
= 556 183
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
imp 554 17610
imp 17611 89
imp 17612 89
all 17613
imp 17614 89
imp 566 17615
all 17616
= 7559 0
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
imp 7558 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
ind 566
+ 58 0
= 17629 0
imp 17630 89
all 17631
imp 17632 89
imp 17633 89
imp 507 17634
imp 17635 89
spec 17625 0 1993
mp 507 1993 15953
* 208 0
+ 17639 0
= 17640 0
spec 17631 0 1993
* 6 0
+ 17643 0
= 17644 1
mul0 208
law 17646
add0 17639
law 17648
subst 17645 17639 0 17647 17649
mp 17641 17642 17650
intro 17651
mp 17633 17638 17652
intro 17653
mp 17636 17637 17654
intro 17655
mp 17627 17628 17656
+ 807 5
= 17658 550
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
imp 4452 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
mp 560 1993 1993
intro 17669
intro 17670
mp 562 1993 17671
intro 17672
dne 17673
+ 12362 5
= 17675 797
imp 17676 89
all 17677
imp 17678 89
imp 17679 89
imp 7585 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
= 6 550
imp 17686 89
= 10192 797
imp 17688 89
all 17689
imp 17690 89
+ 807 183
= 17692 550
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
imp 17691 17697
imp 17698 89
spec 17683 6 1993
imp 15983 89
= 10197 5
imp 17702 89
all 17703
imp 17704 89
imp 17701 17705
imp 4468 17706
spec 225 6 1993
spec 17707 550 17708
mp 11513 17709 1993
mp 17687 17710 1993
mp 17691 1993 17711
+ 555 6
= 17713 183
spec 17694 1 1993
+ 804 183
= 17716 1
s 556
s 12352
= 17719 208
refl 17718
law 17721
subst 17720 556 17 1993 17722
addS 555 5
law 17724
subst 17717 17718 183 17723 17725
mp 17714 17715 17726
intro 17727
mp 17696 17712 17728
intro 17729
mp 17699 17700 17730
intro 17731
mp 17685 1993 17732
intro 17733
+ 807 0
= 17735 550
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
imp 5331 17740
imp 17741 89
spec 17683 0 1993
spec 507 127 1993
mp 5331 1993 17744
* 550 208
+ 17746 0
= 17747 183
spec 17737 208 1993
+ 12772 0
= 17750 1
+ 555 550
= 12617 1
+ 64 1
+ 64 183
= 17754 17755
= 1 797
= 1 183
refl 6
law 17759
subst 17758 6 550 1993 17760
refl 550
law 17762
subst 17757 550 6 17761 17763
+ 58 6
refl 17765
law 17766
subst 17756 6 550 17764 17767
subst 17753 17713 183 17726 17768
mulS 550 1
law 17770
add0 17746
law 17772
subst 17751 17746 17752 17771 17773
subst 17751 17752 183 17769 17774
mp 17748 17749 17775
intro 17776
mp 17739 17745 17777
intro 17778
mp 17742 17743 17779
intro 17780
mp 17685 1993 17781
intro 17782
mp 17687 17734 17783
intro 17784
dne 17785
mp 17685 1993 17786
intro 17787
gen 17788
mp 559 17674 17789
intro 17790
dne 17791
intro 17792
mp 562 1993 12508
intro 17794
dne 17795
mp 554 17793 17796
mp 17668 1993 17797
intro 17798
gen 17799
mp 565 1993 17800
intro 17801
dne 17802
intro 17803
gen 17804
mp 17617 17657 17805
gen 17806
mp 568 17605 17807
intro 17808
= 8 550
imp 17810 89
all 17811
imp 17812 89
imp 17813 266
imp 357 17814
all 17815
imp 17816 539
imp 17817 89
imp 17818 89
imp 357 17819
imp 17820 89
imp 17821 89
all 17822
imp 17823 89
imp 547 17824
all 17825
imp 1415 266
imp 357 17827
all 17828
imp 17829 215
imp 17830 89
imp 17831 89
imp 357 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
ind 547
= 59 183
imp 17839 89
all 17840
imp 17841 89
imp 1415 17842
imp 357 17843
all 17844
imp 117 89
imp 17845 17846
imp 17847 89
imp 17848 89
imp 507 17849
imp 17850 89
spec 17835 208 1993
= 353 0
imp 17853 89
all 17854
imp 17855 89
spec 196 0 1993
spec 5340 1 5341
spec 5339 0 17858
mp 357 17859 1993
mp 1415 17860 1993
mp 17856 17857 17861
intro 17862
dne 17863
intro 17864
intro 17865
gen 17866
mp 17845 1993 17867
mp 117 17868 12145
intro 17869
mp 17848 17638 17870
intro 17871
mp 17851 17852 17872
intro 17873
mp 17837 17838 17874
= 8 797
imp 17876 89
all 17877
imp 17878 89
imp 17879 266
imp 357 17880
all 17881
imp 871 89
imp 17882 17883
imp 17884 89
imp 17885 89
imp 357 17886
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
* 5 183
= 353 17892
imp 17893 89
all 17894
imp 17895 89
* 17 550
= 59 17897
imp 17898 89
all 17899
imp 17900 89
imp 17813 17901
imp 357 17902
all 17903
= 128 17892
imp 17905 89
all 17906
imp 17907 89
imp 17908 89
imp 17904 17909
imp 17910 89
imp 17911 89
imp 17896 17912
imp 17913 89
spec 17889 17188 1993
spec 519 1 1993
spec 518 6 17916
mp 357 17917 1993
spec 507 5 1993
mp 5708 17918 17919
mp 17896 1993 17920
imp 17758 89
spec 3646 183 3648
imp 615 274
imp 357 17924
spec 17925 1 1993
mp 357 17926 1993
spec 529 17 4453
spec 224 183 15282
mp 17813 17929 1993
mp 17922 17930 1993
mp 554 17928 17931
mp 535 17927 17932
mp 266 17923 17933
mp 17901 1993 17934
intro 17935
= 64 17892
spec 17899 5 1993
= 3542 17897
subst 306 1 183 1993 2769
* 1 550
= 555 17941
spec 66 183 1993
spec 17942 5 17943
subst 17939 183 1 17940 17944
mp 17937 17938 17945
intro 17946
mp 17901 1993 17947
intro 17948
mp 17922 17936 17949
intro 17950
dne 17951
intro 17952
intro 17953
gen 17954
mp 17904 1993 17955
= 8 17892
imp 17957 89
all 17958
imp 17959 89
spec 11323 1 11324
spec 13000 17188 17961
mp 136 17962 1993
spec 363 1 1993
spec 362 6 17964
mp 5708 17965 17919
mp 17960 17963 17966
mp 17908 17956 17967
intro 17968
mp 17911 17921 17969
intro 17970
mp 17914 17915 17971
intro 17972
intro 17973
mp 136 1993 1993
intro 17975
intro 17976
mp 540 1993 17977
intro 17978
dne 17979
mp 136 17974 17980
intro 17981
mp 538 1993 1993
intro 17983
intro 17984
mp 540 1993 17985
intro 17986
dne 17987
mp 538 17982 17988
intro 17989
mp 541 1993 1993
intro 17991
intro 17992
mp 543 1993 17993
intro 17994
dne 17995
mp 541 17990 17996
intro 17997
mp 543 1993 11479
intro 17999
dne 18000
mp 357 17998 18001
intro 18002
mp 544 18003 1993
mp 17891 1993 18004
intro 18005
gen 18006
mp 546 1993 18007
intro 18008
dne 18009
intro 18010
gen 18011
mp 17826 17875 18012
gen 18013
mp 549 17809 18014
intro 18015
+ 8766 1
= 18017 15984
imp 18018 89
all 18019
imp 18020 89
= 7066 18
imp 18022 89
all 18023
imp 18024 89
imp 18025 12998
all 18026
spec 181 5 1993
spec 18027 1 18028
spec 179 51 18029
= 184 15984
imp 18031 89
all 18032
imp 18033 89
= 18017 183
imp 18035 89
all 18036
imp 18037 89
+ 8768 1
= 18039 550
imp 18040 89
all 18041
imp 18042 89
= 18039 5
imp 18044 89
all 18045
imp 18046 89
imp 4468 18047
imp 18043 18048
+ 8805 1
= 18050 17
imp 18051 89
all 18052
imp 18053 89
= 18050 5
imp 18055 89
all 18056
imp 18057 89
imp 123 18058
imp 18054 18059
all 18060
spec 140 15984 1993
spec 18061 6 18062
spec 18049 16010 18063
= 15984 6
imp 15987 18047
spec 125 15984 1993
spec 18066 6 18067
subst 17758 6 13678 15999 17760
subst 15987 13678 6 18069 15985
mp 18065 18068 18070
mp 18038 18064 18071
= 7 15984
imp 18073 89
all 18074
imp 18075 89
imp 201 4468
imp 5402 18077
spec 9465 208 9466
spec 18078 16010 18079
mp 188 18080 1993
= 208 16010
imp 16009 201
spec 125 208 1993
spec 18083 16010 18084
subst 16013 16010 353 16012 16027
subst 16009 353 16010 18086 16029
mp 18082 18085 18087
mp 18076 18081 18088
mp 18034 18072 18089
mp 18021 18030 18090
intro 18091
gen 18092
gen 18093
mp 531 18016 18094
intro 18095
= 1564 600
imp 18097 89
all 18098
imp 18099 89
* 127 64
= 18101 69
spec 18098 64 1993
* 142 3630
= 18104 1
* 394 5
* 1562 17
= 18107 3542
refl 18106
law 18109
subst 18108 394 17 1993 18110
= 1 18107
spec 4264 5 4265
subst 18112 18106 18101 18113 18110
subst 18105 18106 69 18111 18114
mp 18102 18103 18115
intro 18116
mp 18100 1993 18117
intro 18118
gen 18119
mp 397 1993 18120
intro 18121
dne 18122
intro 18123
gen 18124
gen 18125
gen 18126
mp 528 18096 18127
intro 18128
+ 2854 1
= 18130 69
imp 18131 89
all 18132
imp 18133 89
= 353 2854
imp 18135 89
all 18136
imp 18137 89
= 18130 5
imp 18139 89
all 18140
imp 18141 89
imp 18142 357
imp 18138 18143
spec 5340 2854 5341
spec 18144 59 18145
= 51 2854
= 51 1
imp 18148 357
spec 125 51 1993
spec 18149 2854 18150
= 1 2854
refl 2854
law 18153
subst 18152 2854 51 2855 18154
mp 18147 18151 18155
mp 18138 18146 18156
= 18130 163
imp 18158 89
all 18159
imp 18160 89
imp 357 18161
imp 736 18162
= 13060 1562
imp 18164 89
all 18165
imp 18166 89
imp 123 18167
imp 611 18168
all 18169
spec 13075 5 13076
spec 18170 51 18171
spec 18163 1 18172
mp 512 18173 1993
mp 357 18174 1993
mp 18134 18157 18175
intro 18176
intro 18177
gen 18178
gen 18179
mp 520 18129 18180
intro 18181
gen 5714
mp 508 18182 18183
intro 18184
= 51 440
imp 18186 89
all 18187
imp 18188 89
imp 18189 89
imp 438 18190
imp 18191 89
= 51 459
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
imp 457 18197
imp 18198 89
s 2976
+ 18200 1
= 18201 473
imp 18202 89
all 18203
imp 18204 89
+ 478 2976
= 51 18206
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
imp 18205 18211
imp 18212 89
imp 18199 18213
imp 451 18214
all 18215
all 18216
imp 18192 89
imp 18217 18218
imp 18219 89
imp 18220 89
imp 18192 18221
imp 18222 89
imp 18223 89
all 18224
imp 18225 89
spec 500 51 1993
s 2854
= 258 18228
imp 18229 89
all 18230
imp 18231 89
* 1 18228
+ 18233 51
= 51 18234
imp 18235 89
all 18236
imp 18237 89
imp 18238 89
imp 18232 18239
imp 18240 89
* 183 51
s 18242
= 7 18243
imp 18244 89
all 18245
imp 18246 89
* 1 18243
+ 18248 5
= 51 18249
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
imp 18247 18254
imp 18255 89
s 1919
+ 18257 1
* 471 51
s 18259
= 18258 18260
imp 18261 89
all 18262
imp 18263 89
* 1 18260
+ 18265 1919
= 51 18266
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
imp 18264 18271
imp 18272 89
imp 18256 18273
imp 451 18274
all 18275
all 18276
imp 18241 89
imp 18277 18278
imp 18279 89
imp 18280 89
imp 18241 18281
imp 18282 89
spec 18224 51 1993
+ 257 0
= 18285 18228
spec 18230 0 1993
= 18285 1
+ 51 51
= 1 18228
= 18228 1
= 1 18289
= 18289 1
+ 51 0
s 18294
= 18295 208
add0 51
law 18297
refl 18295
law 18299
subst 18296 18294 51 18298 18300
addS 51 0
law 18302
subst 18293 18295 257 18301 18303
refl 18289
law 18305
subst 18292 18289 257 18304 18306
= 18228 208
refl 18228
law 18309
subst 18308 2854 51 2855 18310
subst 18291 257 18289 18307 18311
subst 18290 18228 18289 18312 18310
+ 18289 0
add0 18289
law 18315
= 18285 16015
refl 18285
law 18318
subst 18317 257 18289 18307 18319
subst 18288 18314 18289 18316 18320
subst 18288 18289 18228 18313 18321
mp 18286 18287 18322
intro 18323
mp 18232 1993 18324
* 0 18228
+ 18326 51
= 51 18327
spec 18236 0 1993
= 1 18327
= 18327 1
+ 0 51
spec 3 51 1993
= 18327 16010
= 18326 1
* 0 18289
spec 49 18289 1993
= 18326 48
refl 18326
law 18339
subst 18338 18228 18289 18312 18340
subst 18335 18336 0 18337 18341
refl 18327
law 18343
subst 18334 18326 0 18342 18344
subst 18331 18332 51 18333 18345
subst 18330 18327 51 18346 18344
mp 18328 18329 18347
intro 18348
mp 18238 18325 18349
intro 18350
mp 18241 1993 18351
mp 18277 1993 11569
mp 18241 18353 18351
intro 18354
mp 18280 18352 18355
intro 18356
mp 18283 18284 18357
intro 18358
mp 18226 18227 18359
intro 18360
gen 18361
mp 503 18185 18362
intro 18363
mp 422 1993 1993
intro 18365
intro 18366
mp 424 1993 18367
intro 18368
dne 18369
mp 304 18370 1993
mp 414 1993 1993
intro 18372
intro 18373
mp 416 18371 18374
intro 18375
dne 18376
mp 413 18377 7417
intro 18378
dne 18379
mp 266 1993 18380
intro 18381
mp 421 1993 1993
intro 18383
intro 18384
mp 424 1993 18385
intro 18386
dne 18387
mp 303 18388 1993
subst 306 1 51 18389 2769
subst 274 51 1 18390 3780
mp 266 1993 18391
intro 18392
mp 304 18382 18393
intro 18394
dne 18395
intro 18396
gen 18397
gen 18398
mp 432 18364 18399
intro 18400
imp 288 312
spec 419 5 1993
spec 18402 1 18403
mp 417 18404 18371
intro 18405
gen 18406
intro 18407
gen 18408
mp 429 18401 18409
intro 18410
spec 392 1 1993
mp 389 1993 1993
intro 18413
intro 18414
mp 391 18412 18415
intro 18416
dne 18417
mp 2008 1993 1993
intro 18419
intro 18420
mp 2010 1993 18421
intro 18422
dne 18423
mp 2005 1993 1993
intro 18425
intro 18426
mp 2007 18424 18427
intro 18428
dne 18429
spec 2004 1 18430
mp 262 18431 1993
mp 249 18432 1993
imp 402 302
imp 2002 18434
spec 405 5 2103
spec 18435 17 18436
mp 266 18437 1993
mp 2002 18438 1993
mp 274 18433 18439
intro 18440
intro 18441
intro 18442
gen 18443
mp 384 2081 18444
intro 18445
mp 387 18418 18446
intro 18447
mp 411 1993 1993
intro 18449
intro 18450
mp 413 1993 18451
intro 18452
dne 18453
mp 411 18448 18454
intro 18455
mp 413 1993 7417
intro 18457
dne 18458
mp 266 18456 18459
intro 18460
mp 416 1993 18374
intro 18462
dne 18463
mp 414 18461 18464
intro 18465
mp 416 1993 2083
intro 18467
dne 18468
mp 262 18466 18469
intro 18470
mp 417 18471 1993
intro 18472
gen 18473
gen 18474
mp 420 18411 18475
intro 18476
= 4263 17
spec 2089 59 1993
* 467 69
= 18480 1
* 3962 5
= 18482 1
= 18482 64
refl 4010
law 18485
subst 18484 1562 127 1993 18486
subst 18483 394 17 1993 18487
= 1 18482
* 467 70
= 3963 18490
spec 14014 5 14015
spec 18491 1 18492
subst 18489 4010 4263 18493 18486
subst 18481 4010 17 18488 18494
mp 18478 18479 18495
intro 18496
mp 2091 1993 18497
intro 18498
gen 18499
mp 397 1993 18500
intro 18501
dne 18502
mp 3552 1993 18503
intro 18504
gen 18505
mp 397 1993 18506
intro 18507
dne 18508
intro 18509
intro 18510
gen 18511
gen 18512
gen 18513
mp 407 18477 18514
intro 18515
mp 311 1993 2083
intro 18517
dne 18518
mp 262 1993 18519
spec 326 1 1993
spec 325 5 18521
mp 266 18522 1993
mp 262 18523 1993
mp 249 18524 1993
mp 1932 18525 1993
intro 18526
intro 18527
intro 18528
gen 18529
mp 384 18520 18530
intro 18531
intro 18532
mp 388 1993 18533
spec 379 1 1993
mp 262 18535 1993
mp 313 18536 1993
imp 666 408
imp 262 18538
spec 18539 1 1993
mp 262 18540 1993
mp 249 18541 1993
mp 266 18542 1993
intro 18543
mp 249 1993 1993
intro 18545
intro 18546
mp 370 1993 18547
intro 18548
dne 18549
mp 249 18544 18550
intro 18551
mp 370 1993 2083
intro 18553
dne 18554
mp 262 18552 18555
intro 18556
mp 371 1993 1993
intro 18558
intro 18559
mp 373 1993 18560
intro 18561
dne 18562
mp 371 18557 18563
intro 18564
mp 373 1993 7417
intro 18566
dne 18567
mp 266 18565 18568
intro 18569
mp 374 18570 1993
mp 89 1993 18571
intro 18572
gen 18573
mp 376 18537 18574
intro 18575
dne 18576
intro 18577
dne 18578
intro 18579
mp 384 1993 1993
intro 18581
intro 18582
mp 386 1993 18583
intro 18584
dne 18585
mp 384 18580 18586
intro 18587
mp 386 1993 2083
intro 18589
dne 18590
mp 262 18588 18591
intro 18592
mp 387 18593 1993
intro 18594
mp 389 18534 18595
intro 18596
gen 18597
mp 393 18516 18598
intro 18599
spec 339 1 1993
mp 262 18601 1993
mp 313 18602 1993
imp 666 89
imp 262 18604
imp 18605 89
imp 18606 89
imp 274 18607
imp 18608 89
imp 18609 89
all 18610
imp 18611 89
spec 18610 1 1993
imp 18148 89
imp 18614 262
imp 357 18615
spec 225 51 1993
spec 18616 1 18617
spec 351 1 1993
spec 350 5 18619
mp 266 18620 1993
= 0 5
spec 5682 5 5683
= 353 257
imp 18624 89
all 18625
imp 18626 89
imp 262 357
imp 18627 18628
spec 5340 257 5341
spec 18629 5 18630
spec 117 51 1993
mp 18627 18631 18632
mp 322 18633 1993
mp 512 18623 18634
mp 18622 18635 4076
intro 18636
mp 348 18621 18637
mp 206 18638 5619
intro 18639
mp 2450 5618 18640
mp 357 18618 18641
refl 51
law 18643
subst 268 51 1 1993 18644
mp 268 1993 18645
intro 18646
mp 18614 18642 18647
mp 262 1993 18648
spec 224 5 15282
mp 348 7688 18637
mp 219 18650 18651
mp 328 18652 1993
mp 249 18649 18653
intro 18654
mp 371 7415 18655
intro 18656
mp 374 18613 18657
intro 18658
intro 18659
mp 328 1993 1993
intro 18661
intro 18662
mp 330 1993 18663
intro 18664
dne 18665
mp 328 18660 18666
intro 18667
mp 305 1993 1993
intro 18669
intro 18670
mp 330 1993 18671
intro 18672
dne 18673
mp 305 18668 18674
intro 18675
mp 331 1993 1993
intro 18677
intro 18678
mp 333 1993 18679
intro 18680
dne 18681
mp 331 18676 18682
intro 18683
mp 333 1993 7417
intro 18685
dne 18686
mp 266 18684 18687
intro 18688
mp 334 18689 1993
mp 18612 1993 18690
intro 18691
gen 18692
mp 336 18603 18693
intro 18694
dne 18695
intro 18696
intro 18697
gen 18698
mp 380 18600 18699
intro 18700
= 4810 17
imp 18702 89
all 18703
imp 18704 89
= 128 163
imp 18706 89
all 18707
imp 18708 89
= 143 161
imp 18710 89
all 18711
imp 18712 89
= 162 5
imp 18714 89
all 18715
imp 18716 89
imp 18717 871
imp 18713 18718
spec 11323 70 11324
spec 18719 5 18720
= 143 1562
imp 18722 89
all 18723
imp 18724 89
imp 357 18725
spec 363 17 1993
spec 18726 1 18727
mp 357 18728 5622
mp 18709 18721 18729
imp 6087 18717
spec 125 70 1993
spec 18731 5 18732
mp 299 18733 1993
mp 18705 18730 18734
intro 18735
= 163 394
subst 18737 1 0 1993 3750
subst 6087 4850 0 4866 18738
subst 1674 70 0 18739 6100
mp 347 1993 18740
intro 18741
mp 207 18736 18742
mp 132 1993 18743
intro 18744
gen 18745
mp 301 1993 18746
intro 18747
dne 18748
intro 18749
intro 18750
gen 18751
gen 18752
mp 368 18701 18753
intro 18754
+ 3661 1
= 18756 69
imp 18757 89
all 18758
imp 18759 89
= 25 3661
imp 18761 89
all 18762
imp 18763 89
= 128 2870
imp 18765 89
all 18766
imp 18767 89
+ 2870 1
= 18769 5
imp 18770 89
all 18771
imp 18772 89
imp 18773 136
imp 18768 18774
spec 13001 1944 13002
spec 18775 59 18776
= 5 1944
imp 1674 136
spec 125 5 1993
spec 18779 1944 18780
= 1 3661
refl 1944
law 18783
subst 18782 1944 5 8478 18784
mp 18778 18781 18785
mp 18764 18777 18786
= 18769 163
imp 18788 89
all 18789
imp 18790 89
imp 357 18791
imp 4337 18792
= 162 1562
imp 18794 89
all 18795
imp 18796 89
imp 123 18797
imp 13049 18798
all 18799
= 4918 163
imp 18801 89
all 18802
imp 18803 89
imp 123 18804
imp 5384 18805
all 18806
all 18807
spec 172 5 1993
spec 18808 5 18809
spec 18800 51 18810
spec 18793 1 18811
mp 4333 18812 4359
mp 357 18813 1993
mp 18760 18787 18814
intro 18815
gen 18816
gen 18817
mp 364 18755 18818
intro 18819
mp 206 1993 7715
intro 18821
intro 18822
intro 18823
gen 18824
gen 18825
mp 352 18820 18826
intro 18827
spec 49 1 1993
= 1 5068
refl 48
law 18831
subst 18830 48 5 1993 18832
subst 1674 48 0 18829 18833
mp 347 1993 18834
intro 18835
gen 18836
mp 343 1993 18837
intro 18838
dne 18839
intro 18840
gen 18841
mp 346 18828 18842
intro 18843
imp 1462 89
imp 18845 89
imp 305 18846
imp 18847 89
imp 18848 89
imp 274 18849
imp 18850 89
imp 18851 89
all 18852
imp 18853 89
spec 18852 1 1993
mp 328 18669 1993
intro 18856
mp 331 7415 18857
intro 18858
mp 334 18855 18859
intro 18860
mp 18854 1993 18861
intro 18862
dne 18863
intro 18864
intro 18865
gen 18866
mp 309 2081 18867
intro 18868
mp 312 1993 18869
intro 18870
dne 18871
intro 18872
intro 18873
gen 18874
mp 340 18844 18875
intro 18876
imp 1675 313
imp 270 18878
imp 402 18879
spec 317 5 1993
spec 18880 1 18881
mp 302 18882 1993
= 51 5
imp 262 18614
spec 204 51 1993
spec 18885 5 18886
mp 322 18887 1993
subst 1462 5 51 1993 2758
mp 18884 18888 18889
intro 18890
mp 304 18883 18891
imp 4468 1675
spec 204 5 1993
spec 18893 1 18894
mp 201 18895 1993
mp 202 18892 18896
intro 18897
intro 18898
intro 18899
gen 18900
gen 18901
mp 327 18877 18902
intro 18903
mp 309 1993 1993
intro 18905
intro 18906
mp 311 1993 18907
intro 18908
dne 18909
spec 308 5 18910
mp 302 18911 1993
mp 304 18912 1993
mp 119 1993 18913
intro 18914
intro 18915
intro 18916
intro 18917
gen 18918
gen 18919
mp 318 18904 18920
intro 18921
imp 4468 89
imp 18923 535
spec 255 5 1993
spec 18924 1 18925
mp 285 1993 1993
intro 18927
intro 18928
mp 287 1993 18929
intro 18930
dne 18931
mp 282 1993 1993
intro 18933
intro 18934
mp 284 18932 18935
intro 18936
dne 18937
spec 281 5 18938
mp 322 18939 1993
mp 201 18940 1993
mp 2002 18941 1993
intro 18942
mp 289 1993 1993
intro 18944
intro 18945
mp 291 1993 18946
intro 18947
dne 18948
mp 270 18949 1993
mp 288 18943 18950
intro 18951
mp 253 18926 18952
mp 219 1993 18953
intro 18954
mp 269 1993 1993
intro 18956
intro 18957
mp 291 1993 18958
intro 18959
dne 18960
mp 267 18961 1993
subst 306 1 51 18962 2769
subst 535 51 1 18963 18634
mp 219 1993 18964
intro 18965
mp 270 18955 18966
intro 18967
dne 18968
intro 18969
gen 18970
intro 18971
intro 18972
gen 18973
gen 18974
mp 298 18922 18975
intro 18976
mp 201 1993 12853
intro 18978
dne 18979
intro 18980
gen 18981
gen 18982
mp 256 18977 18983
intro 18984
mp 219 18650 7310
spec 18779 1 18780
subst 306 1 5 1993 2769
mp 119 18987 18988
mp 123 1993 18989
intro 18990
mp 328 18986 18991
intro 18992
gen 18993
gen 18994
mp 252 18985 18995
intro 18996
imp 132 89
= 236 235
= 235 4109
imp 19000 4517
imp 15958 19001
= 4109 236
imp 19003 1673
imp 12998 19004
all 19005
spec 241 5 1993
spec 19006 17 19007
spec 19002 1 19008
imp 17883 615
spec 221 17 1993
spec 19010 5 19011
mp 18998 19012 1993
mp 626 19009 19013
* 127 6
= 1 19015
refl 235
law 19017
subst 19016 235 236 1993 19018
mp 18999 19014 19019
subst 1462 5 17 19020 2758
mp 37 1993 19021
intro 19022
= 4109 235
imp 19024 9158
imp 147 19025
* 142 208
= 19027 236
imp 19028 5137
imp 7085 19029
all 19030
spec 241 17 1993
spec 19031 5 19032
spec 19026 1 19033
mp 132 19034 1993
mp 237 19035 1993
mp 37 1993 19036
intro 19037
mp 18998 19023 19038
intro 19039
dne 19040
intro 19041
gen 19042
gen 19043
gen 19044
mp 245 18997 19045
intro 19046
= 17188 0
= 142 143
= 1 13692
refl 4861
law 19051
subst 19050 4861 127 4863 19052
subst 19049 0 1 5686 19053
subst 7179 128 17 1993 19054
intro 19055
= 17754 0
= 14157 0
imp 19058 206
spec 233 64 1993
spec 19059 1 19060
+ 3630 5
= 19062 1
= 1 17892
mulS 1 5
law 19065
refl 17188
law 19067
subst 19064 17188 17754 19066 19068
subst 19063 17188 0 1993 19069
mp 19057 19061 19070
mp 206 19056 19071
intro 19072
+ 19015 17188
+ 19015 0
= 19074 19075
+ 1 17892
= 19077 16015
= 17892 0
imp 19078 19079
+ 1 17897
= 19081 13
= 17897 5
imp 19082 19083
all 19084
spec 46 17188 1993
spec 19085 0 19086
spec 19080 19015 19087
* 142 183
+ 19089 17892
= 19090 1
* 128 6
* 6945 183
= 19093 1
* 17 6
* 127 183
= 19096 1
+ 19089 0
= 1 19098
add0 19015
law 19100
refl 19075
law 19102
subst 19099 19075 19015 19101 19103
= 1 19089
refl 19015
law 19106
subst 19105 19015 19095 1993 19107
subst 19097 19015 19075 19104 19108
* 1 183
= 19093 19110
refl 19092
law 19112
subst 19111 128 17 1993 19113
subst 19094 19095 19075 19109 19114
+ 1919 127
+ 64 19116
+ 1 19117
= 1 19093
* 6597 13678
+ 5 142
* 19121 8746
= 19122 1
+ 1 64
+ 19124 19116
+ 16250 1
+ 5 14157
= 19126 19127
spec 22 64 13469
spec 19128 19116 19129
* 1 13678
* 127 13678
+ 19131 19132
* 5 8746
* 142 8746
+ 19134 19135
= 19136 1
+ 19124 19132
+ 16250 19135
= 19139 19126
= 19135 1
+ 127 1919
spec 6186 1919 6187
+ 2870 163
+ 3693 161
= 19145 1
+ 127 163
+ 142 161
= 19148 143
refl 19147
law 19150
subst 19149 163 1919 4158 19151
= 19145 16535
spec 53 127 1993
refl 19144
law 19155
subst 19153 2870 127 19154 19156
subst 19146 19147 19142 19152 19157
* 142 353
+ 3693 1564
= 19159 19160
spec 16320 51 16321
spec 19161 5 19162
subst 19141 19144 19142 19158 19163
subst 19141 19142 19116 19143 19164
refl 19138
law 19166
subst 19140 19132 19116 19165 19167
+ 1 19135
= 19136 19169
= 19134 1
+ 52 64
+ 1944 3630
+ 1 3630
= 19173 19174
refl 19172
law 19176
subst 19175 52 1 13578 19177
spec 13585 5 13586
subst 19171 19172 19124 19178 19179
refl 19133
law 19181
subst 19170 19131 19124 19180 19182
subst 19137 19138 19125 19168 19183
* 19121 1
+ 59 1564
= 19185 19186
spec 79 127 13596
spec 19187 13678 19188
subst 19123 19133 19125 19184 19189
subst 19123 19125 19118 19130 19190
* 6597 6
* 19121 183
= 19193 19185
refl 19192
law 19195
subst 19194 6 13678 15999 19196
spec 6186 1 6187
subst 19111 128 6597 19198 19113
subst 19094 19192 19120 19197 19199
subst 19094 19120 19118 19191 19200
subst 19119 19092 19118 19201 19113
+ 19116 19124
+ 1794 142
+ 19204 16250
= 19205 1
+ 64 127
+ 1 19207
+ 1919 19208
+ 3630 142
+ 5 19210
+ 1794 19211
= 19212 1
+ 1919 19207
+ 1 19214
+ 1794 19210
+ 5 19216
= 19217 8
+ 1794 14157
+ 3630 15435
= 19219 19220
spec 16427 64 16428
spec 19221 127 19222
refl 19215
law 19224
subst 19218 19214 19117 19223 19225
spec 16427 1 16428
spec 15437 19207 19227
subst 19213 19215 19118 19226 19228
+ 127 19124
+ 1919 19230
+ 142 16250
+ 1794 19232
= 19233 15435
= 19232 1
+ 127 64
+ 1 19236
+ 142 3630
+ 5 19238
= 19239 8
spec 6186 64 6187
refl 19237
law 19242
subst 19240 19236 19207 19241 19243
spec 8800 64 13925
subst 19235 19237 19208 19244 19245
refl 19231
law 19247
subst 19234 19230 19208 19246 19248
+ 19204 1
+ 1794 143
= 19250 19251
+ 1033 5
+ 19253 1
= 19254 16423
all 19255
spec 23 1919 1993
spec 19256 127 19257
spec 19252 19124 19258
subst 19206 19231 19209 19249 19259
subst 19206 19209 19118 19229 19260
+ 19116 17188
+ 19204 17892
= 19263 19250
= 17892 1
= 17892 59
subst 19266 6 13678 15999 19068
subst 19265 19131 19124 19180 19267
refl 19262
law 19269
subst 19264 17188 19124 19268 19270
= 19090 19077
= 19089 1
= 19089 1564
subst 19274 6 13678 15999 19107
subst 19273 19132 19116 19165 19275
refl 19074
law 19277
subst 19272 19015 19116 19276 19278
subst 19091 19262 19203 19271 19279
subst 19091 19203 19118 19261 19280
subst 19091 19118 19092 19202 19281
subst 19091 19092 19075 19115 19282
mp 19076 19088 19283
mp 19048 19073 19284
mp 9158 1993 19285
intro 19286
gen 19287
mp 131 1993 19288
intro 19289
dne 19290
intro 19291
intro 19292
gen 19293
gen 19294
gen 19295
mp 242 19047 19296
intro 19297
+ 5 208
= 19299 0
= 208 0
imp 19300 19301
imp 232 19302
all 19303
= 16015 0
imp 19305 5664
ind 232
mp 19306 19307 5680
= 9 0
nz 8
law 19310
s 18
= 19312 1
+ 17 6
= 1 19314
addS 5 1
law 19316
refl 19299
law 19318
subst 19315 19299 9 19317 19319
subst 19313 19299 0 1993 19320
mp 19309 19311 19321
intro 19322
dne 19323
intro 19324
intro 19325
gen 19326
mp 19304 19308 19327
gen 19328
mp 234 19298 19329
intro 19330
spec 9465 1 9466
spec 4470 5 19332
spec 10475 1 10476
mp 123 19334 1993
mp 202 19335 1993
mp 201 19333 19336
mp 219 19337 1993
mp 11550 11551 19338
intro 19339
dne 19340
intro 19341
intro 19342
gen 19343
gen 19344
mp 230 19331 19345
intro 19346
mp 207 17503 1993
= 798 127
imp 19349 89
all 19350
imp 19351 89
spec 19350 1 1993
+ 797 5
= 19354 1
= 1 148
refl 150
law 19357
subst 19356 150 17 1993 19358
subst 1443 17 150 19359 5722
= 19354 143
+ 51 6597
+ 127 208
+ 142 6
= 1 19364
= 19364 1
+ 142 13678
= 19367 1
+ 51 6945
= 19369 353
refl 8796
law 19371
subst 19370 128 6597 19198 19372
+ 142 353
+ 51 143
= 19374 19375
spec 13917 51 13918
spec 19376 1 19377
subst 19368 8796 19362 19373 19378
= 19364 143
refl 19363
law 19381
subst 19380 208 353 16029 19382
subst 19366 8795 19362 19379 19383
subst 19365 19363 19362 19384 19382
+ 8748 1
+ 8793 5
= 19387 1
+ 8793 1
= 19389 19375
spec 15450 127 15451
spec 19390 1 19391
subst 19388 8796 19362 19373 19392
= 19354 13
refl 901
law 19395
subst 19394 550 8748 14483 19396
subst 19355 19386 19362 19393 19397
subst 19355 19362 19363 19385 19398
subst 19361 208 5 7554 19399
subst 19355 150 17 19360 19400
mp 4461 19353 19401
intro 19402
mp 19352 1993 19403
intro 19404
gen 19405
mp 211 19348 19406
intro 19407
dne 19408
mp 4464 1993 19409
intro 19410
= 127 128
subst 19412 0 1 5686 8514
subst 2661 25 5 1993 19413
mp 37 1993 19414
intro 19415
dne 19416
mp 4464 1993 19417
intro 19418
mp 207 19411 19419
intro 19420
dne 19421
mp 4464 1993 19422
intro 19423
gen 19424
mp 122 1993 19425
intro 19426
dne 19427
intro 19428
intro 19429
gen 19430
gen 19431
mp 226 19347 19432
intro 19433
= 8 183
imp 19435 89
all 19436
imp 19437 89
imp 253 19438
all 19439
imp 221 19440
all 19441
imp 112 89
imp 19443 1415
all 19444
ind 221
mp 112 1993 5617
intro 19447
dne 19448
intro 19449
gen 19450
mp 19445 19446 19451
spec 190 1 1993
spec 189 17 19453
spec 19010 1 1993
imp 871 5363
spec 190 17 1993
spec 19456 1 19457
mp 136 19458 1993
subst 5335 208 5 7554 19459
mp 4464 1993 19460
intro 19461
mp 539 19455 19462
mp 535 19454 19463
subst 17879 208 5 7554 19464
mp 4368 1993 19465
intro 19466
gen 19467
mp 211 19348 19468
intro 19469
dne 19470
mp 19438 1993 19471
intro 19472
spec 112 6 1993
subst 17813 0 1 5686 19474
mp 19438 1993 19475
intro 19476
mp 207 19473 19477
intro 19478
dne 19479
intro 19480
gen 19481
intro 19482
gen 19483
mp 19442 19452 19484
mp 222 19434 19485
intro 19486
imp 19301 89
= 6 208
imp 19489 89
all 19490
imp 19491 89
imp 19488 19492
imp 213 19493
all 19494
imp 5664 89
= 0 208
imp 19497 89
all 19498
imp 19499 89
imp 19496 19500
ind 213
mp 5664 1993 2458
intro 19503
dne 19504
intro 19505
mp 19501 19502 19506
= 208 208
spec 19490 1 1993
refl 208
law 19510
mp 19508 19509 19511
intro 19512
intro 19513
intro 19514
gen 19515
mp 19495 19507 19516
mp 214 19487 19517
intro 19518
mp 201 19333 1993
spec 125 1 1993
spec 124 5 19521
subst 1462 5 1 1993 2758
mp 306 19522 19523
mp 219 19520 19524
mp 11550 11551 19525
intro 19526
intro 19527
gen 19528
gen 19529
mp 205 19519 19530
intro 19531
nz 1
law 19533
= 19299 6102
+ 1 6
= 19536 16015
= 6 0
imp 19537 19538
+ 1 183
= 19540 13
= 183 5
imp 19541 19542
all 19543
spec 46 208 1993
spec 19544 0 19545
spec 19539 5 19546
= 19314 1
= 1 8508
refl 6102
law 19550
subst 19549 6102 5 6104 19551
subst 15968 5 6102 19552 1993
+ 17 13678
= 19554 1
+ 17 353
= 19556 15977
spec 13761 51 13762
spec 19557 1 19558
subst 19555 14935 15965 15975 19559
= 19314 25
subst 19561 208 353 16029 19319
subst 19548 14934 15965 19560 19562
subst 19548 15965 7 16004 19563
subst 19548 7 6102 19553 19564
mp 19535 19547 19565
mp 19301 19534 19566
mp 89 1993 19567
intro 19568
gen 19569
mp 194 1993 19570
intro 19571
dne 19572
intro 19573
gen 19574
mp 197 19532 19575
intro 19576
spec 5400 1 1993
+ 550 5
= 19579 208
= 1 150
refl 25
law 19582
subst 19581 25 5 1993 19583
subst 1462 5 25 19584 2758
= 19579 1
+ 51 42
s 25
s 150
= 1 19589
= 19589 1
+ 42 51
+ 6562 51
= 19593 1
+ 1 8746
spec 14936 17 14938
+ 1 8766
+ 5 8768
= 19598 8
refl 19597
law 19600
subst 19599 8766 8746 8767 19601
+ 6562 1
= 19603 13759
spec 22 17 13469
spec 19604 51 19605
subst 19594 19597 19595 19602 19606
subst 19594 19595 19587 19596 19607
s 42
= 1 19593
+ 42 0
s 19611
+ 6562 0
s 19613
= 19614 208
add0 42
law 19616
refl 19612
law 19618
subst 19615 19611 42 19617 19619
addS 42 0
law 19621
subst 19594 19612 19609 19620 19622
refl 19592
law 19624
subst 19610 19592 19609 19623 19625
= 19589 208
refl 19588
law 19628
subst 19627 25 42 6600 19629
subst 19591 19609 19592 19626 19630
subst 19591 19592 19587 19608 19631
subst 19590 19588 19587 19632 19629
+ 8748 5
= 19634 1
+ 51 150
= 19636 353
refl 15977
law 19638
subst 19637 25 42 6600 19639
= 19386 8796
spec 15450 17 15451
spec 19641 1 19642
subst 19635 15977 19587 19640 19643
= 19579 13
refl 184
law 19646
subst 19645 183 8746 8783 19647
subst 19586 15976 19587 19644 19648
subst 19586 19587 19588 19633 19649
subst 19580 25 5 19585 19650
mp 185 19578 19651
intro 19652
mp 5402 1993 19653
intro 19654
gen 19655
mp 122 1993 19656
intro 19657
dne 19658
intro 19659
gen 19660
gen 19661
mp 191 19577 19662
intro 19663
spec 145 1 1993
+ 128 5
= 19666 18
= 7066 128
= 6945 127
imp 19668 19669
= 11030 8
= 11029 5
imp 19671 19672
all 19673
spec 40 128 1993
spec 19674 17 19675
spec 19670 5 19676
+ 6945 17
= 19678 1
+ 1 6562
+ 148 5
= 1 19681
= 19681 1
+ 6864 5
= 19684 1
+ 5 6597
spec 32 127 13777
+ 17 6945
= 19688 25
refl 13759
law 19690
subst 19689 128 6597 19198 19691
+ 6864 1
+ 17 143
= 19693 19694
spec 13427 127 13428
spec 19695 1 19696
subst 19685 13759 19686 19692 19697
subst 19685 19686 19680 19687 19698
= 19681 13
refl 174
law 19701
subst 19700 150 6562 6889 19702
subst 19683 19603 19680 19699 19703
subst 19682 174 19680 19704 19702
+ 6597 5
+ 19121 17
= 19707 1
+ 1 150
+ 5 148
= 19710 8
refl 19709
law 19712
subst 19711 150 6562 6889 19713
+ 19121 1
= 19715 8799
spec 22 127 13469
spec 19716 5 19717
subst 19708 19709 19680 19714 19718
= 19678 42
refl 19666
law 19721
subst 19720 128 6597 19198 19722
subst 19679 19706 19680 19719 19723
subst 19679 19680 174 19705 19724
subst 19679 174 18 1993 19725
mp 19667 19677 19726
mp 129 19665 19727
intro 19728
mp 147 1993 19729
intro 19730
gen 19731
mp 177 1993 19732
intro 19733
dne 19734
intro 19735
gen 19736
gen 19737
gen 19738
mp 182 19664 19739
intro 19740
+ 1273 1
= 19742 161
imp 19743 89
all 19744
imp 19745 89
+ 8611 1
= 19747 1273
imp 19748 89
all 19749
imp 19750 89
+ 1919 1564
+ 1273 19752
= 19753 161
spec 19749 19752 1993
+ 1794 64
+ 8611 19756
= 19757 1193
= 1 13317
refl 718
law 19760
subst 19759 718 142 1993 19761
subst 2990 142 718 19762 5523
* 13317 5
+ 1794 19764
+ 8611 19765
* 13317 1
= 19766 19767
= 1 6945
refl 128
law 19770
subst 19769 128 17 1993 19771
subst 1443 17 128 19772 5722
= 19766 1
+ 1919 1033
+ 4129 19775
+ 64 19776
* 718 128
* 13317 6945
= 1 19779
= 19779 1
+ 5 467
* 19782 6597
+ 17 751
* 19784 19121
= 19785 1
+ 64 1919
+ 4129 1033
+ 19787 19788
+ 3630 1794
+ 1073 3294
+ 19790 19791
= 19792 1
+ 1919 19788
+ 64 19794
+ 1794 19791
+ 3630 19796
= 19797 14157
+ 1794 13397
+ 1073 15435
= 19799 19800
spec 16427 4129 16428
spec 19801 1033 19802
refl 19795
law 19804
subst 19798 19794 19776 19803 19805
+ 19790 1
= 19807 19220
spec 14267 1919 14268
spec 19808 19788 19809
subst 19793 19795 19777 19806 19810
* 5 6597
* 467 6597
+ 19812 19813
* 17 19121
* 751 19121
+ 19815 19816
= 19817 1
+ 19787 19813
+ 19790 19816
= 19820 19807
= 19816 1
+ 1531 1273
+ 3971 8611
= 19824 1
+ 4129 1273
+ 1073 8611
= 19827 13397
spec 13986 127 13987
refl 19826
law 19830
subst 19828 1273 1033 19829 19831
+ 1 8611
= 19824 19833
refl 19823
law 19835
subst 19834 1531 4129 13988 19836
subst 19825 19826 19788 19832 19837
* 751 8
+ 3971 2096
= 19839 19840
spec 7361 1 7362
spec 19841 127 19842
subst 19822 19823 19788 19838 19843
refl 19819
law 19845
subst 19821 19813 19788 19844 19846
+ 1 19816
= 19817 19848
= 19815 1
+ 59 1919
+ 69 1794
= 19852 16272
refl 19851
law 19854
subst 19853 59 64 3545 19855
spec 13534 1 13535
spec 72 127 19857
subst 19850 19851 19787 19856 19858
refl 19814
law 19860
subst 19849 19812 19787 19859 19861
subst 19818 19819 19789 19847 19862
* 19784 1
+ 70 2096
= 19864 19865
* 150 1
+ 394 59
= 19867 19868
all 19869
spec 80 5 1993
spec 19870 467 19871
spec 19866 6597 19872
subst 19786 19814 19789 19863 19873
subst 19786 19789 19777 19811 19874
* 19782 128
* 19784 6945
= 19877 19864
refl 19876
law 19879
subst 19878 128 6597 19198 19880
* 1 6945
= 19779 19882
spec 6669 5 6670
refl 19778
law 19885
subst 19883 718 19782 19884 19886
subst 19781 19876 19783 19881 19887
subst 19781 19783 19777 19875 19888
subst 19780 19778 19777 19889 19886
+ 4129 1919
+ 64 19891
+ 1033 19892
+ 1073 1794
+ 3630 19894
+ 3294 19895
= 19896 1
+ 1033 19891
+ 64 19898
+ 3294 19894
+ 3630 19900
= 19901 14157
= 19900 1
+ 1033 1919
+ 4129 19904
+ 3294 1794
+ 1073 19906
= 19907 13397
+ 3294 1
+ 1 3294
= 19909 19910
spec 15 1033 1993
spec 19911 1919 19912
refl 19905
law 19914
subst 19908 19904 19775 19913 19915
+ 3294 13397
+ 1073 19909
= 19917 19918
+ 3920 8
+ 3920 1
+ 5 19921
= 19920 19922
all 19923
spec 34 1033 1993
spec 19924 4129 19925
spec 19919 1919 19926
subst 19903 19905 19776 19916 19927
refl 19899
law 19929
subst 19902 19898 19776 19928 19930
+ 3294 14157
+ 3630 19909
= 19932 19933
spec 19924 64 19925
spec 19934 19891 19935
subst 19897 19899 19777 19931 19936
* 718 1
+ 1919 19938
+ 1033 19939
+ 3294 19765
= 19941 19909
= 19765 1
+ 64 4129
+ 1919 19944
+ 3630 1073
+ 1794 19946
= 19947 1
+ 1919 4129
+ 64 19949
+ 1794 1073
+ 3630 19951
= 19952 14157
spec 16273 4129 16274
refl 19950
law 19955
subst 19953 19949 19891 19954 19956
spec 19221 4129 19222
subst 19948 19950 19892 19957 19958
= 19765 15435
= 19764 1
* 19782 1
* 19784 5
= 19963 1
+ 59 1531
+ 69 3971
= 19966 1
+ 64 1531
+ 3630 3971
= 19969 14157
refl 19968
law 19971
subst 19970 1531 4129 13988 19972
= 19966 7330
refl 19965
law 19975
subst 19974 59 64 3545 19976
subst 19967 19968 19944 19973 19977
spec 19866 1 19872
subst 19964 19965 19944 19978 19979
= 19764 64
refl 19938
law 19982
subst 19981 718 19782 19884 19983
subst 19961 19962 19944 19980 19984
refl 19939
law 19986
subst 19960 19938 19944 19985 19987
subst 19943 19945 19892 19959 19988
refl 19940
law 19990
subst 19942 19939 19892 19989 19991
+ 1 19765
= 19766 19993
+ 1273 19939
refl 19995
law 19996
subst 19994 1273 1033 19829 19997
subst 19774 19940 19893 19992 19998
subst 19774 19893 19777 19937 19999
subst 19774 19777 19778 19890 20000
subst 19768 128 17 19773 20001
subst 19758 718 142 19763 20002
mp 19754 19755 20003
intro 20004
mp 19751 1993 20005
intro 20006
gen 20007
mp 131 1993 20008
intro 20009
dne 20010
mp 19746 1993 20011
intro 20012
gen 20013
mp 146 1993 20014
intro 20015
dne 20016
intro 20017
intro 20018
gen 20019
gen 20020
gen 20021
gen 20022
mp 173 19741 20023
intro 20024
+ 8739 1
= 20026 148
imp 20027 89
all 20028
imp 20029 89
+ 1276 1
= 20031 8739
imp 20032 89
all 20033
imp 20034 89
+ 8739 8
= 20036 148
spec 20033 8 1993
+ 1276 18
= 20039 6597
+ 13317 1
= 20039 20041
= 20039 1
+ 5 8790
+ 1 20044
+ 718 128
+ 13317 6945
= 1 20047
= 20047 1
+ 19782 6597
+ 19784 19121
= 20051 1
+ 1 8790
+ 5 20053
spec 32 8790 13777
+ 467 6597
+ 5 20056
+ 751 19121
+ 17 20058
= 20059 25
= 20058 1
+ 1 8739
+ 5 1276
= 20063 8
spec 6669 127 6670
refl 20062
law 20066
subst 20064 8739 8790 20065 20067
+ 758 8
+ 5 6798
= 20069 20070
all 20071
spec 34 467 1993
spec 20072 1 20073
spec 6553 127 20074
subst 20061 20062 20053 20068 20075
refl 20057
law 20077
subst 20060 20056 20053 20076 20078
+ 19784 1
+ 17 5385
= 20080 20081
spec 13427 467 13428
spec 20082 6597 20083
subst 20052 20057 20054 20079 20084
subst 20052 20054 20045 20055 20085
+ 19782 128
+ 19784 6945
= 20088 20080
refl 20087
law 20090
subst 20089 128 6597 19198 20091
+ 1 6945
= 20047 20093
refl 20046
law 20095
subst 20094 718 19782 19884 20096
subst 20049 20087 20050 20092 20097
subst 20049 20050 20045 20086 20098
subst 20048 20046 20045 20099 20096
+ 8790 13
+ 142 751
+ 20102 7009
= 20103 1
+ 1 19782
+ 127 20105
+ 5 19784
+ 142 20107
= 20108 1
+ 127 19782
+ 1 20110
+ 142 19784
+ 5 20112
= 20113 8
+ 142 25
= 20115 19694
spec 13917 5 13918
spec 20116 467 20117
refl 20111
law 20119
subst 20114 20110 20044 20118 20120
spec 8800 19782 13925
subst 20109 20111 20045 20121 20122
+ 467 13
+ 127 20124
+ 751 7009
+ 142 20126
= 20127 143
= 20126 1
+ 1 718
+ 5 13317
= 20131 8
refl 20130
law 20133
subst 20132 718 19782 19884 20134
spec 6553 5 20074
subst 20129 20130 20105 20135 20136
refl 20125
law 20138
subst 20128 20124 20105 20137 20139
+ 20102 1
+ 142 5385
= 20141 20142
= 7077 13914
all 20144
spec 23 127 1993
spec 20145 467 20146
spec 20143 13 20147
subst 20104 20125 20106 20140 20148
subst 20104 20106 20045 20123 20149
+ 8790 8
+ 20102 18
= 20152 20141
refl 20151
law 20154
subst 20153 8 13 7031 20155
+ 1 18
= 20039 20157
refl 20036
law 20159
subst 20158 8739 8790 20065 20160
subst 20043 20151 20101 20156 20161
subst 20043 20101 20045 20150 20162
subst 20043 20045 20046 20100 20163
subst 20042 128 17 19773 20164
subst 20040 718 142 19763 20165
mp 20037 20038 20166
intro 20167
mp 20035 1993 20168
intro 20169
gen 20170
mp 131 1993 20171
intro 20172
dne 20173
mp 20030 1993 20174
intro 20175
gen 20176
mp 146 1993 20177
intro 20178
dne 20179
intro 20180
intro 20181
gen 20182
gen 20183
gen 20184
gen 20185
mp 160 20025 20186
intro 20187
= 8798 17
spec 5382 8 1993
+ 467 18
= 20191 1
= 20191 13
= 1 11029
subst 20194 6945 127 1993 11159
refl 127
law 20196
subst 3504 127 6945 20195 20197
+ 1 19121
+ 11029 5
= 1 20200
= 20200 1
+ 11327 5
= 20203 1
+ 5 5509
spec 32 142 13777
+ 17 718
= 20207 25
spec 6308 1 6309
refl 8799
law 20210
subst 20208 143 5509 20209 20211
+ 11327 1
+ 17 5380
= 20213 20214
spec 13427 142 13428
spec 20215 1 20216
subst 20204 8799 20205 20212 20217
subst 20204 20205 20199 20206 20218
= 20200 13
spec 6308 5 6309
refl 7066
law 20222
subst 20220 6945 19121 20221 20223
subst 20202 19715 20199 20219 20224
subst 20201 7066 20199 20225 20223
+ 142 13
+ 467 7009
= 20228 1
+ 5 11029
= 20230 8
refl 20093
law 20232
subst 20231 6945 19121 20221 20233
spec 6554 1 6555
spec 13916 5 20235
subst 20229 20093 20199 20234 20236
= 20191 5380
refl 8798
law 20239
subst 20238 8 13 7031 20240
subst 20192 20227 20199 20237 20241
subst 20192 20199 7066 20226 20242
subst 20193 6945 127 20198 20243
subst 20192 128 17 19773 20244
mp 20189 20190 20245
intro 20246
mp 5384 1993 20247
intro 20248
gen 20249
mp 131 1993 20250
intro 20251
dne 20252
mp 12998 1993 20253
intro 20254
gen 20255
mp 131 1993 20256
intro 20257
dne 20258
intro 20259
intro 20260
gen 20261
gen 20262
gen 20263
mp 141 20188 20264
intro 20265
= 6102 1
spec 121 0 1993
= 8508 1
subst 20269 5 1 1993 6104
mp 20267 20268 20270
intro 20271
intro 20272
gen 20273
gen 20274
mp 126 20266 20275
intro 20276
= 16010 208
spec 115 51 1993
= 1 6
subst 20280 208 353 16029 19511
subst 16014 353 208 20281 16012
mp 20278 20279 20282
intro 20283
gen 20284
mp 118 20277 20285
intro 20286
spec 110 1 1993
mp 3 20288 5065
intro 20289
gen 20290
mp 113 20287 20291
intro 20292
= 16015 1
spec 105 0 1993
mp 20294 20295 16019
intro 20296
gen 20297
mp 108 20293 20298
intro 20299
* 1 0
= 20301 0
spec 100 0 1993
mul0 1
law 20304
mp 20302 20303 20305
intro 20306
gen 20307
mp 103 20300 20308
intro 20309
spec 95 1 1993
mp 56 20311 7742
intro 20312
gen 20313
mp 98 20310 20314
intro 20315
spec 90 51 1993
mp 53 20317 13578
intro 20318
gen 20319
mp 93 20316 20320
intro 20321
* 69 208
* 17 236
= 20323 20324
imp 84 20325
all 20326
* 59 0
* 5 20301
= 20328 20329
ind 84
* 69 0
= 20332 1
= 4850 70
= 1 5666
refl 20301
law 20336
subst 20335 20301 0 20305 20337
refl 5666
law 20339
subst 20334 0 20301 20338 20340
= 1 4850
mul0 5
law 20343
subst 20342 5666 0 20344 20340
subst 2449 5666 20329 20341 20345
mul0 59
law 20347
subst 20333 0 20329 20346 20348
mp 20330 20331 20349
* 600 6
= 20351 1
+ 82 69
* 600 5
+ 20354 600
= 20355 1
+ 83 69
+ 16668 600
= 20358 1
+ 59 5
* 17 20360
+ 69 17
* 127 20362
= 20363 394
= 1 19095
mulS 5 1
law 20366
refl 236
law 20368
subst 20365 236 20360 20367 20369
refl 20361
law 20371
subst 20364 20360 236 20370 20372
= 1 20363
* 127 1428
+ 16668 394
= 20375 20376
spec 14331 59 14332
spec 20377 5 20378
subst 20374 20361 20357 20379 20372
subst 20359 20361 20324 20373 20380
= 20355 15777
refl 20353
law 20383
subst 20382 82 83 1993 20384
subst 20356 20357 20324 20381 20385
mulS 69 1
law 20387
subst 20352 20353 20324 20386 20388
intro 20389
gen 20390
mp 20327 20350 20391
gen 20392
gen 20393
mp 87 20322 20394
intro 20395
* 7041 5
= 20397 1
* 1 18
* 5 7041
= 20400 1
+ 3542 64
+ 1919 3630
= 20403 1
+ 70 64
+ 163 3630
= 20406 4810
spec 66 1 1993
spec 65 5 20408
refl 20405
law 20410
subst 20407 64 59 20409 20411
= 20403 19174
spec 65 17 20408
refl 20402
law 20415
subst 20413 3542 70 20414 20416
subst 20404 20405 77 20412 20417
* 5 128
+ 1919 59
= 20419 20420
spec 73 17 13570
spec 20421 5 20422
subst 20401 20402 77 20418 20423
* 7041 1
* 1 7041
= 20425 20426
spec 66 18 1993
spec 20427 1 20428
subst 20398 20399 77 20424 20429
gen 20430
gen 20431
gen 20432
mp 81 20396 20433
intro 20434
* 17 19299
+ 69 235
= 20436 20437
imp 72 20438
all 20439
* 5 16015
+ 59 5666
= 20441 20442
ind 72
* 17 6102
= 20445 1
= 69 1
+ 59 0
+ 69 0
= 20449 1428
refl 20448
law 20451
subst 20450 0 5666 20345 20452
= 1 20449
add0 59
law 20455
subst 20454 20448 59 20456 20452
subst 20447 20448 20442 20453 20457
= 20445 70
refl 20441
law 20460
subst 20459 16015 1 16019 20461
subst 20446 59 20442 20458 20462
mp 20443 20444 20463
* 127 19314
= 20465 1
* 17 9
* 127 19312
= 20468 1
+ 68 17
* 127 18
+ 20471 127
= 20472 1
+ 71 17
+ 600 163
+ 20475 127
= 20476 1
+ 70 17
+ 69 20478
+ 163 127
+ 600 20480
= 20481 1627
mulS 17 1
law 20483
subst 19016 235 20478 20484 19018
refl 20479
law 20486
subst 20482 20478 235 20485 20487
+ 20475 1
+ 600 4810
= 20489 20490
+ 5118 1
+ 1658 8
= 20492 20493
all 20494
spec 23 69 1993
spec 20495 70 20496
spec 20491 17 20497
subst 20477 20479 20437 20488 20498
= 20472 6597
refl 20470
law 20501
subst 20500 68 71 1993 20502
subst 20473 20474 20437 20499 20503
mulS 17 8
law 20505
subst 20469 20470 20437 20504 20506
= 20465 394
refl 20436
law 20509
subst 20508 19299 9 19317 20510
subst 20466 20467 20437 20507 20511
intro 20512
gen 20513
mp 20440 20464 20514
gen 20515
gen 20516
mp 75 20435 20517
intro 20518
= 236 17521
imp 65 20520
all 20521
= 20301 48
ind 65
= 5666 1
subst 18830 48 0 18829 18832
subst 20525 0 48 20526 20305
mp 20523 20524 20527
= 19095 1
= 20362 1
+ 64 5
* 6 17
= 1 20532
spec 62 1 1993
spec 61 5 20534
refl 17521
law 20536
subst 20533 17521 20531 20535 20537
= 20362 42
refl 20360
law 20540
subst 20539 59 64 1993 20541
subst 20530 20531 17521 20538 20542
subst 20529 20360 17521 20543 20367
intro 20544
gen 20545
mp 20522 20528 20546
gen 20547
mp 67 20519 20548
intro 20549
* 6 208
+ 236 208
= 20551 20552
imp 61 20553
all 20554
+ 20301 0
= 17639 20556
ind 61
= 17643 1
+ 5666 0
= 1 20560
add0 20301
law 20562
refl 20556
law 20564
subst 20561 20556 20301 20563 20565
subst 2449 20301 20556 20566 20338
subst 20559 0 20556 20567 17647
mp 20557 20558 20568
* 183 6
= 20570 1
+ 5415 183
= 20572 1
+ 60 6
+ 69 5
+ 20575 183
= 20576 1
+ 60 5
s 20578
+ 20575 17
s 20580
= 20581 1
+ 20360 1
s 20583
+ 20362 5
s 20585
= 20586 1
+ 20360 208
+ 20362 6
= 20589 19536
refl 20588
law 20591
subst 20590 20360 236 20370 20592
= 1 20589
addS 20360 1
law 20595
subst 20594 20588 20584 20596 20592
subst 20587 20588 20552 20593 20597
= 20581 208
+ 20575 1
+ 1428 5
= 20600 20601
+ 688 1
+ 1627 5
= 20603 20604
all 20605
spec 29 59 1993
spec 20606 1 20607
spec 20602 5 20608
refl 20579
law 20610
subst 20599 20578 20583 20609 20611
subst 20582 20584 20552 20598 20612
addS 60 5
law 20614
subst 20577 20579 20552 20613 20615
= 20572 19540
subst 20617 58 60 1993 17767
subst 20573 20574 20552 20616 20618
mulS 6 1
law 20620
subst 20571 17765 20552 20619 20621
intro 20622
gen 20623
mp 20555 20569 20624
gen 20625
mp 63 20550 20626
intro 20627
* 51 208
= 20629 208
imp 56 20630
all 20631
* 51 0
= 20633 0
ind 56
mul0 51
law 20636
mp 20634 20635 20637
* 51 6
= 20639 1
+ 55 51
+ 433 51
= 20642 1
+ 55 0
s 20644
+ 433 0
s 20646
= 20647 1
s 55
= 434 208
refl 20649
law 20651
subst 20650 55 1 1993 20652
= 20647 208
add0 55
law 20655
refl 20645
law 20657
subst 20654 20644 55 20656 20658
subst 20648 20649 208 20653 20659
addS 55 0
law 20661
subst 20643 20645 208 20660 20662
mulS 51 1
law 20664
subst 20640 20641 208 20663 20665
intro 20666
gen 20667
mp 20632 20638 20668
mp 57 20628 20669
intro 20670
= 1944 1
+ 20301 1
+ 5666 5
= 20674 1
= 20674 13
refl 20673
law 20677
subst 20676 20301 0 20305 20678
subst 20675 2 1 5065 20679
mulS 1 0
law 20681
subst 20672 20673 1 20680 20682
gen 20683
mp 54 20671 20684
intro 20685
* 0 208
= 20687 0
imp 49 20688
all 20689
* 0 0
= 20691 0
ind 49
mul0 0
law 20694
mp 20692 20693 20695
* 0 6
= 20697 1
+ 48 0
+ 5068 0
= 20700 1
add0 48
law 20702
subst 20701 48 0 1993 20703
mulS 0 1
law 20705
subst 20698 20699 0 20704 20706
intro 20707
gen 20708
mp 20690 20696 20709
mp 50 20686 20710
intro 20711
= 128 25
imp 20713 9158
= 143 8
imp 20715 5137
all 20716
spec 40 17 1993
spec 20717 5 20718
spec 20714 1 20719
= 150 1
= 6562 1
spec 14 5 16011
subst 20722 13 8 20723 1993
subst 20721 42 8 20724 6600
mp 36 20720 20725
intro 20726
gen 20727
gen 20728
gen 20729
mp 47 20712 20730
intro 20731
+ 17 208
= 20733 19299
imp 20734 37
imp 38 20735
all 20736
= 6102 16015
imp 20738 119
ind 38
subst 20269 16015 1 16019 1993
subst 1674 6102 1 20741 19552
intro 20742
mp 20739 20740 20743
= 19588 9
inj 25 8
law 20746
+ 127 6
= 20748 1
subst 20749 19299 9 19317 1993
= 1 20748
addS 17 1
law 20752
refl 20733
law 20754
subst 20751 20733 19588 20753 20755
subst 19591 20733 9 20750 20756
mp 20745 20747 20757
mp 36 1993 20758
intro 20759
intro 20760
gen 20761
mp 20737 20744 20762
gen 20763
gen 20764
mp 41 20732 20765
intro 20766
+ 127 18
= 20768 1
+ 7041 5
= 20770 1
+ 7009 1
+ 7131 1
= 20773 14184
spec 13427 17 13428
spec 20774 1 20775
= 20770 13
spec 6598 5 6599
refl 19
law 20779
subst 20777 18 7009 20778 20780
subst 20771 20772 31 20776 20781
= 1 20770
+ 7041 1
= 20784 14183
spec 8818 5 8819
spec 20785 1 20786
subst 20783 19 20 20787 20780
subst 20769 19 31 20782 20788
gen 20789
gen 20790
gen 20791
mp 35 20767 20792
intro 20793
+ 17 13
+ 150 17
= 1 20796
spec 8818 1 8819
spec 13426 5 20798
refl 26
law 20800
subst 20797 26 20795 20799 20801
= 20768 128
refl 20
law 20804
subst 20803 8 13 7031 20805
subst 20769 20795 26 20802 20806
subst 20771 20 26 20807 20787
gen 20808
gen 20809
gen 20810
mp 30 20794 20811
intro 20812
+ 18 208
+ 17 19299
= 20814 20815
imp 21 20816
all 20817
+ 8 0
+ 5 16015
= 20819 20820
ind 21
+ 18 0
= 20823 1
= 18 25
= 1 6102
refl 16015
law 20827
subst 20826 16015 1 16019 20828
refl 8
law 20830
subst 20825 1 16015 20829 20831
add0 8
law 20833
subst 20824 8 20820 20832 20834
mp 20821 20822 20835
+ 7041 6
= 20837 1
s 19
s 20770
= 20840 1
s 20
s 20768
= 20843 1
+ 17 9
+ 127 19312
= 20846 128
refl 20845
law 20848
subst 20847 9 19299 19320 20849
= 1 20846
addS 17 8
law 20852
subst 20851 20845 20842 20853 20849
subst 20844 20845 20815 20850 20854
= 20840 208
refl 20839
law 20857
subst 20856 19 20 1993 20858
subst 20841 20842 20815 20855 20859
addS 18 1
law 20861
subst 20838 20839 20815 20860 20862
intro 20863
gen 20864
mp 20818 20836 20865
gen 20866
gen 20867
mp 24 20813 20868
intro 20869
= 19299 15960
imp 14 20871
all 20872
= 16015 2
ind 14
= 1 7067
refl 2
law 20877
subst 20876 2 1 5065 20878
subst 20267 1 2 20879 16019
mp 20874 20875 20880
s 13
= 1 15963
spec 11 1 1993
spec 10 5 20884
subst 20883 15960 20882 20885 16031
= 19312 208
refl 9
law 20888
subst 20887 8 13 1993 20889
subst 19313 20882 15960 20886 20890
subst 19548 9 15960 20891 19317
intro 20892
gen 20893
mp 20873 20881 20894
gen 20895
mp 16 20870 20896
intro 20897
+ 6 208
s 19299
= 20899 20900
imp 10 20901
all 20902
+ 208 0
= 20904 16016
ind 10
+ 6 0
= 20907 1
subst 19489 1 16015 20829 19511
add0 208
law 20910
subst 20908 208 16016 20909 20911
mp 20905 20906 20912
+ 183 6
= 20914 1
s 7
s 15966
= 20917 1
s 9
s 19312
= 20920 208
refl 20919
law 20922
subst 20921 9 19299 19320 20923
= 20917 208
refl 20916
law 20926
subst 20925 7 9 1993 20927
subst 20918 20919 20900 20924 20928
addS 6 1
law 20930
subst 20915 20916 20900 20929 20931
intro 20932
gen 20933
mp 20903 20913 20934
gen 20935
mp 12 20898 20936
intro 20937
+ 0 208
= 20939 208
imp 3 20940
all 20941
+ 0 0
= 20943 0
ind 3
add0 0
law 20946
mp 20944 20945 20947
+ 0 6
= 20949 1
s 2
s 7067
= 20952 208
refl 20951
law 20954
subst 20953 2 1 1993 20955
addS 0 1
law 20957
subst 20950 20951 208 20956 20958
intro 20959
gen 20960
mp 20942 20948 20961
mp 4 20938 20962"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 10
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 1 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 10 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = (Nat.succ 0)) → (n3 = (Nat.succ 0))) → ((((n2 = (Nat.succ 0)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = (Nat.succ 0)) → (n4 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → ((((n2 = (Nat.succ 0)) → (n3 = (Nat.succ 0))) ∧ (((n2 = (Nat.succ 0)) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → False)))))))) → ((((n0 = (Nat.succ 0)) → (n4 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → False)))))))) → (n3 = n4)))))))))) :=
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
