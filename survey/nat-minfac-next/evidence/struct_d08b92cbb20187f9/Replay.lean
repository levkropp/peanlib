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
= 17 1
= 4 1
imp 32 33
imp 32 6
= 11 17
imp 36 6
all 37
imp 38 6
* 17 2
v n3
= 40 41
imp 42 6
all 43
imp 44 6
s 4
+ 46 2
= 47 41
imp 48 6
all 49
imp 50 6
v n4
= 16 52
imp 53 6
all 54
imp 55 6
imp 56 6
imp 51 57
imp 15 58
all 59
imp 60 6
imp 45 61
imp 62 6
imp 63 6
imp 39 64
imp 65 6
imp 35 66
imp 67 6
imp 34 68
imp 69 6
* 1 4
s 71
= 11 72
imp 73 6
all 74
imp 75 6
* 2 72
+ 77 1
= 17 78
imp 79 6
all 80
imp 81 6
imp 82 6
imp 76 83
imp 84 6
s 17
+ 86 2
= 87 10
imp 88 6
all 89
imp 90 6
* 86 41
s 92
= 47 93
imp 94 6
all 95
imp 96 6
* 2 93
+ 98 4
= 52 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 97 104
imp 105 6
v n6
* 4 107
s 108
+ 109 2
s 86
* 111 41
s 112
= 110 113
imp 114 6
all 115
imp 116 6
* 2 113
+ 118 108
= 52 119
imp 120 6
all 121
imp 122 6
imp 123 6
imp 117 124
imp 125 6
imp 106 126
imp 91 127
all 128
all 129
s 41
+ 131 2
s 10
* 133 4
s 134
= 132 135
imp 136 6
all 137
imp 138 6
* 2 135
+ 140 41
= 17 141
imp 142 6
all 143
imp 144 6
imp 145 6
imp 139 146
imp 147 6
imp 148 6
imp 130 149
imp 150 6
imp 151 6
imp 85 152
imp 153 6
imp 154 6
all 155
imp 156 6
imp 157 6
all 158
imp 159 6
+ 4 2
= 161 41
imp 162 6
all 163
imp 164 6
imp 160 165
imp 70 166
all 167
all 168
imp 31 169
imp 9 170
all 171"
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
+ 51 1
= 226 5
imp 227 89
all 228
imp 229 89
imp 230 207
all 231
= 226 6
imp 233 89
all 234
imp 235 89
all 236
s 122
= 7 238
imp 239 89
all 240
imp 241 89
* 238 1
+ 243 5
= 244 17
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
imp 251 89
all 252
imp 253 89
all 254
all 255
= 7 122
imp 257 89
all 258
imp 259 89
+ 69 1
= 261 122
imp 262 89
imp 260 263
imp 264 89
imp 265 89
all 266
imp 267 89
imp 268 89
all 269
imp 270 89
imp 230 271
all 272
all 273
= 17 0
= 5 0
imp 275 276
= 226 122
imp 278 89
all 279
imp 280 89
= 7 137
imp 282 89
all 283
imp 284 89
* 122 17
+ 286 1
= 287 137
imp 288 89
imp 285 289
imp 290 89
imp 291 89
all 292
imp 293 89
imp 281 294
imp 295 89
imp 277 296
imp 297 89
imp 265 298
all 299
all 300
all 301
all 302
imp 276 201
= 226 17
imp 305 89
all 306
imp 307 89
imp 308 268
imp 309 89
imp 304 310
imp 311 89
imp 312 89
all 313
imp 314 89
all 315
all 316
= 5 51
= 1 51
imp 318 319
imp 318 89
s 51
+ 322 1
= 323 5
imp 324 89
all 325
imp 326 89
= 59 17
imp 328 89
all 329
imp 330 89
= 7 17
imp 332 89
all 333
imp 334 89
= 59 122
imp 336 89
all 337
imp 338 89
imp 339 89
imp 335 340
imp 327 341
all 342
imp 343 89
imp 331 344
imp 345 89
imp 346 89
imp 327 347
imp 348 89
imp 321 349
imp 350 89
imp 320 351
imp 352 89
imp 353 331
all 354
all 355
imp 210 335
all 357
all 358
s 137
+ 360 1
v n5
s 362
= 361 363
imp 364 89
all 365
imp 366 89
* 360 5
+ 368 122
= 369 362
* 360 1
+ 371 17
= 372 362
imp 373 214
imp 370 374
imp 367 375
all 376
all 377
all 378
all 379
all 380
all 381
+ 238 1
= 383 362
imp 384 89
all 385
imp 386 89
* 137 122
+ 388 17
= 389 362
imp 390 89
imp 387 391
imp 392 89
= 7 362
imp 394 89
all 395
imp 396 89
* 137 5
+ 398 1
= 399 362
imp 400 89
imp 397 401
imp 402 89
= 122 5
= 17 1
imp 405 89
imp 404 406
imp 407 89
imp 403 408
imp 393 409
all 410
all 411
all 412
all 413
all 414
all 415
imp 275 201
+ 158 1
= 418 137
imp 419 89
imp 285 420
imp 421 89
imp 422 89
all 423
imp 424 89
imp 281 425
imp 426 89
imp 417 427
imp 428 89
imp 429 114
imp 298 430
all 431
all 432
all 433
all 434
imp 353 230
all 436
all 437
= 17 51
imp 439 318
imp 439 89
= 323 17
imp 442 89
all 443
imp 444 89
= 70 122
imp 446 89
all 447
imp 448 89
= 59 137
imp 450 89
all 451
imp 452 89
imp 453 89
imp 260 454
imp 327 455
all 456
imp 457 89
imp 449 458
imp 459 89
imp 460 89
imp 445 461
imp 462 89
imp 441 463
imp 464 89
imp 440 465
imp 466 89
imp 312 328
imp 467 468
all 469
all 470
all 471
= 179 238
imp 473 89
all 474
imp 475 89
+ 243 17
= 477 137
imp 478 89
all 479
imp 480 89
imp 481 89
imp 476 482
imp 483 89
= 244 137
imp 485 89
all 486
imp 487 89
imp 488 89
imp 242 489
imp 490 89
imp 491 114
imp 484 492
all 493
all 494
all 495
all 496
* 178 122
s 498
= 7 499
imp 500 89
all 501
imp 502 89
* 1 499
+ 504 5
= 137 505
imp 506 89
all 507
imp 508 89
imp 509 89
imp 503 510
imp 511 89
* 499 1
+ 513 5
= 514 137
imp 515 89
all 516
imp 517 89
imp 518 89
imp 503 519
imp 520 89
imp 512 521
all 522
all 523
all 524
all 525
* 238 137
s 527
= 179 528
imp 529 89
all 530
imp 531 89
* 1 528
+ 533 17
= 362 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
= 7 528
imp 542 89
all 543
imp 544 89
+ 533 5
= 362 546
imp 547 89
all 548
imp 549 89
imp 550 89
imp 545 551
imp 552 89
imp 553 114
imp 541 554
all 555
all 556
all 557
all 558
all 559
* 51 5
s 561
= 323 562
imp 563 89
all 564
imp 565 89
* 1 562
+ 567 51
= 17 568
imp 569 89
all 570
imp 571 89
imp 572 89
imp 566 573
imp 574 89
= 179 0
imp 576 89
all 577
imp 578 89
v n6
* 5 580
s 581
+ 582 1
s 178
* 584 122
s 585
= 583 586
imp 587 89
all 588
imp 589 89
* 1 586
+ 591 581
= 137 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 590 597
imp 598 89
imp 512 599
imp 579 600
all 601
all 602
= 383 562
imp 604 89
all 605
imp 606 89
+ 567 122
= 17 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 607 613
imp 614 89
imp 615 89
imp 603 616
imp 617 89
imp 618 89
imp 575 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 627 319
all 628
all 629
imp 521 512
all 631
all 632
all 633
all 634
imp 512 89
all 636
imp 637 89
all 638
all 639
all 640
s 580
= 179 642
imp 643 89
all 644
imp 645 89
v n7
* 5 647
s 648
+ 649 1
= 650 586
imp 651 89
all 652
imp 653 89
+ 591 648
= 137 655
imp 656 89
all 657
imp 658 89
imp 659 89
imp 654 660
imp 661 89
imp 512 662
imp 646 663
all 664
all 665
s 360
* 667 5
s 668
= 383 669
imp 670 89
all 671
imp 672 89
* 1 669
+ 674 122
= 17 675
imp 676 89
all 677
imp 678 89
imp 679 89
imp 673 680
imp 681 89
imp 682 89
imp 666 683
imp 684 89
imp 685 89
imp 575 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 691 89
all 692
imp 693 89
= 179 647
imp 695 89
all 696
imp 697 89
v n8
* 5 699
s 700
+ 701 1
= 702 586
imp 703 89
all 704
imp 705 89
+ 591 700
= 137 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 706 712
imp 713 89
imp 512 714
imp 698 715
all 716
all 717
* 363 5
s 719
= 383 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 122
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
imp 733 89
imp 718 734
imp 735 89
imp 736 89
imp 575 737
imp 738 89
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
* 1 122
= 5 746
imp 747 89
imp 745 748
imp 749 89
imp 750 89
all 751
imp 752 89
imp 694 753
all 754
all 755
all 756
= 361 720
imp 758 89
all 759
imp 760 89
+ 725 137
= 17 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 761 767
imp 768 89
imp 769 89
imp 718 770
imp 771 89
imp 772 89
imp 575 773
imp 774 89
imp 775 89
all 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 745 114
imp 781 782
all 783
all 784
all 785
all 786
= 226 69
imp 788 89
all 789
imp 790 89
imp 230 791
imp 308 792
all 793
all 794
* 122 1
= 796 17
imp 797 89
all 798
imp 799 89
= 796 69
imp 801 89
all 802
imp 803 89
imp 800 804
all 805
all 806
all 807
imp 183 118
all 809
all 810
= 25 69
imp 812 89
all 813
imp 814 89
imp 230 815
all 816
all 817
= 8 122
imp 819 89
all 820
imp 821 89
imp 822 331
imp 230 823
all 824
imp 131 89
imp 825 826
imp 827 89
imp 828 89
imp 230 829
imp 830 89
imp 831 89
all 832
imp 833 89
all 834
all 835
* 5 5
* 5 837
s 838
= 58 839
imp 840 89
all 841
imp 842 89
imp 230 843
all 844
* 286 59
* 158 70
= 846 847
all 848
all 849
all 850
all 851
= 226 137
imp 853 89
all 854
imp 855 89
= 8 137
imp 857 89
all 858
imp 859 89
= 59 362
imp 861 89
all 862
imp 863 89
imp 860 864
imp 230 865
all 866
= 25 122
imp 868 89
all 869
imp 870 89
* 178 362
s 872
* 873 5
* 238 362
s 875
* 876 1
s 877
= 874 878
imp 879 89
all 880
imp 881 89
imp 882 89
all 883
imp 884 89
imp 335 885
imp 871 886
imp 867 887
imp 856 888
all 889
all 890
all 891
all 892
s 70
* 5 894
+ 895 1
* 17 896
s 897
s 69
* 899 894
= 898 900
all 901
all 902
all 903
imp 214 339
imp 230 905
all 906
* 6 137
s 908
* 909 1
* 528 17
s 911
= 910 912
imp 913 89
all 914
imp 915 89
imp 260 916
all 917
imp 918 89
all 919
imp 920 89
imp 907 921
imp 308 922
all 923
all 924
s 243
+ 286 5
* 926 927
+ 17 928
* 1 927
+ 930 17
* 931 238
+ 932 5
= 929 933
all 934
all 935
all 936
all 937
* 528 1
= 939 5
imp 940 89
all 941
imp 942 89
+ 362 5
= 944 534
imp 945 89
all 946
imp 947 89
imp 948 89
imp 532 949
imp 950 89
imp 943 951
imp 541 952
all 953
all 954
all 955
all 956
all 957
imp 822 453
imp 230 959
all 960
= 5 534
imp 962 89
all 963
imp 964 89
imp 965 89
imp 532 966
imp 967 89
= 179 362
imp 969 89
all 970
imp 971 89
* 178 580
s 973
= 7 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 5
= 647 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
= 122 980
imp 988 89
all 989
imp 990 89
imp 991 89
imp 978 992
imp 993 89
imp 987 994
imp 972 995
all 996
all 997
imp 998 89
imp 968 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 822 1004
imp 961 1005
imp 281 1006
all 1007
all 1008
all 1009
all 1010
imp 512 860
all 1012
all 1013
all 1014
all 1015
= 138 5
imp 1017 89
all 1018
imp 1019 89
* 178 137
s 1021
= 7 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 5
= 122 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 987 1035
imp 972 1036
all 1037
all 1038
imp 1039 89
all 1040
imp 1041 89
imp 1020 1042
imp 825 1043
imp 230 1044
all 1045
all 1046
all 1047
all 1048
s 368
= 383 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 122
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
= 179 580
imp 1064 89
all 1065
imp 1066 89
* 178 647
s 1068
= 7 1069
imp 1070 89
all 1071
imp 1072 89
* 1 1069
+ 1074 5
= 699 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1073 1080
imp 1081 89
imp 1082 512
imp 1067 1083
all 1084
all 1085
imp 1086 89
imp 1063 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
all 1095
all 1096
all 1097
all 1098
* 178 699
s 1100
= 7 1101
imp 1102 89
all 1103
imp 1104 89
v n9
* 1 1101
+ 1107 5
= 1106 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1105 1113
imp 1114 89
imp 1115 987
imp 972 1116
all 1117
all 1118
= 179 122
imp 1120 89
all 1121
imp 1122 89
= 362 1028
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1026 1128
imp 1129 89
imp 1130 987
imp 1123 1131
imp 1119 1132
all 1133
all 1134
all 1135
all 1136
all 1137
all 1138
all 1139
imp 1067 663
all 1141
all 1142
imp 1063 89
imp 1143 1144
imp 1145 89
imp 1146 89
imp 575 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
* 122 362
s 1156
+ 1157 1
= 1158 669
imp 1159 89
all 1160
imp 1161 89
+ 674 1156
= 17 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1162 1168
imp 1169 89
imp 1170 89
imp 666 1171
imp 1172 89
imp 1173 89
imp 575 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1155 1182
all 1183
all 1184
all 1185
* 5 362
s 1187
+ 1188 1
= 1189 586
imp 1190 89
all 1191
imp 1192 89
+ 591 1187
= 137 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 1193 1199
imp 1200 89
imp 512 1201
imp 579 1202
all 1203
all 1204
imp 575 89
imp 1205 1206
imp 1207 89
imp 1208 89
imp 575 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
all 1217
= 179 51
imp 1219 89
all 1220
imp 1221 89
imp 1222 1202
all 1223
all 1224
* 322 5
s 1226
= 383 1227
imp 1228 89
all 1229
imp 1230 89
* 1 1227
+ 1232 122
= 17 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1231 1238
imp 1239 89
imp 1240 89
imp 1225 1241
imp 1242 89
imp 1243 89
imp 575 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
all 1252
= 179 322
imp 1254 89
all 1255
imp 1256 89
imp 1257 1202
all 1258
all 1259
* 122 122
s 1261
+ 1262 1
s 322
* 1264 5
s 1265
= 1263 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 1261
= 17 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
imp 1279 89
imp 1260 1280
imp 1281 89
imp 1282 89
imp 575 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
all 1291
imp 196 89
imp 1293 214
all 1294
all 1295
imp 439 319
imp 335 454
imp 327 1298
all 1299
imp 1300 89
imp 339 1301
imp 1302 89
imp 1303 89
imp 327 1304
imp 1305 89
imp 441 1306
imp 1307 89
imp 1297 1308
imp 1309 89
imp 1310 214
all 1311
imp 331 1312
imp 327 1313
all 1314
all 1315
= 70 5
imp 1317 89
all 1318
imp 1319 89
imp 319 89
= 1 5
imp 1321 1322
imp 331 1323
all 1324
imp 1325 89
imp 327 1326
imp 1327 89
imp 1328 89
imp 197 1329
imp 321 1330
imp 1320 1331
all 1332
all 1333
imp 196 1329
imp 445 1335
imp 1320 1336
all 1337
all 1338
imp 1322 89
imp 1340 89
imp 1321 1341
imp 1342 89
imp 1343 89
imp 331 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1329 1349
imp 327 1350
all 1351
= 48 5
imp 1353 89
all 1354
imp 1355 89
imp 1356 201
all 1357
imp 276 89
imp 202 1359
imp 1320 1360
all 1361
all 1362
imp 202 118
imp 1320 1364
all 1365
all 1366
imp 335 89
imp 327 1368
imp 1369 89
imp 1370 89
imp 331 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1329 1376
imp 327 1377
all 1378
imp 331 89
imp 335 1380
imp 327 1381
all 1382
imp 1383 89
imp 327 1384
imp 1385 89
imp 1328 1386
imp 1386 1328
imp 1388 89
imp 1387 1389
imp 1390 89
all 1391
= 796 5
imp 1393 89
all 1394
imp 1395 89
imp 1320 1396
imp 800 1397
all 1398
all 1399
all 1400
imp 349 1328
all 1402
all 1403
imp 353 1328
all 1405
imp 1321 1406
all 1407
imp 349 89
all 1409
imp 1410 89
imp 1411 89
all 343
imp 1412 1413
all 1414
imp 1306 89
all 1416
imp 1417 89
imp 331 1418
imp 327 1419
all 1420
all 1421
imp 353 89
all 1423
imp 1424 89
all 1425
imp 353 335
all 1427
imp 1329 1428
imp 1428 1329
imp 1430 89
imp 1429 1431
imp 1432 89
imp 327 1433
all 1434
imp 312 118
imp 467 1436
all 1437
all 1438
imp 1329 1439
imp 230 1440
all 1441
imp 429 89
all 1443
= 261 362
imp 1445 89
imp 260 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 308 1451
imp 1452 89
imp 304 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
hyp
spec 316 17 1459
spec 1458 5 1460
= 25 137
imp 1462 89
all 1463
imp 1464 89
= 122 51
imp 1466 439
imp 1466 89
= 323 122
imp 1469 89
all 1470
imp 1471 89
= 796 137
imp 1473 89
all 1474
imp 1475 89
imp 864 89
imp 285 1477
imp 327 1478
all 1479
imp 1480 89
imp 1476 1481
imp 1482 89
imp 1483 89
imp 1472 1484
imp 1485 89
imp 1468 1486
imp 1487 89
imp 1467 1488
imp 1489 89
= 137 51
imp 1491 1466
imp 1491 89
= 323 137
imp 1494 89
all 1495
imp 1496 89
* 137 1
= 1498 362
imp 1499 89
all 1500
imp 1501 89
= 59 580
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 397 1507
imp 327 1508
all 1509
imp 1510 89
imp 1502 1511
imp 1512 89
imp 1513 89
imp 1497 1514
imp 1515 89
imp 1493 1516
imp 1517 89
imp 1492 1518
imp 1519 89
= 122 0
imp 1521 201
imp 403 89
all 1523
imp 1524 89
imp 856 1525
imp 1526 89
imp 1522 1527
imp 1528 89
imp 1529 1473
imp 1520 1530
= 362 51
imp 1532 318
imp 1532 89
= 70 580
imp 1535 89
all 1536
imp 1537 89
= 59 647
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 260 1543
imp 327 1544
all 1545
imp 1546 89
imp 1538 1547
imp 1548 89
imp 1549 89
imp 445 1550
imp 1551 89
imp 1534 1552
imp 1553 89
imp 1533 1554
imp 1555 89
= 261 580
imp 1557 89
imp 260 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 308 1563
imp 1564 89
imp 304 1565
imp 1566 89
imp 1567 861
imp 1556 1568
all 1569
spec 471 122 1459
spec 1570 17 1571
spec 1531 1 1572
mp 1490 1573 1459
mp 429 1574 1459
= 8 156
imp 1576 89
all 1577
imp 1578 89
* 17 17
= 1 17
imp 1257 663
all 1582
all 1583
* 362 362
s 1585
+ 1586 1
= 1587 1266
imp 1588 89
all 1589
imp 1590 89
+ 1271 1585
= 17 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1591 1597
imp 1598 89
imp 1599 89
imp 1584 1600
imp 1601 89
imp 1602 89
imp 575 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
= 361 1266
imp 1612 89
all 1613
imp 1614 89
+ 1271 137
= 17 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1615 1621
imp 1622 89
imp 1623 89
imp 1584 1624
imp 1625 89
imp 1626 89
imp 575 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1257 715
all 1636
all 1637
+ 363 1
= 1639 1266
imp 1640 89
all 1641
imp 1642 89
+ 1271 362
= 17 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1643 1649
imp 1650 89
imp 1651 89
imp 1638 1652
imp 1653 89
imp 1654 89
imp 575 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
= 383 1266
imp 1664 89
all 1665
imp 1666 89
+ 1271 122
= 17 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1667 1673
imp 1674 89
imp 1675 89
imp 1638 1676
imp 1677 89
imp 1678 89
imp 575 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 405
imp 1663 1688
* 5 1106
s 1690
+ 1691 1
= 1692 586
imp 1693 89
all 1694
imp 1695 89
+ 591 1690
= 137 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1696 1702
imp 1703 89
imp 512 1704
imp 1257 1705
all 1706
all 1707
imp 1708 1624
imp 1709 89
imp 1710 89
imp 575 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1708 1676
imp 1720 89
imp 1721 89
imp 575 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 114
imp 1719 1731
all 1732
v n10
* 5 1734
s 1735
+ 1736 1
= 1737 586
imp 1738 89
all 1739
imp 1740 89
+ 591 1735
= 137 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1741 1747
imp 1748 89
imp 512 1749
imp 698 1750
all 1751
all 1752
imp 1753 770
imp 1754 89
imp 1755 89
imp 575 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1753 734
imp 1765 89
imp 1766 89
imp 575 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 114
imp 1764 1776
all 1777
all 1778
spec 786 17 1459
spec 1779 322 1780
spec 1733 5 1781
spec 1689 1580 1782
mp 1635 1783 1459
spec 1291 17 1459
mp 1611 1784 1785
refl 5
law 1787
subst 1581 5 1580 1786 1788
= 123 122
imp 1790 89
all 1791
imp 1792 89
= 138 137
imp 1794 89
all 1795
imp 1796 89
* 137 137
+ 1798 1
= 1799 398
imp 1800 89
all 1801
imp 1802 89
imp 1020 1803
imp 1797 1804
+ 362 1
= 1806 362
imp 1807 89
all 1808
imp 1809 89
* 362 17
+ 1811 1
* 362 5
= 1812 1813
imp 1814 89
all 1815
imp 1816 89
imp 118 1817
imp 1810 1818
all 1819
+ 580 1
= 1821 122
imp 1822 89
all 1823
imp 1824 89
* 580 17
+ 1826 1
= 1827 158
imp 1828 89
all 1829
imp 1830 89
imp 118 1831
imp 1825 1832
all 1833
all 1834
spec 167 17 1459
spec 1835 17 1836
spec 1820 17 1837
spec 1805 1 1838
spec 102 17 1459
mp 1793 1839 1840
imp 1529 1020
imp 1520 1842
imp 1567 118
imp 1556 1844
all 1845
= 1 137
imp 1321 1847
imp 864 1848
all 1849
imp 1850 89
imp 1497 1851
imp 1852 89
imp 1853 89
spec 1441 122 1459
mp 856 1855 1459
mp 1854 1856 1459
spec 1846 17 1857
spec 1843 1 1858
mp 1490 1859 1459
mp 429 1860 1459
mp 131 1841 1861
subst 1579 1580 5 1789 1862
subst 131 70 122 1575 1863
mp 1465 1459 1864
intro 1865
gen 1866
mp 1444 1461 1867
intro 1868
dne 1869
intro 1870
intro 1871
gen 1872
gen 1873
intro 1874
intro 1875
gen 1876
intro 1877
imp 1466 319
imp 335 1477
imp 327 1880
all 1881
imp 1882 89
imp 453 1883
imp 1884 89
imp 1885 89
imp 327 1886
imp 1887 89
imp 1468 1888
imp 1889 89
imp 1879 1890
imp 1891 89
imp 1892 214
imp 1491 319
imp 335 1507
imp 327 1895
all 1896
imp 1897 89
imp 864 1898
imp 1899 89
imp 1900 89
imp 327 1901
imp 1902 89
imp 1493 1903
imp 1904 89
imp 1894 1905
imp 1906 89
imp 1907 214
all 1908
imp 453 1909
imp 327 1910
spec 1315 17 1459
spec 1911 1 1912
= 51 1
imp 1914 89
imp 1915 327
imp 230 1916
spec 220 51 1459
spec 1917 1 1918
= 0 1
imp 1920 89
imp 1921 230
imp 107 1922
spec 220 0 1459
spec 1923 1 1924
spec 107 1 1459
mp 107 1925 1926
= 226 0
imp 1928 89
all 1929
imp 1930 89
spec 191 0 1459
= 122 1
= 69 1
* 5 0
mul0 5
law 1936
= 69 70
refl 59
law 1939
subst 1938 1 0 1459 1940
subst 1934 1935 0 1937 1941
= 1 69
imp 429 446
imp 1490 1944
imp 1491 318
= 70 362
imp 1947 89
all 1948
imp 1949 89
imp 260 1507
imp 327 1951
all 1952
imp 1953 89
imp 1950 1954
imp 1955 89
imp 1956 89
imp 445 1957
imp 1958 89
imp 1493 1959
imp 1960 89
imp 1946 1961
imp 1962 89
imp 1455 450
imp 1963 1964
all 1965
spec 471 17 1459
spec 1966 5 1967
spec 1945 1 1968
mp 467 1969 1459
mp 312 1970 1459
subst 1943 59 17 1971 1940
subst 1933 59 0 1942 1972
subst 230 17 0 1973 1459
mp 1931 1932 1974
intro 1975
refl 0
law 1977
subst 201 0 1 1459 1978
mp 201 1976 1979
intro 1980
mp 1921 1927 1981
mp 230 1919 1982
= 383 122
imp 1984 89
all 1985
imp 1986 89
spec 191 17 1459
* 5 51
* 17 51
= 1990 1
= 1990 70
refl 1
law 1993
subst 1322 1 51 1459 1994
refl 1989
law 1996
subst 1992 51 1 1995 1997
subst 1991 59 17 1971 1998
= 1 1990
spec 53 5 1459
subst 2000 1989 5 2001 1997
subst 405 1989 17 1999 2002
imp 1892 285
= 1 122
imp 1321 2005
imp 453 2006
all 2007
imp 2008 89
imp 1472 2009
imp 2010 89
imp 2011 89
all 2004
imp 2012 2013
imp 2013 2012
imp 2015 89
imp 2014 2016
spec 1434 17 1459
= 51 17
imp 2019 89
spec 1917 17 1918
mp 281 2021 1459
refl 51
law 2023
subst 319 51 17 1459 2024
mp 439 1459 2025
intro 2026
mp 2020 2022 2027
mp 1472 2018 2028
mp 2014 1459 1459
intro 2030
intro 2031
mp 2017 2029 2032
intro 2033
dne 2034
mp 2012 2035 1459
spec 2004 5 2036
mp 467 2037 1459
subst 285 5 17 2003 2038
mp 1987 1988 2039
intro 2040
subst 319 51 1 1459 2024
mp 319 2041 2042
intro 2043
mp 1915 1983 2044
mp 327 1913 2045
= 64 17
spec 337 5 1459
* 5 17
= 2049 1
* 1 17
= 70 2051
spec 66 5 1459
spec 2052 1 2053
subst 1943 59 64 2054 1940
subst 2050 59 17 1971 2055
mp 2047 2048 2056
intro 2057
mp 339 2046 2058
spec 1893 5 2059
mp 467 2060 1459
mp 118 1459 2061
intro 2062
imp 405 131
spec 120 5 1459
spec 2064 1 2065
subst 405 51 1 1995 1459
mp 114 2066 2067
intro 2068
= 561 1
subst 1934 17 51 1459 1971
= 561 64
subst 1581 5 51 1459 1788
refl 55
law 2074
subst 2072 51 5 2073 2075
subst 2070 59 51 2071 2076
= 1 561
spec 56 1 1459
subst 2078 55 1 2079 2075
subst 114 55 51 2077 2080
mp 319 2069 2081
intro 2082
mp 440 1459 1459
intro 2084
intro 2085
mp 466 1459 2086
intro 2087
dne 2088
mp 439 2089 1459
mp 318 2083 2090
mp 118 1459 2091
intro 2092
mp 441 2063 2093
intro 2094
dne 2095
intro 2096
intro 2097
gen 2098
gen 2099
intro 2100
intro 2101
gen 2102
mp 1442 1878 2103
intro 2104
spec 220 1 1459
spec 219 5 2106
imp 1310 822
= 70 17
imp 2109 89
all 2110
imp 2111 89
all 1893
imp 339 2113
imp 327 2114
spec 1315 5 1459
spec 2115 5 2116
mp 445 2117 1459
spec 92 5 1459
mp 2112 2118 2119
spec 2108 1 2120
mp 353 2121 1459
mp 214 2107 2122
imp 1321 1581
imp 339 2124
all 2125
imp 2126 89
imp 445 2127
imp 2128 89
imp 1310 1328
spec 1407 5 1459
= 323 51
imp 2132 89
all 2133
imp 2134 89
spec 191 51 1459
subst 327 5 51 1459 1459
mp 2135 2136 2137
intro 2138
mp 321 2131 2139
spec 2130 1 2140
mp 353 2141 1459
subst 1328 1 5 1459 2142
mp 2129 1459 2143
intro 2144
mp 1340 2123 2145
intro 2146
gen 2147
intro 2148
mp 1429 1459 2149
spec 1425 1 1459
imp 2129 89
spec 1338 1 1459
spec 1337 5 2153
imp 1310 339
spec 355 5 1459
spec 2155 1 2156
mp 353 2157 1459
mp 331 2154 2158
mp 350 1459 1459
intro 2160
intro 2161
mp 352 1459 2162
intro 2163
dne 2164
mp 321 2165 2139
mp 327 1459 1459
intro 2167
intro 2168
mp 348 2166 2169
intro 2170
dne 2171
mp 327 2159 2172
imp 1310 260
spec 2174 1 1459
mp 353 2175 1459
mp 335 2173 2176
mp 2152 1459 2177
intro 2178
gen 2179
mp 1424 2151 2180
intro 2181
dne 2182
intro 2183
mp 1430 2150 2184
intro 2185
intro 2186
gen 2187
mp 1435 2105 2188
intro 2189
spec 1421 1 1459
spec 1420 1 2191
mp 201 1459 1979
intro 2193
mp 1921 1927 2194
mp 230 1919 2195
mp 319 1459 2042
intro 2197
mp 1915 2196 2198
mp 327 2192 2199
spec 92 1 1459
mp 92 2200 2201
imp 1310 89
all 2203
imp 2204 89
spec 2203 1 1459
mp 318 1459 1459
intro 2207
dne 2208
intro 2209
mp 320 1459 2210
intro 1459
mp 350 2211 2212
intro 2213
mp 353 2206 2214
intro 2215
mp 2205 1459 2216
intro 2217
gen 2218
mp 1410 2202 2219
intro 2220
dne 2221
mp 1425 1459 2222
intro 2223
* 322 1
= 2225 5
imp 2226 89
all 2227
imp 2228 89
= 323 322
imp 2230 89
all 2231
imp 2232 89
spec 1420 322 2191
spec 102 322 1459
mp 2233 2234 2235
subst 1322 1 0 1459 1994
* 322 0
= 2238 0
= 2225 0
imp 2240 89
spec 2241 0 1459
= 2238 1
+ 51 51
* 2244 0
mul0 2244
law 2246
* 1 0
= 2238 2248
= 1 2244
= 2244 1
+ 51 0
s 2252
= 2253 203
add0 51
law 2255
refl 2253
law 2257
subst 2254 2252 51 2256 2258
addS 51 0
law 2260
subst 2251 2253 322 2259 2261
refl 2244
law 2263
subst 2250 2244 322 2262 2264
refl 2238
law 2266
subst 2249 322 2244 2265 2267
subst 2243 2245 0 2247 2268
mp 2239 2242 2269
intro 2270
subst 2229 0 1 2237 2271
mp 2229 2236 2272
mp 1410 2273 2219
intro 2274
dne 2275
mp 1425 1459 2276
intro 2277
mp 202 2224 2278
intro 2279
dne 2280
mp 1425 1459 2281
intro 2282
= 51 51
imp 319 2284
= 7 51
imp 2286 89
all 2287
imp 2288 89
imp 2289 1380
imp 327 2290
all 2291
imp 2292 89
imp 97 2293
imp 2294 89
imp 2295 89
imp 2135 2296
imp 2297 89
imp 1321 2298
imp 2299 89
imp 2285 2300
imp 2301 89
spec 1423 51 1459
intro 2024
mp 2285 1459 2304
mp 319 1459 1459
intro 2306
dne 2307
intro 2308
mp 2299 2305 2309
intro 2310
mp 2302 2303 2311
intro 2312
mp 1425 1459 2313
intro 2314
mp 1321 2283 2315
intro 2316
dne 2317
gen 2318
mp 1426 2190 2319
intro 2320
= 7 6
imp 2322 89
all 2323
imp 2324 89
= 7 178
imp 2326 89
all 2327
imp 2328 89
imp 2329 340
imp 327 2330
imp 1418 89
spec 1414 5 1459
mp 2332 2333 1459
spec 1300 203 2334
spec 2331 1 2335
mp 327 2336 1459
spec 102 203 1459
mp 2325 2337 2338
mp 331 2339 1459
intro 2340
dne 2341
intro 2342
intro 2343
gen 2344
gen 2345
mp 1422 2321 2346
intro 2347
all 2331
imp 343 2349
all 2350
= 7 0
imp 2352 89
all 2353
imp 2354 89
imp 2355 1380
imp 327 2356
all 2357
ind 343
spec 191 1 1459
imp 107 196
imp 579 2361
= 383 17
imp 2363 89
all 2364
imp 2365 89
= 383 5
imp 2367 89
all 2368
imp 2369 89
imp 118 2370
imp 2366 2371
all 2372
spec 135 203 1459
spec 2373 0 2374
spec 2362 1 2375
mp 2355 2376 1459
mp 107 2377 1926
mp 190 2360 2378
intro 2379
intro 2380
intro 2381
gen 2382
mp 2358 2359 2383
imp 1888 89
all 2385
imp 2386 89
spec 2385 5 1459
spec 224 1 1459
spec 223 5 2389
spec 810 1 1459
spec 809 5 2391
mp 2329 2392 1459
mp 214 2390 2393
spec 1295 1 1459
spec 1294 5 2395
mp 1368 2396 1459
mp 118 2394 2397
subst 327 1 5 2398 1459
mp 445 1459 2399
subst 453 1 5 2398 1459
mp 449 1459 2401
mp 457 2402 1459
intro 2403
mp 460 2400 2404
intro 2405
mp 463 2388 2406
intro 2407
mp 2387 1459 2408
mp 89 1459 2409
intro 2410
spec 456 1 1459
mp 327 2412 1459
mp 335 2413 1459
mp 339 2414 1459
mp 89 1459 2415
intro 2416
mp 1368 2411 2417
intro 2418
dne 2419
intro 2420
intro 2421
intro 2422
gen 2423
intro 2424
gen 2425
mp 2351 2384 2426
intro 2427
gen 2428
mp 1415 2348 2429
intro 2430
imp 1306 1328
spec 1403 5 1459
spec 2432 1 2433
mp 321 2165 1459
mp 349 2434 2435
intro 2436
gen 2437
intro 2438
gen 2439
mp 1408 2431 2440
intro 2441
spec 1391 1 1459
mp 1388 1459 1459
intro 2444
intro 2445
mp 1390 2443 2446
intro 2447
dne 2448
mp 460 1459 1459
intro 2450
intro 2451
mp 462 1459 2452
intro 2453
dne 2454
mp 457 1459 1459
intro 2456
intro 2457
mp 459 2455 2458
intro 2459
dne 2460
spec 456 1 2461
mp 327 2462 1459
mp 335 2463 1459
imp 1396 1320
imp 449 2465
spec 1400 1 1459
spec 1399 5 2467
spec 2466 17 2468
mp 331 2469 1459
mp 449 2470 1459
mp 339 2464 2471
intro 2472
intro 2473
intro 2474
gen 2475
mp 1383 2167 2476
intro 2477
mp 1386 2449 2478
intro 2479
mp 343 1459 1459
intro 2481
intro 2482
mp 345 1459 2483
intro 2484
dne 2485
mp 343 2480 2486
intro 2487
mp 331 1459 1459
intro 2489
intro 2490
mp 345 1459 2491
intro 2492
dne 2493
mp 331 2488 2494
intro 2495
mp 346 1459 1459
intro 2497
intro 2498
mp 348 1459 2499
intro 2500
dne 2501
mp 346 2496 2502
intro 2503
mp 348 1459 2169
intro 2505
dne 2506
mp 327 2504 2507
intro 2508
mp 349 2509 1459
intro 2510
gen 2511
gen 2512
mp 1404 2442 2513
intro 2514
= 1498 17
imp 2516 89
all 2517
imp 2518 89
* 362 1
= 2520 122
imp 2521 89
all 2522
imp 2523 89
* 137 59
= 2525 17
spec 2522 59 1459
* 362 69
= 2528 1
* 398 1
* 1811 5
= 2531 1
= 2531 64
refl 2530
law 2534
subst 2533 398 122 1459 2535
subst 2532 796 17 1459 2536
= 1 2531
* 1811 1
* 362 70
= 2539 2540
* 580 5
* 2542 1
* 580 59
= 2543 2544
all 2545
spec 86 137 1459
spec 2546 5 2547
spec 2541 1 2548
subst 2538 2530 2525 2549 2535
subst 2529 2530 17 2537 2550
mp 2526 2527 2551
intro 2552
mp 2524 1459 2553
intro 2554
gen 2555
mp 799 1459 2556
intro 2557
dne 2558
mp 2519 1459 2559
intro 2560
gen 2561
mp 799 1459 2562
intro 2563
dne 2564
intro 2565
intro 2566
gen 2567
gen 2568
gen 2569
mp 1401 2515 2570
intro 2571
mp 1327 1459 2169
intro 2573
dne 2574
mp 327 1459 2575
mp 331 2154 1459
mp 327 2577 1459
mp 335 2578 1459
mp 2129 2579 1459
intro 2580
intro 2581
intro 2582
gen 2583
mp 1383 2576 2584
intro 2585
intro 2586
mp 1387 1459 2587
spec 1378 1 1459
mp 327 2589 1459
mp 1329 2590 1459
imp 260 340
imp 327 2592
spec 2593 1 1459
mp 327 2594 1459
mp 335 2595 1459
mp 331 2596 1459
intro 2597
mp 335 1459 1459
intro 2599
intro 2600
mp 1369 1459 2601
intro 2602
dne 2603
mp 335 2598 2604
intro 2605
mp 1369 1459 2169
intro 2607
dne 2608
mp 327 2606 2609
intro 2610
mp 1370 1459 1459
intro 2612
intro 2613
mp 1372 1459 2614
intro 2615
dne 2616
mp 1370 2611 2617
intro 2618
mp 1372 1459 2491
intro 2620
dne 2621
mp 331 2619 2622
intro 2623
mp 1373 2624 1459
mp 89 1459 2625
intro 2626
gen 2627
mp 1375 2591 2628
intro 2629
dne 2630
intro 2631
dne 2632
intro 2633
mp 1383 1459 1459
intro 2635
intro 2636
mp 1385 1459 2637
intro 2638
dne 2639
mp 1383 2634 2640
intro 2641
mp 1385 1459 2169
intro 2643
dne 2644
mp 327 2642 2645
intro 2646
mp 1386 2647 1459
intro 2648
mp 1388 2588 2649
intro 2650
gen 2651
mp 1392 2572 2652
intro 2653
spec 1351 1 1459
mp 327 2655 1459
mp 1329 2656 1459
imp 260 89
imp 327 2658
imp 2659 89
imp 2660 89
imp 339 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
spec 2664 1 1459
spec 1362 1 1459
spec 1361 5 2668
mp 331 2669 1459
= 0 5
imp 230 1921
spec 199 0 1459
spec 2672 5 2673
= 226 322
imp 2675 89
all 2676
imp 2677 89
imp 327 230
imp 2678 2679
imp 118 230
imp 308 2681
all 2682
spec 135 51 1459
spec 2683 322 2684
spec 2680 5 2685
spec 112 51 1459
mp 2678 2686 2687
mp 445 2688 1459
mp 308 2674 2689
subst 1581 5 0 1459 1788
mp 2671 2690 2691
intro 2692
mp 1359 2670 2693
mp 201 2694 1979
intro 2695
mp 1921 1927 2696
mp 230 1919 2697
mp 1915 2698 2198
mp 327 1459 2699
spec 1366 1 1459
spec 1365 5 2701
mp 331 2702 1459
mp 1359 2703 2693
mp 214 2107 2704
mp 1340 2705 1459
mp 335 2700 2706
intro 2707
mp 1370 2489 2708
intro 2709
mp 1373 2667 2710
intro 2711
intro 2712
mp 1340 1459 1459
intro 2714
intro 2715
mp 1342 1459 2716
intro 2717
dne 2718
mp 1340 2713 2719
intro 2720
mp 1321 1459 1459
intro 2722
intro 2723
mp 1342 1459 2724
intro 2725
dne 2726
mp 1321 2721 2727
intro 2728
mp 1343 1459 1459
intro 2730
intro 2731
mp 1345 1459 2732
intro 2733
dne 2734
mp 1343 2729 2735
intro 2736
mp 1345 1459 2491
intro 2738
dne 2739
mp 331 2737 2740
intro 2741
mp 1346 2742 1459
mp 2666 1459 2743
intro 2744
gen 2745
mp 1348 2657 2746
intro 2747
dne 2748
intro 2749
intro 2750
gen 2751
mp 1379 2654 2752
intro 2753
= 418 17
imp 2755 89
all 2756
imp 2757 89
= 123 158
imp 2759 89
all 2760
imp 2761 89
= 138 156
imp 2763 89
all 2764
imp 2765 89
= 157 5
imp 2767 89
all 2768
imp 2769 89
imp 2770 1020
imp 2766 2771
= 1806 17
imp 2773 89
all 2774
imp 2775 89
= 1806 5
imp 2777 89
all 2778
imp 2779 89
imp 118 2780
imp 2776 2781
all 2782
spec 135 17 1459
spec 2783 70 2784
spec 2772 5 2785
= 138 398
imp 2787 89
all 2788
imp 2789 89
imp 230 2790
spec 817 17 1459
spec 2791 1 2792
mp 230 2793 2195
mp 2762 2786 2794
= 158 1
imp 2796 2770
spec 120 70 1459
spec 2797 5 2798
mp 1317 2799 1459
mp 2758 2795 2800
intro 2801
* 17 0
mul0 17
law 2804
= 158 796
refl 70
law 2807
subst 2806 1 0 1459 2808
subst 2796 2803 0 2805 2809
= 1 158
subst 2811 70 5 1459 2808
subst 405 70 0 2810 2812
mp 276 1459 2813
intro 2814
mp 202 2802 2815
mp 127 1459 2816
intro 2817
gen 2818
mp 1319 1459 2819
intro 2820
dne 2821
intro 2822
intro 2823
gen 2824
gen 2825
mp 1367 2754 2826
intro 2827
spec 1357 1 1459
subst 331 5 0 1459 1459
mp 1356 2829 2830
mp 201 1459 2831
intro 2832
intro 2833
intro 2834
gen 2835
gen 2836
mp 1363 2828 2837
intro 2838
spec 49 1 1459
* 0 5
= 1 2841
refl 48
law 2843
subst 2842 48 5 1459 2844
subst 405 48 0 2840 2845
mp 276 1459 2846
intro 2847
gen 2848
mp 1355 1459 2849
intro 2850
dne 2851
intro 2852
gen 2853
mp 1358 2839 2854
intro 2855
imp 1581 89
imp 2857 89
imp 1321 2858
imp 2859 89
imp 2860 89
imp 339 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
spec 2864 1 1459
mp 1340 2722 1459
intro 2868
mp 1343 2489 2869
intro 2870
mp 1346 2867 2871
intro 2872
mp 2866 1459 2873
intro 2874
dne 2875
intro 2876
intro 2877
gen 2878
mp 1325 2167 2879
intro 2880
mp 1328 1459 2881
intro 2882
dne 2883
intro 2884
intro 2885
gen 2886
mp 1352 2856 2887
intro 2888
imp 406 1329
imp 441 2890
imp 1396 2891
spec 1333 5 1459
spec 2892 1 2893
mp 1320 2894 1459
= 51 5
imp 327 1915
spec 199 51 1459
spec 2897 5 2898
mp 445 2899 1459
mp 2896 2900 2073
intro 2901
mp 321 2895 2902
imp 2370 406
spec 199 5 1459
spec 2904 1 2905
mp 196 2906 1459
mp 197 2903 2907
intro 2908
intro 2909
intro 2910
gen 2911
gen 2912
mp 1339 2889 2913
intro 2914
mp 1325 1459 1459
intro 2916
intro 2917
mp 1327 1459 2918
intro 2919
dne 2920
spec 1324 5 2921
mp 1320 2922 1459
mp 321 2923 1459
mp 114 1459 2924
intro 2925
intro 2926
intro 2927
intro 2928
gen 2929
gen 2930
mp 1334 2915 2931
intro 2932
imp 2370 89
imp 2934 822
spec 1295 5 1459
spec 2935 1 2936
mp 1303 1459 1459
intro 2938
intro 2939
mp 1305 1459 2940
intro 2941
dne 2942
mp 1300 1459 1459
intro 2944
intro 2945
mp 1302 2943 2946
intro 2947
dne 2948
spec 1299 5 2949
mp 445 2950 1459
mp 196 2951 1459
mp 449 2952 1459
intro 2953
mp 1307 1459 1459
intro 2955
intro 2956
mp 1309 1459 2957
intro 2958
dne 2959
mp 441 2960 1459
mp 1306 2954 2961
intro 2962
mp 1293 2937 2963
mp 214 1459 2964
intro 2965
mp 1297 1459 1459
intro 2967
intro 2968
mp 1309 1459 2969
intro 2970
dne 2971
mp 439 2972 1459
subst 1322 1 51 2973 1994
subst 822 51 1 2974 2689
mp 214 1459 2975
intro 2976
mp 441 2966 2977
intro 2978
dne 2979
intro 2980
gen 2981
intro 2982
intro 2983
gen 2984
gen 2985
mp 1316 2933 2986
intro 2987
imp 214 89
spec 358 1 1459
spec 357 5 2990
mp 2989 2991 1459
mp 196 1459 2992
intro 2993
dne 2994
intro 2995
gen 2996
gen 2997
mp 1296 2988 2998
intro 2999
imp 1222 600
all 3001
all 3002
imp 3003 1241
imp 3004 89
imp 3005 89
imp 575 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 1257 600
all 3015
all 3016
* 122 137
s 3018
+ 3019 1
= 3020 1266
imp 3021 89
all 3022
imp 3023 89
+ 1271 3018
= 17 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3024 3030
imp 3031 89
imp 3032 89
imp 3017 3033
imp 3034 89
imp 3035 89
imp 575 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3014 3044
spec 1185 1 1459
spec 1184 51 3046
spec 3045 1 3047
spec 1252 1 1459
mp 1252 3048 3049
gen 3050
mp 1292 3000 3051
intro 3052
= 3020 1227
imp 3054 89
all 3055
imp 3056 89
+ 1232 3018
= 17 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3057 3063
imp 3064 89
imp 3065 89
imp 3003 3066
imp 3067 89
imp 3068 89
imp 575 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 627 3077
spec 1184 0 3046
spec 3078 51 3079
spec 1217 1 1459
mp 1217 3080 3081
subst 3014 55 1 2079 3082
gen 3083
mp 1253 3053 3084
intro 3085
= 51 568
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 566 3091
imp 3092 89
= 51 505
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 503 3098
imp 3099 89
* 5 137
s 3101
+ 3102 1
= 3103 586
imp 3104 89
all 3105
imp 3106 89
+ 591 3101
= 51 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
imp 3100 3115
imp 579 3116
all 3117
all 3118
imp 3093 89
imp 3119 3120
imp 3121 89
imp 3122 89
imp 3093 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
spec 1215 51 1459
* 51 51
s 3130
= 323 3131
imp 3132 89
all 3133
imp 3134 89
* 1 3131
+ 3136 51
= 51 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3135 3142
imp 3143 89
* 178 51
s 3145
= 7 3146
imp 3147 89
all 3148
imp 3149 89
* 1 3146
+ 3151 5
= 51 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3150 3157
imp 3158 89
* 5 122
s 3160
+ 3161 1
* 584 51
s 3163
= 3162 3164
imp 3165 89
all 3166
imp 3167 89
* 1 3164
+ 3169 3160
= 51 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3168 3175
imp 3176 89
imp 3159 3177
imp 579 3178
all 3179
all 3180
imp 3144 89
imp 3181 3182
imp 3183 89
imp 3184 89
imp 3144 3185
imp 3186 89
spec 3126 51 1459
+ 322 0
= 3189 3131
spec 3133 0 1459
= 3189 1
= 1 3131
= 3131 1
= 3131 203
spec 56 51 1459
refl 3131
law 3197
subst 3195 3130 51 3196 3198
subst 3194 322 2244 2265 3199
subst 3193 3131 2244 3200 3198
+ 2244 0
add0 2244
law 3203
+ 1 0
= 3189 3205
refl 3189
law 3207
subst 3206 322 2244 2265 3208
subst 3192 3202 2244 3204 3209
subst 3192 2244 3131 3201 3210
mp 3190 3191 3211
intro 3212
mp 3135 1459 3213
* 0 3131
+ 3215 51
= 51 3216
spec 3139 0 1459
= 1 3216
= 3216 1
+ 0 51
spec 3 51 1459
+ 1 51
= 3216 3223
= 3215 1
* 0 2244
spec 49 2244 1459
= 3215 48
refl 3215
law 3229
subst 3228 3131 2244 3200 3230
subst 3225 3226 0 3227 3231
refl 3216
law 3233
subst 3224 3215 0 3232 3234
subst 3220 3221 51 3222 3235
subst 3219 3216 51 3236 3234
mp 3217 3218 3237
intro 3238
mp 3141 3214 3239
intro 3240
mp 3144 1459 3241
= 179 17
imp 3243 89
all 3244
imp 3245 89
spec 191 5 1459
= 2 17
imp 3248 89
all 3249
imp 3250 89
= 383 0
imp 3252 89
all 3253
imp 3254 89
imp 107 2370
imp 3255 3256
= 361 17
imp 3258 89
all 3259
imp 3260 89
= 361 5
imp 3262 89
all 3263
imp 3264 89
imp 118 3265
imp 3261 3266
all 3267
spec 135 6 1459
spec 3268 0 3269
spec 3257 5 3270
mp 579 3271 1459
spec 107 5 1459
mp 3251 3272 3273
mp 3246 3247 3274
intro 3275
dne 3276
intro 3277
intro 3278
gen 3279
gen 3280
mp 3181 1459 3281
mp 3144 3282 3241
intro 3283
mp 3184 3242 3284
intro 3285
mp 3187 3188 3286
intro 3287
mp 3128 3129 3288
intro 3289
gen 3290
mp 1218 3086 3291
intro 3292
s 647
= 179 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 715
all 3299
all 3300
* 137 580
s 3302
+ 3303 1
s 363
* 3305 5
s 3306
= 3304 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 3302
= 17 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
imp 3320 89
imp 3301 3321
imp 3322 89
imp 3323 89
imp 575 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
s 699
= 179 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 1705
all 3338
all 3339
* 362 647
s 3341
+ 3342 1
s 642
* 3344 5
s 3345
= 3343 3346
imp 3347 89
all 3348
imp 3349 89
* 1 3346
+ 3351 3341
= 17 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3350 3357
imp 3358 89
imp 3359 89
imp 3340 3360
imp 3361 89
imp 3362 89
imp 575 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
= 7 873
imp 3372 89
all 3373
imp 3374 89
* 1 873
+ 3376 5
= 580 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3375 3382
imp 3383 89
imp 3384 512
imp 3337 3385
all 3386
all 3387
imp 3388 89
imp 3359 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
s 3294
* 3397 5
s 3398
= 383 3399
imp 3400 89
all 3401
imp 3402 89
* 1 3399
+ 3404 122
= 17 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3403 3410
imp 3411 89
s 1106
= 179 3413
imp 3414 89
all 3415
imp 3416 89
imp 987 512
imp 3417 3418
all 3419
all 3420
imp 3421 89
imp 3412 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
* 17 137
= 1106 1075
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 1073 3436
imp 3437 89
imp 3438 512
imp 1067 3439
all 3440
all 3441
imp 3442 89
imp 1063 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
all 3451
all 3452
spec 1098 5 1459
spec 3453 1 3454
spec 1096 238 3455
spec 3430 3431 3456
imp 3417 1750
all 3458
all 3459
* 580 699
s 3461
+ 3462 1
= 3463 3399
imp 3464 89
all 3465
imp 3466 89
+ 3404 3461
= 17 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3467 3473
imp 3474 89
imp 3475 89
imp 3460 3476
imp 3477 89
imp 3478 89
imp 575 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
s 1734
= 179 3488
imp 3489 89
all 3490
imp 3491 89
v n11
* 5 3493
s 3494
+ 3495 1
= 3496 586
imp 3497 89
all 3498
imp 3499 89
+ 591 3494
= 137 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3500 3506
imp 3507 89
imp 512 3508
imp 3492 3509
all 3510
all 3511
* 647 1106
s 3513
+ 3514 1
s 3333
* 3516 5
s 3517
= 3515 3518
imp 3519 89
all 3520
imp 3521 89
* 1 3518
+ 3523 3513
= 17 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3522 3529
imp 3530 89
imp 3531 89
imp 3512 3532
imp 3533 89
imp 3534 89
imp 575 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
= 122 568
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 566 3548
imp 3549 89
= 362 505
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 503 3555
imp 3556 89
= 362 1742
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 1741 3562
imp 3563 89
imp 3557 3564
imp 3417 3565
all 3566
all 3567
= 122 3468
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3467 3573
imp 3574 89
imp 3575 89
imp 3568 3576
imp 3577 89
imp 3578 89
imp 3550 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
spec 3541 5 1459
spec 3582 1 1459
* 51 122
s 3587
= 323 3588
imp 3589 89
all 3590
imp 3591 89
* 1 3588
+ 3593 51
= 137 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3592 3599
imp 3600 89
= 226 642
imp 3602 89
all 3603
imp 3604 89
= 226 3294
imp 3606 89
all 3607
imp 3608 89
* 51 137
s 3610
= 7 3611
imp 3612 89
all 3613
imp 3614 89
* 1 3611
+ 3616 5
= 362 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3615 3622
imp 3623 89
* 51 17
s 3625
= 7 3626
imp 3627 89
all 3628
imp 3629 89
* 1 3626
+ 3631 5
= 122 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3630 3637
imp 3638 89
imp 3624 3639
imp 3609 3640
spec 3387 0 1459
spec 3641 51 3642
spec 236 362 1459
mp 3605 3643 3644
mp 3601 3645 1459
mp 575 1459 3646
= 5 647
imp 3648 89
= 179 699
imp 3650 89
all 3651
imp 3652 89
* 584 362
s 3654
= 1692 3655
imp 3656 89
all 3657
imp 3658 89
* 1 3655
+ 3660 1690
= 580 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3659 3666
imp 3667 89
+ 584 1
= 3669 3333
imp 3670 89
all 3671
imp 3672 89
s 238
+ 3674 1
= 3675 3413
imp 3676 89
all 3677
imp 3678 89
* 3674 580
s 3680
= 7 3681
imp 3682 89
all 3683
imp 3684 89
* 1 3681
+ 3686 5
= 647 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3685 3692
imp 3693 89
* 3674 137
s 3695
= 7 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 5
= 362 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
imp 3694 3709
imp 3679 3710
* 1 699
imp 1082 3384
imp 3492 3713
all 3714
spec 3715 6 1459
spec 3711 3712 3716
= 3675 6
imp 3718 89
all 3719
imp 3720 89
imp 2370 3721
spec 185 6 1459
spec 3722 647 3723
mp 3653 3724 1459
mp 3673 3717 3725
= 383 1106
imp 3727 89
all 3728
imp 3729 89
* 238 580
s 3731
= 7 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 5
= 647 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
= 1737 3681
imp 3746 89
all 3747
imp 3748 89
+ 3686 1735
= 647 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3749 3755
imp 3756 89
imp 3745 3757
imp 3730 3758
= 179 1734
imp 3760 89
all 3761
imp 3762 89
* 584 647
s 3764
= 3496 3765
imp 3766 89
all 3767
imp 3768 89
* 1 3765
+ 3770 3494
= 699 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3769 3776
imp 3777 89
imp 1082 3778
imp 3763 3779
all 3780
spec 3781 5 1459
spec 3759 1 3782
mp 3653 3783 1459
all 3715
s 3493
= 179 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 1116
all 3791
all 3792
= 383 3413
imp 3794 89
all 3795
imp 3796 89
imp 553 3745
imp 3797 3798
imp 3793 3799
v n12
s 3801
= 179 3802
imp 3803 89
all 3804
imp 3805 89
* 178 1106
s 3807
= 7 3808
imp 3809 89
all 3810
imp 3811 89
* 1 3808
+ 3813 5
= 1734 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 3812 3819
imp 3820 89
imp 3821 1082
imp 3806 3822
all 3823
all 3824
imp 3384 1082
imp 3492 3826
imp 3825 3827
all 3828
* 178 1734
s 3830
= 7 3831
imp 3832 89
all 3833
imp 3834 89
* 1 3831
+ 3836 5
= 3493 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3835 3842
imp 3843 89
imp 3844 1115
imp 972 3845
all 3846
all 3847
imp 987 1115
imp 1123 3849
imp 3848 3850
all 3851
all 3852
* 178 3493
s 3854
= 7 3855
imp 3856 89
all 3857
imp 3858 89
* 1 3855
+ 3860 5
= 3801 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
= 1734 980
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 978 3873
imp 3874 89
imp 3868 3875
imp 972 3876
all 3877
all 3878
= 699 1028
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 1026 3884
imp 3885 89
imp 3886 3821
imp 1123 3887
imp 3879 3888
all 3889
all 3890
all 3891
* 178 3801
s 3893
= 7 3894
imp 3895 89
all 3896
imp 3897 89
v n13
* 1 3894
+ 3900 5
= 3899 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3898 3906
imp 3907 89
imp 3908 987
imp 972 3909
all 3910
all 3911
imp 1130 3844
imp 1123 3913
imp 3912 3914
all 3915
all 3916
all 3917
all 3918
v n14
= 3920 1108
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 1105 3925
imp 3926 89
imp 3927 987
imp 972 3928
all 3929
all 3930
= 3801 980
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 978 3936
imp 3937 89
imp 1130 3938
imp 1123 3939
imp 3931 3940
all 3941
all 3942
all 3943
all 3944
all 3945
spec 1139 362 1459
spec 3946 137 3947
spec 3919 122 3948
spec 3892 17 3949
spec 3853 3294 3950
spec 3829 5 3951
spec 3800 1 3952
mp 3785 3953 1459
mp 3337 3954 1459
mp 512 3955 1459
mp 3384 3784 3956
mp 3668 3726 3957
intro 3958
= 25 699
imp 3960 89
all 3961
imp 3962 89
imp 406 2370
imp 131 3964
spec 220 5 1459
spec 3965 647 3966
= 383 6
imp 3968 89
all 3969
imp 3970 89
imp 3971 131
spec 810 5 1459
spec 3972 647 3973
mp 3337 3974 1459
mp 3963 3967 3975
mp 3649 3976 1459
mp 3653 3959 3977
mp 1704 1459 3978
intro 3979
* 17 1734
s 3981
+ 3982 1
s 6
* 3984 137
s 3985
= 3983 3986
imp 3987 89
all 3988
imp 3989 89
* 1 3986
+ 3991 3981
= 362 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3990 3997
imp 3998 89
subst 1581 5 647 1459 1788
s 3413
* 4001 137
s 4002
= 1737 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 1735
= 362 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
* 3333 122
s 4017
= 7 4018
imp 4019 89
all 4020
imp 4021 89
* 1 4018
+ 4023 5
= 137 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4022 4029
imp 4030 89
+ 3294 1
= 4032 4018
imp 4033 89
all 4034
imp 4035 89
+ 4023 647
= 137 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4036 4042
imp 4043 89
+ 3333 1
* 3413 137
s 4046
= 4045 4047
imp 4048 89
all 4049
imp 4050 89
* 1 4047
+ 4052 699
= 362 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4051 4058
imp 4059 89
= 7 4047
imp 4061 89
all 4062
imp 4063 89
+ 4052 5
= 362 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4064 4070
imp 4071 89
= 647 1
imp 4072 4073
imp 4060 4074
* 3488 362
s 4076
= 179 4077
imp 4078 89
all 4079
imp 4080 89
* 1 4077
+ 4082 17
= 580 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4081 4088
imp 4089 89
= 7 4077
imp 4091 89
all 4092
imp 4093 89
+ 4082 5
= 580 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4094 4100
imp 4101 89
imp 4102 114
imp 4090 4103
all 4104
= 179 3732
imp 4106 89
all 4107
imp 4108 89
+ 3737 17
= 647 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4109 4115
imp 4116 89
imp 3745 114
imp 4117 4118
all 4119
all 4120
= 699 534
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 532 4126
imp 4127 89
= 699 546
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 545 4133
imp 4134 89
imp 4135 114
imp 4128 4136
all 4137
all 4138
all 4139
spec 559 122 1459
spec 4140 17 4141
spec 4121 647 4142
spec 4105 580 4143
spec 4075 1 4144
* 3333 362
s 4146
= 4032 4147
imp 4148 89
all 4149
imp 4150 89
* 1 4147
+ 4152 647
= 580 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4151 4158
imp 4159 89
= 4045 3333
imp 4161 89
all 4162
imp 4163 89
+ 3413 1
= 4165 3413
imp 4166 89
all 4167
imp 4168 89
* 3413 580
s 4170
= 7 4171
imp 4172 89
all 4173
imp 4174 89
* 1 4171
+ 4176 5
= 647 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4175 4182
imp 4183 89
imp 4184 4072
imp 4169 4185
spec 3715 647 1459
spec 4186 580 4187
spec 102 3294 1459
mp 4164 4188 4189
mp 4160 4190 1459
mp 4044 4145 4191
= 179 909
imp 4193 89
all 4194
imp 4195 89
* 1 909
+ 4197 17
= 362 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4196 4203
imp 4204 89
subst 4205 5 647 1459 1459
mp 4031 4192 4206
subst 4016 580 1 4207 1459
subst 3999 647 5 4000 4208
mp 1704 1459 4209
intro 4210
mp 3649 3980 4211
intro 4212
dne 4213
intro 4214
intro 4215
gen 4216
gen 4217
mp 3340 1459 4218
mp 3359 4219 1459
intro 4220
mp 3362 3647 4221
intro 4222
mp 3365 3586 4223
intro 4224
mp 3584 3585 4225
intro 4226
intro 4227
mp 3388 1459 1459
intro 4229
intro 4230
mp 3390 1459 4231
intro 4232
dne 4233
mp 3388 4228 4234
intro 4235
mp 3359 1459 1459
intro 4237
intro 4238
mp 3390 1459 4239
intro 4240
dne 4241
mp 3359 4236 4242
intro 4243
mp 3391 4244 1459
mp 3543 1459 4245
intro 4246
gen 4247
mp 3393 1459 4248
intro 4249
dne 4250
mp 3487 1459 4251
intro 4252
gen 4253
mp 3396 3457 4254
intro 4255
dne 4256
intro 4257
mp 1063 1459 1459
intro 4259
intro 4260
mp 1145 1459 4261
intro 4262
dne 4263
mp 1063 4258 4264
intro 4265
mp 1143 1459 1459
intro 4267
intro 4268
mp 1145 1459 4269
intro 4270
dne 4271
mp 1143 4266 4272
intro 4273
mp 1146 1459 1459
intro 4275
intro 4276
mp 1148 1459 4277
intro 4278
dne 4279
mp 1146 4274 4280
intro 4281
mp 575 1459 1459
intro 4283
intro 4284
mp 1148 1459 4285
intro 4286
dne 4287
mp 575 4282 4288
intro 4289
mp 1149 4290 1459
mp 3371 1459 4291
intro 4292
gen 4293
mp 1151 1459 4294
intro 4295
dne 4296
mp 3332 1459 4297
intro 4298
gen 4299
mp 1154 1459 4300
intro 4301
dne 4302
intro 4303
gen 4304
gen 4305
gen 4306
mp 1186 3293 4307
intro 4308
* 238 647
s 4310
= 7 4311
imp 4312 89
all 4313
imp 4314 89
* 1 4311
+ 4316 5
= 699 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
imp 4324 89
all 4325
imp 1115 89
all 4327
imp 4328 89
= 1734 505
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 503 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
all 4339
spec 640 580 1459
spec 4340 362 4341
spec 4329 5 4342
= 179 4311
imp 4344 89
all 4345
imp 4346 89
+ 4316 17
= 699 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4347 4353
imp 4354 89
* 360 699
s 4356
= 7 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 5
= 1106 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
= 179 876
imp 4371 89
all 4372
imp 4373 89
* 1 876
+ 4375 17
= 580 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4374 4381
imp 4382 89
= 7 876
imp 4384 89
all 4385
imp 4386 89
+ 4375 5
= 580 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 4387 4393
imp 4394 89
* 360 580
s 4396
= 179 4397
imp 4398 89
all 4399
imp 4400 89
* 1 4397
+ 4402 17
= 647 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4401 4408
imp 4409 89
= 7 4397
imp 4411 89
all 4412
imp 4413 89
+ 4402 5
= 647 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4414 4420
imp 4421 89
imp 4422 114
imp 4410 4423
* 363 647
s 4425
= 179 4426
imp 4427 89
all 4428
imp 4429 89
* 1 4426
+ 4431 17
= 699 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4430 4437
imp 4438 89
= 7 4426
imp 4440 89
all 4441
imp 4442 89
+ 4431 5
= 699 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4443 4449
imp 4450 89
imp 4451 114
imp 4439 4452
all 4453
* 238 699
s 4455
= 179 4456
imp 4457 89
all 4458
imp 4459 89
* 1 4456
+ 4461 17
= 1106 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4460 4467
imp 4468 89
= 7 4456
imp 4470 89
all 4471
imp 4472 89
+ 4461 5
= 1106 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4473 4479
imp 4480 89
imp 4481 114
imp 4469 4482
all 4483
all 4484
= 1734 534
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 532 4490
imp 4491 89
= 1734 546
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 545 4497
imp 4498 89
imp 4499 114
imp 4492 4500
all 4501
all 4502
all 4503
spec 559 362 1459
spec 4504 137 4505
spec 4485 17 4506
spec 4454 1 4507
spec 4424 5 4508
= 383 137
imp 4510 89
all 4511
imp 4512 89
= 361 362
imp 4514 89
all 4515
imp 4516 89
imp 4370 4422
imp 4517 4518
imp 1067 3822
all 4520
spec 4521 17 1459
spec 4519 1 4522
mp 4513 4523 1459
mp 4324 4524 1459
mp 4395 4509 4525
mp 4383 4526 1459
subst 4370 1 5 4527 1459
mp 4355 1459 4528
intro 4529
gen 4530
mp 4326 4343 4531
intro 4532
dne 4533
intro 4534
intro 4535
intro 4536
gen 4537
gen 4538
gen 4539
gen 4540
gen 4541
gen 4542
gen 4543
mp 1140 4309 4544
intro 4545
imp 860 331
imp 230 4547
all 4548
+ 362 17
+ 4550 1
= 4551 5
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4549 4556
imp 4557 89
imp 4558 89
imp 230 4559
imp 4560 89
imp 4561 89
all 4562
+ 580 122
+ 4564 1
= 4565 5
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 825 4570
imp 4571 89
imp 4572 89
imp 230 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
spec 835 123 1459
spec 4578 5 4579
imp 1115 512
imp 698 4581
all 4582
all 4583
imp 4584 89
imp 769 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 1082 1035
imp 1067 4594
all 4595
all 4596
imp 4597 89
all 4598
= 8 362
imp 4600 89
all 4601
imp 4602 89
imp 4603 331
imp 230 4604
all 4605
= 1821 5
imp 4607 89
all 4608
imp 4609 89
imp 1115 1035
imp 698 4611
all 4612
all 4613
imp 4614 89
all 4615
imp 4616 89
imp 4610 4617
imp 4606 4618
imp 230 4619
+ 647 1
= 4621 5
imp 4622 89
all 4623
imp 4624 89
imp 3821 1035
imp 972 4626
all 4627
all 4628
imp 4629 89
all 4630
imp 4631 89
imp 4625 4632
imp 825 4633
imp 230 4634
all 4635
+ 699 1
= 4637 5
imp 4638 89
all 4639
imp 4640 89
= 3493 980
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 978 4646
imp 4647 89
imp 4648 1035
imp 972 4649
all 4650
all 4651
imp 4652 89
all 4653
imp 4654 89
imp 4641 4655
imp 825 4656
imp 230 4657
all 4658
all 4659
spec 1048 137 1459
spec 4660 122 4661
spec 4636 17 4662
spec 4620 1 4663
mp 230 4664 1459
mp 4549 4665 1459
= 1806 4550
imp 4667 89
all 4668
imp 4669 89
= 1821 4564
imp 4671 89
all 4672
imp 4673 89
imp 4569 4610
imp 4674 4675
= 4621 17
imp 4677 89
all 4678
imp 4679 89
imp 118 4625
imp 4680 4681
all 4682
+ 137 5
spec 135 137 1459
spec 4683 4684 4685
spec 4676 1 4686
= 4684 4684
spec 4668 5 1459
refl 4684
law 4690
mp 4688 4689 4691
intro 4692
mp 4670 4687 4693
mp 4555 4694 1459
mp 2780 4666 4695
* 642 5
s 4697
= 1639 4698
imp 4699 89
all 4700
imp 4701 89
* 1 4698
+ 4703 362
= 17 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4702 4709
imp 4710 89
imp 3821 512
imp 3653 4712
all 4713
all 4714
imp 4715 89
imp 4711 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
* 363 122
s 4725
= 361 4726
imp 4727 89
all 4728
imp 4729 89
* 1 4726
+ 4731 137
= 5 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4730 4737
imp 4738 89
= 137 3377
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 3375 4744
imp 4745 89
= 122 3377
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 3375 4751
imp 4752 89
imp 4746 4753
imp 698 4754
all 4755
all 4756
imp 4757 89
imp 4739 4758
imp 4759 89
imp 4760 89
all 4761
imp 4603 339
imp 230 4763
all 4764
= 8 580
imp 4766 89
all 4767
imp 4768 89
imp 4769 453
imp 230 4770
all 4771
* 642 137
s 4773
= 179 4774
imp 4775 89
all 4776
imp 4777 89
* 1 4774
+ 4779 17
= 5 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4778 4785
imp 4786 89
= 362 980
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 978 4792
imp 4793 89
imp 4794 994
imp 3653 4795
all 4796
all 4797
imp 4798 89
imp 4787 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 822 4804
imp 4772 4805
imp 281 4806
imp 822 864
imp 230 4808
all 4809
= 5 4376
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4374 4815
imp 4816 89
= 580 1075
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 1073 4822
imp 4823 89
= 122 1075
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 1073 4829
imp 4830 89
imp 4824 4831
imp 972 4832
all 4833
all 4834
imp 4835 89
imp 4817 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 860 4841
imp 4810 4842
imp 856 4843
all 4844
spec 1010 1 1459
spec 1009 5 4846
spec 4845 122 4847
spec 4807 17 4848
mp 308 4849 1459
mp 4765 4850 1459
= 4565 17
imp 4852 89
all 4853
imp 4854 89
= 123 4564
imp 4856 89
all 4857
imp 4858 89
+ 647 137
= 138 4860
imp 4861 89
all 4862
imp 4863 89
+ 4860 1
= 4865 5
imp 4866 89
all 4867
imp 4868 89
imp 4869 1020
imp 4864 4870
spec 2783 4550 2784
spec 4871 5 4872
+ 17 362
= 4874 4550
spec 4857 362 1459
+ 1 122
= 123 4877
spec 15 17 1459
spec 4878 362 4879
mp 4875 4876 4880
intro 4881
mp 4859 4873 4882
mp 4855 4883 1459
mp 127 4851 4884
+ 642 1
* 3294 5
s 4887
= 4886 4888
imp 4889 89
all 4890
imp 4891 89
* 1 4888
+ 4893 580
= 17 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 4892 4899
imp 4900 89
= 179 1106
imp 4902 89
all 4903
imp 4904 89
imp 3844 512
imp 4905 4906
all 4907
all 4908
imp 4909 89
imp 4901 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
spec 4916 1 1459
imp 1115 4753
imp 698 4920
all 4921
all 4922
imp 4923 89
imp 4739 4924
imp 4925 89
spec 4719 17 1459
mp 4739 1459 1459
= 383 699
imp 4929 89
all 4930
imp 4931 89
= 362 3738
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 3736 4937
imp 4938 89
= 137 3738
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 3736 4944
imp 4945 89
imp 4939 4946
imp 4932 4947
= 362 1075
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 1073 4953
imp 4954 89
imp 4824 4955
imp 4905 4956
all 4957
spec 4958 5 1459
spec 4948 1 4959
mp 698 4960 1459
* 238 1106
s 4962
= 7 4963
imp 4964 89
all 4965
imp 4966 89
* 1 4963
+ 4968 5
= 1734 4969
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 4967 4974
imp 4975 89
imp 4976 4939
imp 4932 4977
imp 3844 4824
imp 4905 4979
all 4980
spec 4981 5 1459
spec 4978 1 4982
mp 698 4983 1459
mp 1115 4984 1459
mp 4746 4961 4985
intro 4986
intro 4987
gen 4988
gen 4989
mp 4923 4928 4990
intro 4991
mp 4926 4927 4992
intro 4993
mp 4721 4919 4994
intro 4995
intro 4996
mp 4757 1459 1459
intro 4998
intro 4999
mp 4759 1459 5000
intro 5001
dne 5002
mp 4757 4997 5003
intro 5004
intro 4928
intro 5006
mp 4759 1459 5007
intro 5008
dne 5009
mp 4739 5005 5010
intro 5011
mp 4760 5012 1459
mp 4918 1459 5013
intro 5014
gen 5015
mp 4762 4885 5016
intro 5017
dne 5018
mp 4724 1459 5019
intro 5020
gen 5021
mp 4599 4696 5022
intro 5023
dne 5024
intro 5025
mp 4555 1459 1459
intro 5027
intro 5028
mp 4557 1459 5029
intro 5030
dne 5031
mp 4555 5026 5032
intro 5033
mp 4549 1459 1459
intro 5035
intro 5036
mp 4557 1459 5037
intro 5038
dne 5039
mp 4549 5034 5040
intro 5041
mp 4558 1459 1459
intro 5043
intro 5044
mp 4560 1459 5045
intro 5046
dne 5047
mp 4558 5042 5048
intro 5049
mp 230 1459 1459
intro 5051
intro 5052
mp 4560 1459 5053
intro 5054
dne 5055
mp 230 5050 5056
intro 5057
mp 4561 5058 1459
mp 4593 1459 5059
intro 5060
gen 5061
mp 4563 4580 5062
intro 5063
dne 5064
gen 5065
gen 5066
gen 5067
gen 5068
mp 1099 4546 5069
intro 5070
= 179 137
imp 5072 89
all 5073
imp 5074 89
imp 1082 4753
imp 5075 5076
all 5077
all 5078
imp 5079 89
all 5080
imp 5081 89
imp 822 5082
all 5083
= 25 17
imp 5085 89
all 5086
imp 5087 89
spec 5083 5 1459
spec 102 5 1459
mp 5088 5089 5090
intro 5091
= 179 360
imp 5093 89
all 5094
imp 5095 89
imp 5096 5076
all 5097
all 5098
imp 5099 89
all 5100
imp 5101 89
imp 260 5102
imp 5083 5103
all 5104
imp 579 1036
all 5106
all 5107
imp 5108 89
all 5109
imp 5110 89
imp 3251 5111
ind 5083
= 0 505
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 503 5118
imp 5119 89
imp 3384 5120
imp 579 5121
all 5122
all 5123
spec 5109 0 1459
mp 5124 5125 3281
intro 5126
intro 5127
mp 5112 5113 5128
mp 822 1459 1459
= 179 363
imp 5131 89
all 5132
imp 5133 89
imp 1115 994
imp 5134 5135
all 5136
all 5137
imp 5138 89
all 5139
imp 5140 89
imp 3745 89
all 5142
imp 1082 89
all 5144
imp 5145 89
= 1106 505
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 503 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
all 5156
spec 640 362 1459
spec 5157 137 5158
spec 5146 5 5159
imp 3821 4831
imp 646 5161
all 5162
all 5163
imp 5164 89
all 5165
imp 5166 89
* 360 362
s 5168
= 179 5169
imp 5170 89
all 5171
imp 5172 89
* 1 5169
+ 5174 17
= 5 5175
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 5173 5180
imp 5181 89
imp 4955 4831
imp 1067 5183
all 5184
all 5185
imp 5186 89
imp 5182 5187
imp 5188 89
imp 5189 89
all 5190
= 226 362
imp 5192 89
all 5193
imp 5194 89
imp 4603 1506
imp 230 5196
all 5197
* 363 580
s 5199
= 179 5200
imp 5201 89
all 5202
imp 5203 89
* 1 5200
+ 5205 17
= 5 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5204 5211
imp 5212 89
= 580 1108
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 1105 5218
imp 5219 89
= 122 1108
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 1105 5225
imp 5226 89
imp 5220 5227
imp 698 5228
all 5229
all 5230
imp 5231 89
imp 5213 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 4603 5237
imp 5198 5238
imp 5195 5239
= 226 580
imp 5241 89
all 5242
imp 5243 89
imp 822 1542
imp 230 5245
all 5246
= 5 4348
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 4347 5252
imp 5253 89
= 647 3814
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 3812 5259
imp 5260 89
= 122 3814
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 3812 5266
imp 5267 89
imp 5261 5268
imp 972 5269
all 5270
all 5271
imp 5272 89
imp 5254 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 4769 5278
imp 5247 5279
imp 5244 5280
all 5281
= 699 980
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 978 5287
imp 5288 89
imp 5289 994
imp 972 5290
all 5291
all 5292
imp 5293 89
imp 968 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 822 5299
imp 961 5300
imp 281 5301
all 5302
all 5303
spec 1010 5 1459
spec 5304 122 5305
spec 5282 17 5306
spec 5240 1 5307
mp 856 5308 1459
= 8 647
imp 5310 89
all 5311
imp 5312 89
imp 5313 1506
imp 230 5314
spec 5315 1 1459
mp 230 5316 1459
= 138 580
imp 5318 89
all 5319
imp 5320 89
= 25 362
imp 5322 89
all 5323
imp 5324 89
imp 2780 118
imp 5325 5326
spec 135 1 1459
spec 134 122 5328
spec 5327 362 5329
mp 860 5330 1459
mp 5321 5331 1459
mp 4769 5317 5332
intro 5333
intro 5334
gen 5335
mp 867 5309 5336
= 4621 137
imp 5338 89
all 5339
imp 5340 89
imp 4641 118
imp 3963 5342
spec 134 580 5328
spec 5343 122 5344
* 360 647
s 5346
= 7 5347
imp 5348 89
all 5349
imp 5350 89
* 1 5347
+ 5352 5
= 699 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5351 5358
imp 5359 89
= 8 699
imp 5361 89
all 5362
imp 5363 89
imp 5360 5364
= 8 1106
imp 5366 89
all 5367
imp 5368 89
imp 1115 5369
all 5370
= 8 1734
imp 5372 89
all 5373
imp 5374 89
imp 4336 5375
all 5376
all 5377
spec 1015 580 1459
spec 5378 362 5379
spec 5371 17 5380
spec 5365 1 5381
mp 3745 5382 1459
mp 5313 5345 5383
mp 5341 5384 1459
mp 860 5337 5385
imp 3844 5227
imp 3298 5387
all 5388
all 5389
imp 5390 89
all 5391
imp 5392 89
spec 5391 1 1459
= 5 362
imp 5395 89
= 383 647
imp 5397 89
all 5398
imp 5399 89
= 580 4474
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 4473 5405
imp 5406 89
= 137 4474
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 4473 5412
imp 5413 89
imp 5407 5414
imp 5400 5415
= 362 3814
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 3812 5421
imp 5422 89
imp 5261 5423
imp 3653 5424
all 5425
spec 5426 5 1459
spec 5416 1 5427
mp 1067 5428 1459
* 238 1734
s 5430
= 7 5431
imp 5432 89
all 5433
imp 5434 89
* 1 5431
+ 5436 5
= 3493 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5435 5442
imp 5443 89
imp 5444 5407
imp 5400 5445
imp 3868 5261
imp 3653 5447
all 5448
spec 5449 5 1459
spec 5446 1 5450
mp 1067 5451 1459
mp 3821 5452 1459
mp 4955 5429 5453
intro 5454
= 25 580
imp 5456 89
all 5457
imp 5458 89
spec 3965 362 3966
spec 3972 362 3973
mp 646 5461 1459
mp 5459 5460 5462
mp 5396 5463 1459
mp 1067 5455 5464
mp 4831 1459 5465
intro 5466
* 6 699
s 5468
= 179 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 17
= 137 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
subst 1581 5 362 1459 1788
* 642 1106
s 5484
= 7 5485
imp 5486 89
all 5487
imp 5488 89
* 1 5485
+ 5490 5
= 1734 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5489 5496
imp 5497 89
* 3294 699
s 5499
= 7 5500
imp 5501 89
all 5502
imp 5503 89
* 1 5500
+ 5505 5
= 137 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5504 5511
imp 5512 89
= 361 5485
imp 5514 89
all 5515
imp 5516 89
+ 5490 137
= 1734 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5517 5523
imp 5524 89
* 3294 1734
s 5526
= 1639 5527
imp 5528 89
all 5529
imp 5530 89
* 1 5527
+ 5532 362
= 3493 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 5531 5538
imp 5539 89
= 7 5527
imp 5541 89
all 5542
imp 5543 89
+ 5532 5
= 3493 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 5544 5550
imp 5551 89
= 137 1
imp 5552 5553
imp 5540 5554
* 3333 3493
s 5556
= 179 5557
imp 5558 89
all 5559
imp 5560 89
* 1 5557
+ 5562 17
= 3801 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5561 5568
imp 5569 89
= 7 5557
imp 5571 89
all 5572
imp 5573 89
+ 5562 5
= 3801 5575
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 5574 5580
imp 5581 89
imp 5582 114
imp 5570 5583
all 5584
* 238 3801
s 5586
= 179 5587
imp 5588 89
all 5589
imp 5590 89
* 1 5587
+ 5592 17
= 3899 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5591 5598
imp 5599 89
= 7 5587
imp 5601 89
all 5602
imp 5603 89
+ 5592 5
= 3899 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5604 5610
imp 5611 89
imp 5612 114
imp 5600 5613
all 5614
all 5615
= 3920 534
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 532 5621
imp 5622 89
= 3920 546
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 545 5628
imp 5629 89
imp 5630 114
imp 5623 5631
all 5632
all 5633
all 5634
spec 559 1106 1459
spec 5635 699 5636
spec 5616 362 5637
spec 5585 122 5638
spec 5555 1 5639
mp 5525 5640 1459
mp 5498 5641 1459
subst 5513 122 1 5642 1459
intro 5643
* 6 1734
s 5645
= 179 5646
imp 5647 89
all 5648
imp 5649 89
* 1 5646
+ 5651 17
= 3493 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5650 5657
imp 5658 89
= 1 580
refl 362
law 5661
subst 5660 362 5 5483 5662
subst 5659 5 362 5663 1459
mp 5498 5644 5664
subst 5482 362 5 5483 5665
mp 4831 1459 5666
intro 5667
mp 5396 5467 5668
intro 5669
dne 5670
intro 5671
intro 5672
gen 5673
gen 5674
mp 5164 5394 5675
intro 5676
intro 5677
mp 5186 1459 1459
intro 5679
intro 5680
mp 5188 1459 5681
intro 5682
dne 5683
mp 5186 5678 5684
intro 5685
mp 5182 1459 1459
intro 5687
intro 5688
mp 5188 1459 5689
intro 5690
dne 5691
mp 5182 5686 5692
intro 5693
mp 5189 5694 1459
mp 5393 1459 5695
intro 5696
gen 5697
mp 5191 5386 5698
intro 5699
dne 5700
mp 5167 1459 5701
intro 5702
gen 5703
mp 5143 5160 5704
intro 5705
dne 5706
mp 5141 1459 5707
intro 5708
gen 5709
mp 5081 5130 5710
intro 5711
dne 5712
intro 5713
= 25 178
imp 5715 89
all 5716
imp 5717 89
imp 196 118
imp 5718 5719
spec 134 203 5328
spec 5720 17 5721
spec 112 1 1459
mp 112 5722 5723
mp 260 5724 1459
mp 822 5714 5725
intro 5726
intro 5727
gen 5728
mp 5105 5129 5729
mp 5084 5092 5730
intro 5731
intro 5732
intro 5733
gen 5734
gen 5735
gen 5736
gen 5737
mp 1049 5071 5738
intro 5739
mp 509 1459 1459
intro 5741
intro 5742
mp 511 1459 5743
intro 5744
dne 5745
+ 5 504
= 5747 137
spec 5323 504 1459
* 5 528
+ 17 5750
= 5751 1
= 1 362
refl 137
law 5754
subst 5753 137 505 1459 5755
= 25 42
spec 15 5 1459
spec 5757 504 5758
subst 5752 505 137 5756 5759
mp 5748 5749 5760
intro 5761
mp 5325 1459 5762
intro 5763
gen 5764
mp 508 5746 5765
intro 5766
dne 5767
intro 5768
gen 5769
gen 5770
gen 5771
gen 5772
mp 1016 5740 5773
intro 5774
* 6 362
s 5776
* 5777 1
* 5169 17
s 5779
= 5778 5780
imp 5781 89
all 5782
imp 5783 89
imp 285 5784
all 5785
imp 5786 89
all 5787
imp 214 864
imp 230 5789
all 5790
* 6 580
s 5792
* 5793 1
* 3732 17
s 5795
= 5794 5796
imp 5797 89
all 5798
imp 5799 89
imp 260 5800
all 5801
imp 5802 89
all 5803
imp 5804 89
imp 5791 5805
imp 856 5806
spec 924 17 1459
spec 5807 5 5808
mp 281 5809 1459
mp 961 5810 1459
= 383 5169
imp 5812 89
all 5813
imp 5814 89
+ 5174 122
= 5 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5815 5821
imp 5822 89
imp 1082 4831
imp 1067 5824
all 5825
all 5826
imp 5827 89
imp 5823 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
* 528 5
s 5834
* 527 362
+ 5836 17
* 5835 5837
+ 362 5838
= 5839 534
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 532 5844
imp 5845 89
* 5200 122
s 5847
* 5199 647
+ 5849 137
* 5848 5850
+ 647 5851
= 5852 980
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 978 5857
imp 5858 89
imp 987 5859
imp 972 5860
all 5861
all 5862
imp 5863 89
imp 5846 5864
imp 5865 89
s 513
* 498 137
+ 5868 5
* 5867 5869
+ 137 5870
spec 5831 5871 1459
= 25 527
imp 5873 89
all 5874
imp 5875 89
imp 131 3971
spec 185 5 1459
spec 5877 498 5878
= 138 527
imp 5880 89
all 5881
imp 5882 89
= 123 362
imp 5884 89
all 5885
imp 5886 89
imp 2780 131
imp 5887 5888
= 138 17
imp 5890 89
all 5891
imp 5892 89
imp 118 1020
imp 5893 5894
all 5895
spec 135 5 1459
spec 5896 122 5897
spec 5889 498 5898
mp 1465 5899 1459
+ 3610 1
= 5901 527
imp 5902 89
all 5903
imp 5904 89
= 138 3610
imp 5906 89
all 5907
imp 5908 89
* 51 362
= 1806 5910
imp 5911 89
all 5912
imp 5913 89
+ 5910 1
= 5915 5
imp 5916 89
all 5917
imp 5918 89
imp 5919 2780
imp 5914 5920
= 1821 17
imp 5922 89
all 5923
imp 5924 89
imp 118 4610
imp 5925 5926
all 5927
spec 135 122 1459
spec 5928 3587 5929
spec 5921 498 5930
= 122 3587
imp 5553 2780
spec 120 122 1459
spec 5933 3587 5934
= 1 3610
spec 56 122 1459
refl 3587
law 5938
subst 5936 3587 122 5937 5939
mp 5932 5935 5940
mp 5909 5931 5941
= 226 238
imp 5943 89
all 5944
imp 5945 89
= 226 360
imp 5947 89
all 5948
imp 5949 89
= 5915 368
imp 5951 89
all 5952
imp 5953 89
imp 2780 5954
imp 5950 5955
= 226 363
imp 5957 89
all 5958
imp 5959 89
+ 3625 1
= 5961 719
imp 5962 89
all 5963
imp 5964 89
imp 118 5965
imp 5960 5966
all 5967
= 5961 158
imp 5969 89
all 5970
imp 5971 89
imp 118 5972
imp 281 5973
all 5974
all 5975
spec 167 51 1459
spec 5976 178 5977
spec 5968 122 5978
spec 5956 122 5979
spec 236 17 1459
mp 5946 5980 5981
spec 102 122 1459
mp 1797 5982 5983
mp 5905 5942 5984
mp 5883 5900 5985
mp 5876 5879 5986
mp 532 1459 5987
* 1 5869
+ 5989 137
* 5990 499
+ 5991 5
= 5871 5992
spec 5841 5990 1459
s 939
* 5995 5837
+ 362 5996
* 1 5837
+ 5998 362
* 5999 528
+ 6000 17
= 5997 6001
* 5169 1
s 6003
* 5168 580
+ 6005 5
* 6004 6006
+ 580 6007
* 1 6006
+ 6009 580
* 6010 5169
+ 6011 5
= 6008 6012
all 6013
* 5200 1
s 6015
* 5199 17
+ 6017 5
* 6016 6018
+ 17 6019
* 1 6018
+ 6021 17
* 6022 5200
+ 6023 5
= 6020 6024
all 6025
all 6026
spec 937 498 1459
spec 6027 137 6028
spec 6014 5 6029
spec 6002 1 6030
mp 5993 5994 6031
intro 6032
mp 5843 5988 6033
intro 6034
mp 5846 1459 6035
* 974 1
= 6037 5851
imp 6038 89
all 6039
imp 6040 89
* 4311 1
= 6042 5
imp 6043 89
all 6044
imp 6045 89
+ 699 5
= 6047 4348
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 4347 6052
imp 6053 89
imp 6046 6054
imp 4355 6055
+ 6005 122
* 5780 6057
= 179 4357
imp 6059 89
all 6060
imp 6061 89
+ 4362 17
= 1106 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6062 6068
imp 6069 89
* 4357 1
= 6071 5
imp 6072 89
all 6073
imp 6074 89
+ 1106 5
= 6076 6063
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6062 6081
imp 6082 89
imp 6075 6083
imp 6070 6084
all 6085
= 179 4963
imp 6087 89
all 6088
imp 6089 89
+ 4968 17
= 1734 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6090 6096
imp 6097 89
* 4963 1
= 6099 5
imp 6100 89
all 6101
imp 6102 89
+ 1734 5
= 6104 6091
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6090 6109
imp 6110 89
imp 6103 6111
imp 6098 6112
all 6113
all 6114
= 3493 534
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 532 6120
imp 6121 89
+ 3493 5
= 6123 534
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 532 6128
imp 6129 89
imp 943 6130
imp 6122 6131
all 6132
all 6133
all 6134
spec 957 580 1459
spec 6135 362 6136
spec 6115 5 6137
spec 6086 1 6138
spec 6056 6058 6139
mp 987 6140 1459
= 6037 5848
imp 6142 89
all 6143
imp 6144 89
* 642 647
s 6146
* 6147 137
s 6148
= 6042 6149
imp 6150 89
all 6151
imp 6152 89
* 6149 5
= 6042 6154
imp 6155 89
all 6156
imp 6157 89
imp 6153 6158
= 6071 17
imp 6160 89
all 6161
imp 6162 89
= 6071 69
imp 6164 89
all 6165
imp 6166 89
imp 6163 6167
all 6168
spec 807 5777 1459
spec 6169 5780 6170
spec 6159 6057 6171
= 7 580
imp 6173 89
all 6174
imp 6175 89
* 6 647
s 6177
* 6178 1
= 6179 6149
imp 6180 89
all 6181
imp 6182 89
imp 6176 6183
spec 6184 5 1459
mp 972 6185 1459
mp 6145 6172 6186
mp 6041 6141 6187
intro 6188
intro 6189
gen 6190
gen 6191
mp 5863 6036 6192
intro 6193
mp 5866 5872 6194
intro 6195
mp 5833 1459 6196
intro 6197
gen 6198
mp 5788 5811 6199
intro 6200
dne 6201
intro 6202
intro 6203
intro 6204
gen 6205
gen 6206
gen 6207
gen 6208
mp 1011 5775 6209
intro 6210
mp 532 1459 1459
intro 6212
intro 6213
mp 540 1459 6214
intro 6215
dne 6216
mp 532 1459 6217
mp 538 1459 1459
intro 6219
intro 6220
mp 540 1459 6221
intro 6222
dne 6223
+ 580 17
= 6225 5816
imp 6226 89
all 6227
imp 6228 89
= 6003 17
imp 6230 89
all 6231
+ 647 122
+ 5205 137
= 6233 6234
imp 6235 89
all 6236
imp 6237 89
* 8 5169
+ 6239 122
= 6225 6240
spec 6236 8 1459
* 18 5200
+ 6243 137
= 4877 6244
* 5 5169
+ 6246 122
= 1 647
refl 580
law 6249
subst 6248 580 6247 1459 6250
* 17 5200
+ 6252 137
+ 6253 1
= 6254 6244
* 5200 5
= 1 6256
refl 6003
law 6258
subst 6257 6003 17 1459 6259
refl 17
law 6261
subst 2005 17 6003 6260 6262
+ 6253 6256
= 6264 1
* 137 362
* 1 6266
* 1 362
* 5 6266
+ 1187 122
+ 6269 6270
+ 5 6271
+ 6268 6272
+ 6267 6273
+ 1 6274
= 1 6244
= 6244 1
+ 6269 1187
+ 5 6278
+ 6268 6279
+ 6267 6280
+ 1 6281
+ 6282 122
* 362 580
* 5 6284
* 17 6284
* 17 580
+ 6286 6287
+ 17 6288
+ 581 6289
+ 6285 6290
+ 5 6291
+ 6292 137
= 6293 1
+ 6281 122
+ 1 6295
+ 6291 137
+ 5 6297
= 6298 8
= 6297 1
+ 6280 122
+ 6267 6301
+ 6290 137
+ 6285 6303
+ 6285 1
= 6304 6305
= 6303 1
+ 6279 122
+ 6268 6308
+ 6289 137
+ 581 6310
+ 581 1
= 6311 6312
= 6310 1
+ 6278 122
+ 5 6315
+ 6288 137
+ 17 6317
= 6318 25
+ 6288 1
+ 6287 1
+ 6286 6321
= 6320 6322
* 580 647
* 122 6324
+ 6325 5
+ 6326 1
+ 6325 8
= 6327 6328
all 6329
spec 23 6269 1459
spec 6330 1187 6331
spec 6323 122 6332
refl 6316
law 6334
subst 6319 6315 6271 6333 6335
+ 6289 1
+ 17 6320
= 6337 6338
+ 122 8
= 169 6340
all 6341
spec 23 5 1459
spec 6342 6278 6343
spec 6339 122 6344
subst 6314 6316 6272 6336 6345
refl 6309
law 6347
subst 6313 6308 6272 6346 6348
+ 6290 1
+ 581 6337
= 6350 6351
* 17 647
+ 6353 5
+ 6354 1
+ 6353 8
= 6355 6356
all 6357
spec 23 6268 1459
spec 6358 6279 6359
spec 6352 122 6360
subst 6307 6309 6273 6349 6361
refl 6302
law 6363
subst 6306 6301 6273 6362 6364
+ 6291 1
+ 6285 6350
= 6366 6367
* 17 6324
+ 6369 5
+ 6370 1
+ 6369 8
= 6371 6372
all 6373
spec 23 6267 1459
spec 6374 6280 6375
spec 6368 122 6376
subst 6300 6302 6274 6365 6377
refl 6296
law 6379
subst 6299 6295 6274 6378 6380
+ 6292 1
+ 5 6366
= 6382 6383
spec 23 1 1459
spec 22 6281 6385
spec 6384 122 6386
subst 6294 6296 6275 6381 6387
+ 1 137
= 6244 6389
= 6243 1
+ 6266 362
+ 51 6392
* 13 6393
+ 5 17
+ 6284 580
+ 51 6396
* 6395 6397
= 6398 1
+ 6267 6268
+ 1 6400
+ 6401 6279
+ 6285 581
+ 5 6403
+ 6404 6289
= 6405 1
+ 6400 6279
+ 1 6407
+ 6403 6289
+ 5 6409
= 6410 8
+ 6403 1
+ 6285 6312
= 6412 6413
spec 6374 6268 6375
spec 6414 6279 6415
refl 6408
law 6417
subst 6411 6407 6281 6416 6418
+ 6404 1
+ 5 6412
= 6420 6421
spec 22 6400 6385
spec 6422 6279 6423
subst 6406 6408 6282 6419 6424
* 1 6393
* 5 6393
+ 6426 6427
* 5 6397
* 17 6397
+ 6429 6430
= 6431 1
+ 6401 6427
+ 6404 6430
= 6434 6420
= 6430 1
* 5 6392
+ 1989 6437
* 17 6396
+ 1990 6439
= 6440 1
+ 5 6437
+ 17 6439
= 6443 25
+ 6284 1
* 17 6445
+ 6286 70
= 6446 6447
* 122 8
+ 158 796
= 6449 6450
all 6451
spec 74 5 1459
spec 6452 6266 6453
spec 6448 362 6454
refl 6442
law 6456
subst 6444 6437 6278 6455 6457
+ 1 6439
= 6440 6459
refl 6438
law 6461
subst 6460 1989 5 2001 6462
subst 6441 6442 6279 6458 6463
* 17 226
+ 1990 70
= 6465 6466
spec 6452 51 6453
spec 6467 6392 6468
subst 6436 6438 6279 6464 6469
refl 6433
law 6471
subst 6435 6427 6279 6470 6472
+ 1 6430
= 6431 6474
= 6429 1
* 1 6392
+ 52 6477
* 5 6396
+ 1989 6479
= 6480 1
+ 1 6477
+ 5 6479
= 6483 8
* 5 6445
+ 6285 59
= 6485 6486
spec 74 1 1459
spec 73 6266 6488
spec 6487 362 6489
refl 6482
law 6491
subst 6484 6477 6400 6490 6492
+ 1 6479
= 6480 6494
spec 53 1 1459
refl 6478
law 6497
subst 6495 52 1 6496 6498
subst 6481 6482 6401 6493 6499
* 5 226
+ 1989 59
= 6501 6502
spec 73 51 6488
spec 6503 6392 6504
subst 6476 6478 6401 6500 6505
refl 6428
law 6507
subst 6475 6426 6401 6506 6508
subst 6432 6433 6402 6473 6509
* 6395 1
+ 59 70
= 6511 6512
spec 80 1 1459
spec 79 5 6514
spec 6513 6393 6515
subst 6399 6428 6402 6510 6516
subst 6399 6402 6282 6425 6517
* 13 5169
* 6395 5200
= 6520 6511
= 5200 1
+ 6392 51
+ 6396 51
= 6524 1
+ 51 362
+ 6266 6526
+ 6284 226
+ 51 6445
= 6528 6529
+ 6324 8
+ 6324 1
+ 5 6532
= 6531 6533
all 6534
spec 34 6266 1459
spec 6535 51 6536
spec 6530 362 6537
+ 362 51
+ 6266 6539
+ 580 51
+ 6284 6541
= 6542 6445
+ 1 580
= 1821 6544
spec 15 362 1459
spec 6545 51 6546
refl 6540
law 6548
subst 6543 6539 6526 6547 6549
+ 6396 1
+ 6284 1821
= 6551 6552
+ 6324 5
+ 6554 1
= 6555 6531
all 6556
spec 23 6266 1459
spec 6557 362 6558
spec 6553 51 6559
subst 6525 6540 6527 6550 6560
subst 6525 6527 6393 6538 6561
s 6392
= 1 6524
+ 6392 0
s 6565
+ 6396 0
s 6567
= 6568 203
add0 6392
law 6570
refl 6566
law 6572
subst 6569 6565 6392 6571 6573
addS 6392 0
law 6575
subst 6525 6566 6563 6574 6576
refl 6523
law 6578
subst 6564 6523 6563 6577 6579
= 5200 203
= 5199 1
+ 51 137
* 6583 362
* 6526 580
= 6585 1
+ 362 6266
spec 6545 6266 6546
+ 5910 6266
* 51 580
+ 6590 6284
+ 1 6284
= 6591 6592
spec 56 362 1459
refl 6589
law 6595
subst 6593 5910 362 6594 6596
* 6526 1
+ 55 2520
= 6598 6599
+ 51 5
* 6601 1
+ 55 59
= 6602 6603
all 6604
spec 80 51 1459
spec 6605 137 6606
spec 6600 362 6607
subst 6586 6589 6587 6597 6608
subst 6586 6587 6392 6588 6609
* 1 580
= 5199 6611
= 363 1
+ 137 51
+ 1 362
= 1806 6615
spec 15 137 1459
spec 6616 51 6617
= 1 6539
= 6539 1
+ 137 0
s 6621
+ 362 0
s 6623
= 6624 203
add0 137
law 6626
refl 6622
law 6628
subst 6625 6621 137 6627 6629
addS 137 0
law 6631
subst 6620 6622 360 6630 6632
refl 6614
law 6634
subst 6619 6614 360 6633 6635
subst 6613 6614 6583 6618 6636
refl 5168
law 6638
subst 6612 360 6583 6637 6639
subst 6582 6584 6392 6610 6640
refl 5169
law 6642
subst 6581 5168 6392 6641 6643
subst 6522 6563 6523 6580 6644
subst 6522 6523 6393 6562 6645
refl 6519
law 6647
subst 6521 5169 6393 6646 6648
= 6243 5205
spec 5757 1 5758
refl 6239
law 6652
subst 6650 8 13 6651 6653
subst 6391 6519 6394 6649 6654
subst 6391 6394 6282 6518 6655
refl 6240
law 6657
subst 6390 6239 6282 6656 6658
subst 6277 6283 6275 6388 6659
subst 6276 6240 6275 6660 6658
+ 6272 6401
+ 6287 137
+ 6286 6663
+ 17 6664
+ 6665 6404
= 6666 1
+ 6268 6271
+ 6267 6668
+ 1 6669
+ 5 6670
+ 581 6664
+ 6285 6672
+ 5 6673
+ 17 6674
= 6675 1
+ 5 6669
+ 1 6677
+ 17 6673
+ 5 6679
= 6680 8
= 6679 1
+ 5 6668
+ 6267 6683
+ 17 6672
+ 6285 6685
= 6686 6305
+ 17 6312
+ 581 25
= 6688 6689
+ 5 123
= 6340 6691
all 6692
spec 34 5 1459
spec 6693 6268 6694
spec 6690 6271 6695
refl 6684
law 6697
subst 6687 6683 6273 6696 6698
+ 17 6305
+ 6285 25
= 6700 6701
spec 6693 6267 6694
spec 6702 6668 6703
subst 6682 6684 6274 6699 6704
refl 6678
law 6706
subst 6681 6677 6274 6705 6707
spec 6693 1 6694
spec 32 6669 6709
subst 6676 6678 6275 6708 6710
+ 6271 6401
+ 5 6712
+ 6664 6404
+ 17 6714
= 6715 25
= 6714 1
+ 6268 6270
+ 6267 6718
+ 1 6719
+ 6269 6720
+ 581 6663
+ 6285 6722
+ 5 6723
+ 6286 6724
= 6725 1
+ 6269 6719
+ 1 6727
+ 6286 6723
+ 5 6729
= 6730 8
= 6729 1
+ 6269 6718
+ 6267 6733
+ 6286 6722
+ 6285 6735
= 6736 6305
+ 6286 6312
+ 6286 1
+ 581 6739
= 6738 6740
+ 6325 1
+ 5 6742
= 6328 6743
all 6744
spec 34 6269 1459
spec 6745 6268 6746
spec 6741 6270 6747
refl 6734
law 6749
subst 6737 6733 6668 6748 6750
+ 6286 6305
+ 6285 6739
= 6752 6753
spec 6745 6267 6746
spec 6754 6718 6755
subst 6732 6734 6669 6751 6756
refl 6728
law 6758
subst 6731 6727 6669 6757 6759
+ 6286 8
+ 5 6739
= 6761 6762
spec 6745 1 6746
spec 6763 6719 6764
subst 6726 6728 6670 6760 6765
+ 6270 6401
+ 6269 6767
+ 6663 6404
+ 6286 6769
= 6770 6739
= 6769 1
+ 6268 122
+ 6267 6773
+ 1 6774
+ 1187 6775
+ 581 137
+ 6285 6777
+ 5 6778
+ 6287 6779
= 6780 1
+ 1187 6774
+ 1 6782
+ 6287 6778
+ 5 6784
= 6785 8
= 6784 1
+ 1187 6773
+ 6267 6788
+ 6287 6777
+ 6285 6790
= 6791 6305
+ 6287 6312
+ 581 6321
= 6793 6794
* 122 647
+ 6796 8
+ 6796 1
+ 5 6798
= 6797 6799
all 6800
spec 34 1187 1459
spec 6801 6268 6802
spec 6795 122 6803
refl 6789
law 6805
subst 6792 6788 6718 6804 6806
+ 6287 6305
+ 6285 6321
= 6808 6809
spec 6801 6267 6802
spec 6810 6773 6811
subst 6787 6789 6719 6807 6812
refl 6783
law 6814
subst 6786 6782 6719 6813 6815
+ 6287 8
+ 5 6321
= 6817 6818
spec 6801 1 6802
spec 6819 6774 6820
subst 6781 6783 6720 6816 6821
+ 122 6401
+ 1187 6823
+ 137 6404
+ 6287 6825
= 6826 6321
= 6825 1
+ 122 6400
+ 1 6829
+ 137 6403
+ 5 6831
= 6832 8
= 6831 1
+ 122 6268
+ 6267 6835
+ 137 581
+ 6285 6837
= 6838 6305
= 138 6389
spec 15 122 1459
spec 6840 6268 6841
refl 6836
law 6843
subst 6839 6835 6773 6842 6844
+ 137 6305
+ 6285 138
= 6846 6847
+ 362 8
+ 5 1806
= 6849 6850
all 6851
spec 34 122 1459
spec 6852 6267 6853
spec 6848 6268 6854
subst 6834 6836 6774 6845 6855
refl 6830
law 6857
subst 6833 6829 6774 6856 6858
+ 137 8
+ 5 138
= 6860 6861
spec 6852 1 6853
spec 6862 6400 6863
subst 6828 6830 6775 6859 6864
refl 6824
law 6866
subst 6827 6823 6775 6865 6867
+ 6663 1
+ 6287 138
= 6869 6870
+ 6796 5
+ 6872 1
= 6873 6797
all 6874
spec 23 1187 1459
spec 6875 122 6876
spec 6871 6401 6877
subst 6772 6824 6776 6868 6878
subst 6772 6776 6720 6822 6879
refl 6768
law 6881
subst 6771 6767 6720 6880 6882
+ 6664 1
+ 6286 6869
= 6884 6885
spec 6330 6270 6331
spec 6886 6401 6887
subst 6717 6768 6721 6883 6888
subst 6717 6721 6670 6766 6889
refl 6713
law 6891
subst 6716 6712 6670 6890 6892
+ 6665 1
+ 17 6884
= 6894 6895
spec 6342 6271 6343
spec 6896 6401 6897
subst 6667 6713 6671 6893 6898
subst 6667 6671 6275 6711 6899
+ 6272 6003
+ 6665 6256
= 6902 6894
= 6256 1
* 6393 1
* 6397 5
= 6906 1
* 6392 1
+ 55 6908
* 6396 5
+ 561 6910
= 6911 1
+ 1 6908
+ 5 6910
= 6914 8
= 6910 1
* 6266 1
+ 6917 2520
* 6284 5
+ 6919 2542
= 6920 1
+ 6267 2520
+ 6285 2542
= 6923 6305
* 580 1
= 6925 6611
spec 66 362 1459
spec 6926 1 6927
refl 6922
law 6929
subst 6924 2520 6268 6928 6930
+ 1 2542
= 6920 6932
= 6919 1
* 137 6268
* 362 581
= 6936 1
* 1 137
* 6938 362
* 1187 1
* 5 2520
= 6940 6941
spec 86 1 1459
spec 85 137 6943
spec 6942 362 6944
* 1498 362
* 1813 580
= 6947 6611
= 2520 6268
spec 66 137 1459
spec 6949 1 6950
refl 6946
law 6952
subst 6948 1498 6938 6951 6953
= 1 6947
* 1813 1
* 362 59
= 6956 6957
spec 2546 1 2547
spec 6958 362 6959
subst 6955 6946 6935 6960 6953
subst 6937 6946 6939 6954 6961
subst 6937 6939 6267 6945 6962
* 137 2520
* 362 2542
= 6965 2520
refl 6964
law 6967
subst 6966 2520 6268 6928 6968
* 6284 1
* 362 6925
= 6970 6971
spec 2546 362 2547
spec 6972 1 6973
subst 6934 6964 6935 6969 6974
subst 6934 6935 6267 6963 6975
refl 6918
law 6977
subst 6933 6917 6267 6976 6978
subst 6921 6922 6400 6931 6979
* 6396 1
+ 6970 6925
= 6981 6982
* 6554 1
* 6324 1
+ 6985 59
= 6984 6986
all 6987
spec 80 6266 1459
spec 6988 362 6989
spec 6983 1 6990
subst 6916 6918 6400 6980 6991
refl 6913
law 6993
subst 6915 6908 6400 6992 6994
+ 1 6910
= 6911 6996
refl 6909
law 6998
subst 6997 55 1 2079 6999
subst 6912 6913 6401 6995 7000
* 6397 1
+ 55 6981
= 7002 7003
spec 6605 6392 6606
spec 7004 1 7005
subst 6907 6909 6401 7001 7006
= 6256 64
subst 7008 5169 6393 6646 6259
subst 6904 6905 6401 7007 7009
refl 6901
law 7011
subst 6903 6003 6401 7010 7012
+ 1 6256
= 6264 7014
= 6253 1
= 6253 6389
= 6252 1
= 6252 70
refl 6246
law 7020
subst 7019 5169 6393 6646 7021
subst 7018 6427 6279 6470 7022
refl 6247
law 7024
subst 7017 6246 6279 7023 7025
subst 7016 6308 6272 6346 7026
+ 6247 6003
refl 7028
law 7029
subst 7015 6247 6272 7027 7030
subst 6265 6901 6662 7013 7031
subst 6265 6662 6275 6900 7032
subst 6265 6275 6240 6661 7033
subst 6255 6003 17 6263 7034
subst 6245 6247 580 6251 7035
mp 6241 6242 7036
intro 7037
mp 6238 1459 7038
intro 7039
gen 7040
mp 6232 1459 7041
intro 7042
dne 7043
mp 6229 1459 7044
intro 7045
gen 7046
mp 537 6224 7047
intro 7048
dne 7049
mp 948 6218 7050
intro 7051
intro 7052
intro 7053
gen 7054
gen 7055
gen 7056
gen 7057
gen 7058
mp 958 6211 7059
intro 7060
* 1050 389
+ 122 7062
= 7063 1
* 1 3160
* 17 122
* 1 7066
* 17 1261
* 1 7068
+ 17 7066
+ 5 7070
+ 7069 7071
+ 7067 7072
+ 7065 7073
+ 64 7074
* 5 389
+ 7076 122
* 7077 360
+ 7078 17
= 1 7079
= 7079 1
+ 7069 7070
+ 7067 7082
+ 7065 7083
+ 64 7084
+ 7085 5
* 5 3431
* 5 3018
* 122 1798
* 5 7089
+ 122 3018
+ 7090 7091
+ 7088 7092
+ 7087 7093
+ 2049 7094
+ 7095 17
= 7096 1
+ 7084 5
+ 64 7098
+ 7094 17
+ 2049 7100
+ 2049 1
= 7101 7102
= 7100 1
+ 7083 5
+ 7065 7105
+ 7093 17
+ 7087 7107
+ 7087 1
= 7108 7109
= 7107 1
+ 7082 5
+ 7067 7112
+ 7092 17
+ 7088 7114
+ 7088 1
= 7115 7116
= 7114 1
+ 7070 5
+ 7069 7119
+ 7091 17
+ 7090 7121
+ 7090 1
= 7122 7123
= 7121 1
+ 5 7066
+ 17 7126
+ 122 25
+ 17 123
= 7128 7129
all 6862
spec 34 17 1459
spec 7131 5 7132
spec 7130 7066 7133
+ 7066 5
+ 17 7135
+ 3018 17
+ 122 7137
= 7138 123
+ 3018 1
+ 1 3018
= 7140 7141
spec 15 7066 1459
spec 7142 5 7143
refl 7136
law 7145
subst 7139 7135 7126 7144 7146
+ 7091 1
+ 122 7140
= 7148 7149
+ 4684 1
= 7151 6860
all 7152
spec 23 17 1459
spec 7153 7066 7154
spec 7150 5 7155
subst 7125 7136 7127 7147 7156
subst 7125 7127 7071 7134 7157
refl 7120
law 7159
subst 7124 7119 7071 7158 7160
+ 7092 1
+ 7090 7148
= 7162 7163
* 137 1585
* 17 7165
+ 7166 5
+ 7167 1
+ 7166 8
= 7168 7169
all 7170
spec 23 7069 1459
spec 7171 7070 7172
spec 7164 5 7173
subst 7118 7120 7072 7161 7174
refl 7113
law 7176
subst 7117 7112 7072 7175 7177
+ 7093 1
+ 7088 7162
= 7179 7180
* 17 6266
+ 7182 5
+ 7183 1
+ 7182 8
= 7184 7185
all 7186
spec 23 7067 1459
spec 7187 7082 7188
spec 7181 5 7189
subst 7111 7113 7073 7178 7190
refl 7106
law 7192
subst 7110 7105 7073 7191 7193
+ 7094 1
+ 7087 7179
= 7195 7196
* 17 1156
+ 7198 5
+ 7199 1
+ 7198 8
= 7200 7201
all 7202
spec 23 7065 1459
spec 7203 7083 7204
spec 7197 5 7205
subst 7104 7106 7074 7194 7206
refl 7099
law 7208
subst 7103 7098 7074 7207 7209
+ 7095 1
+ 2049 7195
= 7211 7212
+ 7135 1
+ 7066 8
= 7214 7215
all 7216
spec 23 64 1459
spec 7217 7084 7218
spec 7213 5 7219
subst 7097 7099 7075 7210 7220
= 7079 42
= 7078 1
+ 7067 17
+ 64 7224
+ 51 122
* 7225 7226
+ 7088 122
+ 2049 7228
* 7229 6583
= 7230 1
+ 64 7065
+ 7232 7083
+ 2049 7087
+ 7234 1
+ 2049 7109
= 7235 7236
spec 7217 7065 7218
spec 7237 7083 7238
* 64 7226
* 7224 7226
+ 7240 7241
* 2049 6583
* 7228 6583
+ 7243 7244
= 7245 1
+ 7232 7241
+ 7234 7244
= 7248 7235
= 7244 1
+ 7067 7069
+ 7251 7070
+ 7088 7090
+ 7253 1
+ 7088 7123
= 7254 7255
spec 7187 7069 7188
spec 7256 7070 7257
* 7067 7226
* 17 7226
+ 7259 7260
* 7088 6583
* 122 6583
+ 7262 7263
= 7264 1
+ 7251 7260
+ 7253 7263
= 7267 7254
= 7263 1
+ 1990 7066
* 122 51
+ 7271 3018
= 7272 7141
spec 53 17 1459
refl 7270
law 7275
subst 7273 1990 17 7274 7276
* 122 226
+ 7271 796
= 7278 7279
* 137 8
+ 398 1498
= 7281 7282
all 7283
spec 74 17 1459
spec 7284 51 7285
spec 7280 122 7286
subst 7269 7270 7070 7277 7287
refl 7266
law 7289
subst 7268 7260 7070 7288 7290
+ 1 7263
= 7264 7292
= 7262 1
* 7067 51
* 7067 122
+ 7295 7296
* 7088 51
* 7088 137
+ 7298 7299
= 7300 1
+ 7067 7296
+ 7088 7299
= 7303 7116
= 7299 1
* 7066 122
* 1 7306
* 3018 137
* 5 7308
= 7309 59
* 3018 1
* 122 1498
= 7311 7312
= 2530 2525
all 7314
spec 86 17 1459
spec 7315 122 7316
spec 7313 122 7317
refl 7307
law 7319
subst 7310 7306 7068 7318 7320
* 7088 1
* 5 7311
= 7322 7323
spec 85 7066 6943
spec 7324 122 7325
subst 7305 7307 7069 7321 7326
refl 7302
law 7328
subst 7304 7296 7069 7327 7329
+ 1 7299
= 7300 7331
spec 53 7067 1459
refl 7297
law 7334
subst 7332 7295 7067 7333 7335
subst 7301 7302 7251 7330 7336
* 7088 226
+ 7298 7322
= 7338 7339
* 7182 8
* 7182 5
* 7182 1
+ 7342 7343
= 7341 7344
all 7345
spec 74 7067 1459
spec 7346 51 7347
spec 7340 122 7348
subst 7294 7297 7251 7337 7349
refl 7261
law 7351
subst 7293 7259 7251 7350 7352
subst 7265 7266 7252 7291 7353
* 7228 1
+ 7322 796
= 7355 7356
* 7183 1
+ 7343 59
= 7358 7359
all 7360
spec 80 7067 1459
spec 7361 17 7362
spec 7357 7226 7363
subst 7250 7261 7252 7354 7364
subst 7250 7252 7083 7258 7365
refl 7247
law 7367
subst 7249 7241 7083 7366 7368
+ 1 7244
= 7245 7370
= 7243 1
* 64 51
* 64 122
+ 7373 7374
* 2049 51
* 2049 137
+ 7376 7377
= 7378 1
+ 64 7374
+ 2049 7377
= 7381 7102
* 2049 1
* 5 70
= 7383 7384
spec 85 5 6943
spec 7385 122 7386
refl 7380
law 7388
subst 7382 7374 7065 7387 7389
+ 1 7377
= 7378 7391
spec 53 64 1459
refl 7375
law 7394
subst 7392 7373 64 7393 7395
subst 7379 7380 7232 7390 7396
* 2049 226
+ 7376 7383
= 7398 7399
* 7066 8
* 7066 5
* 7066 1
+ 7402 7403
= 7401 7404
all 7405
spec 74 64 1459
spec 7406 51 7407
spec 7400 122 7408
subst 7372 7375 7232 7397 7409
refl 7242
law 7411
subst 7371 7240 7232 7410 7412
subst 7246 7247 7233 7369 7413
* 7229 1
+ 7383 7355
= 7415 7416
* 7135 1
+ 7403 59
= 7418 7419
all 7420
spec 80 64 1459
spec 7421 7224 7422
spec 7417 7226 7423
subst 7231 7242 7233 7414 7424
subst 7231 7233 7085 7239 7425
* 7225 238
* 7229 360
= 7428 7415
= 360 1
+ 122 51
spec 6840 51 6841
= 1 6614
= 6614 1
+ 122 0
s 7435
= 6622 203
add0 122
law 7438
refl 7436
law 7440
subst 7437 7435 122 7439 7441
addS 122 0
law 7443
subst 7434 7436 238 7442 7444
refl 7431
law 7446
subst 7433 7431 238 7445 7447
subst 7430 7431 7226 7432 7448
refl 7427
law 7450
subst 7429 238 7226 7449 7451
* 1 360
= 7078 7453
= 7077 1
+ 64 7067
+ 7456 17
+ 2049 7088
+ 7458 1
+ 2049 7116
= 7459 7460
spec 7217 7067 7218
spec 7461 17 7462
= 7077 4877
= 7076 1
* 1 7126
* 5 25
+ 2049 59
= 7467 7468
spec 73 5 6488
spec 7469 7066 7470
= 7076 59
= 389 1
= 389 42
= 1498 6938
spec 66 122 1459
spec 7475 17 7476
refl 927
law 7478
subst 7474 286 7066 7477 7479
subst 7473 7135 7126 7144 7480
refl 930
law 7482
subst 7472 927 7126 7481 7483
subst 7465 7466 7456 7471 7484
refl 931
law 7486
subst 7464 930 7456 7485 7487
subst 7455 7457 7225 7463 7488
refl 932
law 7490
subst 7454 931 7225 7489 7491
subst 7223 7427 7227 7452 7492
subst 7223 7227 7085 7426 7493
refl 933
law 7495
subst 7222 932 7085 7494 7496
subst 7081 7086 7075 7221 7497
subst 7080 933 7075 7498 7496
+ 7069 7126
+ 7067 7500
+ 7065 7501
+ 64 7502
+ 17 7503
+ 17 3018
+ 7090 7505
+ 7088 7506
+ 7087 7507
+ 2049 7508
+ 122 7509
= 7510 1
+ 17 7502
+ 64 7512
+ 122 7508
+ 2049 7514
= 7515 7102
= 7514 1
+ 17 7501
+ 7065 7518
+ 122 7507
+ 7087 7520
= 7521 7109
= 7520 1
+ 17 7500
+ 7067 7524
+ 122 7506
+ 7088 7526
= 7527 7116
= 7526 1
+ 7069 7127
+ 122 7505
+ 7090 7531
= 7532 7123
refl 7530
law 7534
subst 7533 7127 7071 7134 7535
+ 122 7123
+ 7090 123
= 7537 7538
spec 7131 7069 7132
spec 7539 7126 7540
subst 7529 7530 7072 7536 7541
refl 7525
law 7543
subst 7528 7524 7072 7542 7544
+ 122 7116
+ 7088 123
= 7546 7547
spec 7131 7067 7132
spec 7548 7500 7549
subst 7523 7525 7073 7545 7550
refl 7519
law 7552
subst 7522 7518 7073 7551 7553
+ 122 7109
+ 7087 123
= 7555 7556
spec 7131 7065 7132
spec 7557 7501 7558
subst 7517 7519 7074 7554 7559
refl 7513
law 7561
subst 7516 7512 7074 7560 7562
+ 122 7102
+ 2049 123
= 7564 7565
spec 7131 64 7132
spec 7566 7502 7567
subst 7511 7513 7075 7563 7568
= 7063 123
= 7062 1
+ 1 746
+ 51 7572
* 7573 7126
+ 5 3101
+ 51 7575
* 7576 7505
= 7577 1
+ 7065 7251
+ 64 7579
+ 7126 7580
+ 7087 7253
+ 2049 7582
+ 7505 7583
= 7584 1
+ 7069 7066
+ 7067 7586
+ 7065 7587
+ 64 7588
+ 5 7589
+ 7090 3018
+ 7088 7591
+ 7087 7592
+ 2049 7593
+ 17 7594
= 7595 1
+ 5 7588
+ 64 7597
+ 17 7593
+ 2049 7599
= 7600 7102
= 7599 1
+ 5 7587
+ 7065 7603
+ 17 7592
+ 7087 7605
= 7606 7109
= 7605 1
+ 5 7586
+ 7067 7609
+ 17 7591
+ 7088 7611
= 7612 7116
+ 17 7123
+ 7090 25
= 7614 7615
spec 6693 7069 6694
spec 7616 7066 7617
refl 7610
law 7619
subst 7613 7609 7500 7618 7620
+ 17 7116
+ 7088 25
= 7622 7623
spec 6693 7067 6694
spec 7624 7586 7625
subst 7608 7610 7501 7621 7626
refl 7604
law 7628
subst 7607 7603 7501 7627 7629
+ 17 7109
+ 7087 25
= 7631 7632
spec 6693 7065 6694
spec 7633 7587 7634
subst 7602 7604 7502 7630 7635
refl 7598
law 7637
subst 7601 7597 7502 7636 7638
+ 17 7102
+ 2049 25
= 7640 7641
spec 6693 64 6694
spec 7642 7588 7643
subst 7596 7598 7503 7639 7644
+ 7066 7580
+ 5 7646
+ 3018 7583
+ 17 7648
= 7649 25
= 7648 1
+ 7066 7579
+ 64 7652
+ 3018 7582
+ 2049 7654
= 7655 7102
= 7654 1
+ 7066 7251
+ 7065 7658
+ 3018 7253
+ 7087 7660
= 7661 7109
= 7660 1
+ 7066 7069
+ 7067 7664
+ 3018 7090
+ 7088 7666
= 7667 7116
spec 7142 7069 7143
refl 7665
law 7670
subst 7668 7664 7586 7669 7671
+ 3018 7116
+ 7088 7140
= 7673 7674
+ 6266 8
+ 6266 1
+ 5 7677
= 7676 7678
all 7679
spec 34 7066 1459
spec 7680 7067 7681
spec 7675 7069 7682
subst 7663 7665 7587 7672 7683
refl 7659
law 7685
subst 7662 7658 7587 7684 7686
+ 3018 7109
+ 7087 7140
= 7688 7689
spec 7680 7065 7681
spec 7690 7251 7691
subst 7657 7659 7588 7687 7692
refl 7653
law 7694
subst 7656 7652 7588 7693 7695
+ 3018 7102
+ 2049 7140
= 7697 7698
spec 7680 64 7681
spec 7699 7579 7700
subst 7651 7653 7589 7696 7701
refl 7647
law 7703
subst 7650 7646 7589 7702 7704
+ 7505 1
+ 17 7140
= 7706 7707
spec 6342 7066 6343
spec 7708 7580 7709
subst 7585 7647 7590 7705 7710
subst 7585 7590 7503 7645 7711
* 51 7126
* 7572 7126
+ 7713 7714
* 51 7505
* 7575 7505
+ 7716 7717
= 7718 1
+ 7126 7714
+ 7505 7717
= 7721 7706
= 7717 1
+ 7065 7069
+ 7456 7724
+ 7087 7090
+ 7458 7726
= 7727 1
+ 7067 7724
+ 64 7729
+ 7088 7726
+ 2049 7731
= 7732 7102
+ 7088 7109
+ 7087 7116
= 7734 7735
+ 7182 1
+ 5 7737
= 7185 7738
all 7739
spec 34 7067 1459
spec 7740 7065 7741
spec 7736 7069 7742
refl 7730
law 7744
subst 7733 7729 7579 7743 7745
spec 7461 7724 7462
subst 7728 7730 7580 7746 7747
* 746 7126
+ 7466 7749
* 5 7505
* 3101 7505
+ 7751 7752
= 7753 1
+ 7456 7749
+ 7458 7752
= 7756 7459
= 7752 1
* 746 5
* 746 7066
+ 7759 7760
* 3101 17
* 3101 3018
+ 7762 7763
= 7764 1
+ 7065 7760
+ 7087 7763
= 7767 7109
= 7763 1
* 122 7066
* 1 7770
* 137 3018
* 5 7772
= 7773 59
= 7772 1
* 286 122
* 388 137
= 7777 6938
refl 7776
law 7779
subst 7778 286 7066 7477 7780
= 1 7777
* 388 1
* 137 796
= 7783 7784
all 6958
spec 86 122 1459
spec 7786 17 7787
spec 7785 122 7788
subst 7782 7776 7770 7789 7780
subst 7775 7776 7306 7781 7790
subst 7775 7306 7068 7318 7791
refl 7771
law 7793
subst 7774 7770 7068 7792 7794
* 3101 1
* 5 1498
= 7796 7797
spec 85 122 6943
spec 7798 7066 7799
subst 7769 7771 7069 7795 7800
refl 7766
law 7802
subst 7768 7760 7069 7801 7803
+ 1 7763
= 7764 7805
= 7762 1
* 1 158
* 5 156
= 7809 59
spec 7475 5 7476
refl 7808
law 7812
subst 7810 158 3160 7811 7813
spec 7798 5 7799
subst 7807 7808 7065 7814 7815
refl 7761
law 7817
subst 7806 7759 7065 7816 7818
subst 7765 7766 7724 7804 7819
* 3101 25
+ 7762 7796
= 7821 7822
* 17 362
* 7824 8
* 7824 5
* 7824 1
+ 7826 7827
= 7825 7828
all 7829
spec 74 746 1459
spec 7830 5 7831
spec 7823 7066 7832
subst 7758 7761 7724 7820 7833
refl 7755
law 7835
subst 7757 7749 7724 7834 7836
+ 1 7752
= 7753 7838
refl 7750
law 7840
subst 7839 7466 7456 7471 7841
subst 7754 7755 7725 7837 7842
* 7575 1
+ 59 7796
= 7844 7845
spec 79 746 6514
spec 7846 7126 7847
subst 7723 7750 7725 7843 7848
subst 7723 7725 7580 7748 7849
refl 7720
law 7851
subst 7722 7714 7580 7850 7852
+ 1 7717
= 7718 7854
= 7716 1
* 51 7066
+ 561 7857
* 51 3018
+ 3625 7859
= 7860 1
+ 5 7857
+ 17 7859
= 7863 25
spec 56 7066 1459
refl 7862
law 7866
subst 7864 7857 7066 7865 7867
+ 1 7859
= 7860 7869
spec 56 5 1459
refl 7858
law 7872
subst 7870 561 5 7871 7873
subst 7861 7862 7126 7868 7874
* 51 25
+ 3625 55
= 7876 7877
* 51 8
+ 561 55
= 7879 7880
all 7881
spec 74 51 1459
spec 7882 5 7883
spec 7878 7066 7884
subst 7856 7858 7126 7875 7885
refl 7715
law 7887
subst 7855 7713 7126 7886 7888
subst 7719 7720 7581 7853 7889
* 7576 1
+ 55 7844
= 7891 7892
spec 6605 7572 6606
spec 7893 7126 7894
subst 7578 7715 7581 7890 7895
subst 7578 7581 7503 7712 7896
* 7573 927
* 7576 389
= 7899 7891
refl 7898
law 7901
subst 7900 927 7126 7481 7902
* 1 389
= 7062 7904
= 1050 1
+ 7572 51
+ 7575 51
= 7908 1
+ 51 746
+ 1 7910
+ 5 226
+ 51 8
= 7912 7913
spec 34 1 1459
spec 33 51 7915
spec 7914 746 7916
+ 746 51
+ 1 7918
+ 3101 51
+ 5 7920
= 7921 8
+ 3101 1
+ 1 3101
= 7923 7924
spec 15 746 1459
spec 7925 51 7926
refl 7919
law 7928
subst 7922 7918 7910 7927 7929
+ 7575 1
+ 5 7923
= 7931 7932
spec 22 746 6385
spec 7933 51 7934
subst 7909 7919 7911 7930 7935
subst 7909 7911 7573 7917 7936
s 7572
= 1 7908
+ 7572 0
s 7940
+ 7575 0
s 7942
= 7943 203
add0 7572
law 7945
refl 7941
law 7947
subst 7944 7940 7572 7946 7948
addS 7572 0
law 7950
subst 7909 7941 7938 7949 7951
refl 7907
law 7953
subst 7939 7907 7938 7952 7954
= 1050 203
= 368 1
* 7226 1
* 6583 5
= 7959 1
+ 55 796
+ 561 398
= 7962 1
+ 1 796
+ 5 398
= 7965 8
spec 7475 1 7476
refl 7964
law 7968
subst 7966 796 746 7967 7969
+ 1 398
= 7962 7971
refl 7961
law 7973
subst 7972 55 1 2079 7974
subst 7963 7964 7572 7970 7975
* 6583 1
+ 55 1498
= 7977 7978
spec 6605 122 6606
spec 7979 1 7980
subst 7960 7961 7572 7976 7981
= 368 64
refl 243
law 7984
subst 7983 238 7226 7449 7985
subst 7957 7958 7572 7982 7986
refl 926
law 7988
subst 7956 243 7572 7987 7989
subst 7906 7938 7907 7955 7990
subst 7906 7907 7573 7937 7991
refl 928
law 7993
subst 7905 926 7573 7992 7994
subst 7571 7898 7574 7903 7995
subst 7571 7574 7503 7897 7996
refl 929
law 7998
subst 7570 928 7503 7997 7999
subst 7064 7504 7075 7569 8000
subst 7064 7075 933 7499 8001
gen 8002
gen 8003
gen 8004
gen 8005
mp 938 7061 8006
intro 8007
imp 260 5784
all 8009
imp 8010 89
all 8011
imp 8012 89
imp 214 8013
all 8014
spec 8014 1 1459
spec 102 1 1459
mp 102 8016 8017
intro 8018
imp 242 5784
all 8020
imp 8021 89
all 8022
imp 8023 89
imp 335 8024
imp 8014 8025
all 8026
imp 2355 916
all 8028
imp 8029 89
all 8030
imp 8031 89
imp 107 8032
ind 8014
* 6 122
s 8035
* 8036 1
* 499 0
s 8038
= 8037 8039
imp 8040 89
all 8041
imp 8042 89
imp 2355 8043
all 8044
spec 8030 0 1459
dne 2380
intro 8047
gen 8048
mp 8045 8046 8049
intro 8050
intro 8051
mp 8033 8034 8052
spec 5720 5 5721
mp 112 8054 5723
mp 335 8055 1459
mp 214 1459 8056
= 7 360
imp 8058 89
all 8059
imp 8060 89
* 5200 17
s 8062
= 5794 8063
imp 8064 89
all 8065
imp 8066 89
imp 8061 8067
all 8068
imp 8069 89
all 8070
imp 8071 89
* 876 5
= 8073 6004
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
* 974 5
= 8080 6016
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 285 8087
imp 1797 8088
imp 5198 8089
imp 5195 8090
imp 4769 1542
imp 230 8092
all 8093
* 1069 5
s 6042
= 8095 8096
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 335 8103
imp 5325 8104
imp 8094 8105
imp 5244 8106
all 8107
= 226 647
imp 8109 89
all 8110
imp 8111 89
= 59 699
imp 8113 89
all 8114
imp 8115 89
imp 860 8116
imp 230 8117
all 8118
* 1101 5
* 4456 1
s 8121
= 8120 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 335 8129
imp 871 8130
imp 8119 8131
imp 8112 8132
all 8133
all 8134
spec 892 122 1459
spec 8135 17 8136
spec 8108 17 8137
spec 8091 5 8138
mp 856 8139 1459
mp 867 8140 1459
mp 1793 8141 1840
mp 1123 8142 1459
= 7 363
imp 8144 89
all 8145
imp 8146 89
* 6147 17
s 8148
= 6179 8149
imp 8150 89
all 8151
imp 8152 89
imp 8147 8153
all 8154
imp 8155 89
all 8156
imp 8157 89
= 7 642
imp 8159 89
all 8160
imp 8161 89
* 5469 1
* 5500 17
s 8164
= 8163 8165
imp 8166 89
all 8167
imp 8168 89
imp 8162 8169
all 8170
imp 8171 89
all 8172
imp 8173 89
* 137 8149
+ 8175 17
* 6147 8176
s 8177
= 6179 8178
imp 8179 89
all 8180
imp 8181 89
imp 8147 8182
all 8183
* 17 6004
+ 8185 1
spec 8172 8186 1459
* 1101 1
= 8188 5
imp 8189 89
all 8190
imp 8191 89
s 6256
* 5848 8193
* 122 8193
+ 8195 5
* 5200 8196
s 8197
= 1 8178
* 6147 1
s 8200
* 137 8201
+ 8202 1
* 6147 8203
s 8204
* 6149 8201
= 8205 8206
* 5500 1
s 8208
* 5 8209
+ 8210 1
* 5500 8211
s 8212
* 5500 5
s 8214
* 8215 8209
= 8213 8216
all 8217
spec 903 5200 1459
spec 8218 122 8219
spec 8207 5 8220
refl 8198
law 8222
subst 8199 8198 8194 8221 8223
imp 1847 89
* 6149 8149
= 6179 8226
imp 8227 89
all 8228
imp 8229 89
* 5500 362
s 8231
= 8188 8232
imp 8233 89
all 8234
imp 8235 89
* 8232 5
= 8188 8237
imp 8238 89
all 8239
imp 8240 89
imp 8236 8241
= 6099 17
imp 8243 89
all 8244
imp 8245 89
= 6099 69
imp 8247 89
all 8248
imp 8249 89
imp 8246 8250
all 8251
* 203 580
s 8253
spec 807 8254 1459
spec 8252 5848 8255
spec 8242 8193 8256
= 8163 8232
imp 8258 89
all 8259
imp 8260 89
imp 6176 8261
spec 8262 1 1459
spec 219 137 2106
spec 809 137 2391
mp 8147 8265 1459
mp 4603 8264 8266
mp 8225 8267 1459
mp 397 8263 8268
mp 6183 8257 8269
mp 8230 1459 8270
intro 8271
* 5500 122
s 8273
* 8232 8274
= 8163 8275
imp 8276 89
all 8277
imp 8278 89
subst 1322 1 137 1459 1994
* 642 699
s 8281
* 8282 1
= 8283 5
imp 8284 89
all 8285
imp 8286 89
* 8193 5848
= 1 8226
* 6149 1
* 1 6149
= 8290 8291
spec 66 5848 1459
spec 8292 8193 8293
refl 8194
law 8295
subst 8289 8194 8288 8294 8296
* 4426 1
= 8298 8149
imp 8299 89
all 8300
imp 8301 89
= 8283 8274
imp 8303 89
all 8304
imp 8305 89
* 8274 5
= 8283 8307
imp 8308 89
all 8309
imp 8310 89
imp 8306 8311
* 3294 1106
s 8313
* 8314 1
= 8315 17
imp 8316 89
all 8317
imp 8318 89
= 8315 69
imp 8320 89
all 8321
imp 8322 89
imp 8319 8323
all 8324
spec 807 4397 1459
spec 8325 8193 8326
spec 8312 5848 8327
* 4397 17
= 8329 8193
spec 8300 17 1459
mp 8330 8331 1459
intro 8332
mp 8302 8328 8333
subst 8287 8288 8194 8297 8334
subst 8279 137 1 8280 8335
mp 8230 1459 8336
intro 8337
mp 8225 8272 8338
intro 8339
dne 8340
subst 8192 8194 8198 8224 8341
intro 8342
gen 8343
mp 8184 8187 8344
intro 8345
mp 8174 1459 8346
intro 8347
gen 8348
mp 8076 1459 8349
intro 8350
dne 8351
mp 8158 1459 8352
intro 8353
gen 8354
mp 8079 8143 8355
intro 8356
dne 8357
mp 8072 1459 8358
intro 8359
gen 8360
mp 8012 8057 8361
intro 8362
dne 8363
intro 8364
intro 8365
gen 8366
mp 8027 8053 8367
mp 8015 8019 8368
intro 8369
intro 8370
gen 8371
gen 8372
mp 925 8008 8373
intro 8374
s 158
* 17 8376
+ 8377 5
* 122 8378
s 8379
= 8380 1
* 5 1580
* 1 8382
+ 2051 2049
+ 8383 8384
+ 51 8385
s 286
* 8387 8376
= 1 8388
= 8388 1
+ 51 2049
+ 51 2051
* 8391 8392
+ 51 7066
+ 51 3160
* 8394 8395
= 8396 1
+ 8383 2049
+ 8392 8398
* 5 7068
+ 8400 7066
+ 8395 8401
= 8402 1
+ 2051 8398
+ 51 8404
+ 3160 8401
+ 51 8406
= 8407 226
+ 8400 1
+ 3160 8409
+ 3160 1
+ 8400 8411
= 8410 8412
+ 3431 8
+ 3431 1
+ 5 8415
= 8414 8416
all 8417
spec 34 2051 1459
spec 8418 8383 8419
spec 8413 2049 8420
refl 8405
law 8422
subst 8408 8404 8385 8421 8423
+ 8395 1
+ 51 8411
= 8425 8426
+ 6601 1
= 8428 7913
all 8429
spec 23 51 1459
spec 8430 2051 8431
spec 8427 8398 8432
subst 8403 8405 8386 8424 8433
* 51 8392
* 2049 8392
+ 8435 8436
* 51 8395
* 7066 8395
+ 8438 8439
= 8440 1
+ 8392 8436
+ 8395 8439
= 8443 8425
= 8439 1
+ 2049 8383
+ 7066 1
+ 1 7066
= 8447 8448
spec 15 2049 1459
spec 8449 8383 8450
* 2049 2051
+ 7376 8452
* 7066 51
* 7066 3160
+ 8454 8455
= 8456 1
+ 2049 8452
+ 7066 8455
= 8459 8447
= 8455 1
* 1 1580
* 5 8462
* 5 1261
* 17 8464
= 8465 1
* 64 1580
spec 7385 1580 7386
* 59 1580
* 69 1261
* 1 1261
= 8470 8471
refl 8469
law 8473
subst 8472 59 64 2054 8474
= 1 8470
* 158 1
* 122 59
= 8477 8478
all 8479
spec 86 5 1459
spec 8480 1 8481
spec 84 1580 8482
subst 8476 8469 8463 8483 8474
subst 8466 8469 8467 8475 8484
subst 8466 8467 8383 8468 8485
* 17 2051
* 5 8487
* 122 3160
* 17 8489
= 8490 70
= 8489 1
* 2051 17
* 3160 1
* 5 796
= 8494 8495
spec 85 17 6943
spec 8496 17 8497
* 70 17
* 158 122
= 8500 746
= 796 746
spec 66 17 1459
spec 8502 1 8503
refl 8499
law 8505
subst 8501 70 2051 8504 8506
= 1 8500
spec 7315 1 7316
spec 8479 17 8509
subst 8508 8499 8487 8510 8506
subst 8492 8499 8493 8507 8511
subst 8492 8493 8462 8498 8512
refl 8488
law 8514
subst 8491 8487 8462 8513 8515
* 17 796
= 7403 8517
spec 8480 17 8481
spec 8518 2051 8519
subst 8461 8488 8463 8516 8520
subst 8461 8463 8383 8486 8521
refl 8458
law 8523
subst 8460 8452 8383 8522 8524
+ 1 8455
= 8456 8526
spec 53 2049 1459
refl 8453
law 8529
subst 8527 7376 2049 8528 8530
subst 8457 8458 8446 8525 8531
* 7066 226
+ 8454 7403
= 8533 8534
* 3018 8
* 3018 5
+ 8537 7311
= 8536 8538
all 8539
spec 74 2049 1459
spec 8540 51 8541
spec 8535 2051 8542
subst 8445 8453 8446 8532 8543
subst 8445 8446 8398 8451 8544
refl 8442
law 8546
subst 8444 8436 8398 8545 8547
+ 1 8439
= 8440 8549
= 8438 1
* 51 2051
+ 3130 8552
* 51 3160
+ 3130 8554
= 8555 1
+ 51 8552
+ 51 8554
= 8558 226
spec 56 2051 1459
refl 8557
law 8561
subst 8559 8552 2051 8560 8562
+ 1 8554
= 8555 8564
refl 8553
law 8566
subst 8565 3130 51 3196 8567
subst 8556 8557 8392 8563 8568
* 51 226
+ 3130 55
= 8570 8571
spec 7882 51 7883
spec 8572 2051 8573
subst 8551 8553 8392 8569 8574
refl 8437
law 8576
subst 8550 8435 8392 8575 8577
subst 8441 8442 8399 8548 8578
* 8394 1
+ 55 7403
= 8580 8581
spec 6605 2049 6606
spec 8582 8392 8583
subst 8397 8437 8399 8579 8584
subst 8397 8399 8386 8434 8585
* 8391 894
* 8394 8376
= 8588 8580
= 8376 1
+ 2051 51
+ 1 3160
= 8411 8592
spec 15 2051 1459
spec 8593 51 8594
s 2051
+ 3160 51
= 1 8597
= 8597 1
+ 2051 0
s 8600
+ 3160 0
s 8602
= 8603 203
add0 2051
law 8605
refl 8601
law 8607
subst 8604 8600 2051 8606 8608
addS 2051 0
law 8610
subst 8599 8601 8596 8609 8611
refl 8591
law 8613
subst 8598 8591 8596 8612 8614
= 8376 203
refl 894
law 8617
subst 8616 70 2051 8504 8618
subst 8590 8596 8591 8615 8619
subst 8590 8591 8392 8595 8620
refl 8587
law 8622
subst 8589 894 8392 8621 8623
* 1 8376
= 8388 8625
= 8387 1
+ 2049 51
spec 8449 51 8450
s 2049
+ 7066 51
= 1 8631
= 8631 1
+ 2049 0
s 8634
+ 7066 0
s 8636
= 8637 203
add0 2049
law 8639
refl 8635
law 8641
subst 8638 8634 2049 8640 8642
addS 2049 0
law 8644
subst 8633 8635 8630 8643 8645
refl 8628
law 8647
subst 8632 8628 8630 8646 8648
= 8387 203
spec 8502 5 8503
refl 899
law 8652
subst 8650 69 2049 8651 8653
subst 8627 8630 8628 8649 8654
subst 8627 8628 8391 8629 8655
refl 900
law 8657
subst 8626 899 8391 8656 8658
subst 8390 8587 8393 8624 8659
subst 8390 8393 8386 8586 8660
subst 8389 900 8386 8661 8658
+ 8385 51
+ 3160 7066
+ 8400 8664
+ 8665 51
= 8666 1
+ 51 8384
+ 8383 8668
+ 8400 226
+ 51 8409
= 8670 8671
* 17 7089
+ 8673 8
+ 8673 1
+ 5 8675
= 8674 8676
all 8677
spec 34 8383 1459
spec 8678 51 8679
spec 8672 8384 8680
+ 8384 51
+ 8383 8682
+ 8664 51
+ 8400 8684
= 8685 8409
= 8684 1
+ 2051 8391
+ 3160 226
= 8689 8426
spec 8418 51 8419
spec 8690 2049 8691
+ 2051 8628
+ 3160 8631
= 8694 8411
refl 8693
law 8696
subst 8695 8628 8391 8629 8697
+ 8664 1
+ 3160 8447
= 8699 8700
+ 3431 5
+ 8702 1
= 8703 8414
all 8704
spec 23 2051 1459
spec 8705 2049 8706
spec 8701 51 8707
subst 8687 8693 8688 8698 8708
subst 8687 8688 8668 8692 8709
refl 8683
law 8711
subst 8686 8682 8668 8710 8712
+ 8665 1
+ 8400 8699
= 8714 8715
+ 8673 5
+ 8717 1
= 8718 8674
all 8719
spec 23 8383 1459
spec 8720 8384 8721
spec 8716 51 8722
subst 8667 8683 8669 8713 8723
subst 8667 8669 8386 8681 8724
s 8385
= 1 8666
+ 8385 0
s 8728
+ 8665 0
s 8730
= 8731 203
add0 8385
law 8733
refl 8729
law 8735
subst 8732 8728 8385 8734 8736
addS 8385 0
law 8738
subst 8667 8729 8726 8737 8739
refl 8663
law 8741
subst 8727 8663 8726 8740 8742
= 8380 203
= 8379 1
* 1 2049
+ 8746 5
+ 1 8747
* 17 8748
* 5 7066
+ 8750 17
+ 5 8751
* 122 8752
= 8753 1
* 17 8747
+ 70 8755
* 122 8751
+ 158 8757
= 8758 1
+ 2051 8755
+ 3160 8757
= 8761 8411
= 8757 1
* 17 8746
+ 8764 69
* 122 8750
+ 8766 286
= 8767 1
+ 8383 69
+ 8400 286
= 8770 8409
refl 8769
law 8772
subst 8771 69 2049 8651 8773
+ 1 286
= 8767 8775
= 8766 1
* 17 2049
* 1 8778
* 5 7770
= 8780 59
= 7770 1
* 2049 17
spec 8518 17 8519
* 69 17
= 7776 746
refl 8785
law 8787
subst 8786 69 2049 8651 8788
= 1 7776
* 286 1
* 122 70
= 8791 8792
spec 7315 5 7316
spec 8793 17 8794
subst 8790 8785 8778 8795 8788
subst 8782 8785 8783 8789 8796
subst 8782 8783 8382 8784 8797
refl 8779
law 8799
subst 8781 8778 8382 8798 8800
* 2051 2049
spec 8496 2049 8497
* 70 2049
* 158 7066
= 8805 7067
refl 8804
law 8807
subst 8806 70 2051 8504 8808
= 1 8805
spec 8479 2049 8509
subst 8810 8804 8764 8811 8808
subst 8777 8804 8802 8809 8812
subst 8777 8802 8779 8803 8813
subst 8777 8779 8383 8801 8814
refl 8765
law 8816
subst 8776 8764 8383 8815 8817
subst 8768 8769 8398 8774 8818
+ 8750 1
* 122 8820
+ 8766 796
= 8821 8822
spec 7284 8746 7285
spec 8823 5 8824
subst 8763 8765 8398 8819 8825
refl 8760
law 8827
subst 8762 8755 8398 8826 8828
+ 1 8757
= 8758 8830
refl 8756
law 8832
subst 8831 70 2051 8504 8833
subst 8759 8760 8404 8829 8834
spec 7284 1 7285
spec 6451 8747 8836
subst 8754 8756 8404 8835 8837
subst 8754 8404 8385 8421 8838
= 8379 796
= 8378 1
+ 8747 1
+ 8751 5
= 8843 1
+ 8746 13
+ 8750 8
+ 5 8820
= 8846 8847
* 17 3018
+ 8849 8
+ 8849 1
+ 5 8851
= 8850 8852
all 8853
spec 34 8746 1459
spec 8854 1 8855
spec 8848 5 8856
+ 8746 8
+ 8750 18
= 8859 8820
refl 8858
law 8861
subst 8860 8 13 6651 8862
+ 8751 1
+ 8750 25
= 8864 8865
+ 8849 5
+ 8867 1
= 8868 8850
all 8869
spec 23 8746 1459
spec 8870 5 8871
spec 8866 1 8872
subst 8844 8858 8845 8863 8873
subst 8844 8845 8748 8857 8874
= 8378 13
= 8377 1
* 5 8392
* 17 8395
= 8879 1
+ 5 8746
spec 5757 8746 5758
* 5 2051
+ 1989 8883
* 17 3160
+ 1990 8885
= 8886 1
+ 5 8883
+ 17 8885
= 8889 25
= 8885 1
* 64 17
spec 7385 17 7386
* 59 17
* 69 122
= 8895 746
refl 8894
law 8897
subst 8896 59 64 2054 8898
= 1 8895
spec 84 17 8482
subst 8900 8894 8883 8901 8898
subst 8891 8894 8892 8899 8902
subst 8891 8892 8746 8893 8903
refl 8888
law 8905
subst 8890 8883 8746 8904 8906
+ 1 8885
= 8886 8908
refl 8884
law 8910
subst 8909 1989 5 2001 8911
subst 8887 8888 8881 8907 8912
spec 6467 2051 6468
subst 8880 8884 8881 8913 8914
subst 8880 8881 8747 8882 8915
= 8377 70
refl 895
law 8918
subst 8917 894 8392 8621 8919
subst 8877 8878 8747 8916 8920
refl 896
law 8922
subst 8876 895 8747 8921 8923
subst 8841 8842 8748 8875 8924
refl 897
law 8926
subst 8840 896 8748 8925 8927
subst 8745 8749 8385 8839 8928
refl 898
law 8930
subst 8744 897 8385 8929 8931
subst 8381 8726 8663 8743 8932
subst 8381 8663 8386 8725 8933
subst 8381 8386 900 8662 8934
gen 8935
gen 8936
gen 8937
mp 904 8375 8938
intro 8939
* 3732 5
* 4397 1
s 8942
= 8941 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
= 58 362
imp 8951 89
all 8952
spec 5197 203 1459
spec 236 1 1459
mp 236 8954 8955
= 123 137
imp 8957 89
all 8958
imp 8959 89
imp 1020 196
imp 5075 8961
spec 2373 17 2374
spec 8962 122 8963
+ 203 5
= 8965 17
spec 258 5 1459
+ 6 17
= 8968 1
+ 51 13
+ 178 5
= 1 8971
= 8971 1
+ 51 17
+ 8974 5
= 8975 1
+ 51 18
= 8977 226
refl 7913
law 8979
subst 8978 8 13 6651 8980
+ 8974 1
+ 51 25
= 8982 8983
spec 8430 5 8431
spec 8984 1 8985
subst 8976 7913 8970 8981 8986
= 8971 13
= 178 1
+ 5 51
spec 5757 51 5758
+ 17 51
= 1 8992
= 8992 1
+ 5 0
s 8995
+ 17 0
s 8997
= 8998 203
add0 5
law 9000
refl 8996
law 9002
subst 8999 8995 5 9001 9003
addS 5 0
law 9005
subst 8994 8996 6 9004 9006
refl 8990
law 9008
subst 8993 8990 6 9007 9009
subst 8989 8990 6601 8991 9010
refl 7
law 9012
subst 8988 6 6601 9011 9013
subst 8973 8428 8970 8987 9014
subst 8972 7 8970 9015 9013
+ 226 5
spec 8430 1 8431
spec 8429 5 9018
= 8968 42
= 6 1
spec 15 1 1459
spec 14 51 9022
= 1 8990
= 8990 1
s 3205
= 8996 203
add0 1
law 9028
refl 9026
law 9030
subst 9027 3205 1 9029 9031
addS 1 0
law 9033
subst 9025 9026 203 9032 9034
refl 3223
law 9036
subst 9024 3223 203 9035 9037
subst 9021 3223 226 9023 9038
refl 8965
law 9040
subst 9020 203 226 9039 9041
subst 8969 9017 8970 9019 9042
subst 8969 8970 7 9016 9043
subst 8969 7 17 1459 9044
mp 8966 8967 9045
intro 9046
mp 260 8964 9047
mp 8960 9048 1459
mp 285 8956 9049
* 5347 5
s 8298
= 9051 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
* 3732 1
* 3731 3731
* 3731 9061
s 9062
= 9060 9063
imp 9064 89
all 9065
= 226 3731
imp 9067 89
all 9068
imp 9069 89
spec 844 872 1459
= 226 368
imp 9072 89
all 9073
imp 9074 89
imp 230 9075
imp 5950 9076
spec 794 178 1459
spec 9077 362 9078
mp 5946 9079 5981
mp 5244 9080 1459
mp 9070 9071 9081
* 363 699
s 9083
* 9084 5
s 8283
= 9085 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
* 360 17
* 360 5346
* 9094 9095
+ 9096 5
* 5347 9097
= 9098 9052
imp 9099 89
all 9100
imp 9101 89
* 238 5
* 238 3731
* 9103 9104
+ 9105 1
spec 9091 9106 1459
* 3732 9106
* 4397 9105
s 9109
= 9108 9110
spec 9100 9105 1459
= 9098 1
* 3732 9105
+ 9114 9060
* 5347 9096
+ 9116 9051
= 9117 1
+ 9114 9063
* 5346 5346
* 5346 9120
s 9121
+ 9116 9122
= 9123 1
* 973 9105
s 9125
+ 9114 9126
* 4310 9096
s 9128
+ 9116 9129
= 9130 1
+ 3732 973
* 9132 9105
s 9133
+ 5347 4310
* 9135 9096
s 9136
* 1 9096
s 9138
= 9137 9139
= 1 4426
= 4426 1
+ 238 178
* 9143 580
s 9144
+ 360 238
* 9146 647
s 9147
= 9148 1
+ 3731 973
s 9150
= 1 9135
+ 5347 1
+ 5346 1
s 9154
= 9153 9155
spec 11 3731 1459
spec 9156 973 9157
refl 9132
law 9159
subst 9152 9132 9151 9158 9160
= 9148 203
* 9146 1
+ 371 243
= 9163 9164
+ 363 5
* 9166 1
* 363 1
+ 9168 59
= 9167 9169
all 9170
spec 80 238 1459
spec 9171 178 9172
spec 9165 580 9173
refl 9145
law 9175
subst 9162 9144 9150 9174 9176
subst 9149 9151 9132 9161 9177
* 1 647
s 9179
= 4426 9180
+ 238 17
s 9182
= 1 9146
addS 238 17
law 9185
refl 9143
law 9187
subst 9184 9143 9183 9186 9188
= 363 203
+ 360 122
= 1 9191
refl 9182
law 9193
subst 9192 9182 137 1459 9194
refl 360
law 9196
subst 9190 137 9182 9195 9197
subst 6613 9183 9143 9189 9198
refl 4397
law 9200
subst 9181 360 9143 9199 9201
subst 9142 9145 9132 9178 9202
subst 9141 4397 9132 9203 9201
refl 9134
law 9205
subst 9140 9132 4397 9204 9206
+ 9114 9125
s 9208
+ 9116 9128
s 9210
= 9211 203
= 1 9136
* 9135 1
* 5347 1
* 4310 1
+ 9215 9216
= 9214 9217
+ 9084 5
* 9219 1
* 9084 1
+ 9221 59
= 9220 9222
all 9223
spec 80 3732 1459
spec 9224 973 9225
spec 9218 9105 9226
refl 9133
law 9228
subst 9213 9133 9208 9227 9229
refl 9209
law 9231
subst 9212 9208 9133 9230 9232
addS 9114 9125
law 9234
subst 9131 9209 9134 9233 9235
subst 9131 9134 9110 9207 9236
+ 9116 203
= 9123 9238
= 1 9128
= 9128 1
* 178 9103
* 580 9104
* 9242 9243
* 647 9095
* 1 9245
= 9246 9121
* 238 9094
= 1 9248
= 9248 1
* 178 5
* 238 9251
* 238 17
* 360 9253
= 9254 371
refl 9252
law 9256
subst 9255 9251 580 1459 9257
+ 8750 3160
+ 2049 9259
+ 5 9260
= 1 9254
= 9254 1
+ 5 2049
* 7226 9264
* 6583 7070
= 9266 1
+ 9264 9259
+ 7070 1
+ 17 8447
= 9269 9270
spec 6342 2049 6343
spec 9271 9259 9272
* 51 9264
* 122 9264
+ 9274 9275
* 51 7070
* 137 7070
+ 9277 9278
= 9279 1
+ 9264 9275
+ 7070 9278
= 9282 9269
= 9278 1
+ 3160 8750
+ 1 3431
= 8415 9286
spec 15 3160 1459
spec 9287 8750 9288
* 122 2049
+ 158 9290
* 137 7066
+ 156 9292
= 9293 1
+ 3160 9290
+ 3431 9292
= 9296 8415
= 9292 1
* 5 286
* 17 388
= 9300 70
refl 9299
law 9302
subst 9301 286 7066 7477 9303
* 3160 17
* 3431 1
* 17 1498
= 9306 9307
spec 8480 122 8481
spec 9308 17 9309
* 158 17
* 156 122
= 9312 746
refl 9311
law 9314
subst 9313 158 3160 7811 9315
= 1 9312
* 156 1
* 137 70
= 9318 9319
spec 7786 5 7787
spec 9320 17 9321
subst 9317 9311 9290 9322 9315
subst 9298 9311 9305 9316 9323
subst 9298 9305 9299 9310 9324
subst 9298 9299 8750 9304 9325
refl 9295
law 9327
subst 9297 9290 8750 9326 9328
+ 1 9292
= 9293 9330
refl 9291
law 9332
subst 9331 158 3160 7811 9333
subst 9294 9295 9285 9329 9334
* 137 25
+ 156 1498
= 9336 9337
* 362 8
+ 1813 2520
= 9339 9340
all 9341
spec 74 122 1459
spec 9342 5 9343
spec 9338 2049 9344
subst 9284 9291 9285 9335 9345
subst 9284 9285 9259 9289 9346
refl 9281
law 9348
subst 9283 9275 9259 9347 9349
+ 1 9278
= 9279 9351
= 9277 1
* 51 2049
+ 561 9354
+ 3625 7857
= 9356 1
+ 5 9354
+ 17 7857
= 9359 25
spec 56 2049 1459
refl 9358
law 9362
subst 9360 9354 2049 9361 9363
+ 1 7857
= 9356 9365
refl 9355
law 9367
subst 9366 561 5 7871 9368
subst 9357 9358 9264 9364 9369
spec 7878 2049 7884
subst 9353 9355 9264 9370 9371
refl 9276
law 9373
subst 9352 9274 9264 9372 9374
subst 9280 9281 9268 9350 9375
spec 7979 9264 7980
subst 9267 9276 9268 9376 9377
subst 9267 9268 9261 9273 9378
* 7226 9251
* 6583 9253
= 9381 7977
= 9253 1
* 8974 5
* 7226 17
= 9385 1
+ 561 69
+ 3625 286
= 9388 1
+ 5 69
+ 17 286
= 9391 25
refl 9390
law 9393
subst 9392 69 2049 8651 9394
= 9388 8775
refl 9387
law 9397
subst 9396 561 5 7871 9398
subst 9389 9390 9264 9395 9399
= 7958 7961
spec 6605 17 6606
spec 9401 5 9402
subst 9386 9387 9264 9400 9403
= 9253 2051
= 238 1
spec 4878 51 4879
= 1 7431
= 7431 1
= 7436 203
add0 17
law 9411
refl 8998
law 9413
subst 9410 8997 17 9412 9414
addS 17 0
law 9416
subst 9409 8998 178 9415 9417
refl 8992
law 9419
subst 9408 8992 178 9418 9420
subst 9406 8992 8974 9407 9421
refl 9251
law 9423
subst 9405 178 8974 9422 9424
subst 9383 9384 9264 9404 9425
refl 9380
law 9427
subst 9382 9251 9264 9426 9428
* 1 9253
= 9254 9430
subst 9431 238 7226 7449 9257
subst 9263 9380 9265 9429 9432
subst 9263 9265 9261 9379 9433
subst 9262 9252 9261 9434 9257
+ 5 3160
* 8974 9436
+ 17 3431
* 7226 9438
= 9439 1
+ 2049 8750
+ 9436 9441
+ 7066 8849
+ 9438 9443
= 9444 1
+ 3160 9441
+ 5 9446
+ 3431 9443
+ 17 9448
= 9449 25
= 9448 1
+ 2049 9285
+ 3431 8849
+ 7066 9453
= 9454 8447
refl 9452
law 9456
subst 9455 9285 9259 9289 9457
+ 3431 8447
+ 7066 8415
= 9459 9460
+ 1156 8
+ 1156 1
+ 5 9463
= 9462 9464
all 9465
spec 34 3160 1459
spec 9466 2049 9467
spec 9461 8750 9468
subst 9451 9452 9260 9458 9469
refl 9447
law 9471
subst 9450 9446 9260 9470 9472
+ 9438 1
+ 17 8415
= 9474 9475
spec 6342 3160 6343
spec 9476 9441 9477
subst 9445 9447 9261 9473 9478
* 51 9436
* 17 9436
+ 9480 9481
* 51 9438
* 122 9438
+ 9483 9484
= 9485 1
+ 9436 9481
+ 9438 9484
= 9488 9474
= 9484 1
+ 69 8885
* 122 3431
+ 286 9492
= 9493 1
+ 2049 8885
+ 7066 9492
= 9496 8447
= 9492 1
* 2049 122
spec 8518 122 8519
* 286 137
= 9501 6938
refl 8895
law 9503
subst 9502 69 2049 8651 9504
= 1 9501
spec 8793 122 8794
subst 9506 8895 8885 9507 9504
subst 9498 8895 9499 9505 9508
subst 9498 9499 8750 9500 9509
refl 9495
law 9511
subst 9497 8885 8750 9510 9512
+ 1 9492
= 9493 9514
refl 9491
law 9516
subst 9515 69 2049 8651 9517
subst 9494 9495 9441 9513 9518
* 122 25
+ 286 796
= 9520 9521
spec 7284 5 7285
spec 9522 3160 9523
subst 9490 9491 9441 9519 9524
refl 9487
law 9526
subst 9489 9481 9441 9525 9527
+ 1 9484
= 9485 9529
= 9483 1
+ 561 8554
* 51 3431
+ 3625 9533
= 9534 1
+ 5 8554
+ 17 9533
= 9537 25
spec 56 3160 1459
refl 9536
law 9540
subst 9538 8554 3160 9539 9541
+ 1 9533
= 9534 9543
refl 9532
law 9545
subst 9544 561 5 7871 9546
subst 9535 9536 9436 9542 9547
spec 7878 3160 7884
subst 9531 9532 9436 9548 9549
refl 9482
law 9551
subst 9530 9480 9436 9550 9552
subst 9486 9487 9442 9528 9553
spec 9401 9436 9402
subst 9440 9482 9442 9554 9555
subst 9440 9442 9261 9479 9556
* 8974 9103
* 7226 9094
= 9559 7958
= 9094 1
* 7226 5
* 6583 17
= 9563 1
+ 561 158
+ 3625 156
= 9566 1
+ 5 158
+ 17 156
= 9569 25
refl 9568
law 9571
subst 9570 158 3160 7811 9572
+ 1 156
= 9566 9574
refl 9565
law 9576
subst 9575 561 5 7871 9577
subst 9567 9568 9436 9573 9578
spec 7979 5 7980
subst 9564 9565 9436 9579 9580
= 9094 2051
refl 9103
law 9583
subst 9582 238 7226 7449 9584
subst 9561 9562 9436 9581 9585
refl 9558
law 9587
subst 9560 9103 9436 9586 9588
* 1 9094
= 9248 9590
refl 9242
law 9592
subst 9591 178 8974 9422 9593
subst 9250 9558 9437 9589 9594
subst 9250 9437 9261 9557 9595
subst 9250 9261 9252 9435 9596
subst 9250 9252 3731 9258 9597
subst 9249 9242 3731 9598 9593
* 5346 1
= 9600 9121
= 1 9245
= 9245 1
* 580 238
* 9604 3731
* 647 360
* 9606 5346
* 1 5346
= 9607 9608
* 647 1
= 9610 9179
spec 66 580 1459
spec 9611 238 9612
refl 9605
law 9614
subst 9609 9604 3731 9613 9615
= 1 9607
* 9606 1
* 647 371
= 9618 9619
* 699 5
* 9621 1
* 699 59
= 9622 9623
all 9624
spec 86 580 1459
spec 9625 238 9626
spec 9620 3731 9627
subst 9617 9605 9243 9628 9615
subst 9603 9605 9061 9616 9629
refl 9243
law 9631
subst 9602 9243 9061 9630 9632
refl 9062
law 9634
subst 9601 9061 9243 9633 9635
subst 9247 3731 9242 9599 9636
* 9094 1
* 4310 9638
* 9248 9610
= 9639 9640
* 4356 59
* 699 1
* 368 9643
= 9642 9644
all 9645
* 363 17
* 9647 59
* 719 70
= 9648 9649
all 9650
all 9651
spec 851 178 1459
spec 9652 580 9653
spec 9646 9103 9654
spec 9641 9104 9655
subst 9241 9244 9062 9637 9656
refl 9125
law 9658
subst 9240 9125 9062 9657 9659
refl 9119
law 9661
subst 9239 9062 9125 9660 9662
subst 9124 9127 9110 9237 9663
+ 9116 1
= 9117 9665
refl 9115
law 9667
subst 9666 9060 9063 1459 9668
subst 9118 9119 9110 9664 9669
+ 9096 1
* 5347 9671
+ 9116 9215
= 9672 9673
* 9084 8
+ 9085 9221
= 9675 9676
all 9677
spec 74 3732 1459
spec 9678 9105 9679
spec 9674 1 9680
subst 9113 9115 9110 9670 9681
mp 9111 9112 9682
intro 9683
mp 9102 9107 9684
intro 9685
mp 9093 1459 9686
intro 9687
gen 9688
mp 9066 9082 9689
intro 9690
dne 9691
mp 9059 1459 9692
intro 9693
gen 9694
mp 8953 9050 9695
intro 9696
dne 9697
mp 8950 1459 9698
intro 9699
gen 9700
mp 334 1459 9701
intro 9702
dne 9703
intro 9704
intro 9705
intro 9706
intro 9707
gen 9708
gen 9709
gen 9710
gen 9711
mp 893 8940 9712
intro 9713
* 388 69
= 9715 1
* 122 83
* 122 69
* 137 9718
= 9719 1
* 122 7384
* 156 158
= 1 9722
spec 9320 70 9321
refl 847
law 9725
subst 9723 847 9721 9724 9726
= 9719 1498
= 9718 1
* 17 158
= 1 9730
= 9730 1
= 9730 70
refl 7384
law 9734
subst 9733 70 2051 8504 9735
subst 9732 8883 8746 8904 9736
subst 9731 7384 8746 9737 9735
* 17 64
= 9290 1
* 1 69
= 9299 59
refl 9741
law 9743
subst 9742 69 2049 8651 9744
* 2051 5
spec 8496 5 8497
* 70 5
= 9311 2051
refl 9748
law 9750
subst 9749 70 2051 8504 9751
= 1 9311
spec 8479 5 8509
subst 9753 9748 9739 9754 9751
subst 9740 9748 9746 9752 9755
subst 9740 9746 9741 9747 9756
subst 9740 9741 8746 9745 9757
= 9718 796
refl 83
law 9760
subst 9759 59 64 2054 9761
subst 9729 9739 8746 9758 9762
subst 9729 8746 7384 9738 9763
refl 9717
law 9765
subst 9728 83 7384 9764 9766
subst 9720 9721 847 9727 9767
spec 7785 59 7788
subst 9716 9717 847 9768 9769
gen 9770
gen 9771
gen 9772
gen 9773
mp 852 9714 9774
intro 9775
spec 231 1 1459
mp 230 9777 1459
* 178 1
* 17 1580
s 9780
= 9779 9781
imp 9782 89
all 9783
imp 9784 89
s 59
* 6 9786
= 9787 839
spec 9783 9786 1459
s 64
* 203 9790
* 1 1
* 1 9792
s 9793
= 9791 9794
subst 1581 5 203 1459 1788
* 6 5
s 9797
* 3984 9798
= 9799 1
+ 9792 9793
+ 9792 9801
+ 9792 9802
+ 1 9803
+ 1 9804
+ 1 9805
+ 51 9806
+ 51 9807
* 203 203
* 203 9809
s 9810
* 6 6
* 6 9812
s 9813
= 1 9814
= 9814 1
+ 9807 51
+ 837 838
+ 837 9818
+ 837 9819
+ 5 9820
+ 5 9821
+ 5 9822
+ 51 9823
+ 9824 51
= 9825 1
+ 9806 51
+ 51 9827
+ 9823 51
+ 51 9829
= 9830 226
= 9829 1
+ 51 9805
+ 1 9833
spec 7914 9805 7916
+ 9805 51
+ 1 9836
+ 9822 51
+ 5 9838
= 9839 8
= 9838 1
+ 51 9804
+ 1 9842
spec 7914 9804 7916
+ 9804 51
+ 1 9845
+ 9821 51
+ 5 9847
= 9848 8
= 9847 1
+ 51 9803
+ 1 9851
spec 7914 9803 7916
+ 9803 51
+ 1 9854
+ 9820 51
+ 5 9856
= 9857 8
= 9856 1
+ 51 9802
+ 9792 9860
+ 837 226
+ 837 1
+ 51 9863
= 9862 9864
+ 1580 8
+ 1580 1
+ 5 9867
= 9866 9868
all 9869
spec 34 9792 1459
spec 9870 51 9871
spec 9865 9802 9872
+ 9802 51
+ 9792 9874
+ 9819 51
+ 837 9876
= 9877 9863
= 9876 1
+ 51 9801
+ 9792 9880
spec 9865 9801 9872
+ 9801 51
+ 9792 9883
+ 9818 51
+ 837 9885
= 9886 9863
= 9885 1
+ 51 9793
+ 9792 9889
spec 9865 9793 9872
+ 9793 51
+ 9792 9892
+ 838 51
+ 837 9894
= 9895 9863
+ 838 1
+ 1 838
= 9897 9898
spec 15 9793 1459
spec 9899 51 9900
refl 9893
law 9902
subst 9896 9892 9889 9901 9903
+ 9818 1
+ 837 9897
= 9905 9906
+ 1580 5
+ 9908 1
= 9909 9866
all 9910
spec 23 9792 1459
spec 9911 9793 9912
spec 9907 51 9913
subst 9888 9893 9890 9904 9914
subst 9888 9890 9880 9891 9915
refl 9884
law 9917
subst 9887 9883 9880 9916 9918
+ 9819 1
+ 837 9905
= 9920 9921
spec 9911 9801 9912
spec 9922 51 9923
subst 9879 9884 9881 9919 9924
subst 9879 9881 9860 9882 9925
refl 9875
law 9927
subst 9878 9874 9860 9926 9928
+ 9820 1
+ 837 9920
= 9930 9931
spec 9911 9802 9912
spec 9932 51 9933
subst 9859 9875 9861 9929 9934
subst 9859 9861 9851 9873 9935
refl 9855
law 9937
subst 9858 9854 9851 9936 9938
+ 9821 1
+ 5 9930
= 9940 9941
spec 22 9803 6385
spec 9942 51 9943
subst 9850 9855 9852 9939 9944
subst 9850 9852 9842 9853 9945
refl 9846
law 9947
subst 9849 9845 9842 9946 9948
+ 9822 1
+ 5 9940
= 9950 9951
spec 22 9804 6385
spec 9952 51 9953
subst 9841 9846 9843 9949 9954
subst 9841 9843 9833 9844 9955
refl 9837
law 9957
subst 9840 9836 9833 9956 9958
+ 9823 1
+ 5 9950
= 9960 9961
spec 22 9805 6385
spec 9962 51 9963
subst 9832 9837 9834 9959 9964
subst 9832 9834 9807 9835 9965
refl 9828
law 9967
subst 9831 9827 9807 9966 9968
+ 9824 1
+ 51 9960
= 9970 9971
spec 8430 9806 8431
spec 9972 51 9973
subst 9826 9828 9808 9969 9974
s 9807
= 1 9825
+ 9807 0
s 9978
+ 9824 0
s 9980
= 9981 203
add0 9807
law 9983
refl 9979
law 9985
subst 9982 9978 9807 9984 9986
addS 9807 0
law 9988
subst 9826 9979 9976 9987 9989
refl 9817
law 9991
subst 9977 9817 9976 9990 9992
= 9814 203
= 9813 1
+ 1 9792
+ 1 9996
+ 51 9997
* 226 9998
+ 5 837
+ 5 10000
+ 51 10001
* 6601 10002
= 10003 1
+ 1 9802
+ 9998 10005
+ 5 9819
+ 10002 10007
= 10008 1
+ 9997 10005
+ 51 10010
+ 10001 10007
+ 51 10012
= 10013 226
= 10012 1
+ 9996 10005
+ 1 10016
+ 10000 10007
+ 5 10018
= 10019 8
= 10018 1
+ 9792 10005
+ 1 10022
+ 837 10007
+ 5 10024
= 10025 8
+ 837 8
+ 5 9863
= 10027 10028
spec 9870 1 9871
spec 10029 9802 10030
refl 10023
law 10032
subst 10026 10022 9804 10031 10033
+ 10000 1
= 10035 10028
spec 22 9792 6385
spec 10036 10005 10037
subst 10021 10023 9805 10034 10038
refl 10017
law 10040
subst 10020 10016 9805 10039 10041
+ 10001 1
+ 5 10035
= 10043 10044
spec 22 9996 6385
spec 10045 10005 10046
subst 10015 10017 9806 10042 10047
refl 10011
law 10049
subst 10014 10010 9806 10048 10050
+ 10002 1
+ 51 10043
= 10052 10053
spec 8430 9997 8431
spec 10054 10005 10055
subst 10009 10011 9807 10051 10056
* 51 9998
* 1 9998
+ 10058 10059
* 51 10002
* 5 10002
+ 10061 10062
= 10063 1
+ 9998 10059
+ 10002 10062
= 10066 10052
= 10062 1
* 1 9997
+ 52 10069
* 5 10001
+ 1989 10071
= 10072 1
+ 1 10069
+ 5 10071
= 10075 8
= 10071 1
* 1 9996
+ 9792 10078
* 5 10000
+ 837 10080
= 10081 9863
* 5 8
+ 837 59
= 10083 10084
spec 73 1 6488
spec 10085 9792 10086
refl 10079
law 10088
subst 10082 10078 9801 10087 10089
spec 10085 9996 10086
subst 10077 10079 9802 10090 10091
refl 10074
law 10093
subst 10076 10069 9802 10092 10094
+ 1 10071
= 10072 10096
refl 10070
law 10098
subst 10097 52 1 6496 10099
subst 10073 10074 10005 10095 10100
spec 6503 9997 6504
subst 10068 10070 10005 10101 10102
refl 10065
law 10104
subst 10067 10059 10005 10103 10105
+ 1 10062
= 10063 10107
= 10061 1
* 51 9997
+ 3130 10110
* 51 10001
+ 3130 10112
= 10113 1
+ 51 10110
+ 51 10112
= 10116 226
= 10112 1
* 51 9996
+ 55 10119
* 51 10000
+ 561 10121
= 10122 1
+ 1 10119
+ 5 10121
= 10125 8
= 10121 1
* 51 9792
+ 55 10128
* 51 837
+ 561 10130
= 10131 1
+ 1 10128
+ 5 10130
= 10134 8
spec 56 9792 1459
refl 10133
law 10137
subst 10135 10128 9792 10136 10138
+ 1 10130
= 10131 10140
refl 10129
law 10142
subst 10141 55 1 2079 10143
subst 10132 10133 9996 10139 10144
spec 7882 1 7883
spec 7881 9792 10146
subst 10127 10129 9996 10145 10147
refl 10124
law 10149
subst 10126 10119 9996 10148 10150
+ 1 10121
= 10122 10152
refl 10120
law 10154
subst 10153 55 1 2079 10155
subst 10123 10124 9997 10151 10156
spec 7881 9996 10146
subst 10118 10120 9997 10157 10158
refl 10115
law 10160
subst 10117 10110 9997 10159 10161
+ 1 10112
= 10113 10163
refl 10111
law 10165
subst 10164 3130 51 3196 10166
subst 10114 10115 9998 10162 10167
spec 8572 9997 8573
subst 10109 10111 9998 10168 10169
refl 10060
law 10171
subst 10108 10058 9998 10170 10172
subst 10064 10065 10006 10106 10173
spec 6605 1 6606
spec 6604 9998 10175
subst 10004 10060 10006 10174 10176
subst 10004 10006 9807 10057 10177
* 226 9809
* 6601 9812
= 10180 6602
= 9812 1
* 226 226
* 6601 6601
= 10184 1
+ 226 9996
spec 8429 9996 9018
* 1 226
+ 8570 10188
* 51 6601
* 5 6601
+ 10190 10191
= 10192 1
+ 226 10188
+ 6601 10191
= 10195 8428
= 10191 1
+ 52 9792
+ 1989 837
+ 1 837
= 10199 10200
refl 10198
law 10202
subst 10201 52 1 6496 10203
spec 6503 1 6504
subst 10197 10198 9996 10204 10205
refl 10194
law 10207
subst 10196 10188 9996 10206 10208
+ 1 10191
= 10192 10210
= 10190 1
+ 3130 561
= 10213 1
+ 51 55
+ 51 561
= 10216 226
refl 10215
law 10218
subst 10217 55 1 2079 10219
+ 1 561
= 10213 10221
refl 8571
law 10223
subst 10222 3130 51 3196 10224
subst 10214 10215 226 10220 10225
spec 8572 1 8573
subst 10212 8571 226 10226 10227
refl 10189
law 10229
subst 10211 8570 226 10228 10230
subst 10193 10194 10186 10209 10231
spec 6604 226 10175
subst 10185 10189 10186 10232 10233
subst 10185 10186 9998 10187 10234
* 226 203
* 6601 6
= 10237 6602
refl 10236
law 10239
subst 10238 203 226 9039 10240
* 1 6
= 9812 10242
refl 9809
law 10244
subst 10243 203 226 9039 10245
subst 10182 10236 10183 10241 10246
subst 10182 10183 9998 10235 10247
refl 10179
law 10249
subst 10181 9809 9998 10248 10250
* 1 9812
= 9813 10252
refl 9810
law 10254
subst 10253 203 226 9039 10255
subst 9995 10179 9999 10251 10256
subst 9995 9999 9807 10178 10257
refl 9811
law 10259
subst 9994 9810 9807 10258 10260
subst 9816 9976 9817 9993 10261
subst 9816 9817 9808 9975 10262
subst 9815 9811 9808 10263 10260
+ 51 226
+ 51 9996
* 10265 10266
+ 51 6601
+ 51 10000
* 10268 10269
= 10270 1
+ 1 10005
+ 51 10272
+ 10266 10273
+ 5 10007
+ 51 10275
+ 10269 10276
= 10277 1
+ 9996 10273
+ 51 10279
+ 10000 10276
+ 51 10281
= 10282 226
= 10281 1
+ 9792 10273
+ 1 10285
+ 837 10276
+ 5 10287
= 10288 8
= 10287 1
+ 9792 10272
+ 51 10291
+ 837 10275
+ 51 10293
= 10294 226
= 10293 1
spec 10029 10005 10030
subst 10296 10023 9805 10034 10297
refl 10292
law 10299
subst 10295 10291 9805 10298 10300
spec 9865 10272 9872
subst 10290 10292 9833 10301 10302
refl 10286
law 10304
subst 10289 10285 9833 10303 10305
spec 10036 10273 10037
subst 10284 10286 9834 10306 10307
subst 10284 9834 9807 9835 10308
refl 10280
law 10310
subst 10283 10279 9807 10309 10311
+ 10269 1
+ 51 10035
= 10313 10314
spec 8430 9996 8431
spec 10315 10273 10316
subst 10278 10280 9808 10312 10317
* 51 10266
* 226 10266
+ 10319 10320
* 51 10269
* 6601 10269
+ 10322 10323
= 10324 1
+ 10266 10320
+ 10269 10323
= 10327 10313
= 10323 1
+ 1 9801
+ 10266 10330
+ 5 9818
+ 10269 10332
= 10333 1
+ 9996 10330
+ 51 10335
+ 10000 10332
+ 51 10337
= 10338 226
= 10337 1
+ 9792 10330
+ 1 10341
+ 837 10332
+ 5 10343
= 10344 8
spec 10029 9801 10030
refl 10342
law 10347
subst 10345 10341 10005 10346 10348
spec 10036 10330 10037
subst 10340 10342 10272 10349 10350
refl 10336
law 10352
subst 10339 10335 10272 10351 10353
spec 10315 10330 10316
subst 10334 10336 10273 10354 10355
* 1 10266
+ 10319 10357
* 5 10269
+ 10322 10359
= 10360 1
+ 10266 10357
+ 10269 10359
= 10363 10313
= 10359 1
+ 52 10078
+ 1989 10080
= 10367 1
+ 1 10078
+ 5 10080
= 10370 8
refl 10369
law 10372
subst 10371 10078 9801 10087 10373
+ 1 10080
= 10367 10375
refl 10366
law 10377
subst 10376 52 1 6496 10378
subst 10368 10369 10330 10374 10379
spec 6503 9996 6504
subst 10365 10366 10330 10380 10381
refl 10362
law 10383
subst 10364 10357 10330 10382 10384
+ 1 10359
= 10360 10386
= 10322 1
+ 3130 10119
+ 3130 10121
= 10390 1
+ 51 10119
+ 51 10121
= 10393 226
refl 10392
law 10395
subst 10394 10119 9996 10148 10396
= 10390 10152
refl 10389
law 10399
subst 10398 3130 51 3196 10400
subst 10391 10392 10266 10397 10401
spec 8572 9996 8573
subst 10388 10389 10266 10402 10403
refl 10358
law 10405
subst 10387 10319 10266 10404 10406
subst 10361 10362 10331 10385 10407
spec 6604 10266 10175
subst 10329 10358 10331 10408 10409
subst 10329 10331 10273 10356 10410
refl 10326
law 10412
subst 10328 10320 10273 10411 10413
+ 1 10323
= 10324 10415
refl 10321
law 10417
subst 10416 10319 10266 10404 10418
subst 10325 10326 10274 10414 10419
* 10268 1
+ 55 6602
= 10421 10422
spec 6605 226 6606
spec 10423 10266 10424
subst 10271 10321 10274 10420 10425
subst 10271 10274 9808 10318 10426
* 203 1
s 10428
* 10265 10429
* 10268 9798
= 10431 10421
= 9798 1
+ 9996 51
+ 10000 51
= 10435 1
+ 51 9792
+ 1 10437
spec 7914 9792 7916
+ 9792 51
+ 1 10440
+ 837 51
+ 5 10442
= 10443 8
= 9863 10200
spec 15 9792 1459
spec 10445 51 10446
refl 10441
law 10448
subst 10444 10440 10437 10447 10449
spec 10036 51 10037
subst 10436 10441 10438 10450 10451
subst 10436 10438 10266 10439 10452
s 9996
= 1 10435
+ 9996 0
s 10456
+ 10000 0
s 10458
= 10459 203
add0 9996
law 10461
refl 10457
law 10463
subst 10460 10456 9996 10462 10464
addS 9996 0
law 10466
subst 10436 10457 10454 10465 10467
refl 10434
law 10469
subst 10455 10434 10454 10468 10470
= 9798 203
= 9797 1
* 226 1
* 6601 5
= 10475 1
+ 55 9792
+ 561 837
= 10478 10200
refl 10477
law 10480
subst 10479 55 1 2079 10481
spec 6604 1 10175
subst 10476 10477 9996 10482 10483
= 9797 64
refl 10428
law 10486
subst 10485 203 226 9039 10487
subst 10473 10474 9996 10484 10488
refl 10429
law 10490
subst 10472 10428 9996 10489 10491
subst 10433 10454 10434 10471 10492
subst 10433 10434 10266 10453 10493
refl 10430
law 10495
subst 10432 10429 10266 10494 10496
* 1 9798
= 9799 10498
s 203
= 3984 1
+ 226 51
+ 6601 51
= 10503 1
+ 51 3223
+ 51 8990
= 10506 226
refl 10505
law 10508
subst 10507 3223 226 9023 10509
spec 8429 51 9018
subst 10504 10505 10265 10510 10511
s 226
= 1 10503
+ 226 0
s 10515
+ 6601 0
s 10517
= 10518 203
add0 226
law 10520
refl 10516
law 10522
subst 10519 10515 226 10521 10523
addS 226 0
law 10525
subst 10504 10516 10513 10524 10526
refl 10502
law 10528
subst 10514 10502 10513 10527 10529
= 3984 203
refl 10500
law 10532
subst 10531 203 226 9039 10533
subst 10501 10513 10502 10530 10534
subst 10501 10502 10265 10512 10535
* 10500 10429
refl 10537
law 10538
subst 10499 10500 10265 10536 10539
subst 9800 10430 10267 10497 10540
subst 9800 10267 9808 10427 10541
subst 9800 9808 9811 10264 10542
subst 9795 203 5 9796 10543
mp 9788 9789 10544
intro 10545
mp 9785 1459 10546
intro 10547
gen 10548
mp 206 9778 10549
intro 10550
dne 10551
intro 10552
gen 10553
mp 845 9776 10554
intro 10555
= 8 238
imp 10557 89
all 10558
imp 10559 89
imp 10560 331
imp 230 10561
all 10562
imp 10563 826
imp 10564 89
imp 10565 89
imp 230 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 834 10571
all 10572
= 8 0
imp 10574 89
all 10575
imp 10576 89
imp 10577 331
imp 230 10578
all 10579
imp 10580 210
imp 10581 89
imp 10582 89
imp 230 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
ind 834
= 59 178
imp 10590 89
all 10591
imp 10592 89
imp 10577 10593
imp 230 10594
all 10595
imp 112 89
imp 10596 10597
imp 10598 89
imp 10599 89
imp 236 10600
imp 10601 89
spec 10586 203 1459
mp 236 1459 8955
spec 2683 1 2684
spec 2682 0 10605
mp 230 10606 1459
mp 10577 10607 1459
mp 1931 1932 10608
intro 10609
dne 10610
intro 10611
intro 10612
gen 10613
mp 10596 1459 10614
mp 112 10615 5723
intro 10616
mp 10599 10604 10617
intro 10618
mp 10602 10603 10619
intro 10620
mp 10588 10589 10621
= 8 360
imp 10623 89
all 10624
imp 10625 89
imp 10626 331
imp 230 10627
all 10628
imp 1020 89
imp 10629 10630
imp 10631 89
imp 10632 89
imp 230 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
* 5 178
= 226 10639
imp 10640 89
all 10641
imp 10642 89
* 17 238
= 59 10644
imp 10645 89
all 10646
imp 10647 89
imp 10560 10648
imp 230 10649
all 10650
= 123 10639
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 10651 10656
imp 10657 89
imp 10658 89
imp 10643 10659
imp 10660 89
spec 10636 10242 1459
= 226 178
imp 10663 89
all 10664
imp 10665 89
spec 794 1 1459
spec 793 6 10667
mp 230 10668 1459
spec 236 5 1459
mp 10666 10669 10670
mp 10643 1459 10671
= 1 178
imp 10673 89
= 70 158
imp 10675 89
all 10676
imp 10677 89
imp 449 10678
spec 807 1 1459
spec 806 5 10680
spec 10679 178 10681
imp 860 339
imp 230 10683
spec 10684 1 1459
mp 230 10685 1459
spec 809 17 2391
spec 219 178 2106
mp 10560 10688 1459
mp 10674 10689 1459
mp 242 10687 10690
mp 822 10686 10691
mp 331 10682 10692
mp 10648 1459 10693
intro 10694
= 64 10639
spec 10646 5 1459
= 2051 10644
subst 1322 1 178 1459 1994
* 1 238
= 243 10700
spec 66 178 1459
spec 10701 5 10702
subst 10698 178 1 10699 10703
mp 10696 10697 10704
intro 10705
mp 10648 1459 10706
intro 10707
mp 10674 10695 10708
intro 10709
dne 10710
intro 10711
intro 10712
gen 10713
mp 10651 1459 10714
= 8 10639
imp 10716 89
all 10717
imp 10718 89
spec 2783 1 2784
spec 5895 10242 10720
mp 131 10721 1459
spec 817 1 1459
spec 816 6 10723
mp 10666 10724 10670
mp 10719 10722 10725
mp 10655 10715 10726
intro 10727
mp 10658 10672 10728
intro 10729
mp 10661 10662 10730
intro 10731
intro 10732
mp 131 1459 1459
intro 10734
intro 10735
mp 827 1459 10736
intro 10737
dne 10738
mp 131 10733 10739
intro 10740
mp 825 1459 1459
intro 10742
intro 10743
mp 827 1459 10744
intro 10745
dne 10746
mp 825 10741 10747
intro 10748
mp 828 1459 1459
intro 10750
intro 10751
mp 830 1459 10752
intro 10753
dne 10754
mp 828 10749 10755
intro 10756
mp 830 1459 5053
intro 10758
dne 10759
mp 230 10757 10760
intro 10761
mp 831 10762 1459
mp 10638 1459 10763
intro 10764
gen 10765
mp 833 1459 10766
intro 10767
dne 10768
intro 10769
gen 10770
mp 10573 10622 10771
gen 10772
mp 836 10556 10773
intro 10774
+ 1990 1
= 10776 69
imp 10777 89
all 10778
imp 10779 89
= 25 1990
imp 10781 89
all 10782
imp 10783 89
= 123 7271
imp 10785 89
all 10786
imp 10787 89
+ 7271 1
= 10789 5
imp 10790 89
all 10791
imp 10792 89
imp 10793 131
imp 10788 10794
spec 5896 1989 5897
spec 10795 59 10796
= 5 1989
spec 2064 1989 2065
mp 10798 10799 2002
mp 10784 10797 10800
= 10789 158
imp 10802 89
all 10803
imp 10804 89
imp 230 10805
imp 1793 10806
= 157 398
imp 10808 89
all 10809
imp 10810 89
imp 118 10811
imp 1797 10812
all 10813
= 1806 122
imp 10815 89
all 10816
imp 10817 89
= 1812 158
imp 10819 89
all 10820
imp 10821 89
imp 118 10822
imp 10818 10823
all 10824
all 10825
spec 167 5 1459
spec 10826 5 10827
spec 10814 51 10828
spec 10807 1 10829
mp 5088 10830 5090
mp 230 10831 1459
mp 10780 10801 10832
intro 10833
gen 10834
gen 10835
mp 818 10775 10836
intro 10837
+ 8992 1
= 10839 8990
imp 10840 89
all 10841
imp 10842 89
= 7151 18
imp 10844 89
all 10845
imp 10846 89
imp 10847 5893
all 10848
spec 176 5 1459
spec 10849 1 10850
spec 174 51 10851
= 179 8990
imp 10853 89
all 10854
imp 10855 89
= 10839 178
imp 10857 89
all 10858
imp 10859 89
+ 7431 1
= 10861 238
imp 10862 89
all 10863
imp 10864 89
= 10861 5
imp 10866 89
all 10867
imp 10868 89
imp 2370 10869
imp 10865 10870
+ 6614 1
= 10872 17
imp 10873 89
all 10874
imp 10875 89
= 10872 5
imp 10877 89
all 10878
imp 10879 89
imp 118 10880
imp 10876 10881
all 10882
spec 135 8990 1459
spec 10883 6 10884
spec 10871 3223 10885
= 8990 6
imp 8994 10869
spec 120 8990 1459
spec 10888 6 10889
refl 6
law 10891
subst 10673 6 6601 9011 10892
subst 8994 6601 6 10893 8991
mp 10887 10890 10894
mp 10860 10886 10895
= 7 8990
imp 10897 89
all 10898
imp 10899 89
= 383 178
imp 10901 89
all 10902
imp 10903 89
imp 196 2370
imp 10904 10905
spec 3268 203 3269
spec 10906 3223 10907
mp 183 10908 1459
= 203 3223
imp 9021 196
spec 120 203 1459
spec 10911 3223 10912
subst 9024 3223 226 9023 9037
subst 9021 226 3223 10914 9039
mp 10910 10913 10915
mp 10900 10909 10916
mp 10856 10896 10917
mp 10843 10852 10918
intro 10919
gen 10920
gen 10921
mp 811 10838 10922
intro 10923
= 1498 286
imp 10925 89
all 10926
imp 10927 89
* 122 64
= 10929 69
spec 10926 64 1459
* 137 2049
= 10932 1
* 796 5
* 398 17
= 10935 2051
refl 10934
law 10937
subst 10936 796 17 1459 10938
= 1 10935
spec 7786 1 7787
spec 7314 5 10941
subst 10940 10934 10929 10942 10938
subst 10933 10934 69 10939 10943
mp 10930 10931 10944
intro 10945
mp 10928 1459 10946
intro 10947
gen 10948
mp 799 1459 10949
intro 10950
dne 10951
intro 10952
gen 10953
gen 10954
gen 10955
mp 808 10924 10956
intro 10957
+ 3130 1
= 10959 69
imp 10960 89
all 10961
imp 10962 89
= 226 3130
imp 10964 89
all 10965
imp 10966 89
= 10959 5
imp 10968 89
all 10969
imp 10970 89
imp 10971 230
imp 10967 10972
spec 2683 3130 2684
spec 10973 59 10974
= 51 3130
imp 1914 230
spec 120 51 1459
spec 10977 3130 10978
= 1 3130
refl 3130
law 10981
subst 10980 3130 51 3196 10982
mp 10976 10979 10983
mp 10967 10975 10984
= 10959 158
imp 10986 89
all 10987
imp 10988 89
imp 230 10989
imp 281 10990
= 5961 398
imp 10992 89
all 10993
imp 10994 89
imp 118 10995
imp 856 10996
all 10997
spec 5976 5 5977
spec 10998 51 10999
spec 10991 1 11000
mp 308 11001 1459
mp 230 11002 1459
mp 10963 10985 11003
intro 11004
intro 11005
gen 11006
gen 11007
mp 795 10958 11008
intro 11009
= 361 3307
imp 11011 89
all 11012
imp 11013 89
+ 3312 137
= 17 11015
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
imp 11014 11020
imp 11021 89
imp 11022 89
imp 3301 11023
imp 11024 89
imp 11025 89
imp 575 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
= 383 3307
imp 11035 89
all 11036
imp 11037 89
+ 3312 122
= 17 11039
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
imp 11038 11044
imp 11045 89
imp 11046 89
imp 3301 11047
imp 11048 89
imp 11049 89
imp 575 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 114
imp 11034 11059
all 11060
all 11061
imp 785 11062
all 11063
imp 579 663
all 11065
all 11066
= 361 562
imp 11068 89
all 11069
imp 11070 89
+ 567 137
= 17 11072
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
imp 11071 11077
imp 11078 89
imp 11079 89
imp 11067 11080
imp 11081 89
imp 11082 89
imp 575 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 11067 616
imp 11092 89
imp 11093 89
imp 575 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 114
imp 11091 11103
all 11104
all 11105
ind 785
imp 579 715
all 11108
all 11109
imp 11110 616
imp 11111 89
imp 11112 89
imp 575 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 319
spec 629 17 1459
spec 11122 1 11123
mp 11102 11124 1459
subst 1322 1 51 11125 1994
spec 11122 5 11123
mp 11091 11127 1459
subst 405 51 1 11126 11128
intro 11129
intro 11130
gen 11131
gen 11132
mp 11106 11107 11133
imp 3653 1705
all 11135
all 11136
= 383 4698
imp 11138 89
all 11139
imp 11140 89
+ 4703 122
= 17 11142
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
imp 11141 11147
imp 11148 89
imp 11149 89
imp 11137 11150
imp 11151 89
imp 11152 89
imp 575 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
= 17 6938
imp 11162 89
imp 11161 11163
imp 11164 89
imp 11165 89
all 11166
= 383 3346
imp 11168 89
all 11169
imp 11170 89
+ 3351 122
= 17 11172
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
imp 11171 11177
imp 11178 89
imp 11179 89
imp 3340 11180
imp 11181 89
imp 11182 89
imp 575 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 4905 1750
all 11192
all 11193
= 383 4888
imp 11195 89
all 11196
imp 11197 89
+ 4893 122
= 17 11199
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
imp 11198 11204
imp 11205 89
imp 11206 89
imp 11194 11207
imp 11208 89
imp 11209 89
imp 575 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
= 5 6268
imp 11219 89
imp 11218 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11191 11225
imp 646 1750
all 11227
all 11228
imp 11229 683
imp 11230 89
imp 11231 89
imp 575 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 698 3509
all 11241
all 11242
imp 11243 734
imp 11244 89
imp 11245 89
imp 575 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
= 5 6611
imp 11255 89
imp 11254 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11240 11261
all 11262
spec 756 122 1459
spec 11263 17 11264
spec 11226 5 11265
mp 11034 11266 1459
= 17 6268
imp 11268 89
imp 11218 11269
imp 11270 89
imp 11271 89
all 11272
= 361 3346
imp 11274 89
all 11275
imp 11276 89
+ 3351 137
= 17 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 11277 11283
imp 11284 89
imp 11285 89
imp 3340 11286
imp 11287 89
imp 11288 89
imp 575 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 3412 89
imp 3460 11298
imp 11299 89
imp 11300 89
imp 575 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 3763 3509
all 11310
all 11311
* 3333 5
s 11313
= 383 11314
imp 11315 89
all 11316
imp 11317 89
* 1 11314
+ 11319 122
= 17 11320
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 11318 11325
imp 11326 89
imp 11327 89
imp 11312 11328
imp 11329 89
imp 11330 89
imp 575 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 11339 11256
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11309 11344
imp 646 3509
all 11346
all 11347
imp 11348 683
imp 11349 89
imp 11350 89
imp 575 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
* 5 3801
s 11360
+ 11361 1
= 11362 586
imp 11363 89
all 11364
imp 11365 89
+ 591 11360
= 137 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 11366 11372
imp 11373 89
imp 512 11374
imp 698 11375
all 11376
all 11377
imp 11378 734
imp 11379 89
imp 11380 89
imp 575 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
= 5 9179
imp 11390 89
imp 11389 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11359 11396
all 11397
spec 756 137 1459
spec 11398 122 11399
spec 11345 5 11400
mp 11297 11401 1459
= 122 17
= 6287 1
mp 11268 1459 1459
intro 11405
intro 11406
mp 11270 1459 11407
intro 11408
dne 11409
subst 2005 17 6268 11410 6262
= 6287 6611
= 361 4888
imp 11413 89
all 11414
imp 11415 89
+ 4893 137
= 17 11417
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 11416 11422
imp 11423 89
imp 11424 89
imp 11194 11425
imp 11426 89
imp 11427 89
imp 575 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
= 1639 11314
imp 11437 89
all 11438
imp 11439 89
+ 11319 362
= 17 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 11440 11446
imp 11447 89
imp 11448 89
imp 11312 11449
imp 11450 89
imp 11451 89
imp 575 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11339 405
imp 11460 11461
= 179 3493
imp 11463 89
all 11464
imp 11465 89
imp 11466 11375
all 11467
all 11468
* 3413 5
s 11470
= 361 11471
imp 11472 89
all 11473
imp 11474 89
* 1 11471
+ 11476 137
= 17 11477
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
imp 11475 11482
imp 11483 89
imp 11484 89
imp 11469 11485
imp 11486 89
imp 11487 89
imp 575 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
= 383 11471
imp 11497 89
all 11498
imp 11499 89
+ 11476 122
= 17 11501
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
imp 11500 11506
imp 11507 89
imp 11508 89
imp 11469 11509
imp 11510 89
imp 11511 89
imp 575 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11520 114
imp 11496 11521
all 11522
spec 11523 5 1459
spec 11462 1 11524
= 122 1187
imp 11526 89
imp 11436 11527
mp 11436 1459 1459
intro 11529
intro 11530
mp 11528 1459 11531
intro 11532
dne 11533
mp 11436 11525 11534
mp 11218 1459 1459
intro 11536
intro 11537
mp 11270 1459 11538
intro 11539
dne 11540
mp 11218 11535 11541
refl 1187
law 11543
subst 11412 5 1 11542 11544
subst 11404 6268 17 11411 11545
mp 11526 1459 1459
intro 11547
intro 11548
mp 11528 1459 11549
intro 11550
dne 11551
subst 5553 1187 17 11546 11552
mp 11403 1459 11553
intro 11554
gen 11555
mp 11273 11402 11556
intro 11557
dne 11558
mp 37 1459 11559
intro 11560
gen 11561
mp 11167 11267 11562
intro 11563
dne 11564
intro 11565
intro 11566
gen 11567
gen 11568
intro 11569
gen 11570
mp 11064 11134 11571
gen 11572
mp 787 11010 11573
intro 11574
imp 11167 89
= 122 6268
imp 11577 89
imp 11218 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
s 9647
= 7 11584
imp 11585 89
all 11586
imp 11587 89
* 1 11584
+ 11589 5
= 122 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11588 11595
imp 11596 89
imp 11597 89
all 11598
imp 3557 89
all 11600
imp 11601 89
all 11602
spec 640 5 1459
spec 11603 1 11604
spec 638 122 11605
= 137 6611
imp 11607 89
imp 11339 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
spec 11611 1 1459
= 137 568
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
imp 566 11619
imp 11620 89
= 580 505
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
imp 503 11626
imp 11627 89
= 580 1697
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
imp 1696 11633
imp 11634 89
imp 11628 11635
imp 3653 11636
all 11637
all 11638
= 179 4698
imp 11640 89
all 11641
imp 11642 89
+ 4703 17
= 137 11644
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
imp 11643 11649
imp 11650 89
imp 11651 89
imp 11639 11652
imp 11653 89
imp 11654 89
imp 11621 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
spec 11216 17 1459
= 323 3626
imp 11662 89
all 11663
imp 11664 89
+ 3631 51
= 122 11666
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
imp 11665 11671
imp 11672 89
* 584 137
s 11674
= 702 11675
imp 11676 89
all 11677
imp 11678 89
* 1 11675
+ 11680 700
= 362 11681
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
imp 11679 11686
imp 11687 89
imp 1130 11688
imp 698 11689
all 11690
all 11691
imp 11692 11598
imp 11693 89
imp 11694 89
imp 11673 11695
imp 11696 89
spec 11658 5 1459
mp 11673 1459 1459
= 383 3333
imp 11700 89
all 11701
imp 11702 89
* 3674 362
s 11704
= 1692 11705
imp 11706 89
all 11707
imp 11708 89
* 1 11705
+ 11710 1690
= 580 11711
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
imp 11709 11716
imp 11717 89
imp 4395 11718
imp 11703 11719
* 584 580
s 11721
= 1737 11722
imp 11723 89
all 11724
imp 11725 89
* 1 11722
+ 11727 1735
= 647 11728
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
imp 11726 11733
imp 11734 89
imp 987 11735
imp 3417 11736
all 11737
spec 11738 5 1459
spec 11720 1 11739
= 4621 3294
imp 11741 89
all 11742
imp 11743 89
imp 4641 2370
imp 4932 11745
spec 3268 580 3269
spec 11746 642 11747
mp 698 11748 1459
spec 112 580 1459
mp 11744 11749 11750
mp 3298 11740 11751
mp 1130 11752 1459
intro 11753
intro 11754
gen 11755
gen 11756
mp 11692 1459 11757
mp 11597 11758 1459
intro 11759
mp 11694 11699 11760
intro 11761
mp 11697 11698 11762
intro 11763
mp 11660 11661 11764
intro 11765
mp 11218 1459 11766
* 3305 17
s 11768
= 583 11769
imp 11770 89
all 11771
imp 11772 89
* 1 11769
+ 11774 581
= 122 11775
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 11773 11780
imp 11781 89
= 361 11769
imp 11783 89
all 11784
imp 11785 89
+ 11774 137
= 122 11787
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
imp 11786 11792
imp 11793 89
* 3344 122
s 11795
= 1639 11796
imp 11797 89
all 11798
imp 11799 89
* 1 11796
+ 11801 362
= 137 11802
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
imp 11800 11807
imp 11808 89
= 7 11796
imp 11810 89
all 11811
imp 11812 89
+ 11801 5
= 137 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11813 11819
imp 11820 89
imp 11821 5553
imp 11809 11822
* 3397 137
s 11824
= 179 11825
imp 11826 89
all 11827
imp 11828 89
* 1 11825
+ 11830 17
= 362 11831
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
imp 11829 11836
imp 11837 89
= 7 11825
imp 11839 89
all 11840
imp 11841 89
+ 11830 5
= 362 11843
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
imp 11842 11848
imp 11849 89
imp 11850 114
imp 11838 11851
all 11852
imp 4395 114
imp 4383 11854
all 11855
all 11856
= 647 534
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 532 11862
imp 11863 89
= 647 546
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
imp 545 11869
imp 11870 89
imp 11871 114
imp 11864 11872
all 11873
all 11874
all 11875
spec 559 17 1459
spec 11876 5 11877
spec 11857 360 11878
spec 11853 122 11879
spec 11823 6268 11880
mp 11794 11881 1459
= 1639 363
imp 11883 89
all 11884
imp 11885 89
= 4886 642
imp 11887 89
all 11888
imp 11889 89
* 642 122
s 11891
= 7 11892
imp 11893 89
all 11894
imp 11895 89
* 1 11892
+ 11897 5
= 137 11898
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
imp 11896 11903
imp 11904 89
= 650 11796
imp 11906 89
all 11907
imp 11908 89
+ 11801 648
= 137 11910
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 11909 11915
imp 11916 89
imp 11905 11917
imp 11890 11918
imp 3298 11689
all 11920
spec 11921 137 1459
spec 11919 1 11922
spec 102 360 1459
mp 11886 11923 11924
mp 11597 11925 1459
mp 11782 11882 11926
mp 11577 11767 11927
intro 11928
mp 11580 11614 11929
intro 11930
mp 11613 1459 11931
intro 11932
gen 11933
mp 11599 11606 11934
intro 11935
dne 11936
intro 11937
mp 682 1459 1459
intro 11939
intro 11940
mp 684 1459 11941
intro 11942
dne 11943
mp 682 11938 11944
intro 11945
mp 666 1459 1459
intro 11947
intro 11948
mp 684 1459 11949
intro 11950
dne 11951
mp 666 11946 11952
intro 11953
mp 685 1459 1459
intro 11955
intro 11956
mp 687 1459 11957
intro 11958
dne 11959
mp 685 11954 11960
intro 11961
mp 687 1459 4285
intro 11963
dne 11964
mp 575 11962 11965
intro 11966
mp 688 11967 1459
mp 11583 1459 11968
intro 11969
gen 11970
mp 690 1459 11971
intro 11972
dne 11973
mp 11576 1459 11974
intro 11975
gen 11976
mp 693 1459 11977
intro 11978
dne 11979
intro 11980
gen 11981
gen 11982
gen 11983
mp 757 11575 11984
intro 11985
imp 521 89
all 11987
+ 939 5
= 11989 17
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
imp 545 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
* 203 5
spec 255 12000 1459
spec 11999 17 12001
imp 553 89
all 12003
imp 12004 89
spec 12003 1 1459
= 11989 362
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 545 12011
imp 12012 89
imp 12013 553
* 873 1
+ 12015 5
= 12016 580
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
imp 3375 12021
imp 12022 89
imp 12023 3384
all 12024
= 514 647
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 503 12030
imp 12031 89
= 647 505
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 503 12037
imp 12038 89
imp 12032 12039
all 12040
all 12041
spec 634 122 1459
spec 12042 17 12043
spec 12025 5 12044
spec 12014 1 12045
mp 521 12046 1459
mp 512 12006 12047
intro 12048
mp 12005 1459 12049
intro 12050
gen 12051
mp 11988 12002 12052
intro 12053
dne 12054
gen 12055
gen 12056
gen 12057
mp 641 11986 12058
intro 12059
mp 503 1459 1459
intro 12061
intro 12062
mp 520 1459 12063
intro 12064
dne 12065
mp 503 1459 12066
mp 518 1459 1459
intro 12068
intro 12069
mp 520 1459 12070
intro 12071
dne 12072
spec 536 1 1459
= 362 1
+ 5834 17
= 12076 42
= 939 533
spec 66 499 1459
spec 12078 1 12079
refl 514
law 12081
subst 12077 513 504 12080 12082
= 1 12076
subst 12084 514 137 1459 12082
subst 12075 514 505 12083 12085
mp 506 12074 12086
intro 12087
mp 538 1459 12088
intro 12089
gen 12090
mp 517 12073 12091
intro 12092
dne 12093
mp 509 12067 12094
intro 12095
intro 12096
gen 12097
gen 12098
gen 12099
gen 12100
mp 635 12060 12101
intro 12102
= 361 3626
imp 12104 89
all 12105
imp 12106 89
+ 3631 137
= 122 12108
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
imp 12107 12113
imp 12114 89
imp 3639 1933
imp 12115 12116
= 179 3588
imp 12118 89
all 12119
imp 12120 89
+ 3593 17
= 137 12122
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 12121 12127
imp 12128 89
= 7 3588
imp 12130 89
all 12131
imp 12132 89
+ 3593 5
= 137 12134
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 12133 12139
imp 12140 89
imp 12141 114
imp 12129 12142
all 12143
= 580 534
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 532 12149
imp 12150 89
= 580 546
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
imp 545 12156
imp 12157 89
imp 12158 114
imp 12151 12159
all 12160
all 12161
all 12162
spec 559 5 1459
spec 12163 1 12164
spec 557 0 12165
spec 12144 17 12166
spec 12117 51 12167
mp 615 12168 1459
mp 575 12169 1459
intro 12170
mp 615 1459 1459
intro 12172
intro 12173
mp 617 1459 12174
intro 12175
dne 12176
mp 615 12171 12177
intro 12178
mp 603 1459 1459
intro 12180
intro 12181
mp 617 1459 12182
intro 12183
dne 12184
mp 603 12179 12185
intro 12186
mp 618 1459 1459
intro 12188
intro 12189
mp 620 1459 12190
intro 12191
dne 12192
mp 618 12187 12193
intro 12194
mp 620 1459 4285
intro 12196
dne 12197
mp 575 12195 12198
intro 12199
mp 621 12200 1459
mp 439 1459 12201
intro 12202
gen 12203
mp 623 1459 12204
intro 12205
dne 12206
mp 318 1459 12207
intro 12208
gen 12209
mp 626 1459 12210
intro 12211
dne 12212
intro 12213
gen 12214
gen 12215
mp 630 12103 12216
intro 12217
+ 939 17
= 12219 362
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 532 12224
imp 12225 89
+ 6003 122
= 12227 580
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 5815 12232
imp 12233 89
= 7 5169
imp 12235 89
all 12236
imp 12237 89
+ 6003 5
= 12239 580
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
imp 12238 12244
imp 12245 89
imp 12246 405
imp 12234 12247
+ 6015 17
= 12249 647
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
imp 5204 12254
imp 12255 89
= 7 5200
imp 12257 89
all 12258
imp 12259 89
+ 6015 5
= 12261 647
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 12260 12266
imp 12267 89
imp 12268 114
imp 12256 12269
all 12270
= 477 699
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 476 12276
imp 12277 89
= 244 699
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
imp 242 12283
imp 12284 89
imp 12285 114
imp 12278 12286
all 12287
all 12288
spec 496 137 1459
spec 12289 498 12290
spec 12271 5 12291
spec 12248 1 12292
+ 5174 5
= 580 12294
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
imp 12238 12299
imp 12300 89
imp 12301 12246
+ 6037 5
= 12303 647
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
imp 978 12308
imp 12309 89
imp 987 12310
all 12311
= 699 505
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 503 12317
imp 12318 89
= 514 699
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
imp 503 12324
imp 12325 89
imp 12319 12326
all 12327
all 12328
spec 525 137 1459
spec 12329 122 12330
spec 12312 17 12331
spec 12302 5 12332
mp 541 12333 1459
mp 12226 12293 12334
spec 12302 1 12332
mp 553 12336 1459
mp 12013 12335 12337
intro 12338
intro 12339
gen 12340
gen 12341
gen 12342
gen 12343
gen 12344
mp 560 12218 12345
intro 12346
mp 511 1459 12063
intro 12348
dne 12349
mp 503 1459 12350
spec 12221 1 1459
= 12076 1
subst 12353 505 137 5756 12083
mp 515 12352 12354
intro 12355
mp 12223 1459 12356
intro 12357
gen 12358
mp 508 5746 12359
intro 12360
dne 12361
mp 518 12351 12362
intro 12363
intro 12364
gen 12365
gen 12366
gen 12367
gen 12368
mp 526 12347 12369
intro 12370
imp 373 89
all 12372
+ 368 17
= 369 12374
= 6389 4877
= 137 122
imp 12376 12377
= 6615 13
= 362 5
imp 12379 12380
all 12381
spec 46 122 1459
spec 12382 17 12383
spec 12378 368 12384
+ 9647 137
= 12386 1
= 580 1
+ 9168 122
+ 9647 122
= 12389 12390
imp 822 405
imp 131 12392
spec 224 5 1459
spec 12393 1 12394
= 383 363
imp 12396 89
all 12397
imp 12398 89
= 361 642
imp 12400 89
all 12401
imp 12402 89
+ 719 122
= 12404 580
+ 9168 137
= 12406 580
imp 12407 214
imp 12405 12408
imp 12403 12409
= 1639 3294
imp 12411 89
all 12412
imp 12413 89
+ 4697 137
= 12415 647
* 642 1
+ 12417 362
= 12418 647
imp 12419 214
imp 12416 12420
imp 12414 12421
all 12422
= 4886 3333
imp 12424 89
all 12425
imp 12426 89
+ 4887 362
= 12428 699
* 3294 1
+ 12430 17
= 12431 699
imp 12432 214
imp 12429 12433
imp 12427 12434
all 12435
all 12436
= 361 3413
imp 12438 89
all 12439
imp 12440 89
+ 11313 122
= 12442 1106
* 3333 1
+ 12444 17
= 12445 1106
imp 12446 214
imp 12443 12447
imp 12441 12448
all 12449
all 12450
all 12451
= 369 1734
= 372 1734
imp 12454 214
imp 12453 12455
imp 367 12456
all 12457
all 12458
all 12459
all 12460
spec 381 362 1459
spec 12461 137 12462
spec 12452 17 12463
spec 12437 122 12464
spec 12423 1 12465
spec 12410 5 12466
mp 12399 12467 1459
mp 373 12468 1459
mp 370 12469 1459
mp 118 12395 12470
= 1639 642
imp 12472 89
all 12473
imp 12474 89
= 12386 580
= 12389 580
imp 12477 822
imp 12476 12478
imp 12475 12479
= 4886 3294
imp 12481 89
all 12482
imp 12483 89
+ 4697 362
= 12485 647
+ 12417 137
= 12487 647
imp 12488 214
imp 12486 12489
imp 12484 12490
all 12491
= 4032 3333
imp 12493 89
all 12494
imp 12495 89
+ 4887 580
= 12497 699
imp 12498 12433
imp 12496 12499
all 12500
all 12501
spec 12452 122 12463
spec 12502 17 12503
spec 12492 5 12504
spec 12480 1 12505
mp 367 12506 1459
mp 370 12507 1459
mp 373 12508 1459
mp 214 12471 12509
subst 1581 5 1 12510 1788
subst 1322 1 5 12511 1994
refl 12374
law 12513
subst 12391 5 1 12512 12514
= 1 12404
refl 372
law 12517
subst 12516 372 362 1459 12518
subst 12388 372 12374 12515 12519
subst 12387 362 12374 12520 1459
mp 12375 12385 12521
mp 11403 1459 12522
intro 12523
gen 12524
mp 12373 1459 12525
intro 12526
dne 12527
mp 37 1459 12528
intro 12529
gen 12530
mp 480 1459 12531
intro 12532
dne 12533
intro 12534
mp 488 1459 1459
intro 12536
intro 12537
mp 490 1459 12538
intro 12539
dne 12540
mp 488 12535 12541
intro 12542
mp 242 1459 1459
intro 12544
intro 12545
mp 490 1459 12546
intro 12547
dne 12548
mp 242 12543 12549
intro 12550
mp 491 12551 1459
intro 12552
mp 481 1459 1459
intro 12554
intro 12555
mp 483 1459 12556
intro 12557
dne 12558
mp 481 12553 12559
intro 12560
mp 476 1459 1459
intro 12562
intro 12563
mp 483 1459 12564
intro 12565
dne 12566
mp 476 12561 12567
intro 12568
mp 484 12569 1459
intro 12570
intro 12571
gen 12572
gen 12573
gen 12574
gen 12575
mp 497 12371 12576
intro 12577
imp 1892 453
spec 355 17 1459
spec 12579 5 12580
mp 467 12581 1459
= 69 122
= 286 1
= 286 796
imp 1521 275
+ 388 1
= 12587 362
imp 12588 89
imp 397 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
imp 856 12594
imp 12595 89
imp 12586 12596
imp 12597 89
imp 1529 405
imp 12598 12599
= 137 0
imp 12601 276
= 1812 580
imp 12603 89
imp 6176 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
imp 5195 12609
imp 12610 89
imp 12602 12611
imp 12612 89
imp 12601 201
+ 1813 1
= 12615 580
imp 12616 89
imp 6176 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
imp 5195 12622
imp 12623 89
imp 12614 12624
imp 12625 89
imp 12626 114
imp 12613 12627
all 12628
= 287 647
imp 12630 89
imp 285 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 281 12636
imp 12637 89
imp 277 12638
imp 12639 89
= 418 647
imp 12641 89
imp 285 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
imp 281 12647
imp 12648 89
imp 417 12649
imp 12650 89
imp 12651 114
imp 12640 12652
all 12653
all 12654
spec 434 122 1459
spec 12655 17 12656
spec 12629 5 12657
spec 12600 1 12658
mp 298 12659 1459
+ 70 0
= 12661 122
imp 12662 89
imp 281 12663
imp 12664 89
imp 1521 276
= 157 362
imp 12667 89
imp 397 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 856 12673
imp 12674 89
imp 12666 12675
imp 12676 89
imp 422 12677
imp 403 12613
all 12679
imp 1560 12640
all 12681
all 12682
spec 302 122 1459
spec 12683 17 12684
spec 12680 1 12685
spec 12678 0 12686
imp 1907 230
spec 437 122 1459
spec 12688 17 12689
mp 1490 12690 1459
mp 281 1459 12691
+ 158 0
= 12693 1
subst 2811 70 2051 8504 2808
= 12693 3205
refl 12661
law 12697
subst 12696 70 2051 8504 12698
subst 12694 8600 2051 8606 12699
subst 12694 2051 70 12695 12700
subst 12694 70 122 1459 12701
mp 12662 12692 12702
intro 12703
mp 12665 12687 12704
mp 429 12660 12705
refl 69
law 12707
subst 12585 5 1 12706 12708
subst 12584 70 122 1459 12709
mp 12583 1459 12710
intro 12711
gen 12712
mp 448 12582 12713
intro 12714
dne 12715
intro 12716
intro 12717
gen 12718
gen 12719
gen 12720
mp 472 12578 12721
intro 12722
spec 2680 1 2685
= 2 51
imp 12725 89
all 12726
imp 12727 89
imp 107 236
spec 185 0 1459
spec 12729 51 12730
spec 107 51 1459
mp 12728 12731 12732
mp 2678 12724 12733
mp 348 2435 2169
intro 12735
dne 12736
mp 327 12734 12737
mp 230 1459 12738
intro 12739
mp 320 1459 1459
intro 12741
intro 12742
mp 352 1459 12743
intro 12744
dne 12745
mp 318 12746 1459
subst 1322 1 51 12747 1994
spec 236 0 1459
subst 230 51 1 12748 12749
mp 230 1459 12750
intro 12751
mp 321 12740 12752
intro 12753
dne 12754
intro 12755
gen 12756
gen 12757
mp 438 12723 12758
intro 12759
imp 275 89
mp 295 1459 1459
intro 12762
intro 12763
mp 297 1459 12764
intro 12765
dne 12766
= 0 17
imp 12768 89
= 2 122
imp 12770 89
all 12771
imp 12772 89
spec 1923 17 1924
spec 107 17 1459
mp 12773 12774 12775
subst 201 0 17 1459 1978
mp 275 1459 12777
intro 12778
mp 12769 12776 12779
mp 281 12767 12780
mp 12674 1459 1459
intro 12782
intro 12783
mp 12676 1459 12784
intro 12785
dne 12786
= 0 122
imp 12788 89
= 2 137
imp 12790 89
all 12791
imp 12792 89
spec 1923 122 1924
spec 107 122 1459
mp 12793 12794 12795
subst 201 0 122 1459 1978
mp 1521 1459 12797
intro 12798
mp 12789 12796 12799
mp 856 12787 12800
imp 11403 197
+ 388 5
= 12803 362
imp 12804 89
imp 972 12805
imp 12806 89
= 383 580
imp 12808 89
all 12809
imp 12810 89
* 362 137
+ 12812 17
= 12813 580
imp 12814 89
imp 12811 12815
imp 12816 89
* 362 122
+ 12818 1
= 12819 580
imp 12820 89
imp 6176 12821
imp 12822 89
imp 12377 406
imp 12824 89
imp 12823 12825
imp 12817 12826
= 361 647
imp 12828 89
all 12829
imp 12830 89
* 580 362
+ 12832 122
= 12833 647
imp 12834 89
imp 12831 12835
imp 12836 89
= 7 647
imp 12838 89
all 12839
imp 12840 89
+ 2542 1
= 12842 647
imp 12843 89
imp 12841 12844
imp 12845 89
imp 1933 89
imp 12380 12847
imp 12848 89
imp 12846 12849
imp 12837 12850
all 12851
* 647 580
+ 12853 17
= 12854 699
imp 12855 89
imp 4932 12856
imp 12857 89
= 7 699
imp 12859 89
all 12860
imp 12861 89
* 647 5
+ 12863 1
= 12864 699
imp 12865 89
imp 12862 12866
imp 12867 89
= 580 5
imp 12869 406
imp 12870 89
imp 12868 12871
imp 12858 12872
all 12873
all 12874
* 699 122
+ 12876 17
= 12877 1106
imp 12878 89
imp 3730 12879
imp 12880 89
= 7 1106
imp 12882 89
all 12883
imp 12884 89
+ 9621 1
= 12886 1106
imp 12887 89
imp 12885 12888
imp 12889 89
imp 12890 408
imp 12881 12891
all 12892
all 12893
all 12894
= 389 1734
imp 12896 89
imp 387 12897
imp 12898 89
= 399 1734
imp 12900 89
imp 397 12901
imp 12902 89
imp 12903 408
imp 12899 12904
all 12905
all 12906
all 12907
all 12908
spec 415 362 1459
spec 12909 137 12910
spec 12895 122 12911
spec 12875 5 12912
spec 12852 17 12913
spec 12827 1 12914
mp 12807 12915 1459
mp 12670 12916 1459
mp 11403 1459 1459
intro 12918
intro 12919
mp 12802 12917 12920
intro 12921
dne 12922
intro 12923
mp 12667 1459 1459
intro 12925
intro 12926
mp 12669 1459 12927
intro 12928
dne 12929
mp 12667 12924 12930
intro 12931
mp 397 1459 1459
intro 12933
intro 12934
mp 12669 1459 12935
intro 12936
dne 12937
mp 397 12932 12938
intro 12939
mp 12670 12940 1459
mp 11403 1459 12941
intro 12942
gen 12943
mp 12672 12801 12944
intro 12945
dne 12946
intro 12947
mp 288 1459 1459
intro 12949
intro 12950
mp 290 1459 12951
intro 12952
dne 12953
mp 288 12948 12954
intro 12955
mp 285 1459 1459
intro 12957
intro 12958
mp 290 1459 12959
intro 12960
dne 12961
mp 285 12956 12962
intro 12963
mp 291 12964 1459
mp 37 1459 12965
intro 12966
gen 12967
mp 293 12781 12968
intro 12969
dne 12970
mp 114 1459 12971
intro 12972
mp 417 1459 1459
intro 12974
intro 12975
mp 428 1459 12976
intro 12977
dne 12978
mp 275 12979 1459
subst 1322 1 0 12980 1994
mp 277 1459 1459
intro 12982
intro 12983
mp 297 1459 12984
intro 12985
dne 12986
mp 275 12987 1459
subst 405 0 1 12981 12988
mp 114 1459 12989
intro 12990
mp 12761 12973 12991
intro 12992
dne 12993
intro 12994
intro 12995
gen 12996
gen 12997
gen 12998
gen 12999
mp 435 12760 13000
intro 13001
= 362 203
imp 13003 89
all 13004
spec 231 137 1459
imp 3265 230
imp 5950 13007
spec 2683 178 2684
spec 13008 137 13009
spec 12729 17 12730
mp 12773 13011 12775
mp 5946 13010 13012
mp 387 1459 1459
intro 13014
intro 13015
mp 392 1459 13016
intro 13017
dne 13018
mp 387 13013 13019
mp 5195 13006 13020
= 137 17
imp 404 89
imp 13022 13023
imp 13024 89
= 361 6
imp 13026 89
all 13027
imp 13028 89
* 203 137
+ 13030 122
= 13031 580
imp 13032 89
imp 13029 13033
imp 13034 89
* 203 17
+ 13036 5
= 13037 580
imp 13038 89
imp 183 13039
imp 13040 89
imp 4769 12075
imp 4610 13042
spec 224 137 1459
spec 13043 17 13044
+ 8035 17
= 13046 647
+ 58 137
= 13048 647
imp 13049 860
imp 13047 13050
imp 10904 13051
= 361 238
imp 13053 89
all 13054
imp 13055 89
+ 9251 122
= 13057 699
+ 9779 362
= 13059 699
imp 13060 214
imp 13058 13061
imp 13056 13062
all 13063
= 1639 360
imp 13065 89
all 13066
imp 13067 89
+ 9103 137
= 13069 1106
= 477 1106
imp 13071 214
imp 13070 13072
imp 13068 13073
all 13074
all 13075
= 369 3493
= 372 3493
imp 13078 214
imp 13077 13079
imp 367 13080
all 13081
all 13082
all 13083
all 13084
spec 381 580 1459
spec 13085 1 13086
spec 12460 5 13087
spec 13076 122 13088
spec 13064 17 13089
spec 13052 137 13090
mp 183 13091 1459
mp 13038 13092 1459
mp 13032 13093 1459
mp 10818 13045 13094
= 1639 178
imp 13096 89
all 13097
imp 13098 89
+ 5776 137
= 13100 647
+ 58 17
= 13102 647
imp 13103 4769
imp 13101 13104
imp 13099 13105
= 4886 238
imp 13107 89
all 13108
imp 13109 89
+ 9251 362
= 13111 699
+ 9779 122
= 13113 699
imp 13114 214
imp 13112 13115
imp 13110 13116
all 13117
= 4032 360
imp 13119 89
all 13120
imp 13121 89
+ 9103 580
= 13123 1106
imp 13124 13072
imp 13122 13125
all 13126
all 13127
spec 12460 122 13087
spec 13128 5 13129
spec 13118 137 13130
spec 13106 17 13131
mp 13029 13132 1459
mp 13032 13133 1459
mp 13038 13134 1459
mp 5887 13095 13135
mp 13022 1459 13136
+ 13030 5
= 13031 13138
= 6389 42
imp 13140 13022
spec 12382 5 12383
spec 13141 13030 13142
= 13100 1
= 13046 13102
subst 5753 137 17 13136 5755
refl 13037
law 13147
subst 13145 17 137 13146 13148
= 1 13046
subst 13150 13037 580 1459 13148
subst 4073 13037 13138 13149 13151
subst 13144 580 13138 13152 1459
mp 13139 13143 13153
mp 404 13137 13154
intro 13155
intro 13156
mp 13038 1459 1459
intro 13158
intro 13159
mp 13040 1459 13160
intro 13161
dne 13162
mp 13038 13157 13163
intro 13164
mp 183 1459 1459
intro 13166
intro 13167
mp 13040 1459 13168
intro 13169
dne 13170
mp 183 13165 13171
intro 13172
+ 746 17
= 13174 647
imp 13175 89
imp 2370 13176
imp 13177 89
subst 13178 362 203 1459 1459
mp 13041 13173 13179
intro 13180
mp 13032 1459 1459
intro 13182
intro 13183
mp 13034 1459 13184
intro 13185
dne 13186
mp 13032 13181 13187
intro 13188
mp 13029 1459 1459
intro 13190
intro 13191
mp 13034 1459 13192
intro 13193
dne 13194
mp 13029 13189 13195
intro 13196
= 1639 5
imp 13198 89
all 13199
imp 13200 89
+ 6268 137
= 13202 647
imp 13203 89
imp 13201 13204
imp 13205 89
subst 13206 362 203 1459 1459
mp 13035 13197 13207
mp 13025 1459 13208
intro 13209
gen 13210
mp 13005 13021 13211
intro 13212
dne 13213
intro 13214
intro 13215
gen 13216
gen 13217
gen 13218
gen 13219
gen 13220
gen 13221
mp 416 13002 13222
intro 13223
s 12386
+ 13225 1
= 13226 12386
imp 13227 89
all 13228
imp 13229 89
spec 191 369 1459
+ 12404 1
= 13232 12386
imp 13233 89
all 13234
imp 13235 89
= 13226 12404
imp 13237 89
all 13238
imp 13239 89
+ 11891 362
s 13241
+ 13242 1
* 642 17
+ 13244 137
= 13243 13245
imp 13246 89
all 13247
imp 13248 89
+ 13245 1
= 13250 5
imp 13251 89
all 13252
imp 13253 89
= 13243 5
imp 13255 89
all 13256
imp 13257 89
imp 13254 13258
imp 13249 13259
* 3294 137
+ 13261 580
s 13262
+ 13263 1
= 13264 17
imp 13265 89
all 13266
imp 13267 89
= 13264 5
imp 13269 89
all 13270
imp 13271 89
imp 118 13272
imp 13268 13273
all 13274
s 369
spec 135 13276 1459
spec 13275 372 13277
spec 13260 369 13278
+ 9647 363
+ 13280 1
= 13281 12404
imp 13282 89
all 13283
imp 13284 89
= 13226 13280
imp 13286 89
all 13287
imp 13288 89
+ 11891 642
= 13243 13290
imp 13291 89
all 13292
imp 13293 89
+ 13290 1
= 13295 5
imp 13296 89
all 13297
imp 13298 89
imp 13299 13258
imp 13294 13300
+ 368 360
spec 13275 13302 13277
spec 13301 372 13303
+ 9647 360
+ 13305 1
= 13306 13280
imp 13307 89
all 13308
imp 13309 89
= 13226 13305
imp 13311 89
all 13312
imp 13313 89
+ 11891 363
= 13243 13315
imp 13316 89
all 13317
imp 13318 89
+ 13315 1
= 13320 5
imp 13321 89
all 13322
imp 13323 89
imp 13324 13258
imp 13319 13325
+ 368 238
spec 13275 13327 13277
spec 13326 13302 13328
= 13276 13327
= 13225 1
imp 13331 13258
spec 120 13276 1459
spec 13332 13327 13333
= 1 13305
addS 368 122
law 13336
refl 13327
law 13338
subst 13335 13327 13276 13337 13339
mp 13330 13334 13340
mp 13314 13329 13341
+ 9647 1
= 13343 9647
imp 13344 89
all 13345
imp 13346 89
+ 11891 1
= 13348 11891
imp 13349 89
all 13350
imp 13351 89
+ 11891 5
= 13320 13353
imp 13354 89
all 13355
imp 13356 89
imp 13201 13357
imp 13352 13358
+ 13261 1
= 13360 13261
imp 13361 89
all 13362
imp 13363 89
+ 13261 17
+ 13365 1
+ 13261 5
= 13366 13367
imp 13368 89
all 13369
imp 13370 89
imp 118 13371
imp 13364 13372
all 13373
+ 4146 1
= 13375 122
imp 13376 89
all 13377
imp 13378 89
+ 4146 17
+ 13380 1
= 13381 145
imp 13382 89
all 13383
imp 13384 89
imp 118 13385
imp 13379 13386
all 13387
all 13388
spec 154 368 1459
spec 13389 368 13390
spec 13374 238 13391
spec 13359 360 13392
spec 102 368 1459
mp 13347 13393 13394
mp 367 13395 1459
mp 13310 13342 13396
mp 13289 13304 13397
+ 719 1
= 13399 12404
imp 13400 89
all 13401
imp 13402 89
= 13281 719
imp 13404 89
all 13405
imp 13406 89
= 13295 13244
imp 13408 89
all 13409
imp 13410 89
+ 13244 1
= 13412 5
imp 13413 89
all 13414
imp 13415 89
imp 13416 13299
imp 13411 13417
+ 13261 3294
+ 13419 1
= 13420 17
imp 13421 89
all 13422
imp 13423 89
= 13420 5
imp 13425 89
all 13426
imp 13427 89
imp 118 13428
imp 13424 13429
all 13430
spec 135 13302 1459
spec 13431 371 13432
spec 13418 372 13433
* 363 178
+ 13435 1
= 13436 719
imp 13437 89
all 13438
imp 13439 89
= 13281 13435
imp 13441 89
all 13442
imp 13443 89
* 642 238
= 13295 13445
imp 13446 89
all 13447
imp 13448 89
+ 13445 1
= 13450 5
imp 13451 89
all 13452
imp 13453 89
imp 13454 13299
imp 13449 13455
* 360 6
spec 13431 13457 13432
spec 13456 371 13458
= 13302 13457
= 13280 1
imp 13461 13299
spec 120 13302 1459
spec 13462 13457 13463
= 1 13435
mulS 360 5
law 13466
refl 13457
law 13468
subst 13465 13457 13302 13467 13469
mp 13460 13464 13470
mp 13444 13459 13471
= 13450 4697
imp 13473 89
all 13474
imp 13475 89
imp 2370 13476
imp 11890 13477
= 4032 3294
imp 13479 89
all 13480
imp 13481 89
* 3294 17
+ 13483 1
= 13484 4887
imp 13485 89
all 13486
imp 13487 89
imp 118 13488
imp 13482 13489
all 13490
= 4045 122
imp 13492 89
all 13493
imp 13494 89
* 3333 17
+ 13496 1
= 13497 158
imp 13498 89
all 13499
imp 13500 89
imp 118 13501
imp 13495 13502
all 13503
all 13504
spec 167 360 1459
spec 13505 360 13506
spec 13491 6 13507
spec 13478 1 13508
mp 11886 13509 11924
mp 196 13510 1459
mp 13440 13472 13511
mp 13407 13434 13512
= 372 372
spec 13401 17 1459
mp 13514 13515 12518
intro 13516
mp 13403 13513 13517
mp 13285 13398 13518
mp 13240 13279 13519
= 372 369
= 12404 1
imp 13522 13254
spec 120 372 1459
spec 13523 369 13524
= 1 12386
refl 369
law 13527
subst 13526 369 362 1459 13528
subst 13522 362 369 13529 1459
mp 13521 13525 13530
mp 13236 13520 13531
mp 13230 13231 13532
intro 13533
mp 196 13534 2992
intro 13535
dne 13536
intro 13537
intro 13538
intro 13539
gen 13540
gen 13541
gen 13542
gen 13543
gen 13544
gen 13545
mp 382 13224 13546
intro 13547
imp 826 822
spec 216 5 1459
spec 13549 1 13550
mp 210 13551 1459
mp 214 2107 13552
subst 1322 1 5 1459 1994
mp 114 2066 13554
mp 118 1459 13555
intro 13556
mp 1340 13553 13557
intro 13558
gen 13559
gen 13560
mp 359 13548 13561
intro 13562
mp 348 2435 2499
intro 13564
dne 13565
mp 345 13566 2491
intro 13567
dne 13568
mp 331 1459 13569
intro 13570
spec 97 5 1459
subst 339 51 1 12748 13572
mp 331 1459 13573
intro 13574
mp 321 13571 13575
intro 13576
dne 13577
intro 13578
gen 13579
gen 13580
mp 356 13563 13581
intro 13582
= 261 137
imp 13584 89
imp 260 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
imp 230 13593
spec 273 5 1459
spec 13594 1 13595
mp 230 13596 2195
imp 1444 89
imp 1529 89
all 13599
imp 13600 89
spec 13599 5 1459
imp 291 12598
spec 12680 5 12685
spec 13603 1 13604
mp 265 13605 1459
mp 298 13602 13606
intro 13607
mp 13601 1459 13608
intro 13609
gen 13610
mp 267 1459 13611
intro 13612
dne 13613
mp 13598 1459 13614
intro 13615
gen 13616
mp 270 13597 13617
intro 13618
dne 13619
mp 315 1459 13620
intro 13621
= 0 0
imp 201 13623
+ 1935 1
= 13625 17
imp 13626 89
imp 335 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 230 13632
imp 13633 89
imp 13624 13634
imp 13635 89
spec 313 0 1459
intro 1978
mp 13624 1459 13638
spec 2672 1 2673
mp 230 13640 1459
mp 1920 13641 2237
intro 13642
dne 13643
intro 13644
mp 13633 13639 13645
intro 13646
mp 13636 13637 13647
intro 13648
mp 315 1459 13649
intro 13650
mp 202 13622 13651
intro 13652
dne 13653
gen 13654
gen 13655
mp 317 13583 13656
intro 13657
spec 2672 17 2673
imp 196 230
imp 10666 13660
spec 2683 203 2684
spec 13661 17 13662
spec 12729 1 12730
mp 107 13664 1926
mp 236 13663 13665
mp 260 1459 1459
intro 13667
intro 13668
mp 264 1459 13669
intro 13670
dne 13671
mp 260 13666 13672
mp 281 13659 13673
subst 2005 17 0 1459 6262
mp 12768 13674 13675
intro 13676
dne 13677
intro 13678
mp 277 1459 13679
spec 292 1 1459
mp 265 13681 1459
intro 13682
intro 13683
mp 295 13680 13684
intro 13685
intro 13686
gen 13687
gen 13688
gen 13689
gen 13690
mp 303 13658 13691
intro 13692
imp 425 89
all 13694
imp 13695 89
imp 1451 89
all 13697
imp 13698 89
+ 9779 5
= 13700 137
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
imp 2329 13705
imp 13706 89
imp 13707 89
all 13708
spec 255 1 1459
spec 254 17 13710
+ 9103 1
= 13712 362
imp 13713 89
imp 8061 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
+ 368 1
= 13723 580
imp 13724 89
imp 8147 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
spec 13731 1 1459
imp 476 13702
imp 13735 89
spec 13717 5 1459
mp 13701 12562 1459
intro 13738
mp 13736 13737 13739
intro 13740
mp 13719 13734 13741
intro 13742
mp 13733 1459 13743
intro 13744
gen 13745
mp 13703 1459 13746
intro 13747
dne 13748
intro 13749
mp 13704 1459 1459
intro 13751
intro 13752
mp 13706 1459 13753
intro 13754
dne 13755
mp 13704 13750 13756
intro 13757
mp 2329 1459 1459
intro 13759
intro 13760
mp 13706 1459 13761
intro 13762
dne 13763
mp 2329 13758 13764
intro 13765
mp 13707 13766 1459
mp 13722 1459 13767
intro 13768
gen 13769
mp 13709 13711 13770
intro 13771
dne 13772
subst 13699 203 5 9796 13773
mp 13696 1459 13774
intro 13775
gen 13776
mp 206 9778 13777
intro 13778
dne 13779
intro 13780
gen 13781
gen 13782
mp 274 13693 13783
intro 13784
= 244 178
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 242 13790
imp 13791 89
imp 13792 89
all 13793
imp 13794 89
imp 254 13795
all 13796
= 13700 0
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 2329 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
ind 254
+ 58 0
= 13809 0
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
imp 236 13814
imp 13815 89
spec 13805 0 1459
* 203 0
+ 13818 0
= 13819 0
spec 13811 0 1459
* 6 0
+ 13822 0
= 13823 1
mul0 203
law 13825
add0 13818
law 13827
subst 13824 13818 0 13826 13828
mp 13820 13821 13829
intro 13830
mp 13813 10604 13831
intro 13832
mp 13816 13817 13833
intro 13834
mp 13807 13808 13835
+ 371 5
= 13837 238
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 8061 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
mp 248 1459 1459
intro 13848
intro 13849
mp 250 1459 13850
intro 13851
dne 13852
+ 9168 5
= 13854 360
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 8147 13859
imp 13860 89
imp 13861 89
all 13862
imp 13863 89
= 6 238
imp 13865 89
= 3669 360
imp 13867 89
all 13868
imp 13869 89
+ 371 178
= 13871 238
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
imp 13870 13876
imp 13877 89
spec 13862 6 1459
imp 8989 89
= 3675 5
imp 13881 89
all 13882
imp 13883 89
imp 13880 13884
imp 2370 13885
spec 220 6 1459
spec 13886 238 13887
mp 5096 13888 1459
mp 13866 13889 1459
mp 13870 1459 13890
+ 243 6
= 13892 178
spec 13873 1 1459
+ 368 178
= 13895 1
s 244
s 12374
= 13898 203
refl 13897
law 13900
subst 13899 244 17 1459 13901
addS 243 5
law 13903
subst 13896 13897 178 13902 13904
mp 13893 13894 13905
intro 13906
mp 13875 13891 13907
intro 13908
mp 13878 13879 13909
intro 13910
mp 13864 1459 13911
intro 13912
+ 371 0
= 13914 238
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
imp 5950 13919
imp 13920 89
spec 13862 0 1459
spec 236 122 1459
mp 5950 1459 13923
* 238 203
+ 13925 0
= 13926 178
spec 13916 203 1459
+ 13457 0
= 13929 1
+ 243 238
= 13302 1
+ 64 1
+ 64 178
= 13933 13934
= 1 360
subst 10673 6 238 1459 10892
refl 238
law 13938
subst 13936 238 6 13937 13939
+ 58 6
refl 13941
law 13942
subst 13935 6 238 13940 13943
subst 13932 13892 178 13905 13944
mulS 238 1
law 13946
add0 13925
law 13948
subst 13930 13925 13931 13947 13949
subst 13930 13931 178 13945 13950
mp 13927 13928 13951
intro 13952
mp 13918 13924 13953
intro 13954
mp 13921 13922 13955
intro 13956
mp 13864 1459 13957
intro 13958
mp 13866 13913 13959
intro 13960
dne 13961
mp 13864 1459 13962
intro 13963
gen 13964
mp 247 13853 13965
intro 13966
dne 13967
intro 13968
mp 250 1459 12546
intro 13970
dne 13971
mp 242 13969 13972
mp 13847 1459 13973
intro 13974
gen 13975
mp 253 1459 13976
intro 13977
dne 13978
intro 13979
gen 13980
mp 13797 13836 13981
gen 13982
mp 256 13785 13983
intro 13984
gen 13665
mp 237 13985 13986
intro 13987
spec 208 1 1459
mp 202 13989 13643
intro 13990
gen 13991
mp 232 13988 13992
intro 13993
spec 3268 1 3269
spec 2372 5 13995
spec 3965 1 3966
mp 118 13997 1459
mp 197 13998 1459
mp 196 13996 13999
mp 214 14000 1459
mp 3246 3247 14001
intro 14002
dne 14003
intro 14004
intro 14005
gen 14006
gen 14007
mp 225 13994 14008
intro 14009
mp 202 13989 1459
= 361 122
imp 14012 89
all 14013
imp 14014 89
spec 14013 1 1459
+ 360 5
= 14017 1
= 1 143
refl 145
law 14020
subst 14019 145 17 1459 14021
subst 2005 17 145 14022 6262
= 14017 138
+ 51 4877
+ 122 203
+ 137 6
= 1 14027
= 14027 1
+ 122 226
+ 137 6601
= 14031 1
+ 51 123
+ 51 4684
= 14034 226
spec 6840 1 6841
refl 14033
law 14037
subst 14035 123 4877 14036 14038
+ 137 226
+ 51 138
= 14040 14041
spec 6852 51 6853
spec 14042 1 14043
subst 14032 14033 14025 14039 14044
= 14027 138
refl 14026
law 14047
subst 14046 203 226 9039 14048
subst 14029 14030 14025 14045 14049
subst 14028 14026 14025 14050 14048
+ 7226 1
+ 6583 5
= 14053 1
+ 6583 1
= 14055 14041
spec 8430 122 8431
spec 14056 1 14057
subst 14054 14033 14025 14039 14058
= 14017 13
refl 383
law 14061
subst 14060 238 7226 7449 14062
subst 14018 14052 14025 14059 14063
subst 14018 14025 14026 14051 14064
subst 14024 203 5 9796 14065
subst 14018 145 17 14023 14066
mp 2363 14016 14067
intro 14068
mp 14015 1459 14069
intro 14070
gen 14071
mp 206 14011 14072
intro 14073
dne 14074
mp 2366 1459 14075
intro 14076
= 122 123
= 1 7435
refl 8997
law 14080
subst 14079 8997 17 9412 14081
subst 14078 0 1 2237 14082
subst 1933 25 5 1459 14083
mp 37 1459 14084
intro 14085
dne 14086
mp 2366 1459 14087
intro 14088
mp 202 14077 14089
intro 14090
dne 14091
mp 2366 1459 14092
intro 14093
gen 14094
mp 117 1459 14095
intro 14096
dne 14097
intro 14098
intro 14099
gen 14100
gen 14101
mp 221 14010 14102
intro 14103
= 8 178
imp 14105 89
all 14106
imp 14107 89
imp 1293 14108
all 14109
imp 216 14110
all 14111
imp 107 89
imp 14113 10577
all 14114
ind 216
mp 107 1459 1926
intro 14117
dne 14118
intro 14119
gen 14120
mp 14115 14116 14121
= 25 238
imp 14123 89
all 14124
imp 14125 89
spec 185 1 1459
spec 184 17 14127
imp 10630 860
spec 14129 1 1459
imp 1020 13029
spec 185 17 1459
spec 14131 1 14132
mp 131 14133 1459
subst 3265 203 5 9796 14134
mp 2366 1459 14135
intro 14136
mp 826 14130 14137
mp 822 14128 14138
subst 10626 203 5 9796 14139
mp 14126 1459 14140
intro 14141
gen 14142
mp 206 14011 14143
intro 14144
dne 14145
mp 14108 1459 14146
intro 14147
spec 107 6 1459
subst 10560 0 1 2237 14149
mp 14108 1459 14150
intro 14151
mp 202 14148 14152
intro 14153
dne 14154
intro 14155
gen 14156
intro 14157
gen 14158
mp 14112 14122 14159
mp 217 14104 14160
intro 14161
= 203 0
imp 14163 89
= 6 203
imp 14165 89
all 14166
imp 14167 89
imp 14164 14168
imp 208 14169
all 14170
imp 13623 89
= 0 203
imp 14173 89
all 14174
imp 14175 89
imp 14172 14176
ind 208
mp 13623 1459 1978
intro 14179
dne 14180
intro 14181
mp 14177 14178 14182
= 203 203
spec 14166 1 1459
refl 203
law 14186
mp 14184 14185 14187
intro 14188
intro 14189
intro 14190
gen 14191
mp 14171 14183 14192
mp 209 14162 14193
intro 14194
mp 196 13996 1459
spec 120 1 1459
spec 119 5 14197
subst 1581 5 1 1459 1788
mp 1322 14198 14199
mp 214 14196 14200
mp 3246 3247 14201
intro 14202
intro 14203
gen 14204
gen 14205
mp 200 14195 14206
intro 14207
nz 1
law 14209
+ 5 203
= 14211 8995
+ 1 6
= 14213 3205
= 6 0
imp 14214 14215
+ 1 178
= 14217 13
= 178 5
imp 14218 14219
all 14220
spec 46 203 1459
spec 14221 0 14222
spec 14216 5 14223
+ 17 6
= 14225 1
= 1 8997
refl 8995
law 14228
subst 14227 8995 5 9001 14229
subst 8973 5 8995 14230 1459
+ 17 6601
= 14232 1
+ 17 226
= 14234 8983
spec 6693 51 6694
spec 14235 1 14236
subst 14233 7913 8970 8981 14237
= 14225 25
refl 14211
law 14240
subst 14239 203 226 9039 14241
subst 14226 7912 8970 14238 14242
subst 14226 8970 7 9016 14243
subst 14226 7 8995 14231 14244
mp 14212 14224 14245
mp 14163 14210 14246
mp 89 1459 14247
intro 14248
gen 14249
mp 189 1459 14250
intro 14251
dne 14252
intro 14253
gen 14254
mp 192 14208 14255
intro 14256
spec 10902 1 1459
+ 238 5
= 14259 203
= 1 145
refl 25
law 14262
subst 14261 25 5 1459 14263
subst 1581 5 25 14264 1788
= 14259 1
+ 51 42
s 25
s 145
= 1 14269
= 14269 1
+ 42 51
+ 5 122
+ 14273 51
= 14274 1
+ 1 8974
spec 7914 17 7916
+ 1 8992
+ 5 7431
= 14279 8
refl 14278
law 14281
subst 14280 8992 8974 9407 14282
+ 14273 1
= 14284 6691
spec 22 17 6385
spec 14285 51 14286
subst 14275 14278 14276 14283 14287
subst 14275 14276 14267 14277 14288
s 42
= 1 14274
+ 42 0
s 14292
+ 14273 0
s 14294
= 14295 203
add0 42
law 14297
refl 14293
law 14299
subst 14296 14292 42 14298 14300
addS 42 0
law 14302
subst 14275 14293 14290 14301 14303
refl 14272
law 14305
subst 14291 14272 14290 14304 14306
= 14269 203
spec 4878 1 4879
refl 14268
law 14310
subst 14308 25 42 14309 14311
subst 14271 14290 14272 14307 14312
subst 14271 14272 14267 14289 14313
subst 14270 14268 14267 14314 14311
+ 7226 5
= 14316 1
+ 51 145
= 14318 226
refl 8983
law 14320
subst 14319 25 42 14309 14321
= 14052 14033
spec 8430 17 8431
spec 14323 1 14324
subst 14317 8983 14267 14322 14325
= 14259 13
refl 179
law 14328
subst 14327 178 8974 9422 14329
subst 14266 8982 14267 14326 14330
subst 14266 14267 14268 14315 14331
subst 14260 25 5 14265 14332
mp 180 14258 14333
intro 14334
mp 10904 1459 14335
intro 14336
gen 14337
mp 117 1459 14338
intro 14339
dne 14340
intro 14341
gen 14342
gen 14343
mp 186 14257 14344
intro 14345
spec 140 1 1459
+ 123 5
= 14348 18
= 7151 123
= 4684 122
imp 14350 14351
= 4551 8
= 4550 5
imp 14353 14354
all 14355
spec 40 123 1459
spec 14356 17 14357
spec 14352 5 14358
+ 4684 17
= 14360 1
+ 1 14273
+ 143 5
= 1 14363
= 14363 1
+ 17 137
+ 14366 5
= 14367 1
+ 5 4877
spec 32 122 6709
+ 17 4684
= 14371 25
refl 6691
law 14373
subst 14372 123 4877 14036 14374
+ 14366 1
+ 17 138
= 14376 14377
spec 6342 122 6343
spec 14378 1 14379
subst 14368 6691 14369 14375 14380
subst 14368 14369 14362 14370 14381
= 14363 13
spec 6840 5 6841
refl 169
law 14385
subst 14383 145 14273 14384 14386
subst 14365 14284 14362 14382 14387
subst 14364 169 14362 14388 14386
+ 4877 5
+ 5 137
+ 14391 17
= 14392 1
+ 1 145
+ 5 143
= 14395 8
refl 14394
law 14397
subst 14396 145 14273 14384 14398
+ 14391 1
= 14400 6861
spec 22 122 6385
spec 14401 5 14402
subst 14393 14394 14362 14399 14403
= 14360 42
refl 14348
law 14406
subst 14405 123 4877 14036 14407
subst 14361 14390 14362 14404 14408
subst 14361 14362 169 14389 14409
subst 14361 169 18 1459 14410
mp 14349 14359 14411
mp 124 14347 14412
intro 14413
mp 142 1459 14414
intro 14415
gen 14416
mp 172 1459 14417
intro 14418
dne 14419
intro 14420
gen 14421
gen 14422
gen 14423
mp 177 14346 14424
intro 14425
= 12819 156
imp 14427 89
all 14428
imp 14429 89
* 580 137
+ 14431 1
= 14432 12818
imp 14433 89
all 14434
imp 14435 89
+ 3160 1498
+ 12818 14437
= 14438 156
spec 14434 14437 1459
+ 3431 64
+ 14431 14441
= 14442 746
= 1 6225
refl 944
law 14445
subst 14444 944 137 1459 14446
subst 5753 137 944 14447 5755
* 6225 5
+ 3431 14449
+ 14431 14450
* 6225 1
= 14451 14452
= 1 4684
refl 123
law 14455
subst 14454 123 17 1459 14456
subst 2005 17 123 14457 6262
= 14451 1
+ 3160 1156
+ 6268 14460
+ 64 14461
* 944 123
* 6225 4684
= 1 14464
= 14464 1
+ 5 362
* 14467 4877
+ 17 580
* 14469 14391
= 14470 1
+ 64 3160
+ 6268 1156
+ 14472 14473
+ 2049 3431
+ 581 3302
+ 14475 14476
= 14477 1
+ 3160 14473
+ 64 14479
+ 3431 14476
+ 2049 14481
= 14482 7102
+ 3431 6312
+ 581 8415
= 14484 14485
spec 9466 6268 9467
spec 14486 1156 14487
refl 14480
law 14489
subst 14483 14479 14461 14488 14490
+ 14475 1
+ 2049 8415
= 14492 14493
spec 7217 3160 7218
spec 14494 14473 14495
subst 14478 14480 14462 14491 14496
* 5 4877
* 362 4877
+ 14498 14499
* 17 14391
* 580 14391
+ 14501 14502
= 14503 1
+ 14472 14499
+ 14475 14502
= 14506 14492
= 14502 1
+ 2520 12818
+ 2542 14431
= 14510 1
+ 6268 12818
+ 581 14431
= 14513 6312
spec 6926 122 6927
refl 14512
law 14516
subst 14514 12818 1156 14515 14517
+ 1 14431
= 14510 14519
refl 14509
law 14521
subst 14520 2520 6268 6928 14522
subst 14511 14512 14473 14518 14523
* 580 8
+ 2542 6925
= 14525 14526
* 647 8
+ 12863 9610
= 14528 14529
all 14530
spec 74 362 1459
spec 14531 1 14532
spec 14527 122 14533
subst 14508 14509 14473 14524 14534
refl 14505
law 14536
subst 14507 14499 14473 14535 14537
+ 1 14502
= 14503 14539
= 14501 1
+ 59 3160
+ 69 3431
= 14543 9286
refl 14542
law 14545
subst 14544 59 64 2054 14546
spec 6452 1 6453
spec 72 122 14548
subst 14541 14542 14472 14547 14549
refl 14500
law 14551
subst 14540 14498 14472 14550 14552
subst 14504 14505 14474 14538 14553
* 14469 1
+ 70 6925
= 14555 14556
* 145 1
+ 796 59
= 14558 14559
all 14560
spec 80 5 1459
spec 14561 362 14562
spec 14557 4877 14563
subst 14471 14500 14474 14554 14564
subst 14471 14474 14462 14497 14565
* 14467 123
* 14469 4684
= 14568 14555
refl 14567
law 14570
subst 14569 123 4877 14036 14571
* 1 4684
= 14464 14573
spec 6545 5 6546
refl 14463
law 14576
subst 14574 944 14467 14575 14577
subst 14466 14567 14468 14572 14578
subst 14466 14468 14462 14566 14579
subst 14465 14463 14462 14580 14577
+ 6268 3160
+ 64 14582
+ 1156 14583
+ 581 3431
+ 2049 14585
+ 3302 14586
= 14587 1
+ 1156 14582
+ 64 14589
+ 3302 14585
+ 2049 14591
= 14592 7102
= 14591 1
+ 1156 3160
+ 6268 14595
+ 3302 3431
+ 581 14597
= 14598 6312
+ 3302 1
+ 1 3302
= 14600 14601
spec 15 1156 1459
spec 14602 3160 14603
refl 14596
law 14605
subst 14599 14595 14460 14604 14606
+ 3302 6312
+ 581 14600
= 14608 14609
+ 3341 8
+ 3341 1
+ 5 14612
= 14611 14613
all 14614
spec 34 1156 1459
spec 14615 6268 14616
spec 14610 3160 14617
subst 14594 14596 14461 14607 14618
refl 14590
law 14620
subst 14593 14589 14461 14619 14621
+ 3302 7102
+ 2049 14600
= 14623 14624
spec 14615 64 14616
spec 14625 14582 14626
subst 14588 14590 14462 14622 14627
* 944 1
+ 3160 14629
+ 1156 14630
+ 3302 14450
= 14632 14600
= 14450 1
+ 64 6268
+ 3160 14635
+ 2049 581
+ 3431 14637
= 14638 1
+ 3160 6268
+ 64 14640
+ 3431 581
+ 2049 14642
= 14643 7102
spec 9287 6268 9288
refl 14641
law 14646
subst 14644 14640 14582 14645 14647
+ 3431 7102
= 14649 14493
spec 9466 64 9467
spec 14650 6268 14651
subst 14639 14641 14583 14648 14652
= 14450 8415
= 14449 1
* 14467 1
* 14469 5
= 14657 1
+ 59 2520
+ 69 2542
= 14660 1
+ 64 2520
+ 2049 2542
= 14663 7102
refl 14662
law 14665
subst 14664 2520 6268 6928 14666
= 14660 6932
refl 14659
law 14669
subst 14668 59 64 2054 14670
subst 14661 14662 14635 14667 14671
spec 14557 1 14563
subst 14658 14659 14635 14672 14673
= 14449 64
refl 14629
law 14676
subst 14675 944 14467 14575 14677
subst 14655 14656 14635 14674 14678
refl 14630
law 14680
subst 14654 14629 14635 14679 14681
subst 14634 14636 14583 14653 14682
refl 14631
law 14684
subst 14633 14630 14583 14683 14685
+ 1 14450
= 14451 14687
+ 12818 14630
refl 14689
law 14690
subst 14688 12818 1156 14515 14691
subst 14459 14631 14584 14686 14692
subst 14459 14584 14462 14628 14693
subst 14459 14462 14463 14581 14694
subst 14453 123 17 14458 14695
subst 14443 944 137 14448 14696
mp 14439 14440 14697
intro 14698
mp 14436 1459 14699
intro 14700
gen 14701
mp 126 1459 14702
intro 14703
dne 14704
mp 14430 1459 14705
intro 14706
gen 14707
mp 141 1459 14708
intro 14709
dne 14710
intro 14711
intro 14712
gen 14713
gen 14714
gen 14715
gen 14716
mp 168 14426 14717
intro 14718
+ 362 122
+ 14720 1
= 14721 143
imp 14722 89
all 14723
imp 14724 89
+ 580 137
+ 14726 1
= 14727 14720
imp 14728 89
all 14729
imp 14730 89
+ 14720 8
= 14732 143
spec 14729 8 1459
+ 14726 18
= 14735 4877
+ 6225 1
= 14735 14737
= 14735 1
+ 122 362
+ 5 14740
+ 1 14741
+ 944 123
+ 6225 4684
= 1 14744
= 14744 1
+ 14467 4877
+ 14469 14391
= 14748 1
+ 1 14740
+ 5 14750
spec 32 14740 6709
+ 362 4877
+ 5 14753
+ 580 14391
+ 17 14755
= 14756 25
= 14755 1
+ 1 14720
+ 5 14726
= 14760 8
spec 6545 122 6546
refl 14759
law 14763
subst 14761 14720 14740 14762 14764
+ 580 8
+ 5 1821
= 14766 14767
+ 647 8
+ 5 4621
= 14769 14770
all 14771
spec 34 362 1459
spec 14772 1 14773
spec 14768 122 14774
subst 14758 14759 14750 14765 14775
refl 14754
law 14777
subst 14757 14753 14750 14776 14778
+ 14469 1
+ 17 1821
= 14780 14781
spec 6342 362 6343
spec 14782 4877 14783
subst 14749 14754 14751 14779 14784
subst 14749 14751 14742 14752 14785
+ 14467 123
+ 14469 4684
= 14788 14780
refl 14787
law 14790
subst 14789 123 4877 14036 14791
+ 1 4684
= 14744 14793
refl 14743
law 14795
subst 14794 944 14467 14575 14796
subst 14746 14787 14747 14792 14797
subst 14746 14747 14742 14786 14798
subst 14745 14743 14742 14799 14796
+ 14740 13
+ 137 580
+ 14802 6395
= 14803 1
+ 1 14467
+ 122 14805
+ 5 14469
+ 137 14807
= 14808 1
+ 122 14467
+ 1 14810
+ 137 14469
+ 5 14812
= 14813 8
+ 137 25
= 14815 14377
spec 6852 5 6853
spec 14816 362 14817
refl 14811
law 14819
subst 14814 14810 14741 14818 14820
spec 6862 14467 6863
subst 14809 14811 14742 14821 14822
+ 362 13
+ 122 14824
+ 580 6395
+ 137 14826
= 14827 138
= 14826 1
+ 1 944
+ 5 6225
= 14831 8
refl 14830
law 14833
subst 14832 944 14467 14575 14834
spec 14768 5 14774
subst 14829 14830 14805 14835 14836
refl 14825
law 14838
subst 14828 14824 14805 14837 14839
+ 14802 1
+ 137 1821
= 14841 14842
+ 944 1
= 14844 6849
all 14845
spec 23 122 1459
spec 14846 362 14847
spec 14843 13 14848
subst 14804 14825 14806 14840 14849
subst 14804 14806 14742 14823 14850
+ 14740 8
+ 14802 18
= 14853 14841
refl 14852
law 14855
subst 14854 8 13 6651 14856
+ 1 18
= 14735 14858
refl 14732
law 14860
subst 14859 14720 14740 14762 14861
subst 14739 14852 14801 14857 14862
subst 14739 14801 14742 14851 14863
subst 14739 14742 14743 14800 14864
subst 14738 123 17 14458 14865
subst 14736 944 137 14448 14866
mp 14733 14734 14867
intro 14868
mp 14731 1459 14869
intro 14870
gen 14871
mp 126 1459 14872
intro 14873
dne 14874
mp 14725 1459 14875
intro 14876
gen 14877
mp 141 1459 14878
intro 14879
dne 14880
intro 14881
intro 14882
gen 14883
gen 14884
gen 14885
gen 14886
mp 155 14719 14887
intro 14888
= 6860 17
spec 10816 8 1459
+ 362 18
= 14892 1
= 14892 13
= 1 4550
subst 14895 4684 122 1459 4691
refl 122
law 14897
subst 1847 122 4684 14896 14898
+ 1 14391
+ 4550 5
= 1 14901
= 14901 1
+ 4874 5
= 14904 1
+ 5 6389
spec 32 137 6709
+ 17 944
= 14908 25
spec 6616 1 6617
refl 6861
law 14911
subst 14909 138 6389 14910 14912
+ 4874 1
+ 17 1806
= 14914 14915
spec 6342 137 6343
spec 14916 1 14917
subst 14905 6861 14906 14913 14918
subst 14905 14906 14900 14907 14919
= 14901 13
spec 6616 5 6617
refl 7151
law 14923
subst 14921 4684 14391 14922 14924
subst 14903 14400 14900 14920 14925
subst 14902 7151 14900 14926 14924
+ 137 13
+ 362 6395
= 14929 1
+ 5 4550
= 14931 8
refl 14793
law 14933
subst 14932 4684 14391 14922 14934
all 14768
spec 34 137 1459
spec 14936 1 14937
spec 6851 5 14938
subst 14930 14793 14900 14935 14939
= 14892 1806
refl 6860
law 14942
subst 14941 8 13 6651 14943
subst 14893 14928 14900 14940 14944
subst 14893 14900 7151 14927 14945
subst 14894 4684 122 14899 14946
subst 14893 123 17 14458 14947
mp 14890 14891 14948
intro 14949
mp 10818 1459 14950
intro 14951
gen 14952
mp 126 1459 14953
intro 14954
dne 14955
mp 5893 1459 14956
intro 14957
gen 14958
mp 126 1459 14959
intro 14960
dne 14961
intro 14962
intro 14963
gen 14964
gen 14965
gen 14966
mp 136 14889 14967
intro 14968
= 8995 1
spec 116 0 1459
= 8997 1
subst 14972 5 1 1459 9001
mp 14970 14971 14973
intro 14974
intro 14975
gen 14976
gen 14977
mp 121 14969 14978
intro 14979
= 3223 203
spec 110 51 1459
= 1 6
subst 14983 203 226 9039 14187
subst 9025 226 203 14984 9023
mp 14981 14982 14985
intro 14986
gen 14987
mp 113 14980 14988
intro 14989
spec 105 1 1459
spec 3 1 1459
mp 3 14991 14992
intro 14993
gen 14994
mp 108 14990 14995
intro 14996
= 3205 1
spec 100 0 1459
mp 14998 14999 9029
intro 15000
gen 15001
mp 103 14997 15002
intro 15003
spec 95 1 1459
mp 56 15005 2079
intro 15006
gen 15007
mp 98 15004 15008
intro 15009
spec 90 51 1459
mp 53 15011 6496
intro 15012
gen 15013
mp 93 15010 15014
intro 15015
* 69 203
* 5 203
* 17 15018
= 15017 15019
imp 84 15020
all 15021
* 59 0
* 5 2248
= 15023 15024
ind 84
* 69 0
= 15027 1
= 2803 70
= 1 1935
mul0 1
law 15031
refl 2248
law 15033
subst 15030 2248 0 15032 15034
refl 1935
law 15036
subst 15029 0 2248 15035 15037
= 1 2803
subst 15039 1935 0 1937 15037
subst 1920 1935 15024 15038 15040
mul0 59
law 15042
subst 15028 0 15024 15041 15043
mp 15025 15026 15044
* 286 6
= 15046 1
+ 82 69
* 286 5
+ 15049 286
= 15050 1
+ 83 69
+ 9718 286
= 15053 1
+ 59 5
* 17 15055
+ 69 17
* 122 15057
= 15058 796
* 17 6
= 1 15060
mulS 5 1
law 15062
refl 15018
law 15064
subst 15061 15018 15055 15063 15065
refl 15056
law 15067
subst 15059 15055 15018 15066 15068
= 1 15058
* 122 261
+ 9718 796
= 15071 15072
spec 7284 59 7285
spec 15073 5 15074
subst 15070 15056 15052 15075 15068
subst 15054 15056 15019 15069 15076
= 15050 8775
refl 15048
law 15079
subst 15078 82 83 1459 15080
subst 15051 15052 15019 15077 15081
mulS 69 1
law 15083
subst 15047 15048 15019 15082 15084
intro 15085
gen 15086
mp 15022 15045 15087
gen 15088
gen 15089
mp 87 15016 15090
intro 15091
+ 122 17
* 15093 5
= 15094 1
* 1 18
* 5 15093
= 15097 1
+ 2051 64
+ 3160 2049
= 15100 1
+ 70 64
+ 158 2049
= 15103 418
spec 66 1 1459
spec 65 5 15105
refl 15102
law 15107
subst 15104 64 59 15106 15108
+ 1 2049
= 15100 15110
spec 65 17 15105
refl 15099
law 15113
subst 15111 2051 70 15112 15114
subst 15101 15102 77 15109 15115
* 5 123
+ 3160 59
= 15117 15118
spec 73 17 6488
spec 15119 5 15120
subst 15098 15099 77 15116 15121
* 15093 1
* 1 15093
= 15123 15124
spec 66 18 1459
spec 15125 1 15126
subst 15095 15096 77 15122 15127
gen 15128
gen 15129
gen 15130
mp 81 15092 15131
intro 15132
* 17 14211
* 17 203
+ 69 15135
= 15134 15136
imp 72 15137
all 15138
* 5 3205
+ 59 1935
= 15140 15141
ind 72
* 17 8995
= 15144 1
+ 59 0
+ 69 0
= 15147 261
refl 15146
law 15149
subst 15148 0 1935 15040 15150
= 1 15147
add0 59
law 15153
subst 15152 15146 59 15154 15150
subst 1934 15146 15141 15151 15155
= 15144 70
refl 15140
law 15158
subst 15157 3205 1 9029 15159
subst 15145 59 15141 15156 15160
mp 15142 15143 15161
* 122 14225
= 15163 1
* 17 9
s 18
* 122 15166
= 15167 1
+ 68 17
* 122 18
+ 15170 122
= 15171 1
+ 71 17
+ 286 158
+ 15174 122
= 15175 1
+ 70 17
+ 69 15177
+ 158 122
+ 286 15179
= 15180 287
* 122 6
= 1 15182
mulS 17 1
law 15184
refl 15135
law 15186
subst 15183 15135 15177 15185 15187
refl 15178
law 15189
subst 15181 15177 15135 15188 15190
+ 15174 1
+ 286 418
= 15192 15193
+ 12803 1
+ 388 8
= 15195 15196
all 15197
spec 23 69 1459
spec 15198 70 15199
spec 15194 17 15200
subst 15176 15178 15136 15191 15201
= 15171 4877
refl 15169
law 15204
subst 15203 68 71 1459 15205
subst 15172 15173 15136 15202 15206
mulS 17 8
law 15208
subst 15168 15169 15136 15207 15209
= 15163 796
addS 5 1
law 15212
refl 15134
law 15214
subst 15211 14211 9 15213 15215
subst 15164 15165 15136 15210 15216
intro 15217
gen 15218
mp 15139 15162 15219
gen 15220
gen 15221
mp 75 15133 15222
intro 15223
= 15018 12000
imp 65 15225
all 15226
= 2248 48
ind 65
= 1935 1
subst 2842 48 0 2840 2844
subst 15230 0 48 15231 15032
mp 15228 15229 15232
= 15060 1
= 15057 1
+ 64 5
* 6 17
= 1 15237
spec 62 1 1459
spec 61 5 15239
refl 12000
law 15241
subst 15238 12000 15236 15240 15242
= 15057 42
refl 15055
law 15245
subst 15244 59 64 1459 15246
subst 15235 15236 12000 15243 15247
subst 15234 15055 12000 15248 15063
intro 15249
gen 15250
mp 15227 15233 15251
gen 15252
mp 67 15224 15253
intro 15254
* 6 203
+ 15018 203
= 15256 15257
imp 61 15258
all 15259
+ 2248 0
= 13818 15261
ind 61
= 13822 1
+ 1935 0
= 1 15265
add0 2248
law 15267
refl 15261
law 15269
subst 15266 15261 2248 15268 15270
subst 1920 2248 15261 15271 15035
subst 15264 0 15261 15272 13826
mp 15262 15263 15273
* 178 6
= 15275 1
+ 9251 178
= 15277 1
+ 60 6
+ 69 5
+ 15280 178
= 15281 1
+ 60 5
s 15283
+ 15280 17
s 15285
= 15286 1
+ 15055 1
s 15288
+ 15057 5
s 15290
= 15291 1
+ 15055 203
+ 15057 6
= 15294 14213
refl 15293
law 15296
subst 15295 15055 15018 15066 15297
= 1 15294
addS 15055 1
law 15300
subst 15299 15293 15289 15301 15297
subst 15292 15293 15257 15298 15302
= 15286 203
+ 15280 1
+ 261 5
= 15305 15306
+ 927 1
+ 287 5
= 15308 15309
all 15310
spec 29 59 1459
spec 15311 1 15312
spec 15307 5 15313
refl 15284
law 15315
subst 15304 15283 15288 15314 15316
subst 15287 15289 15257 15303 15317
addS 60 5
law 15319
subst 15282 15284 15257 15318 15320
= 15277 14217
subst 15322 58 60 1459 13943
subst 15278 15279 15257 15321 15323
mulS 6 1
law 15325
subst 15276 13941 15257 15324 15326
intro 15327
gen 15328
mp 15260 15274 15329
gen 15330
mp 63 15255 15331
intro 15332
* 51 203
= 15334 203
imp 56 15335
all 15336
* 51 0
= 15338 0
ind 56
mul0 51
law 15341
mp 15339 15340 15342
* 51 6
= 15344 1
+ 55 51
+ 561 51
= 15347 1
+ 55 0
s 15349
+ 561 0
s 15351
= 15352 1
s 55
= 562 203
refl 15354
law 15356
subst 15355 55 1 1459 15357
= 15352 203
add0 55
law 15360
refl 15350
law 15362
subst 15359 15349 55 15361 15363
subst 15353 15354 203 15358 15364
addS 55 0
law 15366
subst 15348 15350 203 15365 15367
mulS 51 1
law 15369
subst 15345 15346 203 15368 15370
intro 15371
gen 15372
mp 15337 15343 15373
mp 57 15333 15374
intro 15375
= 1989 1
+ 2248 1
+ 1935 5
= 15379 1
= 15379 13
refl 15378
law 15382
subst 15381 2248 0 15032 15383
subst 15380 2 1 14992 15384
mulS 1 0
law 15386
subst 15377 15378 1 15385 15387
gen 15388
mp 54 15376 15389
intro 15390
* 0 203
= 15392 0
imp 49 15393
all 15394
* 0 0
= 15396 0
ind 49
mul0 0
law 15399
mp 15397 15398 15400
* 0 6
= 15402 1
+ 48 0
+ 2841 0
= 15405 1
add0 48
law 15407
subst 15406 48 0 1459 15408
mulS 0 1
law 15410
subst 15403 15404 0 15409 15411
intro 15412
gen 15413
mp 15395 15401 15414
mp 50 15391 15415
intro 15416
= 123 25
imp 15418 11403
= 138 8
= 137 5
imp 15420 15421
all 15422
spec 40 17 1459
spec 15423 5 15424
spec 15419 1 15425
= 145 1
= 14273 1
spec 14 5 9022
subst 15428 13 8 15429 1459
subst 15427 42 8 15430 14309
mp 36 15426 15431
intro 15432
gen 15433
gen 15434
gen 15435
mp 47 15417 15436
intro 15437
+ 17 203
= 15439 14211
imp 15440 37
imp 38 15441
all 15442
= 8995 3205
imp 15444 114
ind 38
subst 14972 3205 1 9029 1459
subst 405 8995 1 15447 14230
intro 15448
mp 15445 15446 15449
= 14268 9
inj 25 8
law 15452
+ 122 6
= 15454 1
subst 15455 14211 9 15213 1459
= 1 15454
addS 17 1
law 15458
refl 15439
law 15460
subst 15457 15439 14268 15459 15461
subst 14271 15439 9 15456 15462
mp 15451 15453 15463
mp 36 1459 15464
intro 15465
intro 15466
gen 15467
mp 15443 15450 15468
gen 15469
gen 15470
mp 41 15438 15471
intro 15472
+ 122 18
= 15474 1
+ 15093 5
= 15476 1
+ 6395 1
+ 17 122
+ 15479 1
= 15480 7129
spec 6342 17 6343
spec 15481 1 15482
= 15476 13
spec 4878 5 4879
refl 19
law 15486
subst 15484 18 6395 15485 15487
subst 15477 15478 31 15483 15488
= 1 15476
+ 15093 1
= 15491 7128
spec 7153 5 7154
spec 15492 1 15493
subst 15490 19 20 15494 15487
subst 15475 19 31 15489 15495
gen 15496
gen 15497
gen 15498
mp 35 15473 15499
intro 15500
+ 17 13
+ 145 17
= 1 15503
spec 7153 1 7154
spec 6341 5 15505
refl 26
law 15507
subst 15504 26 15502 15506 15508
= 15474 123
refl 20
law 15511
subst 15510 8 13 6651 15512
subst 15475 15502 26 15509 15513
subst 15477 20 26 15514 15494
gen 15515
gen 15516
gen 15517
mp 30 15501 15518
intro 15519
+ 18 203
+ 17 14211
= 15521 15522
imp 21 15523
all 15524
+ 8 0
+ 5 3205
= 15526 15527
ind 21
+ 18 0
= 15530 1
= 18 25
= 1 8995
refl 3205
law 15534
subst 15533 3205 1 9029 15535
refl 8
law 15537
subst 15532 1 3205 15536 15538
add0 8
law 15540
subst 15531 8 15527 15539 15541
mp 15528 15529 15542
+ 15093 6
= 15544 1
s 19
s 15476
= 15547 1
s 20
s 15474
= 15550 1
+ 17 9
+ 122 15166
= 15553 123
= 1 14225
subst 15555 14211 9 15213 14241
refl 15552
law 15557
subst 15554 9 14211 15556 15558
= 1 15553
addS 17 8
law 15561
subst 15560 15552 15549 15562 15558
subst 15551 15552 15522 15559 15563
= 15547 203
refl 15546
law 15566
subst 15565 19 20 1459 15567
subst 15548 15549 15522 15564 15568
addS 18 1
law 15570
subst 15545 15546 15522 15569 15571
intro 15572
gen 15573
mp 15525 15543 15574
gen 15575
gen 15576
mp 24 15520 15577
intro 15578
= 14211 8965
imp 14 15580
all 15581
= 3205 2
ind 14
+ 0 5
= 1 15585
refl 2
law 15587
subst 15586 2 1 14992 15588
subst 14970 1 2 15589 9029
mp 15583 15584 15590
= 15166 1
s 13
= 1 8968
spec 11 1 1459
spec 10 5 15595
subst 15594 8965 15593 15596 9041
= 15166 203
refl 9
law 15599
subst 15598 8 13 1459 15600
subst 15592 15593 8965 15597 15601
subst 14226 9 8965 15602 15213
intro 15603
gen 15604
mp 15582 15591 15605
gen 15606
mp 16 15579 15607
intro 15608
+ 6 203
s 14211
= 15610 15611
imp 10 15612
all 15613
+ 203 0
= 15615 9026
ind 10
+ 6 0
= 15618 1
subst 14165 1 3205 15536 14187
add0 203
law 15621
subst 15619 203 9026 15620 15622
mp 15616 15617 15623
+ 178 6
= 15625 1
s 7
s 8971
= 15628 1
s 9
s 15166
= 15631 203
refl 15630
law 15633
subst 15632 9 14211 15556 15634
= 15628 203
refl 15627
law 15637
subst 15636 7 9 1459 15638
subst 15629 15630 15611 15635 15639
addS 6 1
law 15641
subst 15626 15627 15611 15640 15642
intro 15643
gen 15644
mp 15614 15624 15645
gen 15646
mp 12 15609 15647
intro 15648
+ 0 203
= 15650 203
imp 3 15651
all 15652
+ 0 0
= 15654 0
ind 3
add0 0
law 15657
mp 15655 15656 15658
+ 0 6
= 15660 1
s 2
s 15585
= 15663 203
refl 15662
law 15665
subst 15664 2 1 1459 15666
addS 0 1
law 15668
subst 15661 15662 203 15667 15669
intro 15670
gen 15671
mp 15653 15659 15672
mp 4 15649 15673"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 13
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 14
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 13 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 14 result9
    (link Peanis.Theory.pa target part9.rest 7 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → False) → (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ ((∃ n3 : Nat, ((n1 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n2 + n3) = n0))))))))) :=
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
