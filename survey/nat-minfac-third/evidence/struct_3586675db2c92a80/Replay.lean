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
s 1
= 0 2
bot
imp 3 4
v n1
= 6 2
imp 7 3
imp 7 4
s 2
+ 10 0
= 11 6
imp 12 4
all 13
imp 14 4
* 6 0
v n2
= 16 17
imp 18 4
all 19
imp 20 4
s 6
+ 22 0
= 23 17
imp 24 4
all 25
imp 26 4
v n3
= 16 28
imp 29 4
all 30
imp 31 4
imp 32 4
imp 27 33
imp 15 34
all 35
imp 36 4
imp 21 37
imp 38 4
imp 39 4
imp 15 40
imp 41 4
imp 9 42
imp 43 4
imp 8 44
imp 45 4
+ 28 0
= 47 6
imp 48 4
all 49
imp 50 4
imp 46 51
all 52
imp 5 53
imp 21 51
imp 15 55
all 56
imp 54 57
imp 57 54
imp 59 4
imp 58 60
imp 61 4
all 62
all 63"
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
= 59 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 55 5
imp 88 83
all 89
imp 90 83
all 91
= 8 5
imp 93 83
all 94
imp 95 83
all 96
= 2 5
imp 98 83
all 99
imp 100 83
all 101
= 8 6
imp 103 83
all 104
imp 105 83
all 106
= 5 1
= 25 5
imp 109 83
all 110
imp 111 83
imp 108 112
all 113
all 114
v n3
+ 116 1
= 117 17
imp 118 83
all 119
imp 120 83
= 117 5
imp 122 83
all 123
imp 124 83
imp 112 125
imp 121 126
all 127
all 128
all 129
v n4
+ 131 1
= 132 116
imp 133 83
all 134
imp 135 83
* 131 17
+ 137 1
* 116 5
= 138 139
imp 140 83
all 141
imp 142 83
imp 112 143
imp 136 144
all 145
all 146
all 147
all 148
+ 116 5
+ 150 1
= 151 18
imp 152 83
all 153
imp 154 83
imp 155 121
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 83
all 163
imp 164 83
imp 112 165
all 166
all 167
= 7 5
imp 169 83
all 170
imp 171 83
imp 172 83
all 173
= 1 0
imp 175 83
s 1
= 5 177
imp 178 83
all 179
imp 180 83
imp 176 181
all 182
imp 112 83
= 8 17
imp 185 83
all 186
imp 187 83
imp 184 188
all 189
all 190
imp 108 83
= 161 5
imp 193 83
all 194
imp 195 83
imp 192 196
imp 112 197
all 198
all 199
imp 188 108
imp 112 201
all 202
all 203
imp 165 112
all 205
all 206
= 7 17
imp 208 83
all 209
imp 210 83
imp 184 211
all 212
all 213
imp 196 83
imp 215 188
all 216
all 217
s 51
+ 219 1
= 220 5
imp 221 83
all 222
imp 223 83
= 59 17
imp 225 83
all 226
imp 227 83
= 59 116
imp 229 83
all 230
imp 231 83
imp 232 83
imp 211 233
imp 224 234
all 235
imp 236 83
imp 228 237
imp 238 83
imp 239 83
imp 224 240
imp 241 83
imp 242 83
all 243
imp 244 83
imp 245 83
all 236
imp 246 247
all 248
= 59 131
imp 250 83
all 251
imp 252 83
imp 253 83
imp 211 254
imp 224 255
all 256
imp 257 83
imp 232 258
imp 259 83
imp 260 83
imp 224 261
imp 262 83
imp 263 83
all 264
imp 265 83
imp 228 266
imp 224 267
all 268
all 269
= 5 51
= 1 51
imp 271 272
imp 271 83
imp 274 242
imp 275 83
imp 273 276
imp 277 83
imp 278 83
all 279
imp 280 83
all 281
+ 51 1
= 283 5
imp 284 83
all 285
imp 286 83
= 25 69
imp 288 83
all 289
imp 290 83
imp 287 291
all 292
all 293
= 70 5
imp 295 83
all 296
imp 297 83
imp 176 112
imp 298 299
all 300
all 301
= 48 5
imp 303 83
all 304
imp 305 83
imp 306 175
all 307
imp 228 108
imp 298 309
all 310
all 311
= 59 51
imp 313 83
all 314
imp 315 83
imp 316 272
all 317
= 17 51
imp 319 272
imp 319 83
imp 321 263
imp 322 83
imp 320 323
imp 324 83
imp 325 188
all 326
imp 228 327
imp 224 328
all 329
all 330
imp 278 228
all 332
all 333
imp 228 125
imp 224 335
all 336
imp 272 83
imp 278 125
all 339
imp 338 340
imp 337 341
imp 341 337
hyp
imp 325 83
all 345
spec 281 5 344
= 132 17
imp 348 83
all 349
imp 350 83
= 132 5
imp 352 83
all 353
imp 354 83
v n5
+ 356 1
= 357 17
imp 358 83
all 359
imp 360 83
= 357 5
imp 362 83
all 363
imp 364 83
imp 112 365
imp 361 366
v n6
+ 368 1
= 369 17
imp 370 83
all 371
imp 372 83
= 369 5
imp 374 83
all 375
imp 376 83
imp 112 377
imp 373 378
all 379
spec 129 116 344
spec 380 1 381
spec 367 5 382
= 116 51
imp 384 272
imp 384 83
= 59 356
imp 387 83
all 388
imp 389 83
imp 390 83
imp 211 391
imp 224 392
all 393
imp 394 83
imp 253 395
imp 396 83
imp 397 83
imp 224 398
imp 399 83
imp 386 400
imp 401 83
imp 385 402
imp 403 83
imp 404 365
= 220 51
imp 406 83
all 407
imp 408 83
spec 173 51 344
subst 224 5 51 344 344
mp 409 410 411
intro 412
= 70 51
imp 414 83
all 415
imp 416 83
spec 317 5 344
* 116 1
= 419 5
imp 420 83
all 421
imp 422 83
subst 423 17 51 344 344
mp 417 418 424
mp 271 413 425
intro 426
mp 321 344 427
spec 405 1 428
mp 325 429 344
mp 355 383 430
= 8 116
imp 432 83
all 433
imp 434 83
imp 404 435
= 70 116
imp 437 83
all 438
imp 439 83
= 220 17
imp 441 83
all 442
imp 443 83
= 131 51
imp 445 272
imp 445 83
= 59 368
imp 448 83
all 449
imp 450 83
imp 451 83
imp 211 452
imp 224 453
all 454
imp 455 83
imp 390 456
imp 457 83
imp 458 83
imp 224 459
imp 460 83
imp 447 461
imp 462 83
imp 446 463
imp 464 83
imp 465 188
all 466
imp 253 467
imp 224 468
spec 330 17 344
spec 469 5 470
mp 444 471 344
mp 440 472 344
spec 436 1 473
mp 325 474 344
mp 188 431 475
mp 351 344 476
intro 477
gen 478
mp 346 347 479
intro 480
dne 481
intro 482
intro 483
gen 484
intro 485
mp 343 344 486
imp 232 355
imp 224 488
spec 489 1 344
mp 275 344 344
intro 491
intro 492
mp 277 344 493
intro 494
dne 495
mp 274 496 344
mp 224 344 344
intro 498
intro 499
mp 241 497 500
intro 501
dne 502
mp 224 490 503
imp 325 232
spec 333 5 344
spec 505 1 506
mp 278 507 344
mp 228 504 508
intro 509
gen 510
intro 511
intro 512
mp 342 487 513
intro 514
gen 515
gen 516
intro 517
mp 239 344 344
intro 519
intro 520
mp 241 497 521
intro 522
dne 523
mp 228 344 344
intro 525
intro 526
mp 238 524 527
intro 528
dne 529
mp 228 344 530
intro 531
= 1 5
mp 273 344 344
intro 534
intro 535
mp 277 344 536
intro 537
dne 538
mp 271 539 344
refl 1
law 541
subst 533 1 51 540 542
spec 91 5 344
subst 232 51 1 543 544
mp 228 344 545
intro 546
mp 274 532 547
intro 548
dne 549
intro 550
gen 551
gen 552
mp 334 518 553
intro 554
s 116
+ 556 1
= 557 5
imp 558 83
all 559
imp 560 83
imp 561 83
imp 562 435
spec 217 5 344
spec 563 1 564
mp 260 344 344
intro 566
intro 567
mp 262 344 568
intro 569
dne 570
mp 257 344 344
intro 572
intro 573
mp 259 571 574
intro 575
dne 576
spec 256 5 577
mp 444 578 344
mp 196 579 344
mp 440 580 344
intro 581
mp 322 344 344
intro 583
intro 584
mp 324 344 585
intro 586
dne 587
mp 321 588 344
mp 263 582 589
intro 590
mp 215 565 591
mp 188 344 592
intro 593
mp 320 344 344
intro 595
intro 596
mp 324 344 597
intro 598
dne 599
mp 319 600 344
subst 533 1 51 601 542
= 283 219
imp 603 83
all 604
imp 605 83
imp 224 287
imp 606 607
= 283 17
imp 609 83
all 610
imp 611 83
imp 112 287
imp 612 613
all 614
spec 129 51 344
spec 615 219 616
spec 608 5 617
spec 106 51 344
mp 606 618 619
mp 444 620 344
subst 435 51 1 602 621
mp 188 344 622
intro 623
mp 321 594 624
intro 625
dne 626
intro 627
gen 628
intro 629
intro 630
gen 631
gen 632
mp 331 555 633
intro 634
spec 311 1 344
spec 310 51 636
mp 316 637 344
spec 91 1 344
mp 91 638 639
intro 640
gen 641
mp 318 635 642
intro 643
= 5 0
imp 645 83
= 17 1
imp 435 647
imp 125 648
spec 203 5 344
spec 649 1 650
imp 176 125
imp 423 652
spec 301 5 344
spec 653 1 654
mp 298 655 344
mp 176 656 344
mp 112 651 657
spec 301 1 344
spec 300 5 659
mp 228 660 344
mp 646 661 344
mp 188 658 662
mp 108 344 663
intro 664
= 1 17
refl 5
law 667
subst 666 5 0 344 668
subst 108 0 5 669 344
intro 670
= 48 17
imp 672 83
all 673
imp 674 83
spec 307 5 344
subst 232 1 0 344 344
mp 675 676 677
mp 645 671 678
subst 533 1 5 679 542
mp 108 344 680
intro 681
mp 176 665 682
intro 683
dne 684
mp 108 344 685
intro 686
subst 533 1 0 344 542
subst 647 0 1 688 344
intro 689
spec 307 1 344
subst 228 5 0 344 344
mp 306 691 692
mp 175 690 693
mp 108 344 694
intro 695
mp 646 687 696
intro 697
dne 698
intro 699
intro 700
gen 701
gen 702
mp 312 644 703
intro 704
spec 49 1 344
* 0 5
= 1 707
refl 48
law 709
subst 708 48 5 344 710
subst 647 48 0 706 711
mp 645 344 712
intro 713
gen 714
mp 305 344 715
intro 716
dne 717
intro 718
gen 719
mp 308 705 720
intro 721
+ 139 1
= 723 17
imp 724 83
all 725
imp 726 83
= 117 139
imp 728 83
all 729
imp 730 83
= 132 137
imp 732 83
all 733
imp 734 83
= 138 5
imp 736 83
all 737
imp 738 83
imp 739 355
imp 735 740
all 367
spec 129 17 344
spec 742 70 743
spec 741 5 744
* 131 5
= 132 746
imp 747 83
all 748
imp 749 83
imp 287 750
spec 293 17 344
spec 751 1 752
= 0 1
imp 754 83
imp 755 287
imp 101 756
spec 199 0 344
spec 757 1 758
spec 101 1 344
mp 101 759 760
refl 0
law 762
subst 175 0 1 344 763
mp 175 344 764
intro 765
mp 755 761 766
mp 287 753 767
mp 731 745 768
= 139 1
imp 770 739
spec 114 70 344
spec 771 5 772
mp 295 773 344
mp 727 769 774
intro 775
* 17 0
mul0 17
law 778
= 139 419
refl 70
law 781
subst 780 1 0 344 782
subst 770 777 0 779 783
= 1 139
subst 785 70 5 344 782
subst 647 70 0 784 786
mp 645 344 787
intro 788
mp 176 776 789
mp 121 344 790
intro 791
gen 792
mp 297 344 793
intro 794
dne 795
intro 796
intro 797
gen 798
gen 799
mp 302 722 800
intro 801
* 17 51
+ 803 1
= 804 69
imp 805 83
all 806
imp 807 83
= 25 803
imp 809 83
all 810
imp 811 83
* 116 51
= 117 813
imp 814 83
all 815
imp 816 83
+ 813 1
= 818 5
imp 819 83
all 820
imp 821 83
imp 822 125
imp 817 823
imp 112 355
imp 351 825
all 826
* 5 51
spec 129 5 344
spec 827 828 829
spec 824 59 830
= 5 828
imp 647 125
spec 114 5 344
spec 833 828 834
= 1 803
spec 53 5 344
refl 828
law 838
subst 836 828 5 837 839
mp 832 835 840
mp 812 831 841
= 25 17
imp 843 83
all 844
imp 845 83
= 117 116
imp 847 83
all 848
imp 849 83
= 818 139
imp 851 83
all 852
imp 853 83
imp 287 854
imp 850 855
= 132 131
imp 857 83
all 858
imp 859 83
= 138 746
imp 861 83
all 862
imp 863 83
imp 112 864
imp 860 865
all 866
= 357 116
imp 868 83
all 869
imp 870 83
* 356 17
+ 872 1
= 873 139
imp 874 83
all 875
imp 876 83
imp 112 877
imp 871 878
all 879
all 880
spec 148 5 344
spec 881 5 882
spec 867 51 883
spec 856 1 884
spec 96 5 344
mp 846 885 886
mp 287 887 344
mp 808 842 888
intro 889
gen 890
gen 891
mp 294 802 892
intro 893
spec 269 1 344
spec 268 1 895
= 51 1
imp 897 83
imp 898 224
imp 287 899
spec 199 51 344
spec 900 1 901
mp 287 902 767
refl 51
law 904
subst 272 51 1 344 905
mp 272 344 906
intro 907
mp 898 903 908
mp 224 896 909
spec 86 1 344
mp 86 910 911
imp 346 83
spec 345 1 344
mp 271 344 344
intro 915
dne 916
intro 917
mp 273 344 918
intro 344
mp 275 919 920
intro 921
mp 278 914 922
intro 923
mp 913 344 924
intro 925
gen 926
mp 244 912 927
intro 928
dne 929
mp 281 344 930
intro 931
* 219 1
= 933 5
imp 934 83
all 935
imp 936 83
= 220 219
imp 938 83
all 939
imp 940 83
spec 268 219 895
spec 96 219 344
mp 941 942 943
* 219 0
= 945 0
= 933 0
imp 947 83
spec 948 0 344
= 945 1
+ 51 51
* 951 0
mul0 951
law 953
* 1 0
= 945 955
= 1 951
= 951 1
+ 51 0
s 959
= 960 177
add0 51
law 962
refl 960
law 964
subst 961 959 51 963 965
addS 51 0
law 967
subst 958 960 219 966 968
refl 951
law 970
subst 957 951 219 969 971
refl 945
law 973
subst 956 219 951 972 974
subst 950 952 0 954 975
mp 946 949 976
intro 977
subst 937 0 1 688 978
mp 937 944 979
mp 244 980 927
intro 981
dne 982
mp 281 344 983
intro 984
mp 176 932 985
intro 986
dne 987
mp 281 344 988
intro 989
= 51 51
imp 272 991
= 7 51
imp 993 83
all 994
imp 995 83
imp 228 83
imp 996 997
imp 224 998
all 999
imp 1000 83
imp 91 1001
imp 1002 83
imp 1003 83
imp 409 1004
imp 1005 83
imp 338 1006
imp 1007 83
imp 992 1008
imp 1009 83
spec 279 51 344
intro 905
mp 992 344 1012
mp 272 344 344
intro 1014
dne 1015
intro 1016
mp 1007 1013 1017
intro 1018
mp 1010 1011 1019
intro 1020
mp 281 344 1021
intro 1022
mp 338 990 1023
intro 1024
dne 1025
gen 1026
mp 282 894 1027
intro 1028
= 7 6
imp 1030 83
all 1031
imp 1032 83
= 7 160
imp 1034 83
all 1035
imp 1036 83
imp 1037 233
imp 224 1038
imp 266 83
spec 248 5 344
mp 1040 1041 344
spec 257 177 1042
spec 1039 1 1043
mp 224 1044 344
spec 96 177 344
mp 1033 1045 1046
mp 228 1047 344
intro 1048
dne 1049
intro 1050
intro 1051
gen 1052
gen 1053
mp 270 1029 1054
intro 1055
all 1039
imp 236 1057
all 1058
= 7 0
imp 1060 83
all 1061
imp 1062 83
imp 1063 997
imp 224 1064
all 1065
ind 236
spec 173 1 344
= 161 0
imp 1069 83
all 1070
imp 1071 83
imp 101 196
imp 1072 1073
= 557 17
imp 1075 83
all 1076
imp 1077 83
imp 112 561
imp 1078 1079
all 1080
spec 129 177 344
spec 1081 0 1082
spec 1074 1 1083
mp 1063 1084 344
mp 101 1085 760
mp 172 1068 1086
intro 1087
intro 1088
intro 1089
gen 1090
mp 1066 1067 1091
imp 211 83
imp 400 83
all 1094
imp 1095 83
= 7 116
imp 1097 83
all 1098
imp 1099 83
imp 1100 254
imp 224 1101
all 1102
imp 1103 83
imp 440 1104
imp 1105 83
imp 1106 83
imp 444 1107
imp 1108 83
spec 1094 5 344
spec 203 1 344
spec 202 5 1111
spec 206 1 344
spec 205 5 1113
mp 1037 1114 344
mp 188 1112 1115
spec 217 1 344
spec 216 5 1117
mp 1093 1118 344
mp 112 1116 1119
subst 224 1 5 1120 344
mp 444 344 1121
subst 253 1 5 1120 344
mp 440 344 1123
mp 1103 1124 344
intro 1125
mp 1106 1122 1126
intro 1127
mp 1109 1110 1128
intro 1129
mp 1096 344 1130
mp 83 344 1131
intro 1132
spec 1102 1 344
mp 224 1134 344
mp 211 1135 344
mp 232 1136 344
mp 83 344 1137
intro 1138
mp 1093 1133 1139
intro 1140
dne 1141
intro 1142
intro 1143
intro 1144
gen 1145
intro 1146
gen 1147
mp 1059 1092 1148
intro 1149
gen 1150
mp 249 1056 1151
intro 1152
imp 188 83
spec 213 1 344
spec 212 5 1155
mp 1154 1156 344
mp 196 344 1157
intro 1158
dne 1159
intro 1160
gen 1161
gen 1162
mp 218 1153 1163
intro 1164
imp 533 83
spec 199 1 344
spec 198 5 1167
imp 125 83
imp 1169 435
spec 190 5 344
spec 1170 1 1171
mp 184 1172 344
mp 188 1168 1173
spec 833 1 834
subst 533 1 5 344 542
mp 108 1175 1176
mp 112 344 1177
intro 1178
mp 1166 1174 1179
intro 1180
gen 1181
gen 1182
mp 214 1165 1183
intro 1184
+ 17 51
+ 1186 1
+ 5 51
= 1187 1188
imp 1189 83
all 1190
imp 1191 83
+ 131 5
+ 1193 1
= 1194 18
imp 1195 83
all 1196
imp 1197 83
imp 1198 351
all 1199
spec 158 5 344
spec 1200 1 1201
spec 156 51 1202
= 161 1188
imp 1204 83
all 1205
imp 1206 83
= 1187 160
imp 1208 83
all 1209
imp 1210 83
+ 116 51
+ 1212 1
= 1213 556
imp 1214 83
all 1215
imp 1216 83
= 1213 5
imp 1218 83
all 1219
imp 1220 83
imp 561 1221
imp 1217 1222
+ 1 51
+ 131 51
+ 1225 1
= 1226 17
imp 1227 83
all 1228
imp 1229 83
= 1226 5
imp 1231 83
all 1232
imp 1233 83
imp 112 1234
imp 1230 1235
all 1236
spec 129 1188 344
spec 1237 6 1238
spec 1223 1224 1239
= 1188 6
= 1186 1
imp 1242 1221
spec 114 1188 344
spec 1243 6 1244
+ 51 5
= 1 160
= 160 1
= 25 42
spec 15 5 344
spec 1249 51 1250
= 1 1186
+ 5 0
s 1253
+ 17 0
s 1255
= 1256 177
add0 5
law 1258
refl 1254
law 1260
subst 1257 1253 5 1259 1261
addS 5 0
law 1263
subst 1242 1254 6 1262 1264
refl 1188
law 1266
subst 1252 1188 6 1265 1267
subst 1248 1188 1246 1251 1268
refl 6
law 1270
subst 1247 6 1246 1269 1271
subst 1242 1246 6 1272 1251
mp 1241 1245 1273
mp 1211 1240 1274
= 7 1188
imp 1276 83
all 1277
imp 1278 83
= 557 160
imp 1280 83
all 1281
imp 1282 83
imp 196 561
imp 1283 1284
s 131
+ 1286 1
= 1287 17
imp 1288 83
all 1289
imp 1290 83
= 1287 5
imp 1292 83
all 1293
imp 1294 83
imp 112 1295
imp 1291 1296
all 1297
spec 129 6 344
spec 1298 177 1299
spec 1285 1224 1300
mp 165 1301 344
= 177 1224
= 6 1
imp 1304 196
spec 114 177 344
spec 1305 1224 1306
= 1 1188
spec 15 1 344
spec 14 51 1309
refl 1224
law 1311
subst 1308 1224 283 1310 1312
= 1188 1
+ 1 0
s 1315
= 1254 177
add0 1
law 1318
refl 1316
law 1320
subst 1317 1315 1 1319 1321
addS 1 0
law 1323
subst 1314 1316 177 1322 1324
subst 1308 1224 177 1325 1312
subst 1304 1224 283 1310 1326
subst 1304 283 1224 1313 1327
mp 1303 1307 1328
mp 1279 1302 1329
mp 1207 1275 1330
mp 1192 1203 1331
intro 1332
gen 1333
gen 1334
mp 207 1185 1335
intro 1336
= 161 17
imp 1338 83
all 1339
imp 1340 83
spec 173 5 344
spec 1298 1 1299
spec 1080 5 1343
imp 647 83
imp 1345 561
imp 125 1346
spec 199 5 344
spec 1347 1 1348
mp 112 1349 344
mp 192 1350 344
mp 196 1344 1351
mp 188 1352 344
mp 1341 1342 1353
intro 1354
dne 1355
intro 1356
intro 1357
gen 1358
gen 1359
mp 204 1337 1360
intro 1361
spec 182 1 344
mp 176 1363 344
= 1287 116
imp 1365 83
all 1366
imp 1367 83
spec 1366 1 344
+ 1286 5
= 1370 1
= 1 116
+ 131 17
= 1 1373
refl 150
law 1375
subst 1374 150 17 344 1376
refl 17
law 1378
subst 1372 17 150 1377 1379
= 1370 132
subst 666 5 177 344 668
+ 1 116
+ 51 1383
+ 116 177
+ 131 6
= 1 1386
= 1386 1
+ 116 283
+ 131 1246
= 1390 1
+ 51 117
+ 51 1193
= 1393 283
+ 1 131
= 132 1395
spec 15 116 344
spec 1396 1 1397
refl 1392
law 1399
subst 1394 117 1383 1398 1400
+ 131 283
+ 51 132
= 1402 1403
+ 356 8
+ 5 357
= 1405 1406
all 1407
spec 34 116 344
spec 1408 51 1409
spec 1404 1 1410
subst 1391 1392 1384 1401 1411
= 1386 132
refl 1385
law 1414
subst 1413 177 283 1327 1415
subst 1388 1389 1384 1412 1416
subst 1387 1385 1384 1417 1415
+ 51 116
+ 1419 1
+ 51 131
+ 1421 5
= 1422 1
+ 1421 1
= 1424 1403
+ 1246 1
+ 51 8
= 1426 1427
all 1428
spec 23 51 344
spec 1429 116 1430
spec 1425 1 1431
subst 1423 1392 1384 1401 1432
= 1370 13
= 1286 1
spec 1396 51 1397
= 1 1225
= 1225 1
+ 116 0
s 1439
+ 131 0
s 1441
= 1442 177
add0 116
law 1444
refl 1440
law 1446
subst 1443 1439 116 1445 1447
addS 116 0
law 1449
subst 1438 1440 556 1448 1450
refl 1212
law 1452
subst 1437 1212 556 1451 1453
subst 1435 1212 1419 1436 1454
refl 557
law 1456
subst 1434 556 1419 1455 1457
subst 1371 1420 1384 1433 1458
subst 1371 1384 1385 1418 1459
subst 1381 177 5 1382 1460
subst 1371 150 17 1380 1461
mp 1075 1369 1462
intro 1463
mp 1368 344 1464
intro 1465
gen 1466
mp 180 1364 1467
intro 1468
dne 1469
mp 1078 344 1470
intro 1471
= 116 1
= 116 117
= 1 1439
add0 17
law 1476
refl 1255
law 1478
subst 1475 1255 17 1477 1479
subst 1474 0 1 688 1480
subst 1473 25 5 344 1481
mp 37 344 1482
intro 1483
dne 1484
mp 1078 344 1485
intro 1486
mp 176 1472 1487
intro 1488
dne 1489
mp 1078 344 1490
intro 1491
gen 1492
mp 111 344 1493
intro 1494
dne 1495
intro 1496
intro 1497
gen 1498
gen 1499
mp 200 1362 1500
intro 1501
= 8 160
imp 1503 83
all 1504
imp 1505 83
imp 215 1506
all 1507
imp 190 1508
all 1509
imp 101 83
= 8 0
imp 1512 83
all 1513
imp 1514 83
imp 1511 1515
all 1516
ind 190
mp 101 344 760
intro 1519
dne 1520
intro 1521
gen 1522
mp 1517 1518 1523
= 25 556
imp 1525 83
all 1526
imp 1527 83
= 8 1286
imp 1529 83
all 1530
imp 1531 83
spec 167 1 344
spec 166 17 1533
imp 355 83
= 8 131
imp 1536 83
all 1537
imp 1538 83
imp 1535 1539
spec 1540 1 344
= 1287 6
imp 1542 83
all 1543
imp 1544 83
imp 355 1545
spec 167 17 344
spec 1546 1 1547
mp 125 1548 344
subst 1295 177 5 1382 1549
mp 1078 344 1550
intro 1551
mp 1169 1541 1552
mp 435 1534 1553
subst 1532 177 5 1382 1554
mp 1528 344 1555
intro 1556
gen 1557
mp 180 1364 1558
intro 1559
dne 1560
mp 1506 344 1561
intro 1562
= 8 556
imp 1564 83
all 1565
imp 1566 83
spec 101 6 344
subst 1567 0 1 688 1568
mp 1506 344 1569
intro 1570
mp 176 1563 1571
intro 1572
dne 1573
intro 1574
gen 1575
intro 1576
gen 1577
mp 1510 1524 1578
mp 191 1502 1579
intro 1580
= 177 0
imp 1582 83
= 6 177
imp 1584 83
all 1585
imp 1586 83
imp 1583 1587
imp 182 1588
all 1589
= 0 0
imp 1591 83
= 0 177
imp 1593 83
all 1594
imp 1595 83
imp 1592 1596
ind 182
mp 1591 344 763
intro 1599
dne 1600
intro 1601
mp 1597 1598 1602
= 177 177
spec 1585 1 344
refl 177
law 1606
mp 1604 1605 1607
intro 1608
intro 1609
intro 1610
gen 1611
mp 1590 1603 1612
mp 183 1581 1613
intro 1614
nz 1
law 1616
+ 5 177
= 1618 1253
+ 1 6
= 1620 1315
= 6 0
imp 1621 1622
+ 1 160
= 1624 13
= 160 5
imp 1625 1626
all 1627
spec 46 177 344
spec 1628 0 1629
spec 1623 5 1630
+ 17 6
= 1632 1
+ 160 5
= 1634 1
= 1 1255
refl 1253
law 1637
subst 1636 1253 5 1259 1638
subst 1635 5 1253 1639 344
+ 51 13
= 1 1634
+ 51 17
+ 1643 5
= 1644 1
+ 51 18
= 1646 283
spec 1249 1 1250
refl 1427
law 1649
subst 1647 8 13 1648 1650
+ 1643 1
+ 51 25
= 1652 1653
spec 1429 5 1430
spec 1654 1 1655
subst 1645 1427 1641 1651 1656
= 1634 13
refl 7
law 1659
subst 1658 6 1246 1269 1660
subst 1635 1426 1641 1657 1661
subst 1642 7 1641 1662 1660
+ 5 283
+ 17 1246
= 1665 1
+ 17 283
= 1667 1653
+ 116 8
+ 5 117
= 1669 1670
all 1671
spec 34 5 344
spec 1672 51 1673
spec 1668 1 1674
subst 1666 1427 1641 1651 1675
= 1632 25
refl 1618
law 1678
subst 1677 177 283 1327 1679
subst 1633 1664 1641 1676 1680
subst 1633 1641 7 1663 1681
subst 1633 7 1253 1640 1682
mp 1619 1631 1683
mp 1582 1617 1684
mp 83 344 1685
intro 1686
gen 1687
mp 171 344 1688
intro 1689
dne 1690
intro 1691
gen 1692
mp 174 1615 1693
intro 1694
spec 1281 1 344
+ 556 5
= 1697 177
= 1 150
refl 25
law 1700
subst 1699 25 5 344 1701
subst 666 5 25 1702 668
= 1697 1
+ 51 42
s 25
s 150
= 1 1707
= 1707 1
+ 42 51
+ 5 116
+ 1711 51
= 1712 1
+ 1 1643
= 1664 1427
spec 34 1 344
spec 33 51 1716
spec 1715 17 1717
+ 1 1186
+ 5 1212
= 1720 8
= 117 1383
spec 15 17 344
spec 1722 51 1723
refl 1719
law 1725
subst 1721 1186 1643 1724 1726
+ 1711 1
= 1728 1670
spec 23 1 344
spec 22 17 1730
spec 1729 51 1731
subst 1713 1719 1714 1727 1732
subst 1713 1714 1705 1718 1733
s 42
= 1 1712
+ 42 0
s 1737
+ 1711 0
s 1739
= 1740 177
add0 42
law 1742
refl 1738
law 1744
subst 1741 1737 42 1743 1745
addS 42 0
law 1747
subst 1713 1738 1735 1746 1748
refl 1710
law 1750
subst 1736 1710 1735 1749 1751
= 1707 177
spec 1722 1 1723
refl 1706
law 1755
subst 1753 25 42 1754 1756
subst 1709 1735 1710 1752 1757
subst 1709 1710 1705 1734 1758
subst 1708 1706 1705 1759 1756
+ 1419 5
= 1761 1
+ 51 150
= 1763 283
refl 1653
law 1765
subst 1764 25 42 1754 1766
= 1420 1392
spec 1429 17 1430
spec 1768 1 1769
subst 1762 1653 1705 1767 1770
= 1697 13
= 556 1
= 1 1212
= 1212 1
= 1440 177
refl 1256
law 1777
subst 1776 1255 17 1477 1778
addS 17 0
law 1780
subst 1775 1256 160 1779 1781
refl 1186
law 1783
subst 1774 1186 160 1782 1784
subst 1773 1186 1643 1724 1785
refl 161
law 1787
subst 1772 160 1643 1786 1788
subst 1704 1652 1705 1771 1789
subst 1704 1705 1706 1760 1790
subst 1698 25 5 1703 1791
mp 162 1696 1792
intro 1793
mp 1283 344 1794
intro 1795
gen 1796
mp 111 344 1797
intro 1798
dne 1799
intro 1800
gen 1801
gen 1802
mp 168 1695 1803
intro 1804
spec 134 1 344
+ 117 5
= 1807 18
= 1194 117
= 1193 116
imp 1809 1810
+ 356 17
+ 1812 1
= 1813 8
= 1812 5
imp 1814 1815
all 1816
spec 40 117 344
spec 1817 17 1818
spec 1811 5 1819
+ 1193 17
= 1821 1
+ 1 1711
+ 1373 5
= 1 1824
= 1824 1
+ 17 131
+ 1827 5
= 1828 1
+ 5 1383
spec 1672 1 1673
spec 32 116 1831
+ 17 1193
= 1833 25
refl 1670
law 1835
subst 1834 117 1383 1398 1836
+ 1827 1
+ 17 132
= 1838 1839
= 151 1669
all 1841
spec 23 5 344
spec 1842 116 1843
spec 1840 1 1844
subst 1829 1670 1830 1837 1845
subst 1829 1830 1823 1832 1846
= 1824 13
spec 1396 5 1397
refl 151
law 1850
subst 1848 150 1711 1849 1851
subst 1826 1728 1823 1847 1852
subst 1825 151 1823 1853 1851
+ 1383 5
+ 5 131
+ 1856 17
= 1857 1
+ 1 150
+ 5 1373
= 1860 8
refl 1859
law 1862
subst 1861 150 1711 1849 1863
+ 1856 1
+ 5 132
= 1865 1866
spec 22 116 1730
spec 1867 5 1868
subst 1858 1859 1823 1864 1869
= 1821 42
refl 1807
law 1872
subst 1871 117 1383 1398 1873
subst 1822 1855 1823 1870 1874
subst 1822 1823 151 1854 1875
subst 1822 151 18 344 1876
mp 1808 1820 1877
mp 118 1806 1878
intro 1879
mp 136 344 1880
intro 1881
gen 1882
mp 154 344 1883
intro 1884
dne 1885
intro 1886
gen 1887
gen 1888
gen 1889
mp 159 1805 1890
intro 1891
* 356 116
+ 1893 1
= 1894 137
imp 1895 83
all 1896
imp 1897 83
* 368 131
+ 1899 1
= 1900 1893
imp 1901 83
all 1902
imp 1903 83
* 5 116
* 131 1
+ 1905 1906
+ 1893 1907
= 1908 137
spec 1902 1907 344
* 17 131
+ 1911 64
+ 1899 1912
* 1 116
= 1913 1914
+ 356 5
= 1 356
+ 368 17
= 1 1918
refl 1916
law 1920
subst 1919 1916 131 344 1921
refl 131
law 1923
subst 1917 131 1916 1922 1924
* 1918 5
+ 1911 1926
+ 1899 1927
* 1918 1
= 1928 1929
= 1 1193
refl 117
law 1932
subst 1931 117 17 344 1933
subst 1372 17 117 1934 1379
= 1928 1
* 1 356
* 116 356
+ 1905 1938
+ 1937 1939
+ 64 1940
* 1916 117
* 1918 1193
= 1 1943
= 1943 1
+ 5 356
* 1946 1383
+ 17 368
* 1948 1856
= 1949 1
+ 64 1905
+ 1937 1938
+ 1951 1952
* 5 17
+ 1954 1911
* 5 368
* 131 368
+ 1956 1957
+ 1955 1958
= 1959 1
+ 1905 1952
+ 64 1961
+ 1911 1958
+ 1954 1963
+ 1954 1
= 1964 1965
+ 1956 1
+ 1911 1967
+ 1911 1
+ 1956 1969
= 1968 1970
+ 1938 8
+ 1938 1
+ 5 1973
= 1972 1974
all 1975
spec 34 1905 344
spec 1976 1937 1977
spec 1971 1938 1978
refl 1962
law 1980
subst 1966 1961 1940 1979 1981
+ 1955 1
+ 1954 1969
= 1983 1984
* 17 116
+ 1986 5
+ 1987 1
+ 1986 8
= 1988 1989
all 1990
spec 23 64 344
spec 1991 1905 1992
spec 1985 1952 1993
subst 1960 1962 1941 1982 1994
* 5 1383
* 356 1383
+ 1996 1997
* 17 1856
* 368 1856
+ 1999 2000
= 2001 1
+ 1951 1997
+ 1955 2000
= 2004 1983
= 2000 1
* 356 1
+ 2007 1893
* 368 5
+ 2009 1899
= 2010 1
+ 1937 1893
+ 1956 1899
= 2013 1967
* 368 1
* 1 368
= 2015 2016
spec 66 356 344
spec 2017 116 2018
refl 2012
law 2020
subst 2014 1893 1938 2019 2021
+ 1 1899
= 2010 2023
spec 2017 1 2018
refl 2008
law 2026
subst 2024 2007 1937 2025 2027
subst 2011 2012 1952 2022 2028
* 368 8
+ 2009 2015
= 2030 2031
v n7
* 2033 8
* 2033 5
* 2033 1
+ 2035 2036
= 2034 2037
all 2038
spec 74 356 344
spec 2039 1 2040
spec 2032 116 2041
subst 2006 2008 1952 2029 2042
refl 2003
law 2044
subst 2005 1997 1952 2043 2045
+ 1 2000
= 2001 2047
= 1999 1
+ 59 1905
+ 69 1911
+ 1 1911
= 2051 2052
* 1 17
= 70 2054
spec 66 5 344
spec 2055 1 2056
refl 2050
law 2058
subst 2053 59 64 2057 2059
* 116 8
+ 139 419
= 2061 2062
all 2063
spec 74 5 344
spec 2064 1 2065
spec 72 116 2066
subst 2049 2050 1951 2060 2067
refl 1998
law 2069
subst 2048 1996 1951 2068 2070
subst 2002 2003 1953 2046 2071
* 1948 1
+ 70 2015
= 2073 2074
* 150 1
+ 419 59
= 2076 2077
all 2078
spec 80 5 344
spec 2079 356 2080
spec 2075 1383 2081
subst 1950 1998 1953 2072 2082
subst 1950 1953 1941 1995 2083
* 1946 117
* 1948 1193
= 2086 2073
refl 2085
law 2088
subst 2087 117 1383 1398 2089
* 1 1193
= 1943 2091
+ 1 368
= 369 2093
spec 15 356 344
spec 2094 5 2095
refl 1942
law 2097
subst 2092 1916 1946 2096 2098
subst 1945 2085 1947 2090 2099
subst 1945 1947 1941 2084 2100
subst 1944 1942 1941 2101 2098
+ 1937 1905
+ 64 2103
+ 1938 2104
+ 1956 1911
+ 1954 2106
+ 1957 2107
= 2108 1
+ 1938 2103
+ 64 2110
+ 1957 2106
+ 1954 2112
= 2113 1965
= 2112 1
+ 1938 1905
+ 1937 2116
+ 1957 1911
+ 1956 2118
= 2119 1967
+ 1957 1
+ 1 1957
= 2121 2122
spec 15 1938 344
spec 2123 1905 2124
refl 2117
law 2126
subst 2120 2116 1939 2125 2127
+ 1957 1967
+ 1956 2121
= 2129 2130
* 356 2033
+ 2132 8
+ 2132 1
+ 5 2134
= 2133 2135
all 2136
spec 34 1938 344
spec 2137 1937 2138
spec 2131 1905 2139
subst 2115 2117 1940 2128 2140
refl 2111
law 2142
subst 2114 2110 1940 2141 2143
+ 1957 1965
+ 1954 2121
= 2145 2146
spec 2137 64 2138
spec 2147 2103 2148
subst 2109 2111 1941 2144 2149
* 1916 1
+ 1905 2151
+ 1938 2152
+ 1957 1927
= 2154 2121
= 1927 1
+ 64 1937
+ 1905 2157
+ 1954 1956
+ 1911 2159
= 2160 1
+ 1905 1937
+ 64 2162
+ 1911 1956
+ 1954 2164
= 2165 1965
= 1969 2052
spec 15 1905 344
spec 2167 1937 2168
refl 2163
law 2170
subst 2166 2162 2103 2169 2171
+ 1911 1965
= 2173 1984
spec 1976 64 1977
spec 2174 1937 2175
subst 2161 2163 2104 2172 2176
= 1927 1969
= 1926 1
* 1946 1
* 1948 5
= 2181 1
+ 59 2007
+ 69 2009
= 2184 1
+ 64 2007
+ 1954 2009
= 2187 1965
refl 2186
law 2189
subst 2188 2007 1937 2025 2190
+ 1 2009
= 2184 2192
refl 2183
law 2194
subst 2193 59 64 2057 2195
subst 2185 2186 2157 2191 2196
spec 2075 1 2081
subst 2182 2183 2157 2197 2198
= 1926 64
refl 2151
law 2201
subst 2200 1916 1946 2096 2202
subst 2179 2180 2157 2199 2203
refl 2152
law 2205
subst 2178 2151 2157 2204 2206
subst 2156 2158 2104 2177 2207
refl 2153
law 2209
subst 2155 2152 2104 2208 2210
+ 1 1927
= 1928 2212
+ 1893 2152
refl 2214
law 2215
subst 2213 1893 1938 2019 2216
subst 1936 2153 2105 2211 2217
subst 1936 2105 1941 2150 2218
subst 1936 1941 1942 2102 2219
subst 1930 117 17 1935 2220
subst 1915 1916 131 1925 2221
mp 1909 1910 2222
intro 2223
mp 1904 344 2224
intro 2225
gen 2226
mp 120 344 2227
intro 2228
dne 2229
mp 1898 344 2230
intro 2231
gen 2232
mp 135 344 2233
intro 2234
dne 2235
intro 2236
intro 2237
gen 2238
gen 2239
gen 2240
gen 2241
mp 149 1892 2242
intro 2243
+ 131 8
= 2245 17
spec 869 8 344
+ 356 18
= 2248 1
= 2248 13
= 1 131
= 1 1812
refl 1193
law 2253
subst 2252 1193 116 344 2254
refl 116
law 2256
subst 2251 116 1193 2255 2257
+ 1 1856
+ 1812 5
= 1 2260
= 2260 1
+ 17 356
+ 2263 5
= 2264 1
+ 5 1395
spec 32 131 1831
+ 17 1916
= 2268 25
+ 1 356
= 357 2270
spec 15 131 344
spec 2271 1 2272
refl 1866
law 2274
subst 2269 132 1395 2273 2275
+ 2263 1
+ 17 357
= 2277 2278
spec 1842 131 1843
spec 2279 1 2280
subst 2265 1866 2266 2276 2281
subst 2265 2266 2259 2267 2282
= 2260 13
spec 2271 5 2272
refl 1194
law 2286
subst 2284 1193 1856 2285 2287
subst 2262 1865 2259 2283 2288
subst 2261 1194 2259 2289 2287
+ 131 13
+ 5 17
+ 356 2292
= 2293 1
+ 1 1193
+ 5 1812
= 2296 8
refl 2295
law 2298
subst 2297 1193 1856 2285 2299
+ 368 8
+ 5 369
= 2301 2302
all 2303
spec 34 131 344
spec 2304 1 2305
spec 1407 5 2306
subst 2294 2295 2259 2300 2307
= 2248 357
refl 2245
law 2310
subst 2309 8 13 1648 2311
subst 2249 2291 2259 2308 2312
subst 2249 2259 1194 2290 2313
subst 2250 1193 116 2258 2314
subst 2249 117 17 1935 2315
mp 2246 2247 2316
intro 2317
mp 871 344 2318
intro 2319
gen 2320
mp 120 344 2321
intro 2322
dne 2323
mp 351 344 2324
intro 2325
gen 2326
mp 120 344 2327
intro 2328
dne 2329
intro 2330
intro 2331
gen 2332
gen 2333
gen 2334
mp 130 2244 2335
intro 2336
= 1253 1
spec 110 0 344
= 1255 1
subst 2340 5 1 344 1259
mp 2338 2339 2341
intro 2342
intro 2343
gen 2344
gen 2345
mp 115 2337 2346
intro 2347
= 1224 177
spec 104 51 344
= 1 6
subst 2351 177 283 1327 1607
subst 1314 283 177 2352 1310
mp 2349 2350 2353
intro 2354
gen 2355
mp 107 2348 2356
intro 2357
spec 99 1 344
spec 3 1 344
mp 3 2359 2360
intro 2361
gen 2362
mp 102 2358 2363
intro 2364
= 1315 1
spec 94 0 344
mp 2366 2367 1319
intro 2368
gen 2369
mp 97 2365 2370
intro 2371
spec 89 1 344
spec 56 1 344
mp 56 2373 2374
intro 2375
gen 2376
mp 92 2372 2377
intro 2378
spec 84 51 344
spec 53 1 344
mp 53 2380 2381
intro 2382
gen 2383
mp 87 2379 2384
intro 2385
+ 116 17
* 2387 5
= 2388 1
* 1 18
* 5 2387
= 2391 1
+ 2054 64
+ 1905 1954
= 2394 1
+ 70 64
+ 139 1954
= 2397 723
spec 66 1 344
spec 65 5 2399
refl 2396
law 2401
subst 2398 64 59 2400 2402
+ 1 1954
= 2394 2404
spec 65 17 2399
refl 2393
law 2407
subst 2405 2054 70 2406 2408
subst 2395 2396 77 2403 2409
* 5 117
+ 1905 59
= 2411 2412
spec 74 1 344
spec 73 17 2414
spec 2413 5 2415
subst 2392 2393 77 2410 2416
* 2387 1
* 1 2387
= 2418 2419
spec 66 18 344
spec 2420 1 2421
subst 2389 2390 77 2417 2422
gen 2423
gen 2424
gen 2425
mp 81 2386 2426
intro 2427
* 17 1618
* 17 177
+ 69 2430
= 2429 2431
imp 72 2432
all 2433
* 5 1315
* 5 0
+ 59 2436
= 2435 2437
ind 72
* 17 1253
= 2440 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2444 2445
= 1 777
mul0 5
law 2448
refl 2436
law 2450
subst 2447 2436 0 2449 2451
refl 2443
law 2453
subst 2446 0 2436 2452 2454
= 1 2444
add0 59
law 2457
subst 2456 2443 59 2458 2454
subst 2442 2443 2437 2455 2459
= 2440 70
refl 2435
law 2462
subst 2461 1315 1 1319 2463
subst 2441 59 2437 2460 2464
mp 2438 2439 2465
* 116 1632
= 2467 1
* 17 9
s 18
* 116 2470
= 2471 1
+ 68 17
* 116 18
+ 2474 116
= 2475 1
+ 71 17
* 116 17
+ 2478 139
+ 2479 116
= 2480 1
+ 70 17
+ 69 2482
+ 139 116
+ 2478 2484
+ 2478 1
= 2485 2486
* 116 6
= 1 2488
mulS 17 1
law 2490
refl 2430
law 2492
subst 2489 2430 2482 2491 2493
refl 2483
law 2495
subst 2487 2482 2430 2494 2496
+ 2479 1
+ 2478 723
= 2498 2499
* 131 116
+ 2501 5
+ 2502 1
+ 2501 8
= 2503 2504
all 2505
spec 23 69 344
spec 2506 70 2507
spec 2500 17 2508
subst 2481 2483 2431 2497 2509
= 2475 1383
refl 2473
law 2512
subst 2511 68 71 344 2513
subst 2476 2477 2431 2510 2514
mulS 17 8
law 2516
subst 2472 2473 2431 2515 2517
= 2467 419
addS 5 1
law 2520
refl 2429
law 2522
subst 2519 1618 9 2521 2523
subst 2468 2469 2431 2518 2524
intro 2525
gen 2526
mp 2434 2466 2527
gen 2528
gen 2529
mp 75 2428 2530
intro 2531
* 5 177
* 177 5
= 2533 2534
imp 65 2535
all 2536
= 955 48
ind 65
= 2436 1
subst 708 48 0 706 710
mul0 1
law 2542
subst 2540 0 48 2541 2543
mp 2538 2539 2544
* 17 6
= 2546 1
+ 59 5
+ 69 17
= 2549 1
+ 64 5
* 6 17
= 1 2552
spec 62 1 344
spec 61 5 2554
refl 2534
law 2556
subst 2553 2534 2551 2555 2557
= 2549 42
refl 2548
law 2560
subst 2559 59 64 344 2561
subst 2550 2551 2534 2558 2562
mulS 5 1
law 2564
subst 2547 2548 2534 2563 2565
intro 2566
gen 2567
mp 2537 2545 2568
gen 2569
mp 67 2532 2570
intro 2571
* 6 177
+ 2533 177
= 2573 2574
imp 61 2575
all 2576
* 177 0
+ 955 0
= 2578 2579
ind 61
* 6 0
= 2582 1
+ 2436 0
= 1 2584
add0 955
law 2586
refl 2579
law 2588
subst 2585 2579 955 2587 2589
= 1 2436
refl 955
law 2592
subst 2591 955 0 2543 2593
subst 754 955 2579 2590 2594
mul0 177
law 2596
subst 2583 0 2579 2595 2597
mp 2580 2581 2598
* 160 6
= 2600 1
+ 58 6
* 160 5
+ 2603 160
= 2604 1
+ 60 6
+ 69 5
+ 2607 160
= 2608 1
+ 60 5
s 2610
+ 2607 17
s 2612
= 2613 1
+ 2548 1
s 2615
+ 2549 5
s 2617
= 2618 1
+ 2548 177
+ 2549 6
= 2621 1620
= 1 2546
refl 2533
law 2624
subst 2623 2533 2548 2565 2625
refl 2620
law 2627
subst 2622 2548 2533 2626 2628
= 1 2621
addS 2548 1
law 2631
subst 2630 2620 2616 2632 2628
subst 2619 2620 2574 2629 2633
= 2613 177
+ 2607 1
+ 2445 5
= 2636 2637
+ 2478 5
+ 2639 1
+ 2486 5
= 2640 2641
all 2642
spec 29 59 344
spec 2643 1 2644
spec 2638 5 2645
refl 2611
law 2647
subst 2635 2610 2615 2646 2648
subst 2614 2616 2574 2634 2649
addS 60 5
law 2651
subst 2609 2611 2574 2650 2652
= 2604 1624
refl 2602
law 2655
subst 2654 58 60 344 2656
subst 2605 2606 2574 2653 2657
mulS 6 1
law 2659
subst 2601 2602 2574 2658 2660
intro 2661
gen 2662
mp 2577 2599 2663
gen 2664
mp 63 2572 2665
intro 2666
* 51 177
= 2668 177
imp 56 2669
all 2670
* 51 0
= 2672 0
ind 56
mul0 51
law 2675
mp 2673 2674 2676
* 51 6
= 2678 1
+ 55 51
* 51 5
+ 2681 51
= 2682 1
+ 55 0
s 2684
+ 2681 0
s 2686
= 2687 1
s 55
s 2681
= 2690 177
refl 2689
law 2692
subst 2691 55 1 344 2693
= 2687 177
add0 55
law 2696
refl 2685
law 2698
subst 2695 2684 55 2697 2699
subst 2688 2689 177 2694 2700
addS 55 0
law 2702
subst 2683 2685 177 2701 2703
mulS 51 1
law 2705
subst 2679 2680 177 2704 2706
intro 2707
gen 2708
mp 2671 2677 2709
mp 57 2667 2710
intro 2711
= 828 1
+ 955 1
+ 2436 5
= 2715 1
= 2715 13
refl 2714
law 2718
subst 2717 955 0 2543 2719
subst 2716 2 1 2360 2720
mulS 1 0
law 2722
subst 2713 2714 1 2721 2723
gen 2724
mp 54 2712 2725
intro 2726
* 0 177
= 2728 0
imp 49 2729
all 2730
* 0 0
= 2732 0
ind 49
mul0 0
law 2735
mp 2733 2734 2736
* 0 6
= 2738 1
+ 48 0
+ 707 0
= 2741 1
add0 48
law 2743
subst 2742 48 0 344 2744
mulS 0 1
law 2746
subst 2739 2740 0 2745 2747
intro 2748
gen 2749
mp 2731 2737 2750
mp 50 2727 2751
intro 2752
= 117 25
= 116 17
imp 2754 2755
= 132 8
= 131 5
imp 2757 2758
all 2759
spec 40 17 344
spec 2760 5 2761
spec 2756 1 2762
= 150 1
= 1711 1
spec 14 5 1309
subst 2765 13 8 2766 344
subst 2764 42 8 2767 1754
mp 36 2763 2768
intro 2769
gen 2770
gen 2771
gen 2772
mp 47 2753 2773
intro 2774
+ 17 177
= 2776 1618
imp 2777 37
imp 38 2778
all 2779
= 1253 1315
imp 2781 108
ind 38
subst 2340 1315 1 1319 344
subst 647 1253 1 2784 1639
intro 2785
mp 2782 2783 2786
= 1706 9
inj 25 8
law 2789
+ 116 6
= 2791 1
subst 2792 1618 9 2521 344
= 1 2791
addS 17 1
law 2795
refl 2776
law 2797
subst 2794 2776 1706 2796 2798
subst 1709 2776 9 2793 2799
mp 2788 2790 2800
mp 36 344 2801
intro 2802
intro 2803
gen 2804
mp 2780 2787 2805
gen 2806
gen 2807
mp 41 2775 2808
intro 2809
+ 116 18
= 2811 1
+ 2387 5
= 2813 1
+ 2292 1
+ 17 116
+ 2816 1
+ 17 117
= 2817 2818
spec 1842 17 1843
spec 2819 1 2820
= 2813 13
spec 1722 5 1723
refl 19
law 2824
subst 2822 18 2292 2823 2825
subst 2814 2815 31 2821 2826
= 1 2813
+ 2387 1
+ 116 25
= 2829 2830
= 1194 2245
all 2832
spec 23 17 344
spec 2833 5 2834
spec 2831 1 2835
subst 2828 19 20 2836 2825
subst 2812 19 31 2827 2837
gen 2838
gen 2839
gen 2840
mp 35 2810 2841
intro 2842
+ 17 13
+ 150 17
= 1 2845
spec 2833 1 2834
spec 1841 5 2847
refl 26
law 2849
subst 2846 26 2844 2848 2850
= 2811 117
refl 20
law 2853
subst 2852 8 13 1648 2854
subst 2812 2844 26 2851 2855
subst 2814 20 26 2856 2836
gen 2857
gen 2858
gen 2859
mp 30 2843 2860
intro 2861
+ 18 177
+ 17 1618
= 2863 2864
imp 21 2865
all 2866
+ 8 0
+ 5 1315
= 2868 2869
ind 21
+ 18 0
= 2872 1
= 18 25
= 1 1253
refl 1315
law 2876
subst 2875 1315 1 1319 2877
refl 8
law 2879
subst 2874 1 1315 2878 2880
add0 8
law 2882
subst 2873 8 2869 2881 2883
mp 2870 2871 2884
+ 2387 6
= 2886 1
s 19
s 2813
= 2889 1
s 20
s 2811
= 2892 1
+ 17 9
+ 116 2470
= 2895 117
= 1 1632
subst 2897 1618 9 2521 1679
refl 2894
law 2899
subst 2896 9 1618 2898 2900
= 1 2895
addS 17 8
law 2903
subst 2902 2894 2891 2904 2900
subst 2893 2894 2864 2901 2905
= 2889 177
refl 2888
law 2908
subst 2907 19 20 344 2909
subst 2890 2891 2864 2906 2910
addS 18 1
law 2912
subst 2887 2888 2864 2911 2913
intro 2914
gen 2915
mp 2867 2885 2916
gen 2917
gen 2918
mp 24 2862 2919
intro 2920
+ 177 5
= 1618 2922
imp 14 2923
all 2924
= 1315 2
ind 14
+ 0 5
= 1 2928
refl 2
law 2930
subst 2929 2 1 2360 2931
subst 2338 1 2 2932 1319
mp 2926 2927 2933
= 2470 1
s 13
+ 6 17
= 1 2937
spec 11 1 344
spec 10 5 2939
refl 2922
law 2941
subst 2938 2922 2936 2940 2942
= 2470 177
refl 9
law 2945
subst 2944 8 13 344 2946
subst 2935 2936 2922 2943 2947
subst 1633 9 2922 2948 2521
intro 2949
gen 2950
mp 2925 2934 2951
gen 2952
mp 16 2921 2953
intro 2954
+ 6 177
s 1618
= 2956 2957
imp 10 2958
all 2959
+ 177 0
= 2961 1316
ind 10
+ 6 0
= 2964 1
subst 1584 1 1315 2878 1607
add0 177
law 2967
subst 2965 177 1316 2966 2968
mp 2962 2963 2969
+ 160 6
= 2971 1
s 7
s 1634
= 2974 1
s 9
s 2470
= 2977 177
refl 2976
law 2979
subst 2978 9 1618 2898 2980
= 2974 177
refl 2973
law 2983
subst 2982 7 9 344 2984
subst 2975 2976 2957 2981 2985
addS 6 1
law 2987
subst 2972 2973 2957 2986 2988
intro 2989
gen 2990
mp 2960 2970 2991
gen 2992
mp 12 2955 2993
intro 2994
+ 0 177
= 2996 177
imp 3 2997
all 2998
+ 0 0
= 3000 0
ind 3
add0 0
law 3003
mp 3001 3002 3004
+ 0 6
= 3006 1
s 2
s 2928
= 3009 177
refl 3008
law 3011
subst 3010 2 1 344 3012
addS 0 1
law 3014
subst 3007 3008 177 3013 3015
intro 3016
gen 3017
mp 2999 3005 3018
mp 4 2995 3019"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((n1 = (Nat.succ 0)) → False) → (∀ n2 : Nat, (((((n1 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n1 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False)))) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False)))) → (((n1 = (Nat.succ 0)) → False) → (∀ n2 : Nat, (((((n1 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n1 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n1 = (Nat.succ 0)) → False) → (∀ n2 : Nat, ((((n1 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n1 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))))))) → (∃ n3 : Nat, ((n0 + n3) = n2))))) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((n0 + n3) = n2)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((n0 + n3) = n2))))) → (((n1 = (Nat.succ 0)) → False) → (∀ n2 : Nat, ((((n1 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n1 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))))))) → (∃ n3 : Nat, ((n0 + n3) = n2))))))))) :=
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
