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
imp 46 15
all 47
imp 46 21
all 49
= 17 2
imp 51 3
imp 51 4
v n4
= 16 54
imp 55 4
all 56
imp 57 4
imp 58 4
imp 27 59
imp 15 60
all 61
imp 62 4
imp 32 63
imp 64 4
imp 65 4
imp 15 66
imp 67 4
imp 53 68
imp 69 4
imp 52 70
imp 71 4
+ 6 0
= 73 17
imp 74 4
all 75
imp 76 4
imp 72 77
all 78
imp 21 79
imp 15 80
all 81
imp 82 4
imp 50 83
imp 84 4
imp 85 4
imp 48 86
imp 87 4
imp 5 88
all 89"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 43 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 2 5
imp 82 77
all 83
imp 84 77
all 85
= 8 6
imp 87 77
all 88
imp 89 77
all 90
= 5 1
= 25 5
imp 93 77
all 94
imp 95 77
imp 92 96
all 97
all 98
v n3
+ 100 1
= 101 17
imp 102 77
all 103
imp 104 77
= 101 5
imp 106 77
all 107
imp 108 77
imp 96 109
imp 105 110
all 111
all 112
all 113
s 17
+ 115 1
= 116 6
imp 117 77
all 118
imp 119 77
imp 96 120
all 121
all 122
= 1 0
imp 124 77
s 1
= 5 126
imp 127 77
all 128
imp 129 77
imp 125 130
all 131
imp 96 77
= 8 17
imp 134 77
all 135
imp 136 77
imp 133 137
all 138
all 139
imp 92 77
= 116 5
imp 142 77
all 143
imp 144 77
imp 141 145
imp 96 146
all 147
all 148
= 5 39
= 1 39
imp 150 151
imp 150 77
s 39
+ 154 1
= 155 5
imp 156 77
all 157
imp 158 77
= 47 17
imp 160 77
all 161
imp 162 77
= 7 17
imp 164 77
all 165
imp 166 77
= 47 100
imp 168 77
all 169
imp 170 77
imp 171 77
imp 167 172
imp 159 173
all 174
imp 175 77
imp 163 176
imp 177 77
imp 178 77
imp 159 179
imp 180 77
imp 153 181
imp 182 77
imp 152 183
imp 184 77
imp 185 163
all 186
all 187
imp 133 167
all 189
all 190
imp 145 77
imp 192 137
all 193
all 194
= 17 39
imp 196 151
imp 196 77
v n4
= 47 199
imp 200 77
all 201
imp 202 77
imp 203 77
imp 167 204
imp 159 205
all 206
imp 207 77
imp 171 208
imp 209 77
imp 210 77
imp 159 211
imp 212 77
imp 198 213
imp 214 77
imp 197 215
imp 216 77
imp 217 137
all 218
imp 163 219
imp 159 220
all 221
all 222
imp 222 77
imp 187 224
imp 225 77
imp 185 159
all 227
hyp
mp 182 229 229
intro 230
intro 231
mp 184 229 232
intro 233
dne 234
mp 153 235 229
mp 159 229 229
intro 237
intro 238
mp 180 236 239
intro 240
dne 241
intro 242
gen 243
mp 228 229 244
spec 187 1 229
mp 187 229 246
= 100 39
imp 248 151
imp 248 77
v n5
= 47 251
imp 252 77
all 253
imp 254 77
imp 255 77
imp 167 256
imp 159 257
all 258
imp 259 77
imp 203 260
imp 261 77
imp 262 77
imp 159 263
imp 264 77
imp 250 265
imp 266 77
imp 249 267
imp 268 77
imp 269 137
all 270
imp 171 271
imp 159 272
spec 222 5 229
spec 273 1 274
mp 159 275 229
mp 163 276 229
intro 277
intro 278
gen 279
mp 222 247 280
intro 281
mp 226 245 282
intro 283
intro 284
gen 285
intro 286
s 100
+ 288 1
= 289 5
imp 290 77
all 291
imp 292 77
imp 293 77
= 8 100
imp 295 77
all 296
imp 297 77
imp 294 298
spec 194 5 229
spec 299 1 300
= 58 100
imp 302 77
all 303
imp 304 77
= 155 17
imp 306 77
all 307
imp 308 77
mp 210 229 229
intro 310
intro 311
mp 212 229 312
intro 313
dne 314
mp 207 229 229
intro 316
intro 317
mp 209 315 318
intro 319
dne 320
spec 206 5 321
mp 309 322 229
mp 145 323 229
mp 305 324 229
intro 325
mp 214 229 229
intro 327
intro 328
mp 216 229 329
intro 330
dne 331
mp 198 332 229
mp 213 326 333
intro 334
mp 192 301 335
mp 137 229 336
intro 337
= 1 5
mp 197 229 229
intro 340
intro 341
mp 216 229 342
intro 343
dne 344
mp 196 345 229
refl 1
law 347
subst 339 1 39 346 348
+ 39 1
= 350 154
imp 351 77
all 352
imp 353 77
= 350 5
imp 355 77
all 356
imp 357 77
imp 159 358
imp 354 359
= 350 17
imp 361 77
all 362
imp 363 77
imp 96 358
imp 364 365
all 366
spec 113 39 229
spec 367 154 368
spec 360 5 369
spec 90 39 229
mp 354 370 371
mp 309 372 229
subst 298 39 1 349 373
mp 137 229 374
intro 375
mp 198 338 376
intro 377
dne 378
intro 379
gen 380
intro 381
intro 382
gen 383
gen 384
mp 223 287 385
intro 386
imp 137 77
spec 190 1 229
spec 189 5 389
mp 388 390 229
mp 145 229 391
intro 392
dne 393
intro 394
gen 395
gen 396
mp 195 387 397
intro 398
imp 339 77
spec 148 1 229
spec 147 5 401
imp 109 77
imp 403 298
spec 139 5 229
spec 404 1 405
mp 133 406 229
mp 137 402 407
= 17 1
imp 409 109
spec 98 5 229
spec 410 1 411
subst 339 1 5 229 348
mp 92 412 413
mp 96 229 414
intro 415
mp 400 408 416
intro 417
gen 418
gen 419
mp 191 399 420
intro 421
mp 178 229 229
intro 423
intro 424
mp 180 236 425
intro 426
dne 427
mp 163 229 229
intro 429
intro 430
mp 177 428 431
intro 432
dne 433
mp 163 229 434
intro 435
mp 152 229 229
intro 437
intro 438
mp 184 229 439
intro 440
dne 441
mp 150 442 229
subst 339 1 39 443 348
spec 80 5 229
subst 171 39 1 444 445
mp 163 229 446
intro 447
mp 153 436 448
intro 449
dne 450
intro 451
gen 452
gen 453
mp 188 422 454
intro 455
= 289 17
imp 457 77
all 458
imp 459 77
spec 131 1 229
mp 125 461 229
s 199
+ 463 1
= 464 100
imp 465 77
all 466
imp 467 77
spec 466 1 229
+ 463 5
= 470 1
+ 100 5
= 1 100
+ 199 17
= 1 474
refl 472
law 476
subst 475 472 17 229 477
refl 17
law 479
subst 473 17 472 478 480
+ 199 1
= 470 482
= 1 17
refl 5
law 485
subst 484 5 126 229 486
+ 1 100
+ 39 488
+ 100 126
+ 199 6
= 1 491
= 491 1
+ 100 350
+ 39 5
+ 199 495
= 496 1
+ 39 101
+ 199 5
+ 39 499
= 500 350
+ 1 199
= 482 502
spec 15 100 229
spec 503 1 504
refl 498
law 506
subst 501 101 488 505 507
+ 199 350
+ 39 482
= 509 510
+ 251 8
+ 251 1
+ 5 513
= 512 514
all 515
spec 34 100 229
spec 516 39 517
spec 511 1 518
subst 497 498 489 508 519
= 491 482
= 6 1
+ 1 39
spec 15 1 229
spec 14 39 524
+ 5 39
= 1 526
= 526 1
+ 1 0
s 529
+ 5 0
s 531
= 532 126
add0 1
law 534
refl 530
law 536
subst 533 529 1 535 537
addS 1 0
law 539
subst 528 530 126 538 540
refl 523
law 542
subst 527 523 126 541 543
subst 522 523 350 525 544
refl 490
law 546
subst 521 126 350 545 547
subst 493 494 489 520 548
subst 492 490 489 549 547
+ 39 100
+ 551 1
+ 39 199
+ 553 5
= 554 1
+ 553 1
= 556 510
+ 495 1
+ 39 8
= 558 559
all 560
spec 23 39 229
spec 561 100 562
spec 557 1 563
subst 555 498 489 508 564
= 470 13
= 463 1
+ 100 39
spec 503 39 504
+ 199 39
= 1 570
= 570 1
+ 100 0
s 573
+ 199 0
s 575
= 576 126
add0 100
law 578
refl 574
law 580
subst 577 573 100 579 581
addS 100 0
law 583
subst 572 574 288 582 584
refl 568
law 586
subst 571 568 288 585 587
subst 567 568 551 569 588
refl 289
law 590
subst 566 288 551 589 591
subst 471 552 489 565 592
subst 471 489 490 550 593
subst 483 126 5 487 594
subst 471 472 17 481 595
mp 457 469 596
intro 597
mp 468 229 598
intro 599
gen 600
mp 129 462 601
intro 602
dne 603
mp 460 229 604
intro 605
= 17 5
= 100 1
= 100 101
subst 339 1 0 229 348
= 1 573
+ 17 0
add0 17
law 613
refl 612
law 615
subst 611 612 17 614 616
subst 609 0 1 610 617
subst 608 25 5 229 618
mp 607 229 619
intro 620
dne 621
mp 460 229 622
intro 623
mp 125 606 624
intro 625
dne 626
mp 460 229 627
intro 628
gen 629
mp 95 229 630
intro 631
dne 632
intro 633
intro 634
gen 635
gen 636
mp 149 456 637
intro 638
= 8 115
imp 640 77
all 641
imp 642 77
imp 192 643
all 644
imp 139 645
all 646
imp 85 77
= 8 0
imp 649 77
all 650
imp 651 77
imp 648 652
all 653
ind 139
spec 85 1 229
mp 85 229 656
intro 657
dne 658
intro 659
gen 660
mp 654 655 661
= 25 288
imp 663 77
all 664
imp 665 77
= 8 463
imp 667 77
all 668
imp 669 77
spec 122 1 229
spec 121 17 671
= 482 5
imp 673 77
all 674
imp 675 77
imp 676 77
= 8 199
imp 678 77
all 679
imp 680 77
imp 677 681
spec 682 1 229
= 464 5
imp 684 77
all 685
imp 686 77
= 464 6
imp 688 77
all 689
imp 690 77
imp 676 691
spec 122 17 229
spec 692 1 693
mp 109 694 229
subst 687 126 5 487 695
mp 460 229 696
intro 697
mp 403 683 698
mp 298 672 699
subst 670 126 5 487 700
mp 666 229 701
intro 702
gen 703
mp 129 462 704
intro 705
dne 706
mp 643 229 707
intro 708
= 8 288
imp 710 77
all 711
imp 712 77
spec 85 6 229
subst 713 0 1 610 714
mp 643 229 715
intro 716
mp 125 709 717
intro 718
dne 719
intro 720
gen 721
intro 722
gen 723
mp 647 662 724
mp 140 639 725
intro 726
= 126 0
imp 728 77
= 6 126
imp 730 77
all 731
imp 732 77
imp 729 733
imp 131 734
all 735
= 0 0
imp 737 77
= 0 126
imp 739 77
all 740
imp 741 77
imp 738 742
ind 131
refl 0
law 745
mp 737 229 746
intro 747
dne 748
intro 749
mp 743 744 750
= 126 126
spec 731 1 229
refl 126
law 754
mp 752 753 755
intro 756
intro 757
intro 758
gen 759
mp 736 751 760
mp 132 727 761
intro 762
= 289 115
imp 764 77
all 765
imp 766 77
spec 765 1 229
+ 288 5
= 769 126
= 1 472
refl 25
law 772
subst 771 25 5 229 773
subst 484 5 25 774 486
= 769 1
+ 1 17
+ 39 777
s 25
s 472
= 1 780
= 780 1
+ 777 39
+ 5 100
+ 784 39
= 785 1
+ 39 17
+ 1 787
+ 5 350
= 789 559
spec 34 1 229
spec 33 39 791
spec 790 17 792
+ 17 39
+ 1 794
+ 5 568
= 796 8
= 101 488
spec 15 17 229
spec 798 39 799
refl 795
law 801
subst 797 794 787 800 802
+ 784 1
+ 5 101
= 804 805
spec 23 1 229
spec 22 17 807
spec 806 39 808
subst 786 795 788 803 809
subst 786 788 778 793 810
s 777
= 1 785
+ 777 0
s 814
+ 784 0
s 816
= 817 126
add0 777
law 819
refl 815
law 821
subst 818 814 777 820 822
addS 777 0
law 824
subst 786 815 812 823 825
refl 783
law 827
subst 813 783 812 826 828
= 780 126
spec 798 1 799
refl 779
law 832
subst 830 25 777 831 833
subst 782 812 783 829 834
subst 782 783 778 811 835
subst 781 779 778 836 833
+ 787 1
+ 551 5
= 839 1
+ 39 25
+ 39 472
= 842 350
refl 841
law 844
subst 843 25 777 831 845
= 552 498
spec 561 17 562
spec 847 1 848
subst 840 841 778 846 849
= 769 13
= 288 1
= 1 568
= 568 1
s 612
= 574 126
refl 855
law 857
subst 856 612 17 614 858
addS 17 0
law 860
subst 854 855 115 859 861
refl 794
law 863
subst 853 794 115 862 864
subst 852 794 787 800 865
refl 116
law 867
subst 851 115 787 866 868
subst 776 838 778 850 869
subst 776 778 779 837 870
subst 770 25 5 775 871
mp 117 768 872
intro 873
mp 767 229 874
intro 875
gen 876
mp 95 229 877
intro 878
dne 879
intro 880
gen 881
gen 882
mp 123 763 883
intro 884
= 482 17
imp 886 77
all 887
imp 888 77
= 513 100
imp 890 77
all 891
imp 892 77
+ 199 8
= 894 17
spec 891 8 229
+ 251 18
= 897 1
= 1 499
refl 101
law 900
subst 899 101 17 229 901
subst 473 17 101 902 480
= 897 13
= 1 199
+ 251 17
= 1 906
refl 499
law 908
subst 907 499 100 229 909
refl 100
law 911
subst 905 100 499 910 912
+ 5 199
+ 1 914
+ 499 1
+ 906 5
= 1 917
= 917 1
+ 914 1
+ 17 251
+ 921 5
= 922 1
+ 5 502
+ 100 8
= 925 805
all 926
spec 34 5 229
spec 927 1 928
spec 32 199 929
+ 5 482
+ 251 5
+ 17 932
= 933 25
+ 1 251
= 513 935
spec 15 199 229
spec 936 1 937
refl 931
law 939
subst 934 482 502 938 940
+ 921 1
+ 17 513
= 942 943
+ 472 1
= 945 925
all 946
spec 23 5 229
spec 947 199 948
spec 944 1 949
subst 923 931 924 941 950
subst 923 924 915 930 951
= 917 13
spec 936 5 937
refl 916
law 955
subst 953 499 914 954 956
subst 919 920 915 952 957
subst 918 916 915 958 956
+ 199 13
+ 5 17
+ 251 961
= 962 1
+ 1 499
+ 5 906
= 965 8
refl 964
law 967
subst 966 499 914 954 968
v n6
+ 970 8
+ 970 1
+ 5 972
= 971 973
all 974
spec 34 199 229
spec 975 1 976
spec 515 5 977
subst 963 964 915 969 978
= 897 513
= 25 777
spec 15 5 229
spec 981 1 982
refl 894
law 984
subst 980 8 13 983 985
subst 898 960 915 979 986
subst 898 915 916 959 987
subst 904 499 100 913 988
subst 898 101 17 903 989
mp 895 896 990
intro 991
mp 893 229 992
intro 993
gen 994
mp 104 229 995
intro 996
dne 997
mp 889 229 998
intro 999
gen 1000
mp 104 229 1001
intro 1002
dne 1003
intro 1004
intro 1005
gen 1006
gen 1007
gen 1008
mp 114 885 1009
intro 1010
= 531 1
spec 94 0 229
= 612 1
add0 5
law 1015
subst 1014 5 1 229 1016
mp 1012 1013 1017
intro 1018
intro 1019
gen 1020
gen 1021
mp 99 1011 1022
intro 1023
= 523 126
spec 88 39 229
= 1 6
subst 1027 126 350 545 755
subst 528 350 126 1028 525
mp 1025 1026 1029
intro 1030
gen 1031
mp 91 1024 1032
intro 1033
spec 83 1 229
spec 3 1 229
mp 3 1035 1036
intro 1037
gen 1038
mp 86 1034 1039
intro 1040
spec 78 1 229
spec 44 1 229
mp 44 1042 1043
intro 1044
gen 1045
mp 81 1041 1046
intro 1047
* 57 126
* 5 126
* 17 1050
= 1049 1051
imp 72 1052
all 1053
* 47 0
* 1 0
* 5 1056
= 1055 1057
ind 72
* 57 0
= 1060 1
= 0 1
* 5 0
* 17 0
= 1064 58
= 1 1063
mul0 1
law 1067
refl 1056
law 1069
subst 1066 1056 0 1068 1070
refl 1063
law 1072
subst 1065 0 1056 1071 1073
= 1 1064
mul0 5
law 1076
subst 1075 1063 0 1077 1073
subst 1062 1063 1057 1074 1078
mul0 47
law 1080
subst 1061 0 1057 1079 1081
mp 1058 1059 1082
* 100 17
* 1084 6
= 1085 1
+ 70 57
* 1084 5
+ 1088 1084
= 1089 1
+ 71 57
* 100 57
+ 1092 1084
= 1093 1
+ 47 5
* 17 1095
+ 57 17
* 100 1097
* 100 1
= 1098 1099
* 17 6
= 1 1101
mulS 5 1
law 1103
refl 1050
law 1105
subst 1102 1050 1095 1104 1106
refl 1096
law 1108
subst 1100 1095 1050 1107 1109
= 1 1098
+ 57 1
* 100 1112
+ 1092 1099
= 1113 1114
* 199 8
* 199 5
* 199 1
+ 1117 1118
= 1116 1119
all 1120
spec 62 17 229
spec 1121 47 1122
spec 1115 5 1123
subst 1111 1096 1091 1124 1109
subst 1094 1096 1051 1110 1125
+ 1 1084
= 1089 1127
refl 1087
law 1129
subst 1128 70 71 229 1130
subst 1090 1091 1051 1126 1131
mulS 57 1
law 1133
subst 1086 1087 1051 1132 1134
intro 1135
gen 1136
mp 1054 1083 1137
gen 1138
gen 1139
mp 75 1048 1140
intro 1141
+ 100 17
* 1143 5
= 1144 1
* 1 18
* 5 1143
= 1147 1
* 1 17
+ 1149 52
* 5 100
* 5 17
+ 1151 1152
= 1153 1
+ 58 52
* 100 5
+ 1156 1152
+ 1156 1
= 1157 1158
spec 54 1 229
spec 53 5 1160
refl 1155
law 1162
subst 1159 52 47 1161 1163
+ 1 1152
= 1153 1165
spec 53 17 1160
refl 1150
law 1168
subst 1166 1149 58 1167 1169
subst 1154 1155 65 1164 1170
* 5 101
+ 1151 47
= 1172 1173
spec 62 1 229
spec 61 17 1175
spec 1174 5 1176
subst 1148 1150 65 1171 1177
* 1143 1
* 1 1143
= 1179 1180
spec 54 18 229
spec 1181 1 1182
subst 1145 1146 65 1178 1183
gen 1184
gen 1185
gen 1186
mp 69 1142 1187
intro 1188
+ 5 126
* 17 1190
* 17 126
+ 57 1192
= 1191 1193
imp 60 1194
all 1195
* 5 529
+ 47 1063
= 1197 1198
ind 60
* 17 531
= 1201 1
= 57 1
+ 47 0
+ 57 0
= 1205 1112
refl 1204
law 1207
subst 1206 0 1063 1078 1208
= 1 1205
add0 47
law 1211
subst 1210 1204 47 1212 1208
subst 1203 1204 1198 1209 1213
= 1201 58
refl 1197
law 1216
subst 1215 529 1 535 1217
subst 1202 47 1198 1214 1218
mp 1199 1200 1219
+ 17 6
* 100 1221
= 1222 1
* 17 9
s 18
* 100 1225
= 1226 1
+ 56 17
* 100 18
+ 1229 100
= 1230 1
+ 59 17
+ 1084 1156
+ 1233 100
= 1234 1
+ 58 17
+ 57 1236
+ 1156 100
+ 1084 1238
+ 1084 1
= 1239 1240
* 100 6
= 1 1242
mulS 17 1
law 1244
refl 1192
law 1246
subst 1243 1192 1236 1245 1247
refl 1237
law 1249
subst 1241 1236 1192 1248 1250
+ 1233 1
+ 1084 1158
= 1252 1253
* 199 100
+ 1255 5
+ 1256 1
+ 1255 8
= 1257 1258
all 1259
spec 23 57 229
spec 1260 58 1261
spec 1254 17 1262
subst 1235 1237 1193 1251 1263
= 1230 488
refl 1228
law 1266
subst 1265 56 59 229 1267
subst 1231 1232 1193 1264 1268
mulS 17 8
law 1270
subst 1227 1228 1193 1269 1271
= 1222 1099
addS 5 1
law 1274
refl 1191
law 1276
subst 1273 1190 9 1275 1277
subst 1223 1224 1193 1272 1278
intro 1279
gen 1280
mp 1196 1220 1281
gen 1282
gen 1283
mp 63 1189 1284
intro 1285
* 126 5
= 1050 1287
imp 53 1288
all 1289
= 1056 36
ind 53
= 1063 1
* 0 5
= 1 1294
spec 37 1 229
refl 36
law 1297
subst 1295 36 0 1296 1298
subst 1293 0 36 1299 1068
mp 1291 1292 1300
= 1101 1
= 1097 1
+ 52 5
* 6 17
= 1 1305
spec 50 1 229
spec 49 5 1307
refl 1287
law 1309
subst 1306 1287 1304 1308 1310
= 1097 777
refl 1095
law 1313
subst 1312 47 52 229 1314
subst 1303 1304 1287 1311 1315
subst 1302 1095 1287 1316 1104
intro 1317
gen 1318
mp 1290 1301 1319
gen 1320
mp 55 1286 1321
intro 1322
* 6 126
+ 1050 126
= 1324 1325
imp 49 1326
all 1327
* 126 0
+ 1056 0
= 1329 1330
ind 49
* 6 0
= 1333 1
+ 1063 0
= 1 1335
add0 1056
law 1337
refl 1330
law 1339
subst 1336 1330 1056 1338 1340
subst 1062 1056 1330 1341 1071
mul0 126
law 1343
subst 1334 0 1330 1342 1344
mp 1331 1332 1345
* 115 6
= 1347 1
+ 46 6
* 115 5
+ 1350 115
= 1351 1
+ 48 6
+ 57 5
+ 1354 115
= 1355 1
+ 48 5
s 1357
+ 1354 17
s 1359
= 1360 1
+ 1095 1
s 1362
+ 1097 5
s 1364
= 1365 1
+ 1095 126
+ 1097 6
+ 1 6
= 1368 1369
refl 1367
law 1371
subst 1370 1095 1050 1107 1372
= 1 1368
addS 1095 1
law 1375
subst 1374 1367 1363 1376 1372
subst 1366 1367 1325 1373 1377
= 1360 126
+ 1354 1
+ 1112 5
= 1380 1381
+ 1084 5
+ 1383 1
+ 1240 5
= 1384 1385
all 1386
spec 29 47 229
spec 1387 1 1388
spec 1382 5 1389
refl 1358
law 1391
subst 1379 1357 1362 1390 1392
subst 1361 1363 1325 1378 1393
addS 48 5
law 1395
subst 1356 1358 1325 1394 1396
+ 1 115
= 1351 1398
refl 1349
law 1400
subst 1399 46 48 229 1401
subst 1352 1353 1325 1397 1402
mulS 6 1
law 1404
subst 1348 1349 1325 1403 1405
intro 1406
gen 1407
mp 1328 1346 1408
gen 1409
mp 51 1323 1410
intro 1411
* 39 126
= 1413 126
imp 44 1414
all 1415
* 39 0
= 1417 0
ind 44
mul0 39
law 1420
mp 1418 1419 1421
* 39 6
= 1423 1
+ 43 39
* 39 5
+ 1426 39
= 1427 1
+ 43 0
s 1429
+ 1426 0
s 1431
= 1432 1
s 43
s 1426
= 1435 126
refl 1434
law 1437
subst 1436 43 1 229 1438
= 1432 126
add0 43
law 1441
refl 1430
law 1443
subst 1440 1429 43 1442 1444
subst 1433 1434 126 1439 1445
addS 43 0
law 1447
subst 1428 1430 126 1446 1448
mulS 39 1
law 1450
subst 1424 1425 126 1449 1451
intro 1452
gen 1453
mp 1416 1422 1454
mp 45 1412 1455
intro 1456
* 5 39
= 1458 1
+ 1056 1
+ 1063 5
= 1461 1
= 1461 13
refl 1460
law 1464
subst 1463 1056 0 1068 1465
subst 1462 2 1 1036 1466
mulS 1 0
law 1468
subst 1459 1460 1 1467 1469
gen 1470
mp 42 1457 1471
intro 1472
* 0 126
= 1474 0
imp 37 1475
all 1476
* 0 0
= 1478 0
ind 37
mul0 0
law 1481
mp 1479 1480 1482
* 0 6
= 1484 1
+ 36 0
+ 1294 0
= 1487 1
add0 36
law 1489
subst 1488 36 0 229 1490
mulS 0 1
law 1492
subst 1485 1486 0 1491 1493
intro 1494
gen 1495
mp 1477 1483 1496
mp 38 1473 1497
intro 1498
+ 100 18
= 1500 1
+ 1143 5
= 1502 1
+ 961 1
+ 17 100
+ 1505 1
+ 17 101
= 1506 1507
spec 947 17 948
spec 1508 1 1509
= 1502 13
spec 798 5 799
refl 19
law 1513
subst 1511 18 961 1512 1514
subst 1503 1504 31 1510 1515
= 1 1502
+ 1143 1
+ 100 25
= 1518 1519
= 916 894
all 1521
spec 23 17 229
spec 1522 5 1523
spec 1520 1 1524
subst 1517 19 20 1525 1514
subst 1501 19 31 1516 1526
gen 1527
gen 1528
gen 1529
mp 35 1499 1530
intro 1531
+ 17 13
+ 472 17
= 1 1534
spec 1522 1 1523
spec 946 5 1536
refl 26
law 1538
subst 1535 26 1533 1537 1539
= 1500 101
refl 20
law 1542
subst 1541 8 13 983 1543
subst 1501 1533 26 1540 1544
subst 1503 20 26 1545 1525
gen 1546
gen 1547
gen 1548
mp 30 1532 1549
intro 1550
+ 18 126
+ 17 1190
= 1552 1553
imp 21 1554
all 1555
+ 8 0
+ 5 529
= 1557 1558
ind 21
+ 18 0
= 1561 1
= 18 25
= 1 531
refl 529
law 1565
subst 1564 529 1 535 1566
refl 8
law 1568
subst 1563 1 529 1567 1569
add0 8
law 1571
subst 1562 8 1558 1570 1572
mp 1559 1560 1573
+ 1143 6
= 1575 1
s 19
s 1502
= 1578 1
s 20
s 1500
= 1581 1
+ 17 9
+ 100 1225
= 1584 101
= 1 1221
refl 1190
law 1587
subst 1586 1190 9 1275 1588
refl 1583
law 1590
subst 1585 9 1190 1589 1591
= 1 1584
addS 17 8
law 1594
subst 1593 1583 1580 1595 1591
subst 1582 1583 1553 1592 1596
= 1578 126
refl 1577
law 1599
subst 1598 19 20 229 1600
subst 1579 1580 1553 1597 1601
addS 18 1
law 1603
subst 1576 1577 1553 1602 1604
intro 1605
gen 1606
mp 1556 1574 1607
gen 1608
gen 1609
mp 24 1551 1610
intro 1611
+ 126 5
= 1190 1613
imp 14 1614
all 1615
= 529 2
ind 14
+ 0 5
= 1 1619
refl 2
law 1621
subst 1620 2 1 1036 1622
subst 1012 1 2 1623 535
mp 1617 1618 1624
= 1221 1
= 1225 1
s 13
+ 6 17
= 1 1629
spec 11 1 229
spec 10 5 1631
refl 1613
law 1633
subst 1630 1613 1628 1632 1634
= 1225 126
refl 9
law 1637
subst 1636 8 13 229 1638
subst 1627 1628 1613 1635 1639
subst 1626 9 1613 1640 1275
intro 1641
gen 1642
mp 1616 1625 1643
gen 1644
mp 16 1612 1645
intro 1646
+ 6 126
s 1190
= 1648 1649
imp 10 1650
all 1651
+ 126 0
= 1653 530
ind 10
+ 6 0
= 1656 1
subst 730 1 529 1567 755
add0 126
law 1659
subst 1657 126 530 1658 1660
mp 1654 1655 1661
+ 115 6
= 1663 1
s 7
+ 115 5
s 1666
= 1667 1
s 9
s 1225
= 1670 126
refl 1669
law 1672
subst 1671 9 1190 1589 1673
= 1667 126
refl 1665
law 1676
subst 1675 7 9 229 1677
subst 1668 1669 1649 1674 1678
addS 6 1
law 1680
subst 1664 1665 1649 1679 1681
intro 1682
gen 1683
mp 1652 1662 1684
gen 1685
mp 12 1647 1686
intro 1687
+ 0 126
= 1689 126
imp 3 1690
all 1691
+ 0 0
= 1693 0
ind 3
add0 0
law 1696
mp 1694 1695 1697
+ 0 6
= 1699 1
s 2
s 1619
= 1702 126
refl 1701
law 1704
subst 1703 2 1 229 1705
addS 0 1
law 1707
subst 1700 1701 126 1706 1708
intro 1709
gen 1710
mp 1692 1698 1711
mp 4 1688 1712"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False))) → ((((∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False))) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False)))))) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)))) ∧ ((∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (∃ n2 : Nat, ((n1 * n2) = n0)))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (∃ n3 : Nat, ((n2 + n3) = n1))))))))))) :=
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
