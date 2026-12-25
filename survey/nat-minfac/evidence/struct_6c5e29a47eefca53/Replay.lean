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
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
= 5 1
imp 26 17
imp 26 7
s 5
+ 29 3
= 30 12
imp 31 7
all 32
imp 33 7
v n3
= 11 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 34 40
imp 10 41
all 42
imp 43 7
imp 16 44
imp 45 7
imp 46 7
imp 10 47
imp 48 7
imp 28 49
imp 50 7
imp 27 51
imp 52 7
imp 53 19
all 54
imp 25 55
all 56"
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
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
s 17
+ 132 1
= 133 6
imp 134 89
all 135
imp 136 89
imp 113 137
all 138
all 139
= 7 5
imp 141 89
all 142
imp 143 89
imp 144 89
all 145
= 133 5
imp 147 89
all 148
imp 149 89
imp 109 89
imp 150 151
all 152
all 153
= 1 0
imp 155 89
s 1
= 5 157
imp 158 89
all 159
imp 160 89
imp 156 161
all 162
imp 113 89
= 8 17
imp 165 89
all 166
imp 167 89
imp 164 168
all 169
all 170
imp 151 150
imp 113 172
all 173
all 174
imp 168 109
imp 113 176
all 177
all 178
= 7 17
imp 180 89
all 181
imp 182 89
imp 164 183
all 184
all 185
imp 150 89
imp 187 168
all 188
all 189
s 51
+ 191 1
= 192 5
imp 193 89
all 194
imp 195 89
= 59 17
imp 197 89
all 198
imp 199 89
= 17 51
= 1 51
imp 201 202
imp 201 89
= 59 117
imp 205 89
all 206
imp 207 89
v n4
= 59 209
imp 210 89
all 211
imp 212 89
imp 213 89
imp 183 214
imp 196 215
all 216
imp 217 89
imp 208 218
imp 219 89
imp 220 89
imp 196 221
imp 222 89
imp 204 223
imp 224 89
imp 203 225
imp 226 89
imp 227 168
all 228
imp 200 229
imp 196 230
all 231
all 232
= 70 5
imp 234 89
all 235
imp 236 89
= 5 51
imp 238 89
imp 202 89
= 1 5
imp 240 241
imp 200 242
all 243
imp 244 89
imp 196 245
imp 246 89
imp 247 89
imp 151 248
imp 239 249
imp 237 250
all 251
all 252
= 192 17
imp 254 89
all 255
imp 256 89
imp 150 248
imp 257 258
imp 237 259
all 260
all 261
imp 238 202
imp 208 89
imp 183 264
imp 196 265
all 266
imp 267 89
imp 200 268
imp 269 89
imp 270 89
imp 196 271
imp 272 89
imp 239 273
imp 274 89
imp 263 275
imp 276 89
imp 277 200
all 278
all 279
hyp
spec 178 1 281
spec 177 5 282
= 8 117
imp 284 89
all 285
imp 286 89
imp 227 287
= 70 17
imp 289 89
all 290
imp 291 89
= 117 51
imp 293 202
imp 293 89
v n5
= 59 296
imp 297 89
all 298
imp 299 89
imp 300 89
imp 183 301
imp 196 302
all 303
imp 304 89
imp 213 305
imp 306 89
imp 307 89
imp 196 308
imp 309 89
imp 295 310
imp 311 89
imp 294 312
imp 313 89
imp 314 168
all 315
imp 208 316
imp 196 317
spec 232 5 281
spec 318 5 319
= 1 17
imp 240 321
imp 208 322
all 323
imp 324 89
imp 257 325
mp 257 281 281
intro 327
intro 328
mp 326 281 329
intro 330
dne 331
mp 257 320 332
spec 92 5 281
mp 292 333 334
spec 288 1 335
mp 277 336 281
mp 168 283 337
imp 183 89
spec 189 1 281
spec 188 5 340
imp 326 89
spec 261 1 281
spec 260 5 343
imp 227 208
spec 279 5 281
spec 345 1 346
mp 277 347 281
mp 200 344 348
mp 274 281 281
intro 350
intro 351
mp 276 281 352
intro 353
dne 354
= 192 51
imp 356 89
all 357
imp 358 89
spec 145 51 281
subst 196 5 51 281 332
mp 359 360 361
intro 362
mp 239 355 363
mp 196 281 281
intro 365
intro 366
mp 272 364 367
intro 368
dne 369
mp 196 349 370
mp 183 371 281
mp 342 372 281
intro 373
mp 339 341 374
mp 113 338 375
intro 376
gen 377
intro 378
gen 379
intro 380
mp 239 355 281
mp 270 281 281
intro 383
intro 384
mp 272 382 385
intro 386
dne 387
mp 200 281 281
intro 389
intro 390
mp 269 388 391
intro 392
dne 393
mp 200 281 394
intro 395
mp 263 281 281
intro 397
intro 398
mp 276 281 399
intro 400
dne 401
mp 238 402 281
refl 1
law 404
subst 241 1 51 403 405
spec 97 5 281
subst 208 51 1 406 407
mp 200 281 408
intro 409
mp 239 396 410
intro 411
dne 412
intro 413
gen 414
gen 415
mp 280 381 416
intro 417
* 117 1
= 419 5
imp 420 89
all 421
imp 422 89
= 17 1
imp 424 89
imp 425 248
imp 204 426
imp 423 427
spec 252 5 281
spec 428 1 429
mp 237 430 281
= 51 5
= 51 1
imp 433 89
imp 196 434
spec 153 51 281
spec 435 5 436
mp 257 437 281
refl 5
law 439
subst 321 5 51 281 440
mp 432 438 441
intro 442
mp 239 431 443
s 117
+ 445 1
= 446 5
imp 447 89
all 448
imp 449 89
imp 450 425
spec 153 5 281
spec 451 1 452
mp 150 453 281
mp 151 444 454
intro 455
intro 456
intro 457
gen 458
gen 459
mp 262 418 460
intro 461
mp 244 281 281
intro 463
intro 464
mp 246 281 465
intro 466
dne 467
spec 243 5 468
mp 237 469 281
mp 239 470 281
mp 109 281 471
intro 472
intro 473
intro 474
intro 475
gen 476
gen 477
mp 253 462 478
intro 479
imp 450 89
imp 481 287
spec 189 5 281
spec 482 1 483
= 70 117
imp 485 89
all 486
imp 487 89
mp 220 281 281
intro 489
intro 490
mp 222 281 491
intro 492
dne 493
mp 217 281 281
intro 495
intro 496
mp 219 494 497
intro 498
dne 499
spec 216 5 500
mp 257 501 281
mp 150 502 281
mp 488 503 281
intro 504
mp 224 281 281
intro 506
intro 507
mp 226 281 508
intro 509
dne 510
mp 204 511 281
mp 223 505 512
intro 513
mp 187 484 514
mp 168 281 515
intro 516
mp 203 281 281
intro 518
intro 519
mp 226 281 520
intro 521
dne 522
mp 201 523 281
subst 241 1 51 524 405
+ 51 1
= 526 191
imp 527 89
all 528
imp 529 89
= 526 5
imp 531 89
all 532
imp 533 89
imp 196 534
imp 530 535
= 526 17
imp 537 89
all 538
imp 539 89
imp 113 534
imp 540 541
all 542
spec 130 51 281
spec 543 191 544
spec 536 5 545
spec 107 51 281
mp 530 546 547
mp 257 548 281
subst 287 51 1 525 549
mp 168 281 550
intro 551
mp 204 517 552
intro 553
dne 554
intro 555
gen 556
intro 557
intro 558
gen 559
gen 560
mp 233 480 561
intro 562
imp 168 89
spec 185 1 281
spec 184 5 565
mp 564 566 281
mp 150 281 567
intro 568
dne 569
intro 570
gen 571
gen 572
mp 190 563 573
intro 574
imp 241 89
spec 174 1 281
spec 173 5 577
imp 126 89
imp 579 287
spec 170 5 281
spec 580 1 581
mp 164 582 281
mp 168 578 583
imp 424 126
spec 115 5 281
spec 585 1 586
subst 241 1 5 281 405
mp 109 587 588
mp 113 281 589
intro 590
mp 576 584 591
intro 592
gen 593
gen 594
mp 186 575 595
intro 596
= 133 17
imp 598 89
all 599
imp 600 89
spec 145 5 281
= 446 17
imp 603 89
all 604
imp 605 89
imp 113 450
imp 606 607
s 209
+ 609 1
= 610 17
imp 611 89
all 612
imp 613 89
= 610 5
imp 615 89
all 616
imp 617 89
imp 113 618
imp 614 619
all 620
spec 130 6 281
spec 621 1 622
spec 608 5 623
imp 425 450
imp 126 625
spec 174 5 281
spec 626 1 627
mp 113 628 281
mp 151 629 281
mp 150 624 630
mp 168 631 281
mp 601 602 632
intro 633
dne 634
intro 635
intro 636
gen 637
gen 638
mp 179 597 639
intro 640
spec 162 1 281
mp 156 642 281
= 610 117
imp 644 89
all 645
imp 646 89
spec 645 1 281
+ 609 5
= 649 1
+ 117 5
= 1 117
+ 209 17
= 1 653
refl 651
law 655
subst 654 651 17 281 656
refl 17
law 658
subst 652 17 651 657 659
+ 209 1
= 649 661
subst 321 5 157 281 440
+ 1 117
+ 51 664
+ 117 157
+ 209 6
= 1 667
= 667 1
+ 117 526
+ 51 5
+ 209 671
= 672 1
+ 51 118
+ 209 5
+ 51 675
= 676 526
+ 1 209
= 661 678
spec 15 117 281
spec 679 1 680
refl 674
law 682
subst 677 118 664 681 683
+ 209 526
+ 51 661
= 685 686
+ 296 8
+ 296 1
+ 5 689
= 688 690
all 691
spec 34 117 281
spec 692 51 693
spec 687 1 694
subst 673 674 665 684 695
= 667 661
= 6 1
+ 1 51
spec 15 1 281
spec 14 51 700
+ 5 51
= 1 702
= 702 1
+ 1 0
s 705
+ 5 0
s 707
= 708 157
add0 1
law 710
refl 706
law 712
subst 709 705 1 711 713
addS 1 0
law 715
subst 704 706 157 714 716
refl 699
law 718
subst 703 699 157 717 719
subst 698 699 526 701 720
refl 666
law 722
subst 697 157 526 721 723
subst 669 670 665 696 724
subst 668 666 665 725 723
+ 51 117
+ 727 1
+ 51 209
+ 729 5
= 730 1
+ 729 1
= 732 686
+ 671 1
+ 51 8
= 734 735
all 736
spec 23 51 281
spec 737 117 738
spec 733 1 739
subst 731 674 665 684 740
= 649 13
= 609 1
+ 117 51
spec 679 51 680
+ 209 51
= 1 746
= 746 1
+ 117 0
s 749
+ 209 0
s 751
= 752 157
add0 117
law 754
refl 750
law 756
subst 753 749 117 755 757
addS 117 0
law 759
subst 748 750 445 758 760
refl 744
law 762
subst 747 744 445 761 763
subst 743 744 727 745 764
refl 446
law 766
subst 742 445 727 765 767
subst 650 728 665 741 768
subst 650 665 666 726 769
subst 662 157 5 663 770
subst 650 651 17 660 771
mp 603 648 772
intro 773
mp 647 281 774
intro 775
gen 776
mp 160 643 777
intro 778
dne 779
mp 606 281 780
intro 781
= 117 1
= 117 118
subst 241 1 0 281 405
= 1 749
+ 17 0
add0 17
law 788
refl 787
law 790
subst 786 787 17 789 791
subst 784 0 1 785 792
subst 783 25 5 281 793
mp 37 281 794
intro 795
dne 796
mp 606 281 797
intro 798
mp 156 782 799
intro 800
dne 801
mp 606 281 802
intro 803
gen 804
mp 112 281 805
intro 806
dne 807
intro 808
intro 809
gen 810
gen 811
mp 175 641 812
intro 813
= 8 132
imp 815 89
all 816
imp 817 89
imp 187 818
all 819
imp 170 820
all 821
imp 102 89
= 8 0
imp 824 89
all 825
imp 826 89
imp 823 827
all 828
ind 170
spec 102 1 281
mp 102 281 831
intro 832
dne 833
intro 834
gen 835
mp 829 830 836
= 25 445
imp 838 89
all 839
imp 840 89
= 8 609
imp 842 89
all 843
imp 844 89
spec 139 1 281
spec 138 17 846
= 661 5
imp 848 89
all 849
imp 850 89
imp 851 89
= 8 209
imp 853 89
all 854
imp 855 89
imp 852 856
spec 857 1 281
= 610 6
imp 859 89
all 860
imp 861 89
imp 851 862
spec 139 17 281
spec 863 1 864
mp 126 865 281
subst 618 157 5 663 866
mp 606 281 867
intro 868
mp 579 858 869
mp 287 847 870
subst 845 157 5 663 871
mp 841 281 872
intro 873
gen 874
mp 160 643 875
intro 876
dne 877
mp 818 281 878
intro 879
= 8 445
imp 881 89
all 882
imp 883 89
spec 102 6 281
subst 884 0 1 785 885
mp 818 281 886
intro 887
mp 156 880 888
intro 889
dne 890
intro 891
gen 892
intro 893
gen 894
mp 822 837 895
mp 171 814 896
intro 897
= 157 0
imp 899 89
= 6 157
imp 901 89
all 902
imp 903 89
imp 900 904
imp 162 905
all 906
= 0 0
imp 908 89
= 0 157
imp 910 89
all 911
imp 912 89
imp 909 913
ind 162
refl 0
law 916
mp 908 281 917
intro 918
dne 919
intro 920
mp 914 915 921
= 157 157
spec 902 1 281
refl 157
law 925
mp 923 924 926
intro 927
intro 928
intro 929
gen 930
mp 907 922 931
mp 163 898 932
intro 933
mp 150 624 281
spec 115 1 281
spec 114 5 936
subst 321 5 1 281 440
mp 241 937 938
mp 168 935 939
mp 601 602 940
intro 941
intro 942
gen 943
gen 944
mp 154 934 945
intro 946
nz 1
law 948
+ 5 157
= 950 707
+ 1 6
= 952 705
= 6 0
imp 953 954
+ 1 132
= 956 13
= 132 5
imp 957 958
all 959
spec 46 157 281
spec 960 0 961
spec 955 5 962
+ 17 6
= 964 1
+ 132 5
= 966 1
= 1 787
add0 5
law 969
refl 707
law 971
subst 968 707 5 970 972
subst 967 5 707 973 281
+ 51 13
= 1 966
+ 51 17
+ 977 5
= 978 1
+ 51 18
= 980 526
= 25 42
spec 15 5 281
spec 982 1 983
refl 735
law 985
subst 981 8 13 984 986
+ 977 1
+ 51 25
= 988 989
spec 737 5 738
spec 990 1 991
subst 979 735 975 987 992
= 966 13
= 132 1
spec 982 51 983
+ 17 51
= 1 997
= 997 1
s 787
= 1000 157
refl 708
law 1002
subst 1001 707 5 970 1003
addS 5 0
law 1005
subst 999 708 6 1004 1006
refl 702
law 1008
subst 998 702 6 1007 1009
subst 995 702 671 996 1010
refl 7
law 1012
subst 994 6 671 1011 1013
subst 967 734 975 993 1014
subst 976 7 975 1015 1013
+ 5 526
+ 17 671
= 1018 1
+ 17 526
= 1020 989
+ 117 8
+ 5 118
= 1022 1023
all 1024
spec 34 5 281
spec 1025 51 1026
spec 1021 1 1027
subst 1019 735 975 987 1028
= 964 25
refl 950
law 1031
subst 1030 157 526 721 1032
subst 965 1017 975 1029 1033
subst 965 975 7 1016 1034
subst 965 7 707 974 1035
mp 951 963 1036
mp 899 949 1037
mp 89 281 1038
intro 1039
gen 1040
mp 143 281 1041
intro 1042
dne 1043
intro 1044
gen 1045
mp 146 947 1046
intro 1047
= 446 132
imp 1049 89
all 1050
imp 1051 89
spec 1050 1 281
+ 445 5
= 1054 157
= 1 651
refl 25
law 1057
subst 1056 25 5 281 1058
subst 321 5 25 1059 440
= 1054 1
+ 51 42
s 25
s 651
= 1 1064
= 1064 1
+ 42 51
+ 5 117
+ 1068 51
= 1069 1
+ 1 977
= 1017 735
spec 34 1 281
spec 33 51 1073
spec 1072 17 1074
+ 1 997
+ 5 744
= 1077 8
= 118 664
spec 15 17 281
spec 1079 51 1080
refl 1076
law 1082
subst 1078 997 977 1081 1083
+ 1068 1
= 1085 1023
spec 23 1 281
spec 22 17 1087
spec 1086 51 1088
subst 1070 1076 1071 1084 1089
subst 1070 1071 1062 1075 1090
s 42
= 1 1069
+ 42 0
s 1094
+ 1068 0
s 1096
= 1097 157
add0 42
law 1099
refl 1095
law 1101
subst 1098 1094 42 1100 1102
addS 42 0
law 1104
subst 1070 1095 1092 1103 1105
refl 1067
law 1107
subst 1093 1067 1092 1106 1108
= 1064 157
spec 1079 1 1080
refl 1063
law 1112
subst 1110 25 42 1111 1113
subst 1066 1092 1067 1109 1114
subst 1066 1067 1062 1091 1115
subst 1065 1063 1062 1116 1113
+ 727 5
= 1118 1
+ 51 651
= 1120 526
refl 989
law 1122
subst 1121 25 42 1111 1123
= 728 674
spec 737 17 738
spec 1125 1 1126
subst 1119 989 1062 1124 1127
= 1054 13
= 445 1
= 1 744
= 744 1
= 750 157
refl 1000
law 1134
subst 1133 787 17 789 1135
addS 17 0
law 1137
subst 1132 1000 132 1136 1138
refl 997
law 1140
subst 1131 997 132 1139 1141
subst 1130 997 977 1081 1142
refl 133
law 1144
subst 1129 132 977 1143 1145
subst 1061 988 1062 1128 1146
subst 1061 1062 1063 1117 1147
subst 1055 25 5 1060 1148
mp 134 1053 1149
intro 1150
mp 1052 281 1151
intro 1152
gen 1153
mp 112 281 1154
intro 1155
dne 1156
intro 1157
gen 1158
gen 1159
mp 140 1048 1160
intro 1161
= 661 17
imp 1163 89
all 1164
imp 1165 89
= 689 117
imp 1167 89
all 1168
imp 1169 89
+ 209 8
= 1171 17
spec 1168 8 281
+ 296 18
= 1174 1
= 1 675
refl 118
law 1177
subst 1176 118 17 281 1178
subst 652 17 118 1179 659
= 1174 13
= 1 209
+ 296 17
= 1 1183
refl 675
law 1185
subst 1184 675 117 281 1186
refl 117
law 1188
subst 1182 117 675 1187 1189
+ 5 209
+ 1 1191
+ 675 1
+ 1183 5
= 1 1194
= 1194 1
+ 1191 1
+ 17 296
+ 1198 5
= 1199 1
+ 5 678
spec 1025 1 1026
spec 32 209 1202
+ 5 661
+ 296 5
+ 17 1205
= 1206 25
+ 1 296
= 689 1208
spec 15 209 281
spec 1209 1 1210
refl 1204
law 1212
subst 1207 661 678 1211 1213
+ 1198 1
+ 17 689
= 1215 1216
+ 651 1
= 1218 1022
all 1219
spec 23 5 281
spec 1220 209 1221
spec 1217 1 1222
subst 1200 1204 1201 1214 1223
subst 1200 1201 1192 1203 1224
= 1194 13
spec 1209 5 1210
refl 1193
law 1228
subst 1226 675 1191 1227 1229
subst 1196 1197 1192 1225 1230
subst 1195 1193 1192 1231 1229
+ 209 13
+ 5 17
+ 296 1234
= 1235 1
+ 1 675
+ 5 1183
= 1238 8
refl 1237
law 1240
subst 1239 675 1191 1227 1241
v n6
+ 1243 8
+ 1243 1
+ 5 1245
= 1244 1246
all 1247
spec 34 209 281
spec 1248 1 1249
spec 691 5 1250
subst 1236 1237 1192 1242 1251
= 1174 689
refl 1171
law 1254
subst 1253 8 13 984 1255
subst 1175 1233 1192 1252 1256
subst 1175 1192 1193 1232 1257
subst 1181 675 117 1190 1258
subst 1175 118 17 1180 1259
mp 1172 1173 1260
intro 1261
mp 1170 281 1262
intro 1263
gen 1264
mp 121 281 1265
intro 1266
dne 1267
mp 1166 281 1268
intro 1269
gen 1270
mp 121 281 1271
intro 1272
dne 1273
intro 1274
intro 1275
gen 1276
gen 1277
gen 1278
mp 131 1162 1279
intro 1280
= 707 1
spec 111 0 281
= 787 1
subst 1284 5 1 281 970
mp 1282 1283 1285
intro 1286
intro 1287
gen 1288
gen 1289
mp 116 1281 1290
intro 1291
= 699 157
spec 105 51 281
= 1 6
subst 1295 157 526 721 926
subst 704 526 157 1296 701
mp 1293 1294 1297
intro 1298
gen 1299
mp 108 1292 1300
intro 1301
spec 100 1 281
spec 3 1 281
mp 3 1303 1304
intro 1305
gen 1306
mp 103 1302 1307
intro 1308
spec 95 1 281
spec 56 1 281
mp 56 1310 1311
intro 1312
gen 1313
mp 98 1309 1314
intro 1315
spec 90 51 281
spec 53 1 281
mp 53 1317 1318
intro 1319
gen 1320
mp 93 1316 1321
intro 1322
* 69 157
* 5 157
* 17 1325
= 1324 1326
imp 84 1327
all 1328
* 59 0
* 1 0
* 5 1331
= 1330 1332
ind 84
* 69 0
= 1335 1
= 0 1
* 5 0
* 17 0
= 1339 70
= 1 1338
mul0 1
law 1342
refl 1331
law 1344
subst 1341 1331 0 1343 1345
refl 1338
law 1347
subst 1340 0 1331 1346 1348
= 1 1339
mul0 5
law 1351
subst 1350 1338 0 1352 1348
subst 1337 1338 1332 1349 1353
mul0 59
law 1355
subst 1336 0 1332 1354 1356
mp 1333 1334 1357
* 117 17
* 1359 6
= 1360 1
+ 82 69
* 1359 5
+ 1363 1359
= 1364 1
+ 83 69
* 117 69
+ 1367 1359
= 1368 1
+ 59 5
* 17 1370
+ 69 17
* 117 1372
= 1373 419
* 17 6
= 1 1375
mulS 5 1
law 1377
refl 1325
law 1379
subst 1376 1325 1370 1378 1380
refl 1371
law 1382
subst 1374 1370 1325 1381 1383
= 1 1373
+ 69 1
* 117 1386
+ 1367 419
= 1387 1388
* 209 8
* 209 5
* 209 1
+ 1391 1392
= 1390 1393
all 1394
spec 74 17 281
spec 1395 59 1396
spec 1389 5 1397
subst 1385 1371 1366 1398 1383
subst 1369 1371 1326 1384 1399
+ 1 1359
= 1364 1401
refl 1362
law 1403
subst 1402 82 83 281 1404
subst 1365 1366 1326 1400 1405
mulS 69 1
law 1407
subst 1361 1362 1326 1406 1408
intro 1409
gen 1410
mp 1329 1358 1411
gen 1412
gen 1413
mp 87 1323 1414
intro 1415
+ 117 17
* 1417 5
= 1418 1
* 1 18
* 5 1417
= 1421 1
* 1 17
+ 1423 64
* 5 117
* 5 17
+ 1425 1426
= 1427 1
+ 70 64
* 117 5
+ 1430 1426
+ 1430 1
= 1431 1432
spec 66 1 281
spec 65 5 1434
refl 1429
law 1436
subst 1433 64 59 1435 1437
+ 1 1426
= 1427 1439
spec 65 17 1434
refl 1424
law 1442
subst 1440 1423 70 1441 1443
subst 1428 1429 77 1438 1444
* 5 118
+ 1425 59
= 1446 1447
spec 74 1 281
spec 73 17 1449
spec 1448 5 1450
subst 1422 1424 77 1445 1451
* 1417 1
* 1 1417
= 1453 1454
spec 66 18 281
spec 1455 1 1456
subst 1419 1420 77 1452 1457
gen 1458
gen 1459
gen 1460
mp 81 1416 1461
intro 1462
* 17 950
* 17 157
+ 69 1465
= 1464 1466
imp 72 1467
all 1468
* 5 705
+ 59 1338
= 1470 1471
ind 72
* 17 707
= 1474 1
= 69 1
+ 59 0
+ 69 0
= 1478 1386
refl 1477
law 1480
subst 1479 0 1338 1353 1481
= 1 1478
add0 59
law 1484
subst 1483 1477 59 1485 1481
subst 1476 1477 1471 1482 1486
= 1474 70
refl 1470
law 1489
subst 1488 705 1 711 1490
subst 1475 59 1471 1487 1491
mp 1472 1473 1492
* 117 964
= 1494 1
* 17 9
s 18
* 117 1497
= 1498 1
+ 68 17
* 117 18
+ 1501 117
= 1502 1
+ 71 17
+ 1359 1430
+ 1505 117
= 1506 1
+ 70 17
+ 69 1508
+ 1430 117
+ 1359 1510
+ 1359 1
= 1511 1512
* 117 6
= 1 1514
mulS 17 1
law 1516
refl 1465
law 1518
subst 1515 1465 1508 1517 1519
refl 1509
law 1521
subst 1513 1508 1465 1520 1522
+ 1505 1
+ 1359 1432
= 1524 1525
* 209 117
+ 1527 5
+ 1528 1
+ 1527 8
= 1529 1530
all 1531
spec 23 69 281
spec 1532 70 1533
spec 1526 17 1534
subst 1507 1509 1466 1523 1535
= 1502 664
refl 1500
law 1538
subst 1537 68 71 281 1539
subst 1503 1504 1466 1536 1540
mulS 17 8
law 1542
subst 1499 1500 1466 1541 1543
= 1494 419
addS 5 1
law 1546
refl 1464
law 1548
subst 1545 950 9 1547 1549
subst 1495 1496 1466 1544 1550
intro 1551
gen 1552
mp 1469 1493 1553
gen 1554
gen 1555
mp 75 1463 1556
intro 1557
* 157 5
= 1325 1559
imp 65 1560
all 1561
= 1331 48
ind 65
= 1338 1
* 0 5
= 1 1566
spec 49 1 281
refl 48
law 1569
subst 1567 48 0 1568 1570
subst 1565 0 48 1571 1343
mp 1563 1564 1572
= 1375 1
= 1372 1
+ 64 5
* 6 17
= 1 1577
spec 62 1 281
spec 61 5 1579
refl 1559
law 1581
subst 1578 1559 1576 1580 1582
= 1372 42
refl 1370
law 1585
subst 1584 59 64 281 1586
subst 1575 1576 1559 1583 1587
subst 1574 1370 1559 1588 1378
intro 1589
gen 1590
mp 1562 1573 1591
gen 1592
mp 67 1558 1593
intro 1594
* 6 157
+ 1325 157
= 1596 1597
imp 61 1598
all 1599
* 157 0
+ 1331 0
= 1601 1602
ind 61
* 6 0
= 1605 1
+ 1338 0
= 1 1607
add0 1331
law 1609
refl 1602
law 1611
subst 1608 1602 1331 1610 1612
subst 1337 1331 1602 1613 1346
mul0 157
law 1615
subst 1606 0 1602 1614 1616
mp 1603 1604 1617
* 132 6
= 1619 1
+ 58 6
* 132 5
+ 1622 132
= 1623 1
+ 60 6
+ 69 5
+ 1626 132
= 1627 1
+ 60 5
s 1629
+ 1626 17
s 1631
= 1632 1
+ 1370 1
s 1634
+ 1372 5
s 1636
= 1637 1
+ 1370 157
+ 1372 6
= 1640 952
refl 1639
law 1642
subst 1641 1370 1325 1381 1643
= 1 1640
addS 1370 1
law 1646
subst 1645 1639 1635 1647 1643
subst 1638 1639 1597 1644 1648
= 1632 157
+ 1626 1
+ 1386 5
= 1651 1652
+ 1359 5
+ 1654 1
+ 1512 5
= 1655 1656
all 1657
spec 29 59 281
spec 1658 1 1659
spec 1653 5 1660
refl 1630
law 1662
subst 1650 1629 1634 1661 1663
subst 1633 1635 1597 1649 1664
addS 60 5
law 1666
subst 1628 1630 1597 1665 1667
= 1623 956
refl 1621
law 1670
subst 1669 58 60 281 1671
subst 1624 1625 1597 1668 1672
mulS 6 1
law 1674
subst 1620 1621 1597 1673 1675
intro 1676
gen 1677
mp 1600 1618 1678
gen 1679
mp 63 1595 1680
intro 1681
* 51 157
= 1683 157
imp 56 1684
all 1685
* 51 0
= 1687 0
ind 56
mul0 51
law 1690
mp 1688 1689 1691
* 51 6
= 1693 1
+ 55 51
* 51 5
+ 1696 51
= 1697 1
+ 55 0
s 1699
+ 1696 0
s 1701
= 1702 1
s 55
s 1696
= 1705 157
refl 1704
law 1707
subst 1706 55 1 281 1708
= 1702 157
add0 55
law 1711
refl 1700
law 1713
subst 1710 1699 55 1712 1714
subst 1703 1704 157 1709 1715
addS 55 0
law 1717
subst 1698 1700 157 1716 1718
mulS 51 1
law 1720
subst 1694 1695 157 1719 1721
intro 1722
gen 1723
mp 1686 1692 1724
mp 57 1682 1725
intro 1726
* 5 51
= 1728 1
+ 1331 1
+ 1338 5
= 1731 1
= 1731 13
refl 1730
law 1734
subst 1733 1331 0 1343 1735
subst 1732 2 1 1304 1736
mulS 1 0
law 1738
subst 1729 1730 1 1737 1739
gen 1740
mp 54 1727 1741
intro 1742
* 0 157
= 1744 0
imp 49 1745
all 1746
* 0 0
= 1748 0
ind 49
mul0 0
law 1751
mp 1749 1750 1752
* 0 6
= 1754 1
+ 48 0
+ 1566 0
= 1757 1
add0 48
law 1759
subst 1758 48 0 281 1760
mulS 0 1
law 1762
subst 1755 1756 0 1761 1763
intro 1764
gen 1765
mp 1747 1753 1766
mp 50 1743 1767
intro 1768
= 118 25
= 117 17
imp 1770 1771
= 661 8
= 209 5
imp 1773 1774
all 1775
spec 40 17 281
spec 1776 5 1777
spec 1772 1 1778
= 651 1
= 1068 1
spec 14 5 700
subst 1781 13 8 1782 281
subst 1780 42 8 1783 1111
mp 36 1779 1784
intro 1785
gen 1786
gen 1787
gen 1788
mp 47 1769 1789
intro 1790
+ 17 157
= 1792 950
imp 1793 37
imp 38 1794
all 1795
= 707 705
imp 1797 109
ind 38
subst 1284 705 1 711 281
subst 424 707 1 1800 973
intro 1801
mp 1798 1799 1802
= 1063 9
inj 25 8
law 1805
+ 117 6
= 1807 1
subst 1808 950 9 1547 281
= 1 1807
addS 17 1
law 1811
refl 1792
law 1813
subst 1810 1792 1063 1812 1814
subst 1066 1792 9 1809 1815
mp 1804 1806 1816
mp 36 281 1817
intro 1818
intro 1819
gen 1820
mp 1796 1803 1821
gen 1822
gen 1823
mp 41 1791 1824
intro 1825
+ 117 18
= 1827 1
+ 1417 5
= 1829 1
+ 1234 1
+ 17 117
+ 1832 1
+ 17 118
= 1833 1834
spec 1220 17 1221
spec 1835 1 1836
= 1829 13
spec 1079 5 1080
refl 19
law 1840
subst 1838 18 1234 1839 1841
subst 1830 1831 31 1837 1842
= 1 1829
+ 1417 1
+ 117 25
= 1845 1846
= 1193 1171
all 1848
spec 23 17 281
spec 1849 5 1850
spec 1847 1 1851
subst 1844 19 20 1852 1841
subst 1828 19 31 1843 1853
gen 1854
gen 1855
gen 1856
mp 35 1826 1857
intro 1858
+ 17 13
+ 651 17
= 1 1861
spec 1849 1 1850
spec 1219 5 1863
refl 26
law 1865
subst 1862 26 1860 1864 1866
= 1827 118
refl 20
law 1869
subst 1868 8 13 984 1870
subst 1828 1860 26 1867 1871
subst 1830 20 26 1872 1852
gen 1873
gen 1874
gen 1875
mp 30 1859 1876
intro 1877
+ 18 157
+ 17 950
= 1879 1880
imp 21 1881
all 1882
+ 8 0
+ 5 705
= 1884 1885
ind 21
+ 18 0
= 1888 1
= 18 25
= 1 707
refl 705
law 1892
subst 1891 705 1 711 1893
refl 8
law 1895
subst 1890 1 705 1894 1896
add0 8
law 1898
subst 1889 8 1885 1897 1899
mp 1886 1887 1900
+ 1417 6
= 1902 1
s 19
s 1829
= 1905 1
s 20
s 1827
= 1908 1
+ 17 9
+ 117 1497
= 1911 118
= 1 964
subst 1913 950 9 1547 1032
refl 1910
law 1915
subst 1912 9 950 1914 1916
= 1 1911
addS 17 8
law 1919
subst 1918 1910 1907 1920 1916
subst 1909 1910 1880 1917 1921
= 1905 157
refl 1904
law 1924
subst 1923 19 20 281 1925
subst 1906 1907 1880 1922 1926
addS 18 1
law 1928
subst 1903 1904 1880 1927 1929
intro 1930
gen 1931
mp 1883 1901 1932
gen 1933
gen 1934
mp 24 1878 1935
intro 1936
+ 157 5
= 950 1938
imp 14 1939
all 1940
= 705 2
ind 14
+ 0 5
= 1 1944
refl 2
law 1946
subst 1945 2 1 1304 1947
subst 1282 1 2 1948 711
mp 1942 1943 1949
= 1497 1
s 13
+ 6 17
= 1 1953
spec 11 1 281
spec 10 5 1955
refl 1938
law 1957
subst 1954 1938 1952 1956 1958
= 1497 157
refl 9
law 1961
subst 1960 8 13 281 1962
subst 1951 1952 1938 1959 1963
subst 965 9 1938 1964 1547
intro 1965
gen 1966
mp 1941 1950 1967
gen 1968
mp 16 1937 1969
intro 1970
+ 6 157
s 950
= 1972 1973
imp 10 1974
all 1975
+ 157 0
= 1977 706
ind 10
+ 6 0
= 1980 1
subst 901 1 705 1894 926
add0 157
law 1983
subst 1981 157 706 1982 1984
mp 1978 1979 1985
+ 132 6
= 1987 1
s 7
s 966
= 1990 1
s 9
s 1497
= 1993 157
refl 1992
law 1995
subst 1994 9 950 1914 1996
= 1990 157
refl 1989
law 1999
subst 1998 7 9 281 2000
subst 1991 1992 1973 1997 2001
addS 6 1
law 2003
subst 1988 1989 1973 2002 2004
intro 2005
gen 2006
mp 1976 1986 2007
gen 2008
mp 12 1971 2009
intro 2010
+ 0 157
= 2012 157
imp 3 2013
all 2014
+ 0 0
= 2016 0
ind 3
add0 0
law 2019
mp 2017 2018 2020
+ 0 6
= 2022 1
s 2
s 1944
= 2025 157
refl 2024
law 2027
subst 2026 2 1 281 2028
addS 0 1
law 2030
subst 2023 2024 157 2029 2031
intro 2032
gen 2033
mp 2015 2021 2034
mp 4 2011 2035"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (n1 = n0))))) :=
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
