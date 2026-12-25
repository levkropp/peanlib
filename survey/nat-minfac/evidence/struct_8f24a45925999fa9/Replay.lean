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
= 0 6
imp 5 47
imp 21 48
all 49
imp 50 4
imp 15 51
imp 52 4
imp 46 53
all 54
imp 5 55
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
* 127 17
+ 133 1
* 112 5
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
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
s 17
+ 152 1
= 153 5
imp 154 89
all 155
imp 156 89
imp 104 89
imp 157 158
all 159
all 160
= 1 0
imp 162 89
s 1
= 5 164
imp 165 89
all 166
imp 167 89
imp 163 168
all 169
imp 158 157
imp 108 171
all 172
all 173
= 70 5
imp 175 89
all 176
imp 177 89
= 5 51
imp 179 89
s 51
+ 181 1
= 182 5
imp 183 89
all 184
imp 185 89
= 59 17
imp 187 89
all 188
imp 189 89
= 1 51
imp 191 89
= 1 5
imp 192 193
imp 190 194
all 195
imp 196 89
imp 186 197
imp 198 89
imp 199 89
imp 158 200
imp 180 201
imp 178 202
all 203
all 204
= 182 17
imp 206 89
all 207
imp 208 89
imp 157 200
imp 209 210
imp 178 211
all 212
all 213
imp 193 89
imp 215 89
imp 192 216
imp 217 89
imp 218 89
imp 190 219
imp 220 89
imp 221 89
all 222
imp 223 89
imp 200 224
imp 186 225
all 226
= 48 5
imp 228 89
all 229
imp 230 89
imp 231 162
all 232
= 5 0
imp 234 89
imp 163 235
imp 178 236
all 237
all 238
+ 51 1
= 240 5
imp 241 89
all 242
imp 243 89
= 25 69
imp 245 89
all 246
imp 247 89
imp 244 248
all 249
all 250
imp 163 108
imp 178 252
all 253
all 254
= 7 17
imp 256 89
all 257
imp 258 89
imp 259 89
imp 186 260
imp 261 89
imp 262 89
imp 190 263
imp 264 89
imp 265 89
all 266
imp 267 89
imp 200 268
imp 186 269
all 270
imp 190 89
imp 259 272
imp 186 273
all 274
imp 275 89
imp 186 276
imp 277 89
imp 199 278
imp 278 199
imp 280 89
imp 279 281
imp 282 89
all 283
* 112 1
= 285 17
imp 286 89
all 287
imp 288 89
= 285 5
imp 290 89
all 291
imp 292 89
imp 178 293
imp 289 294
all 295
all 296
all 297
= 59 112
imp 299 89
all 300
imp 301 89
imp 302 89
imp 259 303
imp 186 304
all 305
imp 306 89
imp 190 307
imp 308 89
imp 309 89
imp 186 310
imp 311 89
imp 312 199
all 313
all 314
= 59 127
imp 316 89
all 317
imp 318 89
imp 319 89
imp 259 320
imp 186 321
all 322
imp 323 89
imp 302 324
imp 325 89
imp 326 89
imp 186 327
imp 328 89
imp 329 199
hyp
spec 314 5 331
spec 330 1 332
imp 179 191
imp 180 312
imp 335 89
imp 334 336
mp 335 331 331
intro 338
intro 339
mp 337 331 340
intro 341
dne 342
mp 180 343 331
mp 312 333 344
intro 345
gen 346
intro 347
gen 348
intro 349
spec 283 1 331
mp 280 331 331
intro 352
intro 353
mp 282 351 354
intro 355
dne 356
mp 186 331 331
= 7 112
imp 359 89
all 360
imp 361 89
imp 362 320
imp 186 363
= 70 112
imp 365 89
all 366
imp 367 89
all 364
imp 369 89
imp 368 370
imp 371 89
imp 372 89
imp 209 373
mp 372 331 331
intro 375
intro 376
mp 374 331 377
intro 378
dne 379
mp 369 331 331
intro 381
intro 382
mp 371 380 383
intro 384
dne 385
spec 364 1 386
mp 186 387 331
mp 259 388 331
imp 293 178
imp 368 390
spec 297 1 331
spec 296 5 392
spec 391 17 393
mp 190 394 331
mp 368 395 331
mp 302 389 396
intro 397
intro 398
intro 399
gen 400
mp 275 358 401
intro 402
mp 278 357 403
intro 404
mp 306 331 331
intro 406
intro 407
mp 308 331 408
intro 409
dne 410
mp 306 405 411
intro 412
mp 190 331 331
intro 414
intro 415
mp 308 331 416
intro 417
dne 418
mp 190 413 419
intro 420
mp 309 331 331
intro 422
intro 423
mp 311 331 424
intro 425
dne 426
mp 309 421 427
intro 428
intro 358
intro 430
mp 311 331 431
intro 432
dne 433
mp 186 429 434
intro 435
mp 312 436 331
intro 437
gen 438
gen 439
mp 315 350 440
intro 441
* 127 1
= 443 17
imp 444 89
all 445
imp 446 89
v n5
* 448 1
= 449 112
imp 450 89
all 451
imp 452 89
* 127 59
= 454 17
spec 451 59 331
* 448 69
= 457 1
* 127 5
* 459 1
* 448 17
* 461 5
= 462 1
= 462 64
refl 460
law 465
subst 464 459 112 331 466
subst 463 285 17 331 467
= 1 462
* 461 1
* 448 70
= 470 471
v n6
* 473 5
* 474 1
* 473 59
= 475 476
all 477
spec 86 127 331
spec 478 5 479
spec 472 1 480
subst 469 460 454 481 466
subst 458 460 17 468 482
mp 455 456 483
intro 484
mp 453 331 485
intro 486
gen 487
mp 288 331 488
intro 489
dne 490
mp 447 331 491
intro 492
gen 493
mp 288 331 494
intro 495
dne 496
intro 497
intro 498
gen 499
gen 500
gen 501
mp 298 442 502
intro 503
mp 198 331 431
intro 505
dne 506
mp 186 331 507
= 1 17
imp 192 509
imp 302 510
all 511
imp 512 89
imp 209 513
imp 514 89
spec 213 1 331
spec 212 5 516
mp 190 517 331
mp 186 518 331
mp 259 519 331
mp 515 520 331
intro 521
intro 522
intro 523
gen 524
mp 275 508 525
intro 526
intro 527
mp 279 331 528
spec 270 1 331
mp 186 530 331
mp 200 531 331
imp 362 303
imp 186 533
spec 534 1 331
mp 186 535 331
mp 259 536 331
mp 190 537 331
intro 538
mp 259 331 331
intro 540
intro 541
mp 261 331 542
intro 543
dne 544
mp 259 539 545
intro 546
mp 261 331 431
intro 548
dne 549
mp 186 547 550
intro 551
mp 262 331 331
intro 553
intro 554
mp 264 331 555
intro 556
dne 557
mp 262 552 558
intro 559
mp 264 331 416
intro 561
dne 562
mp 190 560 563
intro 564
mp 265 565 331
mp 89 331 566
intro 567
gen 568
mp 267 532 569
intro 570
dne 571
intro 572
dne 573
intro 574
mp 275 331 331
intro 576
intro 577
mp 277 331 578
intro 579
dne 580
mp 275 575 581
intro 582
mp 277 331 431
intro 584
dne 585
mp 186 583 586
intro 587
mp 278 588 331
intro 589
mp 280 529 590
intro 591
gen 592
mp 284 504 593
intro 594
spec 226 1 331
mp 186 596 331
mp 200 597 331
imp 362 89
imp 186 599
imp 600 89
imp 601 89
imp 302 602
imp 603 89
imp 604 89
all 605
imp 606 89
spec 605 1 331
= 51 1
imp 609 89
imp 610 186
imp 244 611
spec 173 51 331
spec 612 1 613
= 0 1
imp 615 89
imp 616 244
imp 97 617
spec 173 0 331
spec 618 1 619
spec 97 1 331
mp 97 620 621
spec 238 1 331
spec 237 5 623
mp 190 624 331
= 0 5
= 240 17
imp 627 89
all 628
imp 629 89
imp 244 616
spec 160 0 331
spec 631 5 632
= 240 181
imp 634 89
all 635
imp 636 89
imp 186 244
imp 637 638
imp 108 244
imp 630 640
all 641
spec 125 51 331
spec 642 181 643
spec 639 5 644
spec 102 51 331
mp 637 645 646
mp 209 647 331
mp 630 633 648
refl 5
law 650
subst 509 5 0 331 651
mp 626 649 652
intro 653
mp 235 625 654
refl 0
law 656
subst 162 0 1 331 657
mp 162 655 658
intro 659
mp 616 622 660
mp 244 614 661
refl 51
law 663
subst 191 51 1 331 664
mp 191 331 665
intro 666
mp 610 662 667
mp 186 331 668
= 8 17
imp 670 89
all 671
imp 672 89
spec 173 1 331
spec 172 5 674
spec 254 1 331
spec 253 5 676
mp 190 677 331
mp 235 678 654
mp 673 675 679
mp 215 680 331
mp 259 669 681
intro 682
mp 262 414 683
intro 684
mp 265 608 685
intro 686
intro 687
mp 215 331 331
intro 689
intro 690
mp 217 331 691
intro 692
dne 693
mp 215 688 694
intro 695
mp 192 331 331
intro 697
intro 698
mp 217 331 699
intro 700
dne 701
mp 192 696 702
intro 703
mp 218 331 331
intro 705
intro 706
mp 220 331 707
intro 708
dne 709
mp 218 704 710
intro 711
mp 220 331 416
intro 713
dne 714
mp 190 712 715
intro 716
mp 221 717 331
mp 607 331 718
intro 719
gen 720
mp 223 598 721
intro 722
dne 723
intro 724
intro 725
gen 726
mp 271 595 727
intro 728
+ 135 1
= 730 17
imp 731 89
all 732
imp 733 89
= 113 135
imp 735 89
all 736
imp 737 89
= 128 133
imp 739 89
all 740
imp 741 89
= 134 5
imp 743 89
all 744
imp 745 89
= 128 5
imp 747 89
all 748
imp 749 89
imp 746 750
imp 742 751
+ 448 1
= 753 17
imp 754 89
all 755
imp 756 89
= 753 5
imp 758 89
all 759
imp 760 89
imp 108 761
imp 757 762
all 763
spec 125 17 331
spec 764 70 765
spec 752 5 766
= 128 459
imp 768 89
all 769
imp 770 89
imp 244 771
spec 250 17 331
spec 772 1 773
mp 162 331 658
intro 775
mp 616 622 776
mp 244 774 777
mp 738 767 778
= 135 1
imp 780 746
spec 110 70 331
spec 781 5 782
mp 175 783 331
mp 734 779 784
intro 785
= 17 1
* 17 0
mul0 17
law 789
= 135 285
refl 70
law 792
subst 791 1 0 331 793
subst 780 788 0 790 794
= 1 135
subst 796 70 5 331 793
subst 787 70 0 795 797
mp 234 331 798
intro 799
mp 163 786 800
mp 117 331 801
intro 802
gen 803
mp 177 331 804
intro 805
dne 806
intro 807
intro 808
gen 809
gen 810
mp 255 729 811
intro 812
* 17 51
+ 814 1
= 815 69
imp 816 89
all 817
imp 818 89
= 25 814
imp 820 89
all 821
imp 822 89
* 112 51
= 113 824
imp 825 89
all 826
imp 827 89
+ 824 1
= 829 5
imp 830 89
all 831
imp 832 89
imp 833 121
imp 828 834
= 128 17
imp 836 89
all 837
imp 838 89
imp 108 750
imp 839 840
all 841
* 5 51
spec 125 5 331
spec 842 843 844
spec 835 59 845
= 5 843
imp 787 121
spec 110 5 331
spec 848 843 849
= 1 814
spec 53 5 331
refl 843
law 853
subst 851 843 5 852 854
mp 847 850 855
mp 823 846 856
= 25 17
imp 858 89
all 859
imp 860 89
= 113 112
imp 862 89
all 863
imp 864 89
= 829 135
imp 866 89
all 867
imp 868 89
imp 244 869
imp 865 870
= 128 127
imp 872 89
all 873
imp 874 89
= 134 459
imp 876 89
all 877
imp 878 89
imp 108 879
imp 875 880
all 881
= 753 112
imp 883 89
all 884
imp 885 89
+ 461 1
= 887 135
imp 888 89
all 889
imp 890 89
imp 108 891
imp 886 892
all 893
all 894
spec 144 5 331
spec 895 5 896
spec 882 51 897
spec 871 1 898
spec 92 5 331
mp 861 899 900
mp 244 901 331
mp 819 857 902
intro 903
gen 904
gen 905
mp 251 813 906
intro 907
spec 232 1 331
subst 190 5 0 331 331
mp 231 909 910
mp 162 331 911
intro 912
intro 913
intro 914
gen 915
gen 916
mp 239 908 917
intro 918
spec 49 1 331
* 0 5
= 1 921
refl 48
law 923
subst 922 48 5 331 924
subst 787 48 0 920 925
mp 234 331 926
intro 927
gen 928
mp 230 331 929
intro 930
dne 931
intro 932
gen 933
mp 233 919 934
intro 935
imp 509 89
imp 937 89
imp 192 938
imp 939 89
imp 940 89
imp 302 941
imp 942 89
imp 943 89
all 944
imp 945 89
spec 944 1 331
mp 215 697 331
intro 948
mp 218 414 949
intro 950
mp 221 947 951
intro 952
mp 946 331 953
intro 954
dne 955
intro 956
intro 957
gen 958
mp 196 358 959
intro 960
mp 199 331 961
intro 962
dne 963
intro 964
intro 965
gen 966
mp 227 936 967
intro 968
= 17 51
imp 970 89
imp 787 89
imp 972 200
imp 971 973
imp 293 974
spec 204 5 331
spec 975 1 976
mp 178 977 331
= 51 5
imp 186 610
spec 160 51 331
spec 980 5 981
mp 209 982 331
subst 509 5 51 331 651
mp 979 983 984
intro 985
mp 180 978 986
s 112
+ 988 1
= 989 5
imp 990 89
all 991
imp 992 89
imp 993 972
spec 160 5 331
spec 994 1 995
mp 157 996 331
mp 158 987 997
intro 998
intro 999
intro 1000
gen 1001
gen 1002
mp 214 969 1003
intro 1004
mp 196 331 331
intro 1006
intro 1007
mp 198 331 1008
intro 1009
dne 1010
spec 195 5 1011
mp 178 1012 331
mp 180 1013 331
mp 104 331 1014
intro 1015
intro 1016
intro 1017
intro 1018
gen 1019
gen 1020
mp 205 1005 1021
intro 1022
= 989 17
imp 1024 89
all 1025
imp 1026 89
spec 169 1 331
mp 163 1028 331
s 127
+ 1030 1
= 1031 112
imp 1032 89
all 1033
imp 1034 89
spec 1033 1 331
+ 1030 5
= 1037 1
+ 112 5
= 1 112
+ 127 17
= 1 1041
refl 1039
law 1043
subst 1042 1039 17 331 1044
refl 17
law 1046
subst 1040 17 1039 1045 1047
= 1037 128
subst 509 5 164 331 651
+ 1 112
+ 51 1051
+ 112 164
+ 127 6
= 1 1054
= 1054 1
+ 112 240
+ 51 5
+ 127 1058
= 1059 1
+ 51 113
+ 127 5
+ 51 1062
= 1063 240
+ 1 127
= 128 1065
spec 15 112 331
spec 1066 1 1067
refl 1061
law 1069
subst 1064 113 1051 1068 1070
+ 127 240
+ 51 128
= 1072 1073
+ 448 8
+ 5 753
= 1075 1076
all 1077
spec 34 112 331
spec 1078 51 1079
spec 1074 1 1080
subst 1060 1061 1052 1071 1081
= 1054 128
= 6 1
+ 1 51
spec 15 1 331
spec 14 51 1086
+ 5 51
= 1 1088
= 1088 1
+ 1 0
s 1091
+ 5 0
s 1093
= 1094 164
add0 1
law 1096
refl 1092
law 1098
subst 1095 1091 1 1097 1099
addS 1 0
law 1101
subst 1090 1092 164 1100 1102
refl 1085
law 1104
subst 1089 1085 164 1103 1105
subst 1084 1085 240 1087 1106
refl 1053
law 1108
subst 1083 164 240 1107 1109
subst 1056 1057 1052 1082 1110
subst 1055 1053 1052 1111 1109
+ 51 112
+ 1113 1
+ 51 127
+ 1115 5
= 1116 1
+ 1115 1
= 1118 1073
+ 1058 1
+ 51 8
= 1120 1121
all 1122
spec 23 51 331
spec 1123 112 1124
spec 1119 1 1125
subst 1117 1061 1052 1071 1126
= 1037 13
= 1030 1
+ 112 51
spec 1066 51 1067
+ 127 51
= 1 1132
= 1132 1
+ 112 0
s 1135
+ 127 0
s 1137
= 1138 164
add0 112
law 1140
refl 1136
law 1142
subst 1139 1135 112 1141 1143
addS 112 0
law 1145
subst 1134 1136 988 1144 1146
refl 1130
law 1148
subst 1133 1130 988 1147 1149
subst 1129 1130 1113 1131 1150
refl 989
law 1152
subst 1128 988 1113 1151 1153
subst 1038 1114 1052 1127 1154
subst 1038 1052 1053 1112 1155
subst 1049 164 5 1050 1156
subst 1038 1039 17 1048 1157
mp 1024 1036 1158
intro 1159
mp 1035 331 1160
intro 1161
gen 1162
mp 167 1029 1163
intro 1164
dne 1165
mp 1027 331 1166
intro 1167
= 112 1
= 112 113
refl 1
law 1171
subst 193 1 0 331 1172
= 1 1135
+ 17 0
add0 17
law 1176
refl 1175
law 1178
subst 1174 1175 17 1177 1179
subst 1170 0 1 1173 1180
subst 1169 25 5 331 1181
mp 37 331 1182
intro 1183
dne 1184
mp 1027 331 1185
intro 1186
mp 163 1168 1187
intro 1188
dne 1189
mp 1027 331 1190
intro 1191
gen 1192
mp 107 331 1193
intro 1194
dne 1195
intro 1196
intro 1197
gen 1198
gen 1199
mp 174 1023 1200
intro 1201
= 164 0
imp 1203 89
= 6 164
imp 1205 89
all 1206
imp 1207 89
imp 1204 1208
imp 169 1209
all 1210
= 0 0
imp 1212 89
= 0 164
imp 1214 89
all 1215
imp 1216 89
imp 1213 1217
ind 169
mp 1212 331 657
intro 1220
dne 1221
intro 1222
mp 1218 1219 1223
= 164 164
spec 1206 1 331
refl 164
law 1227
mp 1225 1226 1228
intro 1229
intro 1230
intro 1231
gen 1232
mp 1211 1224 1233
mp 170 1202 1234
intro 1235
= 153 17
imp 1237 89
all 1238
imp 1239 89
spec 150 5 331
imp 108 993
imp 1027 1242
= 1031 17
imp 1244 89
all 1245
imp 1246 89
= 1031 5
imp 1248 89
all 1249
imp 1250 89
imp 108 1251
imp 1247 1252
all 1253
spec 125 6 331
spec 1254 1 1255
spec 1243 5 1256
mp 157 1257 331
spec 110 1 331
spec 109 5 1259
subst 509 5 1 331 651
mp 193 1260 1261
mp 673 1258 1262
mp 1240 1241 1263
intro 1264
intro 1265
gen 1266
gen 1267
mp 161 1236 1268
intro 1269
nz 1
law 1271
+ 5 164
= 1273 1093
+ 1 6
= 1275 1091
= 6 0
imp 1276 1277
+ 1 152
= 1279 13
= 152 5
imp 1280 1281
all 1282
spec 46 164 331
spec 1283 0 1284
spec 1278 5 1285
+ 17 6
= 1287 1
+ 152 5
= 1289 1
= 1 1175
add0 5
law 1292
refl 1093
law 1294
subst 1291 1093 5 1293 1295
subst 1290 5 1093 1296 331
+ 51 13
= 1 1289
+ 51 17
+ 1300 5
= 1301 1
+ 51 18
= 1303 240
= 25 42
spec 15 5 331
spec 1305 1 1306
refl 1121
law 1308
subst 1304 8 13 1307 1309
+ 1300 1
+ 51 25
= 1311 1312
spec 1123 5 1124
spec 1313 1 1314
subst 1302 1121 1298 1310 1315
= 1289 13
= 152 1
spec 1305 51 1306
+ 17 51
= 1 1320
= 1320 1
s 1175
= 1323 164
refl 1094
law 1325
subst 1324 1093 5 1293 1326
addS 5 0
law 1328
subst 1322 1094 6 1327 1329
refl 1088
law 1331
subst 1321 1088 6 1330 1332
subst 1318 1088 1058 1319 1333
refl 7
law 1335
subst 1317 6 1058 1334 1336
subst 1290 1120 1298 1316 1337
subst 1299 7 1298 1338 1336
+ 5 240
+ 17 1058
= 1341 1
+ 17 240
= 1343 1312
+ 112 8
+ 5 113
= 1345 1346
all 1347
spec 34 5 331
spec 1348 51 1349
spec 1344 1 1350
subst 1342 1121 1298 1310 1351
= 1287 25
refl 1273
law 1354
subst 1353 164 240 1107 1355
subst 1288 1340 1298 1352 1356
subst 1288 1298 7 1339 1357
subst 1288 7 1093 1297 1358
mp 1274 1286 1359
mp 1203 1272 1360
mp 89 331 1361
intro 1362
gen 1363
mp 148 331 1364
intro 1365
dne 1366
intro 1367
gen 1368
mp 151 1270 1369
intro 1370
* 448 112
+ 1372 1
= 1373 133
imp 1374 89
all 1375
imp 1376 89
* 473 127
+ 1378 1
= 1379 1372
imp 1380 89
all 1381
imp 1382 89
* 5 112
+ 1384 443
+ 1372 1385
= 1386 133
spec 1381 1385 331
* 17 127
+ 1389 64
+ 1378 1390
* 1 112
= 1391 1392
+ 448 5
= 1 448
+ 473 17
= 1 1396
refl 1394
law 1398
subst 1397 1394 127 331 1399
refl 127
law 1401
subst 1395 127 1394 1400 1402
* 1396 5
+ 1389 1404
+ 1378 1405
* 1396 1
= 1406 1407
= 1 1062
refl 113
law 1410
subst 1409 113 17 331 1411
subst 1040 17 113 1412 1047
= 1406 1
* 1 448
* 112 448
+ 1384 1416
+ 1415 1417
+ 64 1418
* 1394 113
* 1396 1062
= 1 1421
= 1421 1
+ 5 448
* 1424 1051
+ 17 473
+ 5 127
* 1426 1427
= 1428 1
+ 64 1384
+ 1415 1416
+ 1430 1431
* 5 17
+ 1433 1389
* 5 473
* 127 473
+ 1435 1436
+ 1434 1437
= 1438 1
+ 1384 1431
+ 64 1440
+ 1389 1437
+ 1433 1442
+ 1433 1
= 1443 1444
+ 1435 1
+ 1389 1446
+ 1389 1
+ 1435 1448
= 1447 1449
+ 1416 8
+ 1416 1
+ 5 1452
= 1451 1453
all 1454
spec 34 1384 331
spec 1455 1415 1456
spec 1450 1416 1457
refl 1441
law 1459
subst 1445 1440 1418 1458 1460
+ 1434 1
+ 1433 1448
= 1462 1463
* 17 112
+ 1465 5
+ 1466 1
+ 1465 8
= 1467 1468
all 1469
spec 23 64 331
spec 1470 1384 1471
spec 1464 1431 1472
subst 1439 1441 1419 1461 1473
* 5 1051
* 448 1051
+ 1475 1476
* 17 1427
* 473 1427
+ 1478 1479
= 1480 1
+ 1430 1476
+ 1434 1479
= 1483 1462
= 1479 1
+ 449 1372
+ 474 1378
= 1487 1
+ 1415 1372
+ 1435 1378
= 1490 1446
* 473 1
* 1 473
= 1492 1493
spec 66 448 331
spec 1494 112 1495
refl 1489
law 1497
subst 1491 1372 1416 1496 1498
+ 1 1378
= 1487 1500
spec 1494 1 1495
refl 1486
law 1503
subst 1501 449 1415 1502 1504
subst 1488 1489 1431 1499 1505
* 473 8
+ 474 1492
= 1507 1508
v n7
* 1510 8
* 1510 5
* 1510 1
+ 1512 1513
= 1511 1514
all 1515
spec 74 448 331
spec 1516 1 1517
spec 1509 112 1518
subst 1485 1486 1431 1506 1519
refl 1482
law 1521
subst 1484 1476 1431 1520 1522
+ 1 1479
= 1480 1524
= 1478 1
+ 59 1384
+ 69 1389
+ 1 1389
= 1528 1529
* 1 17
= 70 1531
spec 66 5 331
spec 1532 1 1533
refl 1527
law 1535
subst 1530 59 64 1534 1536
* 112 8
+ 135 285
= 1538 1539
all 1540
spec 74 5 331
spec 1541 1 1542
spec 72 112 1543
subst 1526 1527 1430 1537 1544
refl 1477
law 1546
subst 1525 1475 1430 1545 1547
subst 1481 1482 1432 1523 1548
* 1426 1
+ 70 1492
= 1550 1551
* 1039 1
+ 285 59
= 1553 1554
all 1555
spec 80 5 331
spec 1556 448 1557
spec 1552 1051 1558
subst 1429 1477 1432 1549 1559
subst 1429 1432 1419 1474 1560
* 1424 113
* 1426 1062
= 1563 1550
refl 1562
law 1565
subst 1564 113 1051 1068 1566
* 1 1062
= 1421 1568
+ 473 1
+ 1 473
= 1570 1571
spec 15 448 331
spec 1572 5 1573
refl 1420
law 1575
subst 1569 1394 1424 1574 1576
subst 1423 1562 1425 1567 1577
subst 1423 1425 1419 1561 1578
subst 1422 1420 1419 1579 1576
+ 1415 1384
+ 64 1581
+ 1416 1582
+ 1435 1389
+ 1433 1584
+ 1436 1585
= 1586 1
+ 1416 1581
+ 64 1588
+ 1436 1584
+ 1433 1590
= 1591 1444
= 1590 1
+ 1416 1384
+ 1415 1594
+ 1436 1389
+ 1435 1596
= 1597 1446
+ 1436 1
+ 1 1436
= 1599 1600
spec 15 1416 331
spec 1601 1384 1602
refl 1595
law 1604
subst 1598 1594 1417 1603 1605
+ 1436 1446
+ 1435 1599
= 1607 1608
* 448 1510
+ 1610 8
+ 1610 1
+ 5 1612
= 1611 1613
all 1614
spec 34 1416 331
spec 1615 1415 1616
spec 1609 1384 1617
subst 1593 1595 1418 1606 1618
refl 1589
law 1620
subst 1592 1588 1418 1619 1621
+ 1436 1444
+ 1433 1599
= 1623 1624
spec 1615 64 1616
spec 1625 1581 1626
subst 1587 1589 1419 1622 1627
* 1394 1
+ 1384 1629
+ 1416 1630
+ 1436 1405
= 1632 1599
= 1405 1
+ 64 1415
+ 1384 1635
+ 1433 1435
+ 1389 1637
= 1638 1
+ 1384 1415
+ 64 1640
+ 1389 1435
+ 1433 1642
= 1643 1444
= 1448 1529
spec 15 1384 331
spec 1645 1415 1646
refl 1641
law 1648
subst 1644 1640 1581 1647 1649
+ 1389 1444
= 1651 1463
spec 1455 64 1456
spec 1652 1415 1653
subst 1639 1641 1582 1650 1654
= 1405 1448
= 1404 1
* 1424 1
* 1426 5
= 1659 1
+ 59 449
+ 69 474
= 1662 1
+ 64 449
+ 1433 474
= 1665 1444
refl 1664
law 1667
subst 1666 449 1415 1502 1668
+ 1 474
= 1662 1670
refl 1661
law 1672
subst 1671 59 64 1534 1673
subst 1663 1664 1635 1669 1674
spec 1552 1 1558
subst 1660 1661 1635 1675 1676
= 1404 64
refl 1629
law 1679
subst 1678 1394 1424 1574 1680
subst 1657 1658 1635 1677 1681
refl 1630
law 1683
subst 1656 1629 1635 1682 1684
subst 1634 1636 1582 1655 1685
refl 1631
law 1687
subst 1633 1630 1582 1686 1688
+ 1 1405
= 1406 1690
+ 1372 1630
refl 1692
law 1693
subst 1691 1372 1416 1496 1694
subst 1414 1631 1583 1689 1695
subst 1414 1583 1419 1628 1696
subst 1414 1419 1420 1580 1697
subst 1408 113 17 1413 1698
subst 1393 1394 127 1403 1699
mp 1387 1388 1700
intro 1701
mp 1383 331 1702
intro 1703
gen 1704
mp 116 331 1705
intro 1706
dne 1707
mp 1377 331 1708
intro 1709
gen 1710
mp 131 331 1711
intro 1712
dne 1713
intro 1714
intro 1715
gen 1716
gen 1717
gen 1718
gen 1719
mp 145 1371 1720
intro 1721
+ 127 8
= 1723 17
spec 884 8 331
+ 448 18
= 1726 1
= 1726 13
= 1 127
+ 448 17
= 1 1730
refl 1062
law 1732
subst 1731 1062 112 331 1733
refl 112
law 1735
subst 1729 112 1062 1734 1736
+ 1 1427
+ 1062 1
+ 1730 5
= 1 1740
= 1740 1
+ 1427 1
+ 17 448
+ 1744 5
= 1745 1
+ 5 1065
spec 1348 1 1349
spec 32 127 1748
+ 5 128
+ 17 1394
= 1751 25
+ 1 448
= 753 1753
spec 15 127 331
spec 1754 1 1755
refl 1750
law 1757
subst 1752 128 1065 1756 1758
+ 1744 1
+ 17 753
= 1760 1761
+ 1039 1
= 1763 1345
all 1764
spec 23 5 331
spec 1765 127 1766
spec 1762 1 1767
subst 1746 1750 1747 1759 1768
subst 1746 1747 1738 1749 1769
= 1740 13
spec 1754 5 1755
refl 1739
law 1773
subst 1771 1062 1427 1772 1774
subst 1742 1743 1738 1770 1775
subst 1741 1739 1738 1776 1774
+ 127 13
+ 5 17
+ 448 1779
= 1780 1
+ 1 1062
+ 5 1730
= 1783 8
refl 1782
law 1785
subst 1784 1062 1427 1772 1786
+ 473 8
+ 5 1570
= 1788 1789
all 1790
spec 34 127 331
spec 1791 1 1792
spec 1077 5 1793
subst 1781 1782 1738 1787 1794
= 1726 753
refl 1723
law 1797
subst 1796 8 13 1307 1798
subst 1727 1778 1738 1795 1799
subst 1727 1738 1739 1777 1800
subst 1728 1062 112 1737 1801
subst 1727 113 17 1413 1802
mp 1724 1725 1803
intro 1804
mp 886 331 1805
intro 1806
gen 1807
mp 116 331 1808
intro 1809
dne 1810
mp 839 331 1811
intro 1812
gen 1813
mp 116 331 1814
intro 1815
dne 1816
intro 1817
intro 1818
gen 1819
gen 1820
gen 1821
mp 126 1722 1822
intro 1823
= 1093 1
spec 106 0 331
= 1175 1
subst 1827 5 1 331 1293
mp 1825 1826 1828
intro 1829
intro 1830
gen 1831
gen 1832
mp 111 1824 1833
intro 1834
= 1085 164
spec 100 51 331
= 1 6
subst 1838 164 240 1107 1228
subst 1090 240 164 1839 1087
mp 1836 1837 1840
intro 1841
gen 1842
mp 103 1835 1843
intro 1844
spec 95 1 331
spec 3 1 331
mp 3 1846 1847
intro 1848
gen 1849
mp 98 1845 1850
intro 1851
= 1091 1
spec 90 0 331
mp 1853 1854 1097
intro 1855
gen 1856
mp 93 1852 1857
intro 1858
* 69 164
* 5 164
* 17 1861
= 1860 1862
imp 84 1863
all 1864
* 59 0
* 1 0
* 5 1867
= 1866 1868
ind 84
* 69 0
= 1871 1
* 5 0
= 788 70
= 1 1873
mul0 1
law 1876
refl 1867
law 1878
subst 1875 1867 0 1877 1879
refl 1873
law 1881
subst 1874 0 1867 1880 1882
= 1 788
mul0 5
law 1885
subst 1884 1873 0 1886 1882
subst 615 1873 1868 1883 1887
mul0 59
law 1889
subst 1872 0 1868 1888 1890
mp 1869 1870 1891
* 112 17
* 1893 6
= 1894 1
+ 82 69
* 1893 5
+ 1897 1893
= 1898 1
+ 83 69
* 112 69
+ 1901 1893
= 1902 1
+ 59 5
* 17 1904
+ 69 17
* 112 1906
= 1907 285
* 17 6
= 1 1909
mulS 5 1
law 1911
refl 1861
law 1913
subst 1910 1861 1904 1912 1914
refl 1905
law 1916
subst 1908 1904 1861 1915 1917
= 1 1907
+ 69 1
* 112 1920
+ 1901 285
= 1921 1922
* 127 8
+ 459 443
= 1924 1925
all 1926
spec 74 17 331
spec 1927 59 1928
spec 1923 5 1929
subst 1919 1905 1900 1930 1917
subst 1903 1905 1862 1918 1931
+ 1 1893
= 1898 1933
refl 1896
law 1935
subst 1934 82 83 331 1936
subst 1899 1900 1862 1932 1937
mulS 69 1
law 1939
subst 1895 1896 1862 1938 1940
intro 1941
gen 1942
mp 1865 1892 1943
gen 1944
gen 1945
mp 87 1859 1946
intro 1947
+ 112 17
* 1949 5
= 1950 1
* 1 18
* 5 1949
= 1953 1
+ 1531 64
+ 1384 1433
= 1956 1
+ 70 64
+ 135 1433
= 1959 730
spec 66 1 331
spec 65 5 1961
refl 1958
law 1963
subst 1960 64 59 1962 1964
+ 1 1433
= 1956 1966
spec 65 17 1961
refl 1955
law 1969
subst 1967 1531 70 1968 1970
subst 1957 1958 77 1965 1971
* 5 113
+ 1384 59
= 1973 1974
spec 74 1 331
spec 73 17 1976
spec 1975 5 1977
subst 1954 1955 77 1972 1978
* 1949 1
* 1 1949
= 1980 1981
spec 66 18 331
spec 1982 1 1983
subst 1951 1952 77 1979 1984
gen 1985
gen 1986
gen 1987
mp 81 1948 1988
intro 1989
* 17 1273
* 17 164
+ 69 1992
= 1991 1993
imp 72 1994
all 1995
* 5 1091
+ 59 1873
= 1997 1998
ind 72
* 17 1093
= 2001 1
= 69 1
+ 59 0
+ 69 0
= 2005 1920
refl 2004
law 2007
subst 2006 0 1873 1887 2008
= 1 2005
add0 59
law 2011
subst 2010 2004 59 2012 2008
subst 2003 2004 1998 2009 2013
= 2001 70
refl 1997
law 2016
subst 2015 1091 1 1097 2017
subst 2002 59 1998 2014 2018
mp 1999 2000 2019
* 112 1287
= 2021 1
* 17 9
s 18
* 112 2024
= 2025 1
+ 68 17
* 112 18
+ 2028 112
= 2029 1
+ 71 17
+ 1893 135
+ 2032 112
= 2033 1
+ 70 17
+ 69 2035
+ 135 112
+ 1893 2037
+ 1893 1
= 2038 2039
* 112 6
= 1 2041
mulS 17 1
law 2043
refl 1992
law 2045
subst 2042 1992 2035 2044 2046
refl 2036
law 2048
subst 2040 2035 1992 2047 2049
+ 2032 1
+ 1893 730
= 2051 2052
* 127 112
+ 2054 5
+ 2055 1
+ 2054 8
= 2056 2057
all 2058
spec 23 69 331
spec 2059 70 2060
spec 2053 17 2061
subst 2034 2036 1993 2050 2062
= 2029 1051
refl 2027
law 2065
subst 2064 68 71 331 2066
subst 2030 2031 1993 2063 2067
mulS 17 8
law 2069
subst 2026 2027 1993 2068 2070
= 2021 285
addS 5 1
law 2073
refl 1991
law 2075
subst 2072 1273 9 2074 2076
subst 2022 2023 1993 2071 2077
intro 2078
gen 2079
mp 1996 2020 2080
gen 2081
gen 2082
mp 75 1990 2083
intro 2084
* 164 5
= 1861 2086
imp 65 2087
all 2088
= 1867 48
ind 65
= 1873 1
subst 922 48 0 920 924
subst 2092 0 48 2093 1877
mp 2090 2091 2094
= 1909 1
= 1906 1
+ 64 5
* 6 17
= 1 2099
spec 62 1 331
spec 61 5 2101
refl 2086
law 2103
subst 2100 2086 2098 2102 2104
= 1906 42
refl 1904
law 2107
subst 2106 59 64 331 2108
subst 2097 2098 2086 2105 2109
subst 2096 1904 2086 2110 1912
intro 2111
gen 2112
mp 2089 2095 2113
gen 2114
mp 67 2085 2115
intro 2116
* 6 164
+ 1861 164
= 2118 2119
imp 61 2120
all 2121
* 164 0
+ 1867 0
= 2123 2124
ind 61
* 6 0
= 2127 1
+ 1873 0
= 1 2129
add0 1867
law 2131
refl 2124
law 2133
subst 2130 2124 1867 2132 2134
subst 615 1867 2124 2135 1880
mul0 164
law 2137
subst 2128 0 2124 2136 2138
mp 2125 2126 2139
* 152 6
= 2141 1
+ 58 6
* 152 5
+ 2144 152
= 2145 1
+ 60 6
+ 69 5
+ 2148 152
= 2149 1
+ 60 5
s 2151
+ 2148 17
s 2153
= 2154 1
+ 1904 1
s 2156
+ 1906 5
s 2158
= 2159 1
+ 1904 164
+ 1906 6
= 2162 1275
refl 2161
law 2164
subst 2163 1904 1861 1915 2165
= 1 2162
addS 1904 1
law 2168
subst 2167 2161 2157 2169 2165
subst 2160 2161 2119 2166 2170
= 2154 164
+ 2148 1
+ 1920 5
= 2173 2174
+ 1893 5
+ 2176 1
+ 2039 5
= 2177 2178
all 2179
spec 29 59 331
spec 2180 1 2181
spec 2175 5 2182
refl 2152
law 2184
subst 2172 2151 2156 2183 2185
subst 2155 2157 2119 2171 2186
addS 60 5
law 2188
subst 2150 2152 2119 2187 2189
= 2145 1279
refl 2143
law 2192
subst 2191 58 60 331 2193
subst 2146 2147 2119 2190 2194
mulS 6 1
law 2196
subst 2142 2143 2119 2195 2197
intro 2198
gen 2199
mp 2122 2140 2200
gen 2201
mp 63 2117 2202
intro 2203
* 51 164
= 2205 164
imp 56 2206
all 2207
* 51 0
= 2209 0
ind 56
mul0 51
law 2212
mp 2210 2211 2213
* 51 6
= 2215 1
+ 55 51
* 51 5
+ 2218 51
= 2219 1
+ 55 0
s 2221
+ 2218 0
s 2223
= 2224 1
s 55
s 2218
= 2227 164
refl 2226
law 2229
subst 2228 55 1 331 2230
= 2224 164
add0 55
law 2233
refl 2222
law 2235
subst 2232 2221 55 2234 2236
subst 2225 2226 164 2231 2237
addS 55 0
law 2239
subst 2220 2222 164 2238 2240
mulS 51 1
law 2242
subst 2216 2217 164 2241 2243
intro 2244
gen 2245
mp 2208 2214 2246
mp 57 2204 2247
intro 2248
= 843 1
+ 1867 1
+ 1873 5
= 2252 1
= 2252 13
refl 2251
law 2255
subst 2254 1867 0 1877 2256
subst 2253 2 1 1847 2257
mulS 1 0
law 2259
subst 2250 2251 1 2258 2260
gen 2261
mp 54 2249 2262
intro 2263
* 0 164
= 2265 0
imp 49 2266
all 2267
* 0 0
= 2269 0
ind 49
mul0 0
law 2272
mp 2270 2271 2273
* 0 6
= 2275 1
+ 48 0
+ 921 0
= 2278 1
add0 48
law 2280
subst 2279 48 0 331 2281
mulS 0 1
law 2283
subst 2276 2277 0 2282 2284
intro 2285
gen 2286
mp 2268 2274 2287
mp 50 2264 2288
intro 2289
= 113 25
= 112 17
imp 2291 2292
= 128 8
= 127 5
imp 2294 2295
all 2296
spec 40 17 331
spec 2297 5 2298
spec 2293 1 2299
= 1039 1
+ 5 112
= 2302 1
spec 14 5 1086
subst 2303 13 8 2304 331
= 113 1051
spec 15 17 331
spec 2306 1 2307
subst 2301 42 8 2305 2308
mp 36 2300 2309
intro 2310
gen 2311
gen 2312
gen 2313
mp 47 2290 2314
intro 2315
+ 17 164
= 2317 1273
imp 2318 37
imp 38 2319
all 2320
= 1093 1091
imp 2322 104
ind 38
subst 1827 1091 1 1097 331
subst 787 1093 1 2325 1296
intro 2326
mp 2323 2324 2327
s 25
= 2329 9
inj 25 8
law 2331
s 1039
= 2333 1
+ 112 6
= 2335 1
subst 2336 1273 9 2074 331
= 1 2335
addS 17 1
law 2339
refl 2317
law 2341
subst 2338 2317 2329 2340 2342
subst 2334 2317 9 2337 2343
mp 2330 2332 2344
mp 36 331 2345
intro 2346
intro 2347
gen 2348
mp 2321 2328 2349
gen 2350
gen 2351
mp 41 2316 2352
intro 2353
+ 112 18
= 2355 1
+ 1949 5
= 2357 1
+ 1779 1
+ 17 112
+ 2360 1
+ 17 113
= 2361 2362
spec 1765 17 1766
spec 2363 1 2364
= 2357 13
spec 2306 5 2307
refl 19
law 2368
subst 2366 18 1779 2367 2369
subst 2358 2359 31 2365 2370
= 1 2357
+ 1949 1
+ 112 25
= 2373 2374
= 1739 1723
all 2376
spec 23 17 331
spec 2377 5 2378
spec 2375 1 2379
subst 2372 19 20 2380 2369
subst 2356 19 31 2371 2381
gen 2382
gen 2383
gen 2384
mp 35 2354 2385
intro 2386
+ 17 13
+ 1039 17
= 1 2389
spec 2377 1 2378
spec 1764 5 2391
refl 26
law 2393
subst 2390 26 2388 2392 2394
= 2355 113
refl 20
law 2397
subst 2396 8 13 1307 2398
subst 2356 2388 26 2395 2399
subst 2358 20 26 2400 2380
gen 2401
gen 2402
gen 2403
mp 30 2387 2404
intro 2405
+ 18 164
+ 17 1273
= 2407 2408
imp 21 2409
all 2410
+ 8 0
+ 5 1091
= 2412 2413
ind 21
+ 18 0
= 2416 1
= 18 25
= 1 1093
refl 1091
law 2420
subst 2419 1091 1 1097 2421
refl 8
law 2423
subst 2418 1 1091 2422 2424
add0 8
law 2426
subst 2417 8 2413 2425 2427
mp 2414 2415 2428
+ 1949 6
= 2430 1
s 19
s 2357
= 2433 1
s 20
s 2355
= 2436 1
+ 17 9
+ 112 2024
= 2439 113
= 1 1287
subst 2441 1273 9 2074 1355
refl 2438
law 2443
subst 2440 9 1273 2442 2444
= 1 2439
addS 17 8
law 2447
subst 2446 2438 2435 2448 2444
subst 2437 2438 2408 2445 2449
= 2433 164
refl 2432
law 2452
subst 2451 19 20 331 2453
subst 2434 2435 2408 2450 2454
addS 18 1
law 2456
subst 2431 2432 2408 2455 2457
intro 2458
gen 2459
mp 2411 2429 2460
gen 2461
gen 2462
mp 24 2406 2463
intro 2464
+ 164 5
= 1273 2466
imp 14 2467
all 2468
= 1091 2
ind 14
+ 0 5
= 1 2472
refl 2
law 2474
subst 2473 2 1 1847 2475
subst 1825 1 2 2476 1097
mp 2470 2471 2477
= 2024 1
s 13
+ 6 17
= 1 2481
spec 11 1 331
spec 10 5 2483
refl 2466
law 2485
subst 2482 2466 2480 2484 2486
= 2024 164
refl 9
law 2489
subst 2488 8 13 331 2490
subst 2479 2480 2466 2487 2491
subst 1288 9 2466 2492 2074
intro 2493
gen 2494
mp 2469 2478 2495
gen 2496
mp 16 2465 2497
intro 2498
+ 6 164
s 1273
= 2500 2501
imp 10 2502
all 2503
+ 164 0
= 2505 1092
ind 10
+ 6 0
= 2508 1
subst 1205 1 1091 2422 1228
add0 164
law 2511
subst 2509 164 1092 2510 2512
mp 2506 2507 2513
+ 152 6
= 2515 1
s 7
s 1289
= 2518 1
s 9
s 2024
= 2521 164
refl 2520
law 2523
subst 2522 9 1273 2442 2524
= 2518 164
refl 2517
law 2527
subst 2526 7 9 331 2528
subst 2519 2520 2501 2525 2529
addS 6 1
law 2531
subst 2516 2517 2501 2530 2532
intro 2533
gen 2534
mp 2504 2514 2535
gen 2536
mp 12 2499 2537
intro 2538
+ 0 164
= 2540 164
imp 3 2541
all 2542
+ 0 0
= 2544 0
ind 3
add0 0
law 2547
mp 2545 2546 2548
+ 0 6
= 2550 1
s 2
s 2472
= 2553 164
refl 2552
law 2555
subst 2554 2 1 331 2556
addS 0 1
law 2558
subst 2551 2552 164 2557 2559
intro 2560
gen 2561
mp 2543 2549 2562
mp 4 2539 2563"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))))))) :=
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
