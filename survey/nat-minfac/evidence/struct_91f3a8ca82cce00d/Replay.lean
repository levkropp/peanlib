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
= 0 1
v n0
= 3 1
imp 2 4
bot
imp 2 6
s 1
+ 8 3
v n1
= 9 10
imp 11 6
all 12
imp 13 6
* 10 3
= 15 0
imp 16 6
all 17
imp 18 6
s 10
+ 20 3
v n2
= 21 22
imp 23 6
all 24
imp 25 6
imp 19 6
imp 26 27
imp 14 28
all 29
imp 30 6
imp 19 31
imp 32 6
imp 33 6
imp 14 34
imp 35 6
imp 7 36
imp 37 6
imp 5 38
imp 39 6
= 3 8
imp 40 41
all 42"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 2 5
imp 49 44
all 50
imp 51 44
all 52
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
s 17
+ 77 1
= 78 6
imp 79 44
all 80
imp 81 44
imp 58 82
all 83
all 84
= 7 5
imp 86 44
all 87
imp 88 44
imp 89 44
all 90
= 78 5
imp 92 44
all 93
imp 94 44
imp 54 44
imp 95 96
all 97
all 98
= 1 0
imp 100 44
s 1
= 5 102
imp 103 44
all 104
imp 105 44
imp 101 106
all 107
imp 58 44
= 8 17
imp 110 44
all 111
imp 112 44
imp 109 113
all 114
all 115
imp 96 95
imp 58 117
all 118
all 119
imp 113 54
imp 58 121
all 122
all 123
= 7 17
imp 125 44
all 126
imp 127 44
imp 109 128
all 129
all 130
imp 95 44
imp 132 113
all 133
all 134
s 0
s 136
+ 137 1
= 138 17
imp 139 44
all 140
imp 141 44
* 17 1
= 143 62
imp 144 44
all 145
imp 146 44
= 138 5
imp 148 44
all 149
imp 150 44
= 7 62
imp 152 44
all 153
imp 154 44
* 5 1
v n4
= 156 157
imp 158 44
all 159
imp 160 44
imp 161 44
imp 155 162
imp 151 163
all 164
imp 165 44
imp 147 166
imp 167 44
imp 168 44
imp 142 169
imp 170 44
= 156 62
imp 172 44
all 173
imp 174 44
imp 128 162
imp 151 176
all 177
imp 178 44
imp 175 179
imp 180 44
imp 181 44
imp 151 182
imp 183 44
imp 184 54
imp 171 185
all 186
all 187
all 188
+ 136 1
= 190 6
imp 191 44
all 192
imp 193 44
all 194
* 137 1
= 196 5
imp 197 44
all 198
imp 199 44
= 138 137
imp 201 44
all 202
imp 203 44
= 7 137
imp 205 44
all 206
imp 207 44
= 156 17
imp 209 44
all 210
imp 211 44
imp 212 44
imp 208 213
imp 151 214
all 215
imp 216 44
imp 200 217
imp 218 44
imp 219 44
imp 204 220
imp 221 44
imp 200 222
all 223
= 196 0
imp 225 44
all 226
imp 227 44
= 156 0
imp 229 44
all 230
imp 231 44
imp 232 44
imp 208 233
imp 151 234
all 235
imp 236 44
imp 228 237
imp 238 44
imp 239 44
imp 204 240
imp 241 44
imp 128 233
imp 151 243
all 244
imp 245 44
imp 232 246
imp 247 44
imp 248 44
imp 151 249
imp 250 44
= 143 0
imp 252 44
all 253
imp 254 44
imp 155 233
imp 151 256
all 257
imp 258 44
imp 255 259
imp 260 44
imp 261 44
imp 142 262
imp 263 44
imp 251 54
imp 264 265
all 266
hyp
spec 188 0 268
spec 267 1 269
spec 266 137 270
= 0 136
imp 272 44
= 1 136
imp 272 274
imp 273 251
imp 276 44
imp 275 277
mp 276 268 268
intro 279
intro 280
mp 278 268 281
intro 282
dne 283
= 190 136
imp 285 44
all 286
imp 287 44
= 190 5
imp 289 44
all 290
imp 291 44
= 0 1
imp 293 44
imp 292 294
spec 98 0 268
spec 295 136 296
spec 194 0 268
mp 288 297 298
mp 273 284 299
mp 251 271 300
spec 223 0 268
* 137 0
= 303 0
spec 226 0 268
= 303 1
+ 136 136
* 307 0
mul0 307
law 309
* 1 0
= 303 311
= 1 307
= 307 1
+ 136 0
s 315
= 316 102
add0 136
law 318
refl 316
law 320
subst 317 315 136 319 321
addS 136 0
law 323
subst 314 316 137 322 324
refl 307
law 326
subst 313 307 137 325 327
refl 303
law 329
subst 312 137 307 328 330
subst 306 308 0 310 331
mp 304 305 332
intro 333
mp 228 302 334
mp 242 301 335
intro 336
gen 337
intro 338
spec 47 137 268
mp 204 268 340
mp 200 268 268
spec 90 1 268
= 78 137
imp 344 44
all 345
imp 346 44
imp 151 95
imp 347 348
s 62
+ 350 1
= 351 17
imp 352 44
all 353
imp 354 44
= 351 5
imp 356 44
all 357
imp 358 44
imp 58 359
imp 355 360
all 361
spec 75 102 268
spec 362 137 363
spec 349 1 364
mp 208 365 268
mp 151 366 268
mp 89 343 367
intro 368
intro 369
intro 370
gen 371
mp 216 342 372
intro 373
mp 219 341 374
intro 375
intro 376
gen 377
mp 224 339 378
intro 379
imp 52 194
spec 84 0 268
spec 381 1 382
spec 52 1 268
mp 52 383 384
gen 385
mp 195 380 386
intro 387
imp 128 44
= 8 62
imp 390 44
all 391
imp 392 44
= 17 1
imp 393 394
imp 71 395
spec 123 5 268
spec 396 1 397
spec 134 1 268
spec 133 5 399
mp 389 400 268
mp 58 398 401
imp 359 44
imp 403 393
spec 134 5 268
spec 404 1 405
mp 132 406 268
mp 113 402 407
mp 54 268 408
intro 409
mp 168 268 268
intro 411
intro 412
mp 170 268 413
intro 414
dne 415
mp 165 268 268
intro 417
intro 418
mp 167 416 419
intro 420
dne 421
spec 164 1 422
mp 151 268 268
intro 424
intro 425
mp 183 268 426
intro 427
dne 428
mp 151 423 429
mp 128 430 268
mp 181 268 268
intro 432
intro 433
mp 183 268 434
intro 435
dne 436
mp 175 268 268
intro 438
intro 439
mp 180 437 440
intro 441
dne 442
mp 175 431 443
intro 444
dne 445
mp 54 268 446
intro 447
mp 389 410 448
intro 449
dne 450
mp 54 268 451
intro 452
mp 178 268 268
intro 454
intro 455
mp 180 437 456
intro 457
dne 458
spec 177 5 459
mp 142 268 268
intro 461
intro 462
mp 170 268 463
intro 464
dne 465
mp 142 460 466
mp 95 467 268
mp 147 268 268
intro 469
intro 470
mp 167 416 471
intro 472
dne 473
mp 147 468 474
intro 475
dne 476
mp 54 268 477
intro 478
mp 132 453 479
intro 480
dne 481
intro 482
intro 483
gen 484
gen 485
gen 486
mp 189 388 487
intro 488
imp 113 44
spec 130 1 268
spec 129 5 491
mp 490 492 268
mp 95 268 493
intro 494
dne 495
intro 496
gen 497
gen 498
mp 135 489 499
intro 500
= 1 5
imp 502 44
spec 119 1 268
spec 118 5 504
imp 71 44
imp 506 393
spec 115 5 268
spec 507 1 508
mp 109 509 268
mp 113 505 510
imp 394 71
spec 60 5 268
spec 512 1 513
refl 1
law 515
subst 502 1 5 268 516
mp 54 514 517
mp 58 268 518
intro 519
mp 503 511 520
intro 521
gen 522
gen 523
mp 131 501 524
intro 525
= 78 17
imp 527 44
all 528
imp 529 44
spec 90 5 268
s 157
+ 532 1
= 533 17
imp 534 44
all 535
imp 536 44
= 533 5
imp 538 44
all 539
imp 540 44
imp 58 541
imp 537 542
all 543
spec 75 6 268
spec 544 1 545
spec 361 5 546
imp 394 44
imp 548 359
imp 71 549
spec 119 5 268
spec 550 1 551
mp 58 552 268
mp 96 553 268
mp 95 547 554
mp 113 555 268
mp 530 531 556
intro 557
dne 558
intro 559
intro 560
gen 561
gen 562
mp 124 526 563
intro 564
spec 107 1 268
mp 101 566 268
= 533 62
imp 568 44
all 569
imp 570 44
spec 569 1 268
+ 532 5
= 573 1
+ 62 5
= 1 62
+ 157 17
= 1 577
refl 575
law 579
subst 578 575 17 268 580
refl 17
law 582
subst 576 17 575 581 583
+ 157 1
= 573 585
= 1 17
refl 5
law 588
subst 587 5 102 268 589
+ 1 62
+ 136 591
+ 62 102
+ 157 6
= 1 594
= 594 1
+ 62 190
+ 136 5
+ 157 598
= 599 1
+ 136 63
+ 157 5
+ 136 602
= 603 190
+ 1 157
= 585 605
spec 15 62 268
spec 606 1 607
refl 601
law 609
subst 604 63 591 608 610
+ 157 190
+ 136 585
= 612 613
v n5
+ 615 8
+ 615 1
+ 5 617
= 616 618
all 619
spec 29 62 268
spec 620 136 621
spec 614 1 622
subst 600 601 592 611 623
= 594 585
= 6 1
+ 1 136
spec 15 1 268
spec 14 136 628
+ 5 136
= 1 630
= 630 1
+ 1 0
s 633
+ 5 0
s 635
= 636 102
add0 1
law 638
refl 634
law 640
subst 637 633 1 639 641
addS 1 0
law 643
subst 632 634 102 642 644
refl 627
law 646
subst 631 627 102 645 647
subst 626 627 190 629 648
refl 593
law 650
subst 625 102 190 649 651
subst 596 597 592 624 652
subst 595 593 592 653 651
+ 136 62
+ 655 1
+ 136 157
+ 657 5
= 658 1
+ 657 1
= 660 613
+ 598 1
+ 136 8
= 662 663
all 664
spec 23 136 268
spec 665 62 666
spec 661 1 667
subst 659 601 592 611 668
= 573 13
= 532 1
+ 62 136
spec 606 136 607
+ 157 136
= 1 674
= 674 1
+ 62 0
s 677
+ 157 0
s 679
= 680 102
add0 62
law 682
refl 678
law 684
subst 681 677 62 683 685
addS 62 0
law 687
subst 676 678 350 686 688
refl 672
law 690
subst 675 672 350 689 691
subst 671 672 655 673 692
refl 351
law 694
subst 670 350 655 693 695
subst 574 656 592 669 696
subst 574 592 593 654 697
subst 586 102 5 590 698
subst 574 575 17 584 699
mp 352 572 700
intro 701
mp 571 268 702
intro 703
gen 704
mp 105 567 705
intro 706
dne 707
mp 355 268 708
intro 709
= 62 1
= 62 63
subst 502 1 0 268 516
= 1 677
+ 17 0
add0 17
law 716
refl 715
law 718
subst 714 715 17 717 719
subst 712 0 1 713 720
subst 711 25 5 268 721
mp 32 268 722
intro 723
dne 724
mp 355 268 725
intro 726
mp 101 710 727
intro 728
dne 729
mp 355 268 730
intro 731
gen 732
mp 57 268 733
intro 734
dne 735
intro 736
intro 737
gen 738
gen 739
mp 120 565 740
intro 741
= 8 77
imp 743 44
all 744
imp 745 44
imp 132 746
all 747
imp 115 748
all 749
imp 52 44
= 8 0
imp 752 44
all 753
imp 754 44
imp 751 755
all 756
ind 115
mp 52 268 384
intro 759
dne 760
intro 761
gen 762
mp 757 758 763
= 25 350
imp 765 44
all 766
imp 767 44
= 8 532
imp 769 44
all 770
imp 771 44
spec 84 1 268
spec 83 17 773
= 585 5
imp 775 44
all 776
imp 777 44
imp 778 44
= 8 157
imp 780 44
all 781
imp 782 44
imp 779 783
spec 784 1 268
= 533 6
imp 786 44
all 787
imp 788 44
imp 778 789
spec 84 17 268
spec 790 1 791
mp 71 792 268
subst 541 102 5 590 793
mp 355 268 794
intro 795
mp 506 785 796
mp 393 774 797
subst 772 102 5 590 798
mp 768 268 799
intro 800
gen 801
mp 105 567 802
intro 803
dne 804
mp 746 268 805
intro 806
= 8 350
imp 808 44
all 809
imp 810 44
spec 52 6 268
subst 811 0 1 713 812
mp 746 268 813
intro 814
mp 101 807 815
intro 816
dne 817
intro 818
gen 819
intro 820
gen 821
mp 750 764 822
mp 116 742 823
intro 824
= 102 0
imp 826 44
= 6 102
imp 828 44
all 829
imp 830 44
imp 827 831
imp 107 832
all 833
= 0 0
imp 835 44
= 0 102
imp 837 44
all 838
imp 839 44
imp 836 840
ind 107
refl 0
law 843
mp 835 268 844
intro 845
dne 846
intro 847
mp 841 842 848
= 102 102
spec 829 1 268
refl 102
law 852
mp 850 851 853
intro 854
intro 855
intro 856
gen 857
mp 834 849 858
mp 108 825 859
intro 860
mp 95 547 268
spec 60 1 268
spec 59 5 863
subst 587 5 1 268 589
mp 502 864 865
mp 113 862 866
mp 530 531 867
intro 868
intro 869
gen 870
gen 871
mp 99 861 872
intro 873
nz 1
law 875
+ 5 102
= 877 635
+ 1 6
= 879 633
= 6 0
imp 880 881
+ 1 77
= 883 13
= 77 5
imp 884 885
all 886
spec 41 102 268
spec 887 0 888
spec 882 5 889
+ 17 6
= 891 1
+ 77 5
= 893 1
= 1 715
add0 5
law 896
refl 635
law 898
subst 895 635 5 897 899
subst 894 5 635 900 268
+ 136 13
= 1 893
+ 136 17
+ 904 5
= 905 1
+ 136 18
= 907 190
= 25 37
spec 15 5 268
spec 909 1 910
refl 663
law 912
subst 908 8 13 911 913
+ 904 1
+ 136 25
= 915 916
spec 665 5 666
spec 917 1 918
subst 906 663 902 914 919
= 893 13
= 77 1
spec 909 136 910
+ 17 136
= 1 924
= 924 1
s 715
= 927 102
refl 636
law 929
subst 928 635 5 897 930
addS 5 0
law 932
subst 926 636 6 931 933
refl 630
law 935
subst 925 630 6 934 936
subst 922 630 598 923 937
refl 7
law 939
subst 921 6 598 938 940
subst 894 662 902 920 941
subst 903 7 902 942 940
+ 5 190
+ 17 598
= 945 1
+ 17 190
= 947 916
+ 62 8
+ 5 63
= 949 950
all 951
spec 29 5 268
spec 952 136 953
spec 948 1 954
subst 946 663 902 914 955
= 891 25
refl 877
law 958
subst 957 102 190 649 959
subst 892 944 902 956 960
subst 892 902 7 943 961
subst 892 7 635 901 962
mp 878 890 963
mp 826 876 964
mp 44 268 965
intro 966
gen 967
mp 88 268 968
intro 969
dne 970
intro 971
gen 972
mp 91 874 973
intro 974
= 351 77
imp 976 44
all 977
imp 978 44
spec 977 1 268
+ 350 5
= 981 102
= 1 575
refl 25
law 984
subst 983 25 5 268 985
subst 587 5 25 986 589
= 981 1
+ 136 37
s 25
s 575
= 1 991
= 991 1
+ 37 136
+ 5 62
+ 995 136
= 996 1
+ 1 904
= 944 663
spec 29 1 268
spec 28 136 1000
spec 999 17 1001
+ 1 924
+ 5 672
= 1004 8
= 63 591
spec 15 17 268
spec 1006 136 1007
refl 1003
law 1009
subst 1005 924 904 1008 1010
+ 995 1
= 1012 950
spec 23 1 268
spec 22 17 1014
spec 1013 136 1015
subst 997 1003 998 1011 1016
subst 997 998 989 1002 1017
s 37
= 1 996
+ 37 0
s 1021
+ 995 0
s 1023
= 1024 102
add0 37
law 1026
refl 1022
law 1028
subst 1025 1021 37 1027 1029
addS 37 0
law 1031
subst 997 1022 1019 1030 1032
refl 994
law 1034
subst 1020 994 1019 1033 1035
= 991 102
spec 1006 1 1007
refl 990
law 1039
subst 1037 25 37 1038 1040
subst 993 1019 994 1036 1041
subst 993 994 989 1018 1042
subst 992 990 989 1043 1040
+ 655 5
= 1045 1
+ 136 575
= 1047 190
refl 916
law 1049
subst 1048 25 37 1038 1050
= 656 601
spec 665 17 666
spec 1052 1 1053
subst 1046 916 989 1051 1054
= 981 13
= 350 1
= 1 672
= 672 1
= 678 102
refl 927
law 1061
subst 1060 715 17 717 1062
addS 17 0
law 1064
subst 1059 927 77 1063 1065
refl 924
law 1067
subst 1058 924 77 1066 1068
subst 1057 924 904 1008 1069
refl 78
law 1071
subst 1056 77 904 1070 1072
subst 988 915 989 1055 1073
subst 988 989 990 1044 1074
subst 982 25 5 987 1075
mp 79 980 1076
intro 1077
mp 979 268 1078
intro 1079
gen 1080
mp 57 268 1081
intro 1082
dne 1083
intro 1084
gen 1085
gen 1086
mp 85 975 1087
intro 1088
= 585 17
imp 1090 44
all 1091
imp 1092 44
= 617 62
imp 1094 44
all 1095
imp 1096 44
+ 157 8
= 1098 17
spec 1095 8 268
+ 615 18
= 1101 1
= 1 602
refl 63
law 1104
subst 1103 63 17 268 1105
subst 576 17 63 1106 583
= 1101 13
= 1 157
+ 615 17
= 1 1110
refl 602
law 1112
subst 1111 602 62 268 1113
refl 62
law 1115
subst 1109 62 602 1114 1116
+ 5 157
+ 1 1118
+ 602 1
+ 1110 5
= 1 1121
= 1121 1
+ 1118 1
+ 17 615
+ 1125 5
= 1126 1
+ 5 605
spec 952 1 953
spec 27 157 1129
+ 5 585
+ 615 5
+ 17 1132
= 1133 25
+ 1 615
= 617 1135
spec 15 157 268
spec 1136 1 1137
refl 1131
law 1139
subst 1134 585 605 1138 1140
+ 1125 1
+ 17 617
= 1142 1143
+ 575 1
= 1145 949
all 1146
spec 23 5 268
spec 1147 157 1148
spec 1144 1 1149
subst 1127 1131 1128 1141 1150
subst 1127 1128 1119 1130 1151
= 1121 13
spec 1136 5 1137
refl 1120
law 1155
subst 1153 602 1118 1154 1156
subst 1123 1124 1119 1152 1157
subst 1122 1120 1119 1158 1156
+ 157 13
+ 5 17
+ 615 1161
= 1162 1
+ 1 602
+ 5 1110
= 1165 8
refl 1164
law 1167
subst 1166 602 1118 1154 1168
v n6
+ 1170 8
+ 1170 1
+ 5 1172
= 1171 1173
all 1174
spec 29 157 268
spec 1175 1 1176
spec 619 5 1177
subst 1163 1164 1119 1169 1178
= 1101 617
refl 1098
law 1181
subst 1180 8 13 911 1182
subst 1102 1160 1119 1179 1183
subst 1102 1119 1120 1159 1184
subst 1108 602 62 1117 1185
subst 1102 63 17 1107 1186
mp 1099 1100 1187
intro 1188
mp 1097 268 1189
intro 1190
gen 1191
mp 66 268 1192
intro 1193
dne 1194
mp 1093 268 1195
intro 1196
gen 1197
mp 66 268 1198
intro 1199
dne 1200
intro 1201
intro 1202
gen 1203
gen 1204
gen 1205
mp 76 1089 1206
intro 1207
= 635 1
spec 56 0 268
= 715 1
subst 1211 5 1 268 897
mp 1209 1210 1212
intro 1213
intro 1214
gen 1215
gen 1216
mp 61 1208 1217
intro 1218
spec 50 1 268
spec 3 1 268
mp 3 1220 1221
intro 1222
gen 1223
mp 53 1219 1224
intro 1225
= 633 1
spec 45 0 268
mp 1227 1228 639
intro 1229
gen 1230
mp 48 1226 1231
intro 1232
= 63 25
= 62 17
imp 1234 1235
= 585 8
= 157 5
imp 1237 1238
all 1239
spec 35 17 268
spec 1240 5 1241
spec 1236 1 1242
= 575 1
= 995 1
spec 14 5 628
subst 1245 13 8 1246 268
subst 1244 37 8 1247 1038
mp 31 1243 1248
intro 1249
gen 1250
gen 1251
gen 1252
mp 42 1233 1253
intro 1254
+ 17 102
= 1256 877
imp 1257 32
imp 33 1258
all 1259
= 635 633
imp 1261 54
ind 33
subst 1211 633 1 639 268
subst 394 635 1 1264 900
intro 1265
mp 1262 1263 1266
= 990 9
inj 25 8
law 1269
+ 62 6
= 1271 1
addS 5 1
law 1273
subst 1272 877 9 1274 268
= 1 1271
addS 17 1
law 1277
refl 1256
law 1279
subst 1276 1256 990 1278 1280
subst 993 1256 9 1275 1281
mp 1268 1270 1282
mp 31 268 1283
intro 1284
intro 1285
gen 1286
mp 1260 1267 1287
gen 1288
gen 1289
mp 36 1255 1290
intro 1291
+ 62 18
= 1293 1
+ 62 17
+ 1295 5
= 1296 1
+ 1161 1
+ 17 62
+ 1299 1
+ 17 63
= 1300 1301
spec 1147 17 1148
spec 1302 1 1303
= 1296 13
spec 1006 5 1007
refl 19
law 1307
subst 1305 18 1161 1306 1308
subst 1297 1298 26 1304 1309
= 1 1296
+ 1295 1
+ 62 25
= 1312 1313
= 1120 1098
all 1315
spec 23 17 268
spec 1316 5 1317
spec 1314 1 1318
subst 1311 19 20 1319 1308
subst 1294 19 26 1310 1320
gen 1321
gen 1322
gen 1323
mp 30 1292 1324
intro 1325
+ 18 102
+ 17 877
= 1327 1328
imp 21 1329
all 1330
+ 8 0
+ 5 633
= 1332 1333
ind 21
+ 18 0
= 1336 1
= 18 25
= 1 635
refl 633
law 1340
subst 1339 633 1 639 1341
refl 8
law 1343
subst 1338 1 633 1342 1344
add0 8
law 1346
subst 1337 8 1333 1345 1347
mp 1334 1335 1348
+ 1295 6
= 1350 1
s 19
s 1296
= 1353 1
s 20
s 1293
= 1356 1
+ 17 9
s 18
+ 62 1359
= 1360 63
= 1 891
subst 1362 877 9 1274 959
refl 1358
law 1364
subst 1361 9 877 1363 1365
= 1 1360
addS 17 8
law 1368
subst 1367 1358 1355 1369 1365
subst 1357 1358 1328 1366 1370
= 1353 102
refl 1352
law 1373
subst 1372 19 20 268 1374
subst 1354 1355 1328 1371 1375
addS 18 1
law 1377
subst 1351 1352 1328 1376 1378
intro 1379
gen 1380
mp 1331 1349 1381
gen 1382
gen 1383
mp 24 1326 1384
intro 1385
+ 102 5
= 877 1387
imp 14 1388
all 1389
= 633 2
ind 14
+ 0 5
= 1 1393
refl 2
law 1395
subst 1394 2 1 1221 1396
subst 1209 1 2 1397 639
mp 1391 1392 1398
= 1359 1
s 13
+ 6 17
= 1 1402
spec 11 1 268
spec 10 5 1404
refl 1387
law 1406
subst 1403 1387 1401 1405 1407
= 1359 102
refl 9
law 1410
subst 1409 8 13 268 1411
subst 1400 1401 1387 1408 1412
subst 892 9 1387 1413 1274
intro 1414
gen 1415
mp 1390 1399 1416
gen 1417
mp 16 1386 1418
intro 1419
+ 6 102
s 877
= 1421 1422
imp 10 1423
all 1424
+ 102 0
= 1426 634
ind 10
+ 6 0
= 1429 1
subst 828 1 633 1342 853
add0 102
law 1432
subst 1430 102 634 1431 1433
mp 1427 1428 1434
+ 77 6
= 1436 1
s 7
s 893
= 1439 1
s 9
s 1359
= 1442 102
refl 1441
law 1444
subst 1443 9 877 1363 1445
= 1439 102
refl 1438
law 1448
subst 1447 7 9 268 1449
subst 1440 1441 1422 1446 1450
addS 6 1
law 1452
subst 1437 1438 1422 1451 1453
intro 1454
gen 1455
mp 1425 1435 1456
gen 1457
mp 12 1420 1458
intro 1459
+ 0 102
= 1461 102
imp 3 1462
all 1463
+ 0 0
= 1465 0
ind 3
add0 0
law 1468
mp 1466 1467 1469
+ 0 6
= 1471 1
s 2
s 1393
= 1474 102
refl 1473
law 1476
subst 1475 2 1 268 1477
addS 0 1
law 1479
subst 1472 1473 102 1478 1480
intro 1481
gen 1482
mp 1464 1470 1483
mp 4 1460 1484"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((((0 = (Nat.succ 0)) → (n0 = (Nat.succ 0))) → ((((0 = (Nat.succ 0)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (((((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n0 = (Nat.succ (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((0 = (Nat.succ 0)) → (n0 = (Nat.succ 0))) ∧ (((0 = (Nat.succ 0)) → False) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ ((∃ n1 : Nat, ((n0 * n1) = 0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = 0)) → False)))))))) → (n0 = (Nat.succ (Nat.succ 0))))) :=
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
