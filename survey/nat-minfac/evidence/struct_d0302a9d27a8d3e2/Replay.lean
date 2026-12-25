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
= 2 1
v n0
= 4 1
imp 3 5
bot
imp 3 7
+ 2 4
v n1
= 9 10
imp 11 7
all 12
imp 13 7
* 10 4
= 15 2
imp 16 7
all 17
imp 18 7
s 10
+ 20 4
v n2
= 21 22
imp 23 7
all 24
imp 25 7
imp 19 7
imp 26 27
imp 14 28
all 29
imp 30 7
imp 19 31
imp 32 7
imp 33 7
imp 14 34
imp 35 7
imp 8 36
imp 37 7
imp 6 38
imp 39 7
= 4 2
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
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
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
s 17
+ 127 1
= 128 6
imp 129 89
all 130
imp 131 89
imp 108 132
all 133
all 134
= 7 5
imp 136 89
all 137
imp 138 89
imp 139 89
all 140
= 1 0
imp 142 89
s 1
= 5 144
imp 145 89
all 146
imp 147 89
imp 143 148
all 149
imp 108 89
= 8 17
imp 152 89
all 153
imp 154 89
imp 151 155
all 156
all 157
imp 104 89
= 128 5
imp 160 89
all 161
imp 162 89
imp 159 163
imp 108 164
all 165
all 166
imp 155 104
imp 108 168
all 169
all 170
= 7 17
imp 172 89
all 173
imp 174 89
imp 151 175
all 176
all 177
imp 163 89
imp 179 155
all 180
all 181
s 51
+ 183 1
= 184 17
imp 185 89
all 186
imp 187 89
= 70 112
imp 189 89
all 190
imp 191 89
= 184 5
imp 193 89
all 194
imp 195 89
= 7 112
imp 197 89
all 198
imp 199 89
v n4
= 59 201
imp 202 89
all 203
imp 204 89
imp 205 89
imp 200 206
imp 196 207
all 208
imp 209 89
imp 192 210
imp 211 89
imp 212 89
imp 188 213
imp 214 89
= 59 112
imp 216 89
all 217
imp 218 89
imp 175 206
imp 196 220
all 221
imp 222 89
imp 219 223
imp 224 89
imp 225 89
imp 196 226
imp 227 89
imp 228 104
imp 215 229
all 230
all 231
all 232
* 183 1
= 234 5
imp 235 89
all 236
imp 237 89
= 184 183
imp 239 89
all 240
imp 241 89
= 7 183
imp 243 89
all 244
imp 245 89
= 59 17
imp 247 89
all 248
imp 249 89
imp 250 89
imp 246 251
imp 196 252
all 253
imp 254 89
imp 238 255
imp 256 89
imp 257 89
imp 242 258
imp 259 89
imp 238 260
all 261
= 234 183
imp 263 89
all 264
imp 265 89
= 59 183
imp 267 89
all 268
imp 269 89
imp 270 89
imp 246 271
imp 196 272
all 273
imp 274 89
imp 266 275
imp 276 89
imp 277 89
imp 242 278
imp 279 89
imp 175 271
imp 196 281
all 282
imp 283 89
imp 270 284
imp 285 89
imp 286 89
imp 196 287
imp 288 89
= 70 183
imp 290 89
all 291
imp 292 89
imp 200 271
imp 196 294
all 295
imp 296 89
imp 293 297
imp 298 89
imp 299 89
imp 188 300
imp 301 89
imp 289 104
imp 302 303
all 304
hyp
spec 232 183 306
spec 305 1 307
spec 304 183 308
= 183 51
imp 310 89
= 1 51
imp 310 312
imp 311 289
imp 314 89
imp 313 315
mp 314 306 306
intro 317
intro 318
mp 316 306 319
intro 320
dne 321
= 184 51
imp 323 89
all 324
imp 325 89
spec 140 51 306
spec 97 183 306
subst 196 183 51 306 328
mp 326 327 329
intro 330
mp 311 322 331
mp 289 309 332
spec 261 183 306
spec 92 183 306
mp 266 334 335
mp 280 333 336
intro 337
gen 338
intro 339
mp 242 306 328
mp 238 306 306
spec 140 1 306
= 128 183
imp 344 89
all 345
imp 346 89
imp 196 163
imp 347 348
s 112
+ 350 1
= 351 17
imp 352 89
all 353
imp 354 89
= 351 5
imp 356 89
all 357
imp 358 89
imp 108 359
imp 355 360
all 361
spec 125 144 306
spec 362 183 363
spec 349 1 364
mp 246 365 306
mp 196 366 306
mp 139 343 367
intro 368
intro 369
intro 370
gen 371
mp 254 342 372
intro 373
mp 257 341 374
intro 375
intro 376
gen 377
mp 262 340 378
intro 379
imp 175 89
= 8 112
imp 382 89
all 383
imp 384 89
= 17 1
imp 385 386
imp 121 387
spec 170 5 306
spec 388 1 389
spec 181 1 306
spec 180 5 391
mp 381 392 306
mp 108 390 393
imp 359 89
imp 395 385
spec 181 5 306
spec 396 1 397
mp 179 398 306
mp 155 394 399
mp 104 306 400
intro 401
mp 212 306 306
intro 403
intro 404
mp 214 306 405
intro 406
dne 407
mp 209 306 306
intro 409
intro 410
mp 211 408 411
intro 412
dne 413
spec 208 1 414
mp 196 306 306
intro 416
intro 417
mp 227 306 418
intro 419
dne 420
mp 196 415 421
mp 175 422 306
mp 225 306 306
intro 424
intro 425
mp 227 306 426
intro 427
dne 428
mp 219 306 306
intro 430
intro 431
mp 224 429 432
intro 433
dne 434
mp 219 423 435
intro 436
dne 437
mp 104 306 438
intro 439
mp 381 402 440
intro 441
dne 442
mp 104 306 443
intro 444
mp 222 306 306
intro 446
intro 447
mp 224 429 448
intro 449
dne 450
spec 221 5 451
mp 188 306 306
intro 453
intro 454
mp 214 306 455
intro 456
dne 457
mp 188 452 458
mp 163 459 306
mp 192 306 306
intro 461
intro 462
mp 211 408 463
intro 464
dne 465
mp 192 460 466
intro 467
dne 468
mp 104 306 469
intro 470
mp 179 445 471
intro 472
dne 473
intro 474
intro 475
gen 476
gen 477
gen 478
mp 233 380 479
intro 480
imp 155 89
spec 177 1 306
spec 176 5 483
mp 482 484 306
mp 163 306 485
intro 486
dne 487
intro 488
gen 489
gen 490
mp 182 481 491
intro 492
= 1 5
imp 494 89
spec 166 1 306
spec 165 5 496
imp 121 89
imp 498 385
spec 157 5 306
spec 499 1 500
mp 151 501 306
mp 155 497 502
imp 386 121
spec 110 5 306
spec 504 1 505
refl 1
law 507
subst 494 1 5 306 508
mp 104 506 509
mp 108 306 510
intro 511
mp 495 503 512
intro 513
gen 514
gen 515
mp 178 493 516
intro 517
= 128 17
imp 519 89
all 520
imp 521 89
spec 140 5 306
s 201
+ 524 1
= 525 17
imp 526 89
all 527
imp 528 89
= 525 5
imp 530 89
all 531
imp 532 89
imp 108 533
imp 529 534
all 535
spec 125 6 306
spec 536 1 537
spec 361 5 538
imp 386 89
imp 540 359
imp 121 541
spec 166 5 306
spec 542 1 543
mp 108 544 306
mp 159 545 306
mp 163 539 546
mp 155 547 306
mp 522 523 548
intro 549
dne 550
intro 551
intro 552
gen 553
gen 554
mp 171 518 555
intro 556
spec 149 1 306
mp 143 558 306
= 525 112
imp 560 89
all 561
imp 562 89
spec 561 1 306
+ 524 5
= 565 1
+ 112 5
= 1 112
+ 201 17
= 1 569
refl 567
law 571
subst 570 567 17 306 572
refl 17
law 574
subst 568 17 567 573 575
+ 201 1
= 565 577
= 1 17
refl 5
law 580
subst 579 5 144 306 581
+ 1 112
+ 51 583
+ 112 144
+ 201 6
= 1 586
= 586 1
+ 51 1
+ 112 589
+ 51 5
+ 201 591
= 592 1
+ 51 113
+ 201 5
+ 51 595
= 596 589
+ 1 201
= 577 598
spec 15 112 306
spec 599 1 600
refl 594
law 602
subst 597 113 583 601 603
+ 201 589
+ 51 577
= 605 606
v n5
+ 608 8
+ 608 1
+ 5 610
= 609 611
all 612
spec 34 112 306
spec 613 51 614
spec 607 1 615
subst 593 594 584 604 616
= 586 577
= 6 1
+ 1 51
spec 15 1 306
spec 14 51 621
+ 5 51
= 1 623
= 623 1
+ 1 0
s 626
+ 5 0
s 628
= 629 144
add0 1
law 631
refl 627
law 633
subst 630 626 1 632 634
addS 1 0
law 636
subst 625 627 144 635 637
refl 620
law 639
subst 624 620 144 638 640
subst 619 620 589 622 641
refl 585
law 643
subst 618 144 589 642 644
subst 588 590 584 617 645
subst 587 585 584 646 644
+ 51 112
+ 648 1
+ 51 201
+ 650 5
= 651 1
+ 650 1
= 653 606
+ 591 1
+ 51 8
= 655 656
all 657
spec 23 51 306
spec 658 112 659
spec 654 1 660
subst 652 594 584 604 661
= 565 13
= 524 1
+ 112 51
spec 599 51 600
+ 201 51
= 1 667
= 667 1
+ 112 0
s 670
+ 201 0
s 672
= 673 144
add0 112
law 675
refl 671
law 677
subst 674 670 112 676 678
addS 112 0
law 680
subst 669 671 350 679 681
refl 665
law 683
subst 668 665 350 682 684
subst 664 665 648 666 685
refl 351
law 687
subst 663 350 648 686 688
subst 566 649 584 662 689
subst 566 584 585 647 690
subst 578 144 5 582 691
subst 566 567 17 576 692
mp 352 564 693
intro 694
mp 563 306 695
intro 696
gen 697
mp 147 559 698
intro 699
dne 700
mp 355 306 701
intro 702
= 112 1
= 112 113
subst 494 1 0 306 508
= 1 670
+ 17 0
add0 17
law 709
refl 708
law 711
subst 707 708 17 710 712
subst 705 0 1 706 713
subst 704 25 5 306 714
mp 37 306 715
intro 716
dne 717
mp 355 306 718
intro 719
mp 143 703 720
intro 721
dne 722
mp 355 306 723
intro 724
gen 725
mp 107 306 726
intro 727
dne 728
intro 729
intro 730
gen 731
gen 732
mp 167 557 733
intro 734
= 8 127
imp 736 89
all 737
imp 738 89
imp 179 739
all 740
imp 157 741
all 742
imp 102 89
= 8 0
imp 745 89
all 746
imp 747 89
imp 744 748
all 749
ind 157
spec 102 1 306
mp 102 306 752
intro 753
dne 754
intro 755
gen 756
mp 750 751 757
= 25 350
imp 759 89
all 760
imp 761 89
= 8 524
imp 763 89
all 764
imp 765 89
spec 134 1 306
spec 133 17 767
= 577 5
imp 769 89
all 770
imp 771 89
imp 772 89
= 8 201
imp 774 89
all 775
imp 776 89
imp 773 777
spec 778 1 306
= 525 6
imp 780 89
all 781
imp 782 89
imp 772 783
spec 134 17 306
spec 784 1 785
mp 121 786 306
subst 533 144 5 582 787
mp 355 306 788
intro 789
mp 498 779 790
mp 385 768 791
subst 766 144 5 582 792
mp 762 306 793
intro 794
gen 795
mp 147 559 796
intro 797
dne 798
mp 739 306 799
intro 800
= 8 350
imp 802 89
all 803
imp 804 89
spec 102 6 306
subst 805 0 1 706 806
mp 739 306 807
intro 808
mp 143 801 809
intro 810
dne 811
intro 812
gen 813
intro 814
gen 815
mp 743 758 816
mp 158 735 817
intro 818
= 144 0
imp 820 89
= 6 144
imp 822 89
all 823
imp 824 89
imp 821 825
imp 149 826
all 827
= 0 0
imp 829 89
= 0 144
imp 831 89
all 832
imp 833 89
imp 830 834
ind 149
refl 0
law 837
mp 829 306 838
intro 839
dne 840
intro 841
mp 835 836 842
= 144 144
spec 823 1 306
refl 144
law 846
mp 844 845 847
intro 848
intro 849
intro 850
gen 851
mp 828 843 852
mp 150 819 853
intro 854
nz 1
law 856
+ 5 144
= 858 628
+ 1 6
= 860 626
= 6 0
imp 861 862
+ 1 127
= 864 13
= 127 5
imp 865 866
all 867
spec 46 144 306
spec 868 0 869
spec 863 5 870
+ 17 6
= 872 1
+ 127 5
= 874 1
= 1 708
add0 5
law 877
refl 628
law 879
subst 876 628 5 878 880
subst 875 5 628 881 306
+ 51 13
= 1 874
+ 51 17
+ 885 5
= 886 1
+ 51 18
= 888 589
= 25 42
spec 15 5 306
spec 890 1 891
refl 656
law 893
subst 889 8 13 892 894
+ 885 1
+ 51 25
= 896 897
spec 658 5 659
spec 898 1 899
subst 887 656 883 895 900
= 874 13
= 127 1
spec 890 51 891
+ 17 51
= 1 905
= 905 1
s 708
= 908 144
refl 629
law 910
subst 909 628 5 878 911
addS 5 0
law 913
subst 907 629 6 912 914
refl 623
law 916
subst 906 623 6 915 917
subst 903 623 591 904 918
refl 7
law 920
subst 902 6 591 919 921
subst 875 655 883 901 922
subst 884 7 883 923 921
+ 5 589
+ 17 591
= 926 1
+ 17 589
= 928 897
+ 112 8
+ 5 113
= 930 931
all 932
spec 34 5 306
spec 933 51 934
spec 929 1 935
subst 927 656 883 895 936
= 872 25
refl 858
law 939
subst 938 144 589 642 940
subst 873 925 883 937 941
subst 873 883 7 924 942
subst 873 7 628 882 943
mp 859 871 944
mp 820 857 945
mp 89 306 946
intro 947
gen 948
mp 138 306 949
intro 950
dne 951
intro 952
gen 953
mp 141 855 954
intro 955
= 351 127
imp 957 89
all 958
imp 959 89
spec 958 1 306
+ 350 5
= 962 144
= 1 567
refl 25
law 965
subst 964 25 5 306 966
subst 579 5 25 967 581
= 962 1
+ 51 42
s 25
s 567
= 1 972
= 972 1
+ 42 51
+ 5 112
+ 976 51
= 977 1
+ 1 885
= 925 656
spec 34 1 306
spec 33 51 981
spec 980 17 982
+ 1 905
+ 5 665
= 985 8
= 113 583
spec 15 17 306
spec 987 51 988
refl 984
law 990
subst 986 905 885 989 991
+ 976 1
= 993 931
spec 23 1 306
spec 22 17 995
spec 994 51 996
subst 978 984 979 992 997
subst 978 979 970 983 998
s 42
= 1 977
+ 42 0
s 1002
+ 976 0
s 1004
= 1005 144
add0 42
law 1007
refl 1003
law 1009
subst 1006 1002 42 1008 1010
addS 42 0
law 1012
subst 978 1003 1000 1011 1013
refl 975
law 1015
subst 1001 975 1000 1014 1016
= 972 144
spec 987 1 988
refl 971
law 1020
subst 1018 25 42 1019 1021
subst 974 1000 975 1017 1022
subst 974 975 970 999 1023
subst 973 971 970 1024 1021
+ 648 5
= 1026 1
+ 51 567
= 1028 589
refl 897
law 1030
subst 1029 25 42 1019 1031
= 649 594
spec 658 17 659
spec 1033 1 1034
subst 1027 897 970 1032 1035
= 962 13
= 350 1
= 1 665
= 665 1
= 671 144
refl 908
law 1042
subst 1041 708 17 710 1043
addS 17 0
law 1045
subst 1040 908 127 1044 1046
refl 905
law 1048
subst 1039 905 127 1047 1049
subst 1038 905 885 989 1050
refl 128
law 1052
subst 1037 127 885 1051 1053
subst 969 896 970 1036 1054
subst 969 970 971 1025 1055
subst 963 25 5 968 1056
mp 129 961 1057
intro 1058
mp 960 306 1059
intro 1060
gen 1061
mp 107 306 1062
intro 1063
dne 1064
intro 1065
gen 1066
gen 1067
mp 135 956 1068
intro 1069
= 577 17
imp 1071 89
all 1072
imp 1073 89
= 610 112
imp 1075 89
all 1076
imp 1077 89
+ 201 8
= 1079 17
spec 1076 8 306
+ 608 18
= 1082 1
= 1 595
refl 113
law 1085
subst 1084 113 17 306 1086
subst 568 17 113 1087 575
= 1082 13
= 1 201
+ 608 17
= 1 1091
refl 595
law 1093
subst 1092 595 112 306 1094
refl 112
law 1096
subst 1090 112 595 1095 1097
+ 5 201
+ 1 1099
+ 595 1
+ 1091 5
= 1 1102
= 1102 1
+ 1099 1
+ 17 608
+ 1106 5
= 1107 1
+ 5 598
spec 933 1 934
spec 32 201 1110
+ 5 577
+ 608 5
+ 17 1113
= 1114 25
+ 1 608
= 610 1116
spec 15 201 306
spec 1117 1 1118
refl 1112
law 1120
subst 1115 577 598 1119 1121
+ 1106 1
+ 17 610
= 1123 1124
+ 567 1
= 1126 930
all 1127
spec 23 5 306
spec 1128 201 1129
spec 1125 1 1130
subst 1108 1112 1109 1122 1131
subst 1108 1109 1100 1111 1132
= 1102 13
spec 1117 5 1118
refl 1101
law 1136
subst 1134 595 1099 1135 1137
subst 1104 1105 1100 1133 1138
subst 1103 1101 1100 1139 1137
+ 201 13
+ 5 17
+ 608 1142
= 1143 1
+ 1 595
+ 5 1091
= 1146 8
refl 1145
law 1148
subst 1147 595 1099 1135 1149
v n6
+ 1151 8
+ 1151 1
+ 5 1153
= 1152 1154
all 1155
spec 34 201 306
spec 1156 1 1157
spec 612 5 1158
subst 1144 1145 1100 1150 1159
= 1082 610
refl 1079
law 1162
subst 1161 8 13 892 1163
subst 1083 1141 1100 1160 1164
subst 1083 1100 1101 1140 1165
subst 1089 595 112 1098 1166
subst 1083 113 17 1088 1167
mp 1080 1081 1168
intro 1169
mp 1078 306 1170
intro 1171
gen 1172
mp 116 306 1173
intro 1174
dne 1175
mp 1074 306 1176
intro 1177
gen 1178
mp 116 306 1179
intro 1180
dne 1181
intro 1182
intro 1183
gen 1184
gen 1185
gen 1186
mp 126 1070 1187
intro 1188
= 628 1
spec 106 0 306
= 708 1
subst 1192 5 1 306 878
mp 1190 1191 1193
intro 1194
intro 1195
gen 1196
gen 1197
mp 111 1189 1198
intro 1199
spec 100 1 306
spec 3 1 306
mp 3 1201 1202
intro 1203
gen 1204
mp 103 1200 1205
intro 1206
= 626 1
spec 95 0 306
mp 1208 1209 632
intro 1210
gen 1211
mp 98 1207 1212
intro 1213
spec 90 51 306
spec 53 1 306
mp 53 1215 1216
intro 1217
gen 1218
mp 93 1214 1219
intro 1220
* 69 144
* 5 144
* 17 1223
= 1222 1224
imp 84 1225
all 1226
* 59 0
* 1 0
* 5 1229
= 1228 1230
ind 84
* 69 0
= 1233 1
= 0 1
* 5 0
* 17 0
= 1237 70
= 1 1236
mul0 1
law 1240
refl 1229
law 1242
subst 1239 1229 0 1241 1243
refl 1236
law 1245
subst 1238 0 1229 1244 1246
= 1 1237
mul0 5
law 1249
subst 1248 1236 0 1250 1246
subst 1235 1236 1230 1247 1251
mul0 59
law 1253
subst 1234 0 1230 1252 1254
mp 1231 1232 1255
* 112 17
* 1257 6
= 1258 1
+ 82 69
* 1257 5
+ 1261 1257
= 1262 1
+ 83 69
* 112 69
+ 1265 1257
= 1266 1
+ 59 5
* 17 1268
+ 69 17
* 112 1270
* 112 1
= 1271 1272
* 17 6
= 1 1274
mulS 5 1
law 1276
refl 1223
law 1278
subst 1275 1223 1268 1277 1279
refl 1269
law 1281
subst 1273 1268 1223 1280 1282
= 1 1271
+ 69 1
* 112 1285
+ 1265 1272
= 1286 1287
* 201 8
* 201 5
* 201 1
+ 1290 1291
= 1289 1292
all 1293
spec 74 17 306
spec 1294 59 1295
spec 1288 5 1296
subst 1284 1269 1264 1297 1282
subst 1267 1269 1224 1283 1298
+ 1 1257
= 1262 1300
refl 1260
law 1302
subst 1301 82 83 306 1303
subst 1263 1264 1224 1299 1304
mulS 69 1
law 1306
subst 1259 1260 1224 1305 1307
intro 1308
gen 1309
mp 1227 1256 1310
gen 1311
gen 1312
mp 87 1221 1313
intro 1314
+ 112 17
* 1316 5
= 1317 1
* 1 18
* 5 1316
= 1320 1
* 1 17
+ 1322 64
* 5 112
* 5 17
+ 1324 1325
= 1326 1
+ 70 64
* 112 5
+ 1329 1325
+ 1329 1
= 1330 1331
spec 66 1 306
spec 65 5 1333
refl 1328
law 1335
subst 1332 64 59 1334 1336
+ 1 1325
= 1326 1338
spec 65 17 1333
refl 1323
law 1341
subst 1339 1322 70 1340 1342
subst 1327 1328 77 1337 1343
* 5 113
+ 1324 59
= 1345 1346
spec 74 1 306
spec 73 17 1348
spec 1347 5 1349
subst 1321 1323 77 1344 1350
* 1316 1
* 1 1316
= 1352 1353
spec 66 18 306
spec 1354 1 1355
subst 1318 1319 77 1351 1356
gen 1357
gen 1358
gen 1359
mp 81 1315 1360
intro 1361
* 17 858
* 17 144
+ 69 1364
= 1363 1365
imp 72 1366
all 1367
* 5 626
+ 59 1236
= 1369 1370
ind 72
* 17 628
= 1373 1
= 69 1
+ 59 0
+ 69 0
= 1377 1285
refl 1376
law 1379
subst 1378 0 1236 1251 1380
= 1 1377
add0 59
law 1383
subst 1382 1376 59 1384 1380
subst 1375 1376 1370 1381 1385
= 1373 70
refl 1369
law 1388
subst 1387 626 1 632 1389
subst 1374 59 1370 1386 1390
mp 1371 1372 1391
* 112 872
= 1393 1
* 17 9
s 18
* 112 1396
= 1397 1
+ 68 17
* 112 18
+ 1400 112
= 1401 1
+ 71 17
+ 1257 1329
+ 1404 112
= 1405 1
+ 70 17
+ 69 1407
+ 1329 112
+ 1257 1409
+ 1257 1
= 1410 1411
* 112 6
= 1 1413
mulS 17 1
law 1415
refl 1364
law 1417
subst 1414 1364 1407 1416 1418
refl 1408
law 1420
subst 1412 1407 1364 1419 1421
+ 1404 1
+ 1257 1331
= 1423 1424
* 201 112
+ 1426 5
+ 1427 1
+ 1426 8
= 1428 1429
all 1430
spec 23 69 306
spec 1431 70 1432
spec 1425 17 1433
subst 1406 1408 1365 1422 1434
= 1401 583
refl 1399
law 1437
subst 1436 68 71 306 1438
subst 1402 1403 1365 1435 1439
mulS 17 8
law 1441
subst 1398 1399 1365 1440 1442
= 1393 1272
addS 5 1
law 1445
refl 1363
law 1447
subst 1444 858 9 1446 1448
subst 1394 1395 1365 1443 1449
intro 1450
gen 1451
mp 1368 1392 1452
gen 1453
gen 1454
mp 75 1362 1455
intro 1456
* 144 5
= 1223 1458
imp 65 1459
all 1460
= 1229 48
ind 65
= 1236 1
* 0 5
= 1 1465
spec 49 1 306
refl 48
law 1468
subst 1466 48 0 1467 1469
subst 1464 0 48 1470 1241
mp 1462 1463 1471
= 1274 1
= 1270 1
+ 64 5
* 6 17
= 1 1476
spec 62 1 306
spec 61 5 1478
refl 1458
law 1480
subst 1477 1458 1475 1479 1481
= 1270 42
refl 1268
law 1484
subst 1483 59 64 306 1485
subst 1474 1475 1458 1482 1486
subst 1473 1268 1458 1487 1277
intro 1488
gen 1489
mp 1461 1472 1490
gen 1491
mp 67 1457 1492
intro 1493
* 6 144
+ 1223 144
= 1495 1496
imp 61 1497
all 1498
* 144 0
+ 1229 0
= 1500 1501
ind 61
* 6 0
= 1504 1
+ 1236 0
= 1 1506
add0 1229
law 1508
refl 1501
law 1510
subst 1507 1501 1229 1509 1511
subst 1235 1229 1501 1512 1244
mul0 144
law 1514
subst 1505 0 1501 1513 1515
mp 1502 1503 1516
* 127 6
= 1518 1
+ 58 6
* 127 5
+ 1521 127
= 1522 1
+ 60 6
+ 69 5
+ 1525 127
= 1526 1
+ 60 5
s 1528
+ 1525 17
s 1530
= 1531 1
+ 1268 1
s 1533
+ 1270 5
s 1535
= 1536 1
+ 1268 144
+ 1270 6
= 1539 860
refl 1538
law 1541
subst 1540 1268 1223 1280 1542
= 1 1539
addS 1268 1
law 1545
subst 1544 1538 1534 1546 1542
subst 1537 1538 1496 1543 1547
= 1531 144
+ 1525 1
+ 1285 5
= 1550 1551
+ 1257 5
+ 1553 1
+ 1411 5
= 1554 1555
all 1556
spec 29 59 306
spec 1557 1 1558
spec 1552 5 1559
refl 1529
law 1561
subst 1549 1528 1533 1560 1562
subst 1532 1534 1496 1548 1563
addS 60 5
law 1565
subst 1527 1529 1496 1564 1566
= 1522 864
refl 1520
law 1569
subst 1568 58 60 306 1570
subst 1523 1524 1496 1567 1571
mulS 6 1
law 1573
subst 1519 1520 1496 1572 1574
intro 1575
gen 1576
mp 1499 1517 1577
gen 1578
mp 63 1494 1579
intro 1580
* 51 144
= 1582 144
imp 56 1583
all 1584
* 51 0
= 1586 0
ind 56
mul0 51
law 1589
mp 1587 1588 1590
* 51 6
= 1592 1
+ 55 51
* 51 5
+ 1595 51
= 1596 1
+ 55 0
s 1598
+ 1595 0
s 1600
= 1601 1
s 55
s 1595
= 1604 144
refl 1603
law 1606
subst 1605 55 1 306 1607
= 1601 144
add0 55
law 1610
refl 1599
law 1612
subst 1609 1598 55 1611 1613
subst 1602 1603 144 1608 1614
addS 55 0
law 1616
subst 1597 1599 144 1615 1617
mulS 51 1
law 1619
subst 1593 1594 144 1618 1620
intro 1621
gen 1622
mp 1585 1591 1623
mp 57 1581 1624
intro 1625
* 5 51
= 1627 1
+ 1229 1
+ 1236 5
= 1630 1
= 1630 13
refl 1629
law 1633
subst 1632 1229 0 1241 1634
subst 1631 2 1 1202 1635
mulS 1 0
law 1637
subst 1628 1629 1 1636 1638
gen 1639
mp 54 1626 1640
intro 1641
* 0 144
= 1643 0
imp 49 1644
all 1645
* 0 0
= 1647 0
ind 49
mul0 0
law 1650
mp 1648 1649 1651
* 0 6
= 1653 1
+ 48 0
+ 1465 0
= 1656 1
add0 48
law 1658
subst 1657 48 0 306 1659
mulS 0 1
law 1661
subst 1654 1655 0 1660 1662
intro 1663
gen 1664
mp 1646 1652 1665
mp 50 1642 1666
intro 1667
= 113 25
= 112 17
imp 1669 1670
= 577 8
= 201 5
imp 1672 1673
all 1674
spec 40 17 306
spec 1675 5 1676
spec 1671 1 1677
= 567 1
= 976 1
spec 14 5 621
subst 1680 13 8 1681 306
subst 1679 42 8 1682 1019
mp 36 1678 1683
intro 1684
gen 1685
gen 1686
gen 1687
mp 47 1668 1688
intro 1689
+ 17 144
= 1691 858
imp 1692 37
imp 38 1693
all 1694
= 628 626
imp 1696 104
ind 38
subst 1192 626 1 632 306
subst 386 628 1 1699 881
intro 1700
mp 1697 1698 1701
= 971 9
inj 25 8
law 1704
+ 112 6
= 1706 1
subst 1707 858 9 1446 306
= 1 1706
addS 17 1
law 1710
refl 1691
law 1712
subst 1709 1691 971 1711 1713
subst 974 1691 9 1708 1714
mp 1703 1705 1715
mp 36 306 1716
intro 1717
intro 1718
gen 1719
mp 1695 1702 1720
gen 1721
gen 1722
mp 41 1690 1723
intro 1724
+ 112 18
= 1726 1
+ 1316 5
= 1728 1
+ 1142 1
+ 17 112
+ 1731 1
+ 17 113
= 1732 1733
spec 1128 17 1129
spec 1734 1 1735
= 1728 13
spec 987 5 988
refl 19
law 1739
subst 1737 18 1142 1738 1740
subst 1729 1730 31 1736 1741
= 1 1728
+ 1316 1
+ 112 25
= 1744 1745
= 1101 1079
all 1747
spec 23 17 306
spec 1748 5 1749
spec 1746 1 1750
subst 1743 19 20 1751 1740
subst 1727 19 31 1742 1752
gen 1753
gen 1754
gen 1755
mp 35 1725 1756
intro 1757
+ 17 13
+ 567 17
= 1 1760
spec 1748 1 1749
spec 1127 5 1762
refl 26
law 1764
subst 1761 26 1759 1763 1765
= 1726 113
refl 20
law 1768
subst 1767 8 13 892 1769
subst 1727 1759 26 1766 1770
subst 1729 20 26 1771 1751
gen 1772
gen 1773
gen 1774
mp 30 1758 1775
intro 1776
+ 18 144
+ 17 858
= 1778 1779
imp 21 1780
all 1781
+ 8 0
+ 5 626
= 1783 1784
ind 21
+ 18 0
= 1787 1
= 18 25
= 1 628
refl 626
law 1791
subst 1790 626 1 632 1792
refl 8
law 1794
subst 1789 1 626 1793 1795
add0 8
law 1797
subst 1788 8 1784 1796 1798
mp 1785 1786 1799
+ 1316 6
= 1801 1
s 19
s 1728
= 1804 1
s 20
s 1726
= 1807 1
+ 17 9
+ 112 1396
= 1810 113
= 1 872
subst 1812 858 9 1446 940
refl 1809
law 1814
subst 1811 9 858 1813 1815
= 1 1810
addS 17 8
law 1818
subst 1817 1809 1806 1819 1815
subst 1808 1809 1779 1816 1820
= 1804 144
refl 1803
law 1823
subst 1822 19 20 306 1824
subst 1805 1806 1779 1821 1825
addS 18 1
law 1827
subst 1802 1803 1779 1826 1828
intro 1829
gen 1830
mp 1782 1800 1831
gen 1832
gen 1833
mp 24 1777 1834
intro 1835
+ 144 5
= 858 1837
imp 14 1838
all 1839
= 626 2
ind 14
+ 0 5
= 1 1843
refl 2
law 1845
subst 1844 2 1 1202 1846
subst 1190 1 2 1847 632
mp 1841 1842 1848
= 1396 1
s 13
+ 6 17
= 1 1852
spec 11 1 306
spec 10 5 1854
refl 1837
law 1856
subst 1853 1837 1851 1855 1857
= 1396 144
refl 9
law 1860
subst 1859 8 13 306 1861
subst 1850 1851 1837 1858 1862
subst 873 9 1837 1863 1446
intro 1864
gen 1865
mp 1840 1849 1866
gen 1867
mp 16 1836 1868
intro 1869
+ 6 144
s 858
= 1871 1872
imp 10 1873
all 1874
+ 144 0
= 1876 627
ind 10
+ 6 0
= 1879 1
subst 822 1 626 1793 847
add0 144
law 1882
subst 1880 144 627 1881 1883
mp 1877 1878 1884
+ 127 6
= 1886 1
s 7
s 874
= 1889 1
s 9
s 1396
= 1892 144
refl 1891
law 1894
subst 1893 9 858 1813 1895
= 1889 144
refl 1888
law 1898
subst 1897 7 9 306 1899
subst 1890 1891 1872 1896 1900
addS 6 1
law 1902
subst 1887 1888 1872 1901 1903
intro 1904
gen 1905
mp 1875 1885 1906
gen 1907
mp 12 1870 1908
intro 1909
+ 0 144
= 1911 144
imp 3 1912
all 1913
+ 0 0
= 1915 0
ind 3
add0 0
law 1918
mp 1916 1917 1919
+ 0 6
= 1921 1
s 2
s 1843
= 1924 144
refl 1923
law 1926
subst 1925 2 1 306 1927
addS 0 1
law 1929
subst 1922 1923 144 1928 1930
intro 1931
gen 1932
mp 1914 1920 1933
mp 4 1910 1934"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = (Nat.succ 0)) → (n0 = (Nat.succ 0))) → (((((Nat.succ (Nat.succ 0)) = (Nat.succ 0)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (((((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n0 = (Nat.succ (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = (Nat.succ 0)) → (n0 = (Nat.succ 0))) ∧ ((((Nat.succ (Nat.succ 0)) = (Nat.succ 0)) → False) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ (Nat.succ 0)))) → False)))))))) → (n0 = (Nat.succ (Nat.succ 0))))) :=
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
