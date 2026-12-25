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
  peanis_table% "v n1
z
s 1
= 0 2
v n0
= 4 2
imp 3 5
bot
imp 3 7
s 2
+ 9 4
= 10 0
imp 11 7
all 12
imp 13 7
* 0 4
v n2
= 15 16
imp 17 7
all 18
imp 19 7
s 0
+ 21 4
= 22 16
imp 23 7
all 24
imp 25 7
v n3
= 15 27
imp 28 7
all 29
imp 30 7
imp 31 7
imp 26 32
imp 14 33
all 34
imp 35 7
imp 20 36
imp 37 7
imp 38 7
imp 14 39
imp 40 7
imp 8 41
imp 42 7
imp 6 43
imp 44 7
imp 45 5
all 46
imp 47 5
imp 5 47
imp 49 7
imp 48 50
imp 51 7
all 52"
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
s 0
* 1 43
= 44 1
all 45
* 5 1
= 47 5
bot
imp 48 49
all 50
imp 51 49
all 52
= 8 5
imp 54 49
all 55
imp 56 49
all 57
= 2 5
imp 59 49
all 60
imp 61 49
all 62
= 5 1
= 25 5
imp 65 49
all 66
imp 67 49
imp 64 68
all 69
all 70
v n3
+ 72 1
= 73 17
imp 74 49
all 75
imp 76 49
= 73 5
imp 78 49
all 79
imp 80 49
imp 68 81
imp 77 82
all 83
all 84
all 85
+ 72 5
+ 87 1
= 88 18
imp 89 49
all 90
imp 91 49
imp 92 77
all 93
all 94
all 95
s 17
+ 97 1
= 98 6
imp 99 49
all 100
imp 101 49
imp 68 102
all 103
all 104
= 7 5
imp 106 49
all 107
imp 108 49
imp 109 49
all 110
= 1 0
imp 112 49
s 1
= 5 114
imp 115 49
all 116
imp 117 49
imp 113 118
all 119
imp 68 49
= 8 17
imp 122 49
all 123
imp 124 49
imp 121 125
all 126
all 127
imp 64 49
= 98 5
imp 130 49
all 131
imp 132 49
imp 129 133
imp 68 134
all 135
all 136
imp 125 64
imp 68 138
all 139
all 140
imp 102 68
all 142
all 143
= 7 17
imp 145 49
all 146
imp 147 49
imp 121 148
all 149
all 150
imp 133 49
imp 152 125
all 153
all 154
s 43
+ 156 1
= 157 5
imp 158 49
all 159
imp 160 49
= 47 17
imp 162 49
all 163
imp 164 49
= 47 72
imp 166 49
all 167
imp 168 49
imp 169 49
imp 148 170
imp 161 171
all 172
imp 173 49
imp 165 174
imp 175 49
imp 176 49
imp 161 177
imp 178 49
imp 179 49
all 180
imp 181 49
imp 182 49
all 173
imp 183 184
all 185
v n4
= 47 187
imp 188 49
all 189
imp 190 49
imp 191 49
imp 148 192
imp 161 193
all 194
imp 195 49
imp 169 196
imp 197 49
imp 198 49
imp 161 199
imp 200 49
imp 201 49
all 202
imp 203 49
imp 165 204
imp 161 205
all 206
all 207
= 5 43
= 1 43
imp 209 210
imp 209 49
imp 212 179
imp 213 49
imp 211 214
imp 215 49
imp 216 49
all 217
imp 218 49
all 219
imp 216 210
all 221
imp 210 222
imp 222 210
hyp
spec 219 1 225
= 157 43
imp 227 49
all 228
imp 229 49
spec 110 43 225
= 17 43
imp 232 210
imp 232 49
imp 234 201
imp 235 49
imp 233 236
imp 237 49
imp 238 210
spec 239 1 225
mp 216 240 225
mp 213 225 225
intro 242
intro 243
mp 215 225 244
intro 245
dne 246
mp 212 247 225
mp 161 225 225
intro 249
intro 250
mp 178 248 251
intro 252
dne 253
subst 161 1 43 241 254
mp 230 231 255
mp 49 225 256
intro 257
gen 258
mp 218 226 259
intro 260
dne 261
intro 262
dne 263
intro 264
mp 224 225 265
mp 211 225 225
intro 267
intro 268
mp 215 225 269
intro 270
dne 271
mp 209 272 225
intro 273
gen 274
intro 275
mp 223 266 276
intro 277
gen 278
intro 279
imp 210 49
spec 207 1 225
spec 206 1 282
= 43 1
imp 284 49
+ 43 1
= 286 5
imp 287 49
all 288
imp 289 49
imp 285 161
imp 290 291
spec 136 43 225
spec 292 1 293
= 0 1
imp 295 49
imp 296 290
imp 62 297
spec 136 0 225
spec 298 1 299
spec 62 1 225
mp 62 300 301
refl 0
law 303
subst 112 0 1 225 304
mp 112 225 305
intro 306
mp 296 302 307
mp 290 294 308
refl 43
law 310
subst 210 43 1 225 311
mp 210 225 312
intro 313
mp 285 309 314
mp 161 283 315
spec 52 1 225
mp 52 316 317
imp 238 49
all 319
imp 320 49
spec 319 1 225
mp 209 225 225
intro 323
dne 324
intro 325
mp 211 225 326
intro 225
mp 213 327 328
intro 329
mp 216 322 330
intro 331
mp 321 225 332
intro 333
gen 334
mp 181 318 335
intro 336
dne 337
mp 219 225 338
intro 339
* 156 1
= 341 5
imp 342 49
all 343
imp 344 49
= 157 156
imp 346 49
all 347
imp 348 49
spec 206 156 282
spec 57 156 225
mp 349 350 351
= 1 5
refl 1
law 354
subst 353 1 0 225 355
* 156 0
= 357 0
= 341 0
imp 359 49
spec 360 0 225
= 357 1
+ 43 43
* 363 0
mul0 363
law 365
* 1 0
= 357 367
= 1 363
= 363 1
+ 43 0
s 371
= 372 114
add0 43
law 374
refl 372
law 376
subst 373 371 43 375 377
addS 43 0
law 379
subst 370 372 156 378 380
refl 363
law 382
subst 369 363 156 381 383
refl 357
law 385
subst 368 156 363 384 386
subst 362 364 0 366 387
mp 358 361 388
intro 389
subst 345 0 1 356 390
mp 345 352 391
mp 181 392 335
intro 393
dne 394
mp 219 225 395
intro 396
mp 113 340 397
intro 398
dne 399
mp 219 225 400
intro 401
= 43 43
imp 210 403
* 43 1
= 405 5
imp 406 49
all 407
imp 408 49
= 7 43
imp 410 49
all 411
imp 412 49
imp 165 49
imp 413 414
imp 161 415
all 416
imp 417 49
imp 409 418
imp 419 49
imp 420 49
imp 230 421
imp 422 49
imp 281 423
imp 424 49
imp 404 425
imp 426 49
spec 217 43 225
intro 311
mp 404 225 429
mp 210 225 225
intro 431
dne 432
intro 433
mp 424 430 434
intro 435
mp 427 428 436
intro 437
mp 219 225 438
intro 439
mp 281 402 440
intro 441
dne 442
gen 443
mp 220 280 444
intro 445
= 7 6
imp 447 49
all 448
imp 449 49
= 7 97
imp 451 49
all 452
imp 453 49
imp 454 170
imp 161 455
imp 204 49
spec 185 5 225
mp 457 458 225
spec 195 114 459
spec 456 1 460
mp 161 461 225
spec 57 114 225
mp 450 462 463
mp 165 464 225
intro 465
dne 466
intro 467
intro 468
gen 469
gen 470
mp 208 446 471
intro 472
all 456
imp 173 474
all 475
= 7 0
imp 477 49
all 478
imp 479 49
imp 480 414
imp 161 481
all 482
ind 173
spec 110 1 225
= 98 0
imp 486 49
all 487
imp 488 49
imp 62 133
imp 489 490
s 72
+ 492 1
= 493 17
imp 494 49
all 495
imp 496 49
= 493 5
imp 498 49
all 499
imp 500 49
imp 68 501
imp 497 502
all 503
spec 85 114 225
spec 504 0 505
spec 491 1 506
mp 480 507 225
mp 62 508 301
mp 109 485 509
intro 510
intro 511
intro 512
gen 513
mp 483 484 514
imp 148 49
v n5
= 47 517
imp 518 49
all 519
imp 520 49
imp 521 49
imp 148 522
imp 161 523
all 524
imp 525 49
imp 191 526
imp 527 49
imp 528 49
imp 161 529
imp 530 49
imp 531 49
all 532
imp 533 49
= 157 17
imp 535 49
all 536
imp 537 49
* 17 1
= 539 72
imp 540 49
all 541
imp 542 49
= 7 72
imp 544 49
all 545
imp 546 49
imp 547 192
imp 161 548
all 549
imp 550 49
imp 543 551
imp 552 49
imp 553 49
imp 538 554
imp 555 49
spec 532 5 225
spec 140 1 225
spec 139 5 558
spec 143 1 225
spec 142 5 560
mp 454 561 225
mp 125 559 562
spec 154 1 225
spec 153 5 564
mp 516 565 225
mp 68 563 566
subst 161 1 5 567 225
mp 538 225 568
subst 191 1 5 567 225
mp 543 225 570
mp 550 571 225
intro 572
mp 553 569 573
intro 574
mp 556 557 575
intro 576
mp 534 225 577
mp 49 225 578
intro 579
spec 549 1 225
mp 161 581 225
mp 148 582 225
mp 169 583 225
mp 49 225 584
intro 585
mp 516 580 586
intro 587
dne 588
intro 589
intro 590
intro 591
gen 592
intro 593
gen 594
mp 476 515 595
intro 596
gen 597
mp 186 473 598
intro 599
imp 125 49
spec 150 1 225
spec 149 5 602
mp 601 603 225
mp 133 225 604
intro 605
dne 606
intro 607
gen 608
gen 609
mp 155 600 610
intro 611
imp 353 49
spec 136 1 225
spec 135 5 614
imp 81 49
= 8 72
imp 617 49
all 618
imp 619 49
imp 616 620
spec 127 5 225
spec 621 1 622
mp 121 623 225
mp 125 615 624
= 17 1
imp 626 81
spec 70 5 225
spec 627 1 628
subst 353 1 5 225 355
mp 64 629 630
mp 68 225 631
intro 632
mp 613 625 633
intro 634
gen 635
gen 636
mp 151 612 637
intro 638
+ 17 43
+ 640 1
+ 5 43
= 641 642
imp 643 49
all 644
imp 645 49
+ 187 5
+ 647 1
= 648 18
imp 649 49
all 650
imp 651 49
+ 187 1
= 653 17
imp 654 49
all 655
imp 656 49
imp 652 657
all 658
spec 95 5 225
spec 659 1 660
spec 93 43 661
= 98 642
imp 663 49
all 664
imp 665 49
= 641 97
imp 667 49
all 668
imp 669 49
+ 72 43
+ 671 1
= 672 492
imp 673 49
all 674
imp 675 49
= 672 5
imp 677 49
all 678
imp 679 49
imp 501 680
imp 676 681
+ 1 43
+ 187 43
+ 684 1
= 685 17
imp 686 49
all 687
imp 688 49
= 685 5
imp 690 49
all 691
imp 692 49
imp 68 693
imp 689 694
all 695
spec 85 642 225
spec 696 6 697
spec 682 683 698
= 642 6
= 640 1
imp 701 680
spec 70 642 225
spec 702 6 703
+ 43 5
= 1 97
= 97 1
= 25 37
spec 15 5 225
spec 708 43 709
= 1 640
+ 5 0
s 712
+ 17 0
s 714
= 715 114
add0 5
law 717
refl 713
law 719
subst 716 712 5 718 720
addS 5 0
law 722
subst 701 713 6 721 723
refl 642
law 725
subst 711 642 6 724 726
subst 707 642 705 710 727
refl 6
law 729
subst 706 6 705 728 730
subst 701 705 6 731 710
mp 700 704 732
mp 670 699 733
= 7 642
imp 735 49
all 736
imp 737 49
= 493 97
imp 739 49
all 740
imp 741 49
imp 133 501
imp 742 743
s 187
+ 745 1
= 746 17
imp 747 49
all 748
imp 749 49
= 746 5
imp 751 49
all 752
imp 753 49
imp 68 754
imp 750 755
all 756
spec 85 6 225
spec 757 114 758
spec 744 683 759
mp 102 760 225
= 114 683
= 6 1
imp 763 133
spec 70 114 225
spec 764 683 765
= 1 642
spec 15 1 225
spec 14 43 768
refl 683
law 770
subst 767 683 286 769 771
= 642 1
+ 1 0
s 774
= 713 114
add0 1
law 777
refl 775
law 779
subst 776 774 1 778 780
addS 1 0
law 782
subst 773 775 114 781 783
subst 767 683 114 784 771
subst 763 683 286 769 785
subst 763 286 683 772 786
mp 762 766 787
mp 738 761 788
mp 666 734 789
mp 646 662 790
intro 791
gen 792
gen 793
mp 144 639 794
intro 795
= 98 17
imp 797 49
all 798
imp 799 49
spec 110 5 225
spec 757 1 758
spec 503 5 802
imp 626 49
imp 804 501
imp 81 805
spec 136 5 225
spec 806 1 807
mp 68 808 225
mp 129 809 225
mp 133 803 810
mp 125 811 225
mp 800 801 812
intro 813
dne 814
intro 815
intro 816
gen 817
gen 818
mp 141 796 819
intro 820
spec 119 1 225
mp 113 822 225
= 746 72
imp 824 49
all 825
imp 826 49
spec 825 1 225
+ 745 5
= 829 1
= 1 72
+ 187 17
= 1 832
refl 87
law 834
subst 833 87 17 225 835
refl 17
law 837
subst 831 17 87 836 838
= 829 653
= 1 17
refl 5
law 842
subst 841 5 114 225 843
+ 1 72
+ 43 845
+ 72 114
+ 187 6
= 1 848
= 848 1
+ 72 286
+ 187 705
= 852 1
+ 43 73
+ 43 647
= 855 286
+ 1 187
= 653 857
spec 15 72 225
spec 858 1 859
refl 854
law 861
subst 856 73 845 860 862
+ 187 286
+ 43 653
= 864 865
+ 517 8
+ 517 1
+ 5 868
= 867 869
all 870
spec 29 72 225
spec 871 43 872
spec 866 1 873
subst 853 854 846 863 874
= 848 653
refl 847
law 877
subst 876 114 286 786 878
subst 850 851 846 875 879
subst 849 847 846 880 878
+ 43 72
+ 882 1
+ 43 187
+ 884 5
= 885 1
+ 884 1
= 887 865
+ 705 1
+ 43 8
= 889 890
all 891
spec 23 43 225
spec 892 72 893
spec 888 1 894
subst 886 854 846 863 895
= 829 13
= 745 1
spec 858 43 859
= 1 684
= 684 1
+ 72 0
s 902
+ 187 0
s 904
= 905 114
add0 72
law 907
refl 903
law 909
subst 906 902 72 908 910
addS 72 0
law 912
subst 901 903 492 911 913
refl 671
law 915
subst 900 671 492 914 916
subst 898 671 882 899 917
refl 493
law 919
subst 897 492 882 918 920
subst 830 883 846 896 921
subst 830 846 847 881 922
subst 840 114 5 844 923
subst 830 87 17 839 924
mp 494 828 925
intro 926
mp 827 225 927
intro 928
gen 929
mp 117 823 930
intro 931
dne 932
mp 497 225 933
intro 934
= 72 1
= 72 73
= 1 902
add0 17
law 939
refl 714
law 941
subst 938 714 17 940 942
subst 937 0 1 356 943
subst 936 25 5 225 944
mp 32 225 945
intro 946
dne 947
mp 497 225 948
intro 949
mp 113 935 950
intro 951
dne 952
mp 497 225 953
intro 954
gen 955
mp 67 225 956
intro 957
dne 958
intro 959
intro 960
gen 961
gen 962
mp 137 821 963
intro 964
= 8 97
imp 966 49
all 967
imp 968 49
imp 152 969
all 970
imp 127 971
all 972
imp 62 49
= 8 0
imp 975 49
all 976
imp 977 49
imp 974 978
all 979
ind 127
mp 62 225 301
intro 982
dne 983
intro 984
gen 985
mp 980 981 986
= 25 492
imp 988 49
all 989
imp 990 49
= 8 745
imp 992 49
all 993
imp 994 49
spec 104 1 225
spec 103 17 996
= 653 5
imp 998 49
all 999
imp 1000 49
imp 1001 49
= 8 187
imp 1003 49
all 1004
imp 1005 49
imp 1002 1006
spec 1007 1 225
= 746 6
imp 1009 49
all 1010
imp 1011 49
imp 1001 1012
spec 104 17 225
spec 1013 1 1014
mp 81 1015 225
subst 754 114 5 844 1016
mp 497 225 1017
intro 1018
mp 616 1008 1019
mp 620 997 1020
subst 995 114 5 844 1021
mp 991 225 1022
intro 1023
gen 1024
mp 117 823 1025
intro 1026
dne 1027
mp 969 225 1028
intro 1029
= 8 492
imp 1031 49
all 1032
imp 1033 49
spec 62 6 225
subst 1034 0 1 356 1035
mp 969 225 1036
intro 1037
mp 113 1030 1038
intro 1039
dne 1040
intro 1041
gen 1042
intro 1043
gen 1044
mp 973 987 1045
mp 128 965 1046
intro 1047
= 114 0
imp 1049 49
= 6 114
imp 1051 49
all 1052
imp 1053 49
imp 1050 1054
imp 119 1055
all 1056
= 0 0
imp 1058 49
= 0 114
imp 1060 49
all 1061
imp 1062 49
imp 1059 1063
ind 119
mp 1058 225 304
intro 1066
dne 1067
intro 1068
mp 1064 1065 1069
= 114 114
spec 1052 1 225
refl 114
law 1073
mp 1071 1072 1074
intro 1075
intro 1076
intro 1077
gen 1078
mp 1057 1070 1079
mp 120 1048 1080
intro 1081
nz 1
law 1083
+ 5 114
= 1085 712
+ 1 6
= 1087 774
= 6 0
imp 1088 1089
+ 1 97
= 1091 13
= 97 5
imp 1092 1093
all 1094
spec 41 114 225
spec 1095 0 1096
spec 1090 5 1097
+ 17 6
= 1099 1
+ 97 5
= 1101 1
= 1 714
refl 712
law 1104
subst 1103 712 5 718 1105
subst 1102 5 712 1106 225
+ 43 13
= 1 1101
+ 43 17
+ 1110 5
= 1111 1
+ 43 18
= 1113 286
spec 708 1 709
refl 890
law 1116
subst 1114 8 13 1115 1117
+ 1110 1
+ 43 25
= 1119 1120
spec 892 5 893
spec 1121 1 1122
subst 1112 890 1108 1118 1123
= 1101 13
refl 7
law 1126
subst 1125 6 705 728 1127
subst 1102 889 1108 1124 1128
subst 1109 7 1108 1129 1127
+ 5 286
+ 17 705
= 1132 1
+ 17 286
= 1134 1120
+ 72 8
+ 5 73
= 1136 1137
all 1138
spec 29 5 225
spec 1139 43 1140
spec 1135 1 1141
subst 1133 890 1108 1118 1142
= 1099 25
refl 1085
law 1145
subst 1144 114 286 786 1146
subst 1100 1131 1108 1143 1147
subst 1100 1108 7 1130 1148
subst 1100 7 712 1107 1149
mp 1086 1098 1150
mp 1049 1084 1151
mp 49 225 1152
intro 1153
gen 1154
mp 108 225 1155
intro 1156
dne 1157
intro 1158
gen 1159
mp 111 1082 1160
intro 1161
spec 740 1 225
+ 492 5
= 1164 114
= 1 87
refl 25
law 1167
subst 1166 25 5 225 1168
subst 841 5 25 1169 843
= 1164 1
+ 43 37
s 25
s 87
= 1 1174
= 1174 1
+ 37 43
+ 5 72
+ 1178 43
= 1179 1
+ 1 1110
= 1131 890
spec 29 1 225
spec 28 43 1183
spec 1182 17 1184
+ 1 640
+ 5 671
= 1187 8
= 73 845
spec 15 17 225
spec 1189 43 1190
refl 1186
law 1192
subst 1188 640 1110 1191 1193
+ 1178 1
= 1195 1137
spec 23 1 225
spec 22 17 1197
spec 1196 43 1198
subst 1180 1186 1181 1194 1199
subst 1180 1181 1172 1185 1200
s 37
= 1 1179
+ 37 0
s 1204
+ 1178 0
s 1206
= 1207 114
add0 37
law 1209
refl 1205
law 1211
subst 1208 1204 37 1210 1212
addS 37 0
law 1214
subst 1180 1205 1202 1213 1215
refl 1177
law 1217
subst 1203 1177 1202 1216 1218
= 1174 114
spec 1189 1 1190
refl 1173
law 1222
subst 1220 25 37 1221 1223
subst 1176 1202 1177 1219 1224
subst 1176 1177 1172 1201 1225
subst 1175 1173 1172 1226 1223
+ 882 5
= 1228 1
+ 43 87
= 1230 286
refl 1120
law 1232
subst 1231 25 37 1221 1233
= 883 854
spec 892 17 893
spec 1235 1 1236
subst 1229 1120 1172 1234 1237
= 1164 13
= 492 1
= 1 671
= 671 1
= 903 114
refl 715
law 1244
subst 1243 714 17 940 1245
addS 17 0
law 1247
subst 1242 715 97 1246 1248
refl 640
law 1250
subst 1241 640 97 1249 1251
subst 1240 640 1110 1191 1252
refl 98
law 1254
subst 1239 97 1110 1253 1255
subst 1171 1119 1172 1238 1256
subst 1171 1172 1173 1227 1257
subst 1165 25 5 1170 1258
mp 99 1163 1259
intro 1260
mp 742 225 1261
intro 1262
gen 1263
mp 67 225 1264
intro 1265
dne 1266
intro 1267
gen 1268
gen 1269
mp 105 1162 1270
intro 1271
= 653 72
imp 1273 49
all 1274
imp 1275 49
spec 1274 1 225
+ 73 5
= 1278 18
= 648 73
= 647 72
imp 1280 1281
+ 517 17
+ 1283 1
= 1284 8
= 1283 5
imp 1285 1286
all 1287
spec 35 73 225
spec 1288 17 1289
spec 1282 5 1290
+ 647 17
= 1292 1
+ 1 1178
+ 832 5
= 1 1295
= 1295 1
+ 17 187
+ 1298 5
= 1299 1
+ 5 845
spec 1139 1 1140
spec 27 72 1302
+ 17 647
= 1304 25
refl 1137
law 1306
subst 1305 73 845 860 1307
+ 1298 1
+ 17 653
= 1309 1310
= 88 1136
all 1312
spec 23 5 225
spec 1313 72 1314
spec 1311 1 1315
subst 1300 1137 1301 1308 1316
subst 1300 1301 1294 1303 1317
= 1295 13
spec 858 5 859
refl 88
law 1321
subst 1319 87 1178 1320 1322
subst 1297 1195 1294 1318 1323
subst 1296 88 1294 1324 1322
+ 845 5
+ 5 187
+ 1327 17
= 1328 1
+ 1 87
+ 5 832
= 1331 8
refl 1330
law 1333
subst 1332 87 1178 1320 1334
+ 1327 1
+ 5 653
= 1336 1337
spec 22 72 1197
spec 1338 5 1339
subst 1329 1330 1294 1335 1340
= 1292 37
refl 1278
law 1343
subst 1342 73 845 860 1344
subst 1293 1326 1294 1341 1345
subst 1293 1294 88 1325 1346
subst 1293 88 18 225 1347
mp 1279 1291 1348
mp 74 1277 1349
intro 1350
mp 1276 225 1351
intro 1352
gen 1353
mp 91 225 1354
intro 1355
dne 1356
intro 1357
gen 1358
gen 1359
gen 1360
mp 96 1272 1361
intro 1362
= 868 72
imp 1364 49
all 1365
imp 1366 49
+ 187 8
= 1368 17
spec 1365 8 225
+ 517 18
= 1371 1
= 1 647
refl 73
law 1374
subst 1373 73 17 225 1375
subst 831 17 73 1376 838
= 1371 13
= 1 187
= 1 1283
refl 647
law 1381
subst 1380 647 72 225 1382
refl 72
law 1384
subst 1379 72 647 1383 1385
+ 1 1327
+ 1283 5
= 1 1388
= 1388 1
+ 17 517
+ 1391 5
= 1392 1
+ 5 857
spec 27 187 1302
+ 517 5
+ 17 1396
= 1397 25
+ 1 517
= 868 1399
spec 15 187 225
spec 1400 1 1401
refl 1337
law 1403
subst 1398 653 857 1402 1404
+ 1391 1
+ 17 868
= 1406 1407
spec 1313 187 1314
spec 1408 1 1409
subst 1393 1337 1394 1405 1410
subst 1393 1394 1387 1395 1411
= 1388 13
spec 1400 5 1401
refl 648
law 1415
subst 1413 647 1327 1414 1416
subst 1390 1336 1387 1412 1417
subst 1389 648 1387 1418 1416
+ 187 13
+ 5 17
+ 517 1421
= 1422 1
+ 1 647
+ 5 1283
= 1425 8
refl 1424
law 1427
subst 1426 647 1327 1414 1428
v n6
+ 1430 8
+ 1430 1
+ 5 1432
= 1431 1433
all 1434
spec 29 187 225
spec 1435 1 1436
spec 870 5 1437
subst 1423 1424 1387 1429 1438
= 1371 868
refl 1368
law 1441
subst 1440 8 13 1115 1442
subst 1372 1420 1387 1439 1443
subst 1372 1387 648 1419 1444
subst 1378 647 72 1386 1445
subst 1372 73 17 1377 1446
mp 1369 1370 1447
intro 1448
mp 1367 225 1449
intro 1450
gen 1451
mp 76 225 1452
intro 1453
dne 1454
mp 657 225 1455
intro 1456
gen 1457
mp 76 225 1458
intro 1459
dne 1460
intro 1461
intro 1462
gen 1463
gen 1464
gen 1465
mp 86 1363 1466
intro 1467
= 712 1
spec 66 0 225
= 714 1
subst 1471 5 1 225 718
mp 1469 1470 1472
intro 1473
intro 1474
gen 1475
gen 1476
mp 71 1468 1477
intro 1478
spec 60 1 225
spec 3 1 225
mp 3 1480 1481
intro 1482
gen 1483
mp 63 1479 1484
intro 1485
= 774 1
spec 55 0 225
mp 1487 1488 778
intro 1489
gen 1490
mp 58 1486 1491
intro 1492
spec 50 43 225
spec 45 1 225
mp 45 1494 1495
intro 1496
gen 1497
mp 53 1493 1498
intro 1499
* 5 43
= 1501 1
+ 367 1
* 5 0
+ 1504 5
= 1505 1
= 1505 13
mul0 1
law 1508
refl 1503
law 1510
subst 1507 367 0 1509 1511
subst 1506 2 1 1481 1512
mulS 1 0
law 1514
subst 1502 1503 1 1513 1515
gen 1516
mp 46 1500 1517
intro 1518
= 73 25
= 72 17
imp 1520 1521
= 653 8
= 187 5
imp 1523 1524
all 1525
spec 35 17 225
spec 1526 5 1527
spec 1522 1 1528
= 87 1
= 1178 1
spec 14 5 768
subst 1531 13 8 1532 225
subst 1530 37 8 1533 1221
mp 31 1529 1534
intro 1535
gen 1536
gen 1537
gen 1538
mp 42 1519 1539
intro 1540
+ 17 114
= 1542 1085
imp 1543 32
imp 33 1544
all 1545
= 712 774
imp 1547 64
ind 33
subst 1471 774 1 778 225
subst 626 712 1 1550 1106
intro 1551
mp 1548 1549 1552
= 1173 9
inj 25 8
law 1555
+ 72 6
= 1557 1
addS 5 1
law 1559
subst 1558 1085 9 1560 225
= 1 1557
addS 17 1
law 1563
refl 1542
law 1565
subst 1562 1542 1173 1564 1566
subst 1176 1542 9 1561 1567
mp 1554 1556 1568
mp 31 225 1569
intro 1570
intro 1571
gen 1572
mp 1546 1553 1573
gen 1574
gen 1575
mp 36 1541 1576
intro 1577
+ 72 18
= 1579 1
+ 72 17
+ 1581 5
= 1582 1
+ 1421 1
+ 17 72
+ 1585 1
+ 17 73
= 1586 1587
spec 1313 17 1314
spec 1588 1 1589
= 1582 13
spec 1189 5 1190
refl 19
law 1593
subst 1591 18 1421 1592 1594
subst 1583 1584 26 1590 1595
= 1 1582
+ 1581 1
+ 72 25
= 1598 1599
= 648 1368
all 1601
spec 23 17 225
spec 1602 5 1603
spec 1600 1 1604
subst 1597 19 20 1605 1594
subst 1580 19 26 1596 1606
gen 1607
gen 1608
gen 1609
mp 30 1578 1610
intro 1611
+ 18 114
+ 17 1085
= 1613 1614
imp 21 1615
all 1616
+ 8 0
+ 5 774
= 1618 1619
ind 21
+ 18 0
= 1622 1
= 18 25
= 1 712
refl 774
law 1626
subst 1625 774 1 778 1627
refl 8
law 1629
subst 1624 1 774 1628 1630
add0 8
law 1632
subst 1623 8 1619 1631 1633
mp 1620 1621 1634
+ 1581 6
= 1636 1
s 19
s 1582
= 1639 1
s 20
s 1579
= 1642 1
+ 17 9
s 18
+ 72 1645
= 1646 73
= 1 1099
subst 1648 1085 9 1560 1146
refl 1644
law 1650
subst 1647 9 1085 1649 1651
= 1 1646
addS 17 8
law 1654
subst 1653 1644 1641 1655 1651
subst 1643 1644 1614 1652 1656
= 1639 114
refl 1638
law 1659
subst 1658 19 20 225 1660
subst 1640 1641 1614 1657 1661
addS 18 1
law 1663
subst 1637 1638 1614 1662 1664
intro 1665
gen 1666
mp 1617 1635 1667
gen 1668
gen 1669
mp 24 1612 1670
intro 1671
+ 114 5
= 1085 1673
imp 14 1674
all 1675
= 774 2
ind 14
+ 0 5
= 1 1679
refl 2
law 1681
subst 1680 2 1 1481 1682
subst 1469 1 2 1683 778
mp 1677 1678 1684
= 1645 1
s 13
+ 6 17
= 1 1688
spec 11 1 225
spec 10 5 1690
refl 1673
law 1692
subst 1689 1673 1687 1691 1693
= 1645 114
refl 9
law 1696
subst 1695 8 13 225 1697
subst 1686 1687 1673 1694 1698
subst 1100 9 1673 1699 1560
intro 1700
gen 1701
mp 1676 1685 1702
gen 1703
mp 16 1672 1704
intro 1705
+ 6 114
s 1085
= 1707 1708
imp 10 1709
all 1710
+ 114 0
= 1712 775
ind 10
+ 6 0
= 1715 1
subst 1051 1 774 1628 1074
add0 114
law 1718
subst 1716 114 775 1717 1719
mp 1713 1714 1720
+ 97 6
= 1722 1
s 7
s 1101
= 1725 1
s 9
s 1645
= 1728 114
refl 1727
law 1730
subst 1729 9 1085 1649 1731
= 1725 114
refl 1724
law 1734
subst 1733 7 9 225 1735
subst 1726 1727 1708 1732 1736
addS 6 1
law 1738
subst 1723 1724 1708 1737 1739
intro 1740
gen 1741
mp 1711 1721 1742
gen 1743
mp 12 1706 1744
intro 1745
+ 0 114
= 1747 114
imp 3 1748
all 1749
+ 0 0
= 1751 0
ind 3
add0 0
law 1754
mp 1752 1753 1755
+ 0 6
= 1757 1
s 2
s 1679
= 1760 114
refl 1759
law 1762
subst 1761 2 1 225 1763
addS 0 1
law 1765
subst 1758 1759 114 1764 1766
intro 1767
gen 1768
mp 1750 1756 1769
mp 4 1746 1770"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → (n0 = (Nat.succ 0))) → (((n0 = (Nat.succ 0)) → (∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (n1 = (Nat.succ 0)))) → (n0 = (Nat.succ 0))) ∧ ((n0 = (Nat.succ 0)) → (∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (n1 = (Nat.succ 0))))))) :=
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
