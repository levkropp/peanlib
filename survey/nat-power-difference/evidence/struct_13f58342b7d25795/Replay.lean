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
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
+ 1 10
v n4
= 11 12
imp 9 13
+ 4 2
= 15 1
imp 16 6
all 17
imp 18 6
= 10 0
imp 19 20
imp 21 6
imp 14 22
imp 23 6
s 1
+ 25 2
v n1
* 1 27
s 28
= 26 29
imp 30 6
all 31
imp 32 6
* 2 29
+ 34 1
= 10 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 33 40
imp 41 6
s 10
+ 43 2
v n8
= 44 45
imp 46 6
all 47
imp 48 6
s 27
+ 50 2
v n3
* 43 52
s 53
= 51 54
imp 55 6
all 56
imp 57 6
* 2 54
+ 59 27
= 12 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 58 65
imp 66 6
v n9
* 27 68
s 69
+ 70 2
s 43
* 72 52
s 73
= 71 74
imp 75 6
all 76
imp 77 6
* 2 74
+ 79 69
= 12 80
imp 81 6
all 82
imp 83 6
imp 84 6
imp 78 85
imp 86 6
imp 67 87
imp 49 88
all 89
all 90
s 12
+ 92 2
v n6
s 94
* 95 27
s 96
= 93 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 12
= 10 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 110 6
imp 91 111
imp 112 6
imp 113 6
imp 42 114
imp 115 6
imp 116 6
all 117
imp 118 6
imp 119 6
all 120
imp 121 6
= 3 10
imp 123 6
all 124
imp 125 6
= 3 27
imp 126 127
+ 10 2
= 129 1
imp 130 6
all 131
imp 132 6
= 2 0
imp 133 134
imp 135 6
imp 128 136
imp 137 6
* 52 2
= 139 27
imp 140 6
all 141
imp 142 6
imp 138 143
imp 122 144
imp 24 145
all 146
all 147
all 148
all 149
all 150"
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
= 59 0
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
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 7 17
imp 221 89
all 222
imp 223 89
imp 205 224
all 225
all 226
s 132
+ 228 1
v n5
s 230
= 229 231
imp 232 89
all 233
imp 234 89
* 228 5
+ 236 117
= 237 230
* 228 1
+ 239 17
= 240 230
imp 241 209
imp 238 242
imp 235 243
all 244
all 245
all 246
all 247
all 248
all 249
s 117
= 174 251
imp 252 89
all 253
imp 254 89
* 251 1
+ 256 17
= 257 132
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
= 7 251
imp 265 89
all 266
imp 267 89
+ 256 5
= 269 132
imp 270 89
all 271
imp 272 89
imp 273 89
imp 268 274
imp 275 89
imp 276 109
imp 264 277
all 278
all 279
all 280
all 281
* 173 117
s 283
= 7 284
imp 285 89
all 286
imp 287 89
* 1 284
+ 289 5
= 132 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 288 295
imp 296 89
* 284 1
+ 298 5
= 299 132
imp 300 89
all 301
imp 302 89
imp 303 89
imp 288 304
imp 305 89
imp 297 306
all 307
all 308
all 309
all 310
* 251 132
s 312
= 174 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 17
= 230 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
= 7 313
imp 327 89
all 328
imp 329 89
+ 318 5
= 230 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 338 109
imp 326 339
all 340
all 341
all 342
all 343
all 344
s 51
+ 346 1
* 51 5
s 348
= 347 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 51
= 17 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
= 174 0
imp 363 89
all 364
imp 365 89
v n6
* 5 367
s 368
+ 369 1
s 173
* 371 117
s 372
= 370 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 368
= 132 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 297 386
imp 366 387
all 388
all 389
+ 251 1
= 391 349
imp 392 89
all 393
imp 394 89
+ 354 117
= 17 396
imp 397 89
all 398
imp 399 89
imp 400 89
imp 395 401
imp 402 89
imp 403 89
imp 390 404
imp 405 89
imp 406 89
imp 362 407
imp 408 89
imp 409 89
all 410
imp 411 89
imp 412 89
all 413
imp 414 89
= 1 51
imp 415 416
all 417
all 418
+ 51 1
= 420 6
imp 421 89
all 422
imp 423 89
all 424
= 269 17
imp 426 89
all 427
imp 428 89
imp 429 89
imp 268 430
imp 431 89
imp 432 89
all 433
imp 434 89
all 435
all 436
imp 306 297
all 438
all 439
all 440
all 441
imp 297 89
all 443
imp 444 89
all 445
all 446
all 447
s 367
= 174 449
imp 450 89
all 451
imp 452 89
v n7
* 5 454
s 455
+ 456 1
= 457 373
imp 458 89
all 459
imp 460 89
+ 378 455
= 132 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 461 467
imp 468 89
imp 297 469
imp 453 470
all 471
all 472
s 228
* 474 5
s 475
= 391 476
imp 477 89
all 478
imp 479 89
* 1 476
+ 481 117
= 17 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
imp 489 89
imp 473 490
imp 491 89
imp 492 89
imp 362 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
= 174 454
imp 502 89
all 503
imp 504 89
v n8
* 5 506
s 507
+ 508 1
= 509 373
imp 510 89
all 511
imp 512 89
+ 378 507
= 132 514
imp 515 89
all 516
imp 517 89
imp 518 89
imp 513 519
imp 520 89
imp 297 521
imp 505 522
all 523
all 524
* 231 5
s 526
= 391 527
imp 528 89
all 529
imp 530 89
* 1 527
+ 532 117
= 17 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
imp 540 89
imp 525 541
imp 542 89
imp 543 89
imp 362 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
* 1 117
= 5 553
imp 554 89
imp 552 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 501 560
all 561
all 562
all 563
v n9
* 5 565
s 566
+ 567 1
= 568 373
imp 569 89
all 570
imp 571 89
+ 378 566
= 132 573
imp 574 89
all 575
imp 576 89
imp 577 89
imp 572 578
imp 579 89
imp 297 580
imp 505 581
all 582
all 583
= 229 527
imp 585 89
all 586
imp 587 89
+ 532 132
= 17 589
imp 590 89
all 591
imp 592 89
imp 593 89
imp 588 594
imp 595 89
imp 596 89
imp 584 597
imp 598 89
imp 599 89
imp 362 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 552 113
imp 608 609
all 610
all 611
all 612
imp 113 613
all 614
all 615
= 8 0
imp 617 89
all 618
imp 619 89
imp 620 196
all 621
* 117 1
= 623 17
imp 624 89
all 625
imp 626 89
= 623 18
imp 628 89
all 629
imp 630 89
= 623 5
imp 632 89
all 633
imp 634 89
imp 631 635
imp 627 636
all 637
all 638
all 639
imp 631 627
imp 635 641
all 642
all 643
all 644
+ 17 153
+ 0 623
= 646 647
imp 648 89
all 649
imp 650 89
imp 651 89
all 652
imp 653 89
= 70 5
imp 655 89
all 656
imp 657 89
imp 654 658
all 659
all 660
+ 17 132
* 230 5
+ 662 663
+ 17 117
* 230 1
+ 665 666
= 664 667
imp 668 89
all 669
imp 670 89
imp 671 89
all 672
imp 673 89
+ 132 663
+ 117 666
= 675 676
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
imp 674 683
all 684
all 685
all 686
all 687
* 132 5
+ 117 689
* 132 1
+ 17 691
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
all 697
imp 698 89
+ 17 689
+ 117 691
= 700 701
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
imp 699 708
all 709
all 710
all 711
imp 683 674
all 713
all 714
all 715
all 716
imp 658 654
all 718
all 719
+ 117 17
+ 721 691
= 690 722
imp 723 89
all 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 729 635
imp 635 729
imp 731 89
imp 730 732
imp 733 89
all 734
all 735
all 736
imp 122 110
= 25 117
imp 739 89
all 740
imp 741 89
imp 742 196
imp 743 89
imp 738 744
imp 745 89
= 691 5
imp 747 89
all 748
imp 749 89
imp 746 750
all 751
imp 699 752
all 753
all 754
all 755
+ 17 623
= 646 757
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
all 764
all 765
+ 117 663
+ 17 666
= 767 768
imp 769 89
all 770
imp 771 89
imp 772 89
all 773
imp 774 89
= 675 768
imp 776 89
all 777
imp 778 89
imp 779 89
all 780
imp 781 89
imp 775 782
imp 683 783
all 784
all 785
all 786
all 787
+ 151 663
* 117 17
+ 790 666
= 789 791
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 683 798
all 799
all 800
all 801
all 802
* 17 132
+ 804 663
* 17 117
+ 806 666
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 683 814
all 815
all 816
all 817
all 818
* 367 5
+ 230 820
* 367 1
+ 132 822
= 821 823
imp 824 89
all 825
imp 826 89
imp 827 89
all 828
imp 829 89
+ 117 820
+ 17 822
= 831 832
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
* 230 117
+ 840 820
+ 151 822
= 841 842
imp 843 89
all 844
imp 845 89
imp 846 89
all 847
imp 848 89
imp 839 849
imp 830 850
all 851
all 852
all 853
all 854
all 855
* 454 5
+ 117 857
* 454 1
+ 17 859
= 858 860
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 552 867
imp 608 868
all 869
all 870
all 871
imp 699 872
all 873
all 874
all 875
imp 742 206
imp 122 196
imp 878 89
imp 877 879
imp 880 89
+ 132 69
+ 117 70
= 882 883
imp 884 89
all 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 881 890
all 891
imp 209 892
all 893
all 894
+ 367 1
= 896 454
imp 897 89
all 898
imp 899 89
+ 230 117
= 901 367
imp 900 902
+ 454 1
= 904 367
imp 905 89
all 906
imp 907 89
= 117 0
imp 908 909
imp 910 89
imp 903 911
imp 912 89
= 174 565
imp 914 89
all 915
imp 916 89
v n11
* 5 918
s 919
+ 920 1
= 921 373
imp 922 89
all 923
imp 924 89
+ 378 919
= 132 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 925 931
imp 932 89
imp 297 933
imp 917 934
all 935
all 936
+ 231 1
s 454
* 939 5
s 940
= 938 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 230
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
imp 954 89
imp 937 955
imp 956 89
imp 957 89
imp 362 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
v n10
* 5 967
s 968
+ 969 1
= 970 373
imp 971 89
all 972
imp 973 89
+ 378 968
= 132 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 974 980
imp 981 89
imp 297 982
imp 917 983
all 984
all 985
= 229 941
imp 987 89
all 988
imp 989 89
+ 946 132
= 17 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 998 89
imp 986 999
imp 1000 89
imp 1001 89
imp 362 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 881 750
imp 1010 1011
imp 966 1012
imp 913 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
all 1020
* 5 230
s 1022
+ 1023 1
= 1024 373
imp 1025 89
all 1026
imp 1027 89
+ 378 1022
= 132 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1028 1034
imp 1035 89
imp 297 1036
imp 366 1037
all 1038
all 1039
imp 362 89
imp 1040 1041
imp 1042 89
imp 1043 89
imp 362 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
all 1052
= 420 17
imp 1054 89
all 1055
imp 1056 89
= 420 5
imp 1058 89
all 1059
imp 1060 89
= 420 69
imp 1062 89
all 1063
imp 1064 89
imp 1061 1065
imp 1057 1066
all 1067
all 1068
= 623 69
imp 1070 89
all 1071
imp 1072 89
imp 627 1073
all 1074
all 1075
all 1076
imp 178 113
all 1078
all 1079
= 25 69
imp 1081 89
all 1082
imp 1083 89
imp 1061 1084
all 1085
all 1086
= 8 117
imp 1088 89
all 1089
imp 1090 89
= 59 17
imp 1092 89
all 1093
imp 1094 89
imp 1091 1095
imp 1061 1096
all 1097
imp 126 89
imp 1098 1099
imp 1100 89
imp 1101 89
imp 1061 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
all 1107
all 1108
imp 1061 202
all 1110
* 5 5
* 5 1112
s 1113
= 58 1114
imp 1115 89
all 1116
imp 1117 89
imp 1061 1118
all 1119
* 790 59
* 153 70
= 1121 1122
all 1123
all 1124
all 1125
all 1126
= 420 132
imp 1128 89
all 1129
imp 1130 89
= 8 132
imp 1132 89
all 1133
imp 1134 89
= 59 230
imp 1136 89
all 1137
imp 1138 89
imp 1135 1139
imp 1061 1140
all 1141
* 173 230
s 1143
* 1144 5
* 251 230
s 1146
* 1147 1
s 1148
= 1145 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 224 1156
imp 742 1157
imp 1142 1158
imp 1131 1159
all 1160
all 1161
all 1162
all 1163
s 70
* 5 1165
+ 1166 1
* 17 1167
s 1168
s 69
* 1170 1165
= 1169 1171
all 1172
all 1173
all 1174
= 59 117
imp 1176 89
all 1177
imp 1178 89
imp 209 1179
imp 1061 1180
all 1181
= 7 117
imp 1183 89
all 1184
imp 1185 89
* 6 132
s 1187
* 1188 1
* 313 17
s 1190
= 1189 1191
imp 1192 89
all 1193
imp 1194 89
imp 1186 1195
all 1196
imp 1197 89
all 1198
imp 1199 89
imp 1182 1200
imp 1057 1201
all 1202
all 1203
s 256
+ 790 5
* 1205 1206
+ 17 1207
* 1 1206
+ 1209 17
* 1210 251
+ 1211 5
= 1208 1212
all 1213
all 1214
all 1215
all 1216
* 313 1
= 1218 5
imp 1219 89
all 1220
imp 1221 89
+ 230 5
= 1223 319
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 317 1228
imp 1229 89
imp 1222 1230
imp 326 1231
all 1232
all 1233
all 1234
all 1235
all 1236
= 420 117
imp 1238 89
all 1239
imp 1240 89
= 59 132
imp 1242 89
all 1243
imp 1244 89
imp 1091 1245
imp 1061 1246
all 1247
= 5 319
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
imp 317 1253
imp 1254 89
= 174 230
imp 1256 89
all 1257
imp 1258 89
* 173 367
s 1260
= 7 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 5
= 454 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
= 117 1267
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1265 1279
imp 1280 89
imp 1274 1281
imp 1259 1282
all 1283
all 1284
imp 1285 89
imp 1255 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1091 1291
imp 1248 1292
imp 1241 1293
all 1294
all 1295
all 1296
all 1297
imp 297 1135
all 1299
all 1300
all 1301
all 1302
= 133 5
imp 1304 89
all 1305
imp 1306 89
* 173 132
s 1308
= 7 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 5
= 117 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1274 1322
imp 1259 1323
all 1324
all 1325
imp 1326 89
all 1327
imp 1328 89
imp 1307 1329
imp 1098 1330
imp 1061 1331
all 1332
all 1333
all 1334
all 1335
s 236
= 391 1337
imp 1338 89
all 1339
imp 1340 89
* 1 1337
+ 1342 117
= 17 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1341 1348
imp 1349 89
= 174 367
imp 1351 89
all 1352
imp 1353 89
* 173 454
s 1355
= 7 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 5
= 506 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 297
imp 1354 1370
all 1371
all 1372
imp 1373 89
imp 1350 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
all 1382
all 1383
all 1384
all 1385
* 173 506
s 1387
= 7 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 5
= 565 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 1401 1274
imp 1259 1402
all 1403
all 1404
= 174 117
imp 1406 89
all 1407
imp 1408 89
= 230 1315
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1313 1414
imp 1415 89
imp 1416 1274
imp 1409 1417
imp 1405 1418
all 1419
all 1420
all 1421
all 1422
all 1423
all 1424
all 1425
imp 1354 470
all 1427
all 1428
imp 1350 89
imp 1429 1430
imp 1431 89
imp 1432 89
imp 362 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
* 117 230
s 1442
+ 1443 1
= 1444 476
imp 1445 89
all 1446
imp 1447 89
+ 481 1442
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 1456 89
imp 473 1457
imp 1458 89
imp 1459 89
imp 362 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1441 1468
all 1469
all 1470
all 1471
* 5 51
s 1473
+ 1474 1
= 1475 373
imp 1476 89
all 1477
imp 1478 89
+ 378 1473
= 132 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1479 1485
imp 1486 89
imp 297 1487
imp 1259 1488
all 1489
all 1490
* 251 5
s 1492
= 347 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 51
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1491 1507
imp 1508 89
imp 1509 89
imp 362 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
all 1518
imp 1057 1058
= 25 51
imp 1521 89
all 1522
imp 1523 89
imp 1524 196
imp 1525 89
imp 1520 1526
imp 1527 89
= 174 506
imp 1529 89
all 1530
imp 1531 89
imp 1532 1488
all 1533
all 1534
* 449 5
s 1536
= 347 1537
imp 1538 89
all 1539
imp 1540 89
* 1 1537
+ 1542 51
= 17 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1541 1548
imp 1549 89
imp 1550 89
imp 1535 1551
imp 1552 89
imp 1553 89
imp 362 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1532 581
all 1563
all 1564
= 229 1537
imp 1566 89
all 1567
imp 1568 89
+ 1542 132
= 17 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1569 1575
imp 1576 89
imp 1577 89
imp 1565 1578
imp 1579 89
imp 1580 89
imp 362 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
= 420 230
imp 1590 89
all 1591
imp 1592 89
+ 51 17
= 1594 132
imp 1593 1595
+ 230 1
= 1597 51
imp 1598 89
all 1599
imp 1600 89
= 17 0
imp 1601 1602
imp 1603 89
imp 1596 1604
imp 1605 89
= 420 367
imp 1607 89
all 1608
imp 1609 89
+ 51 117
= 1611 230
imp 1610 1612
= 896 51
imp 1614 89
all 1615
imp 1616 89
imp 1617 909
imp 1618 89
imp 1613 1619
imp 1620 89
imp 986 955
imp 1622 89
imp 1623 89
imp 362 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 917 1488
all 1633
all 1634
= 347 941
imp 1636 89
all 1637
imp 1638 89
+ 946 51
= 17 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1639 1645
imp 1646 89
imp 1647 89
imp 1635 1648
imp 1649 89
imp 1650 89
imp 362 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1241 1054
= 118 51
imp 1661 89
all 1662
imp 1663 89
imp 1664 196
imp 1665 89
imp 1660 1666
imp 1667 89
imp 1668 750
imp 1659 1669
imp 1632 1670
imp 1621 1671
= 420 454
imp 1673 89
all 1674
imp 1675 89
+ 51 132
= 1677 367
imp 1676 1678
= 904 51
imp 1680 89
all 1681
imp 1682 89
= 132 0
imp 1683 1684
imp 1685 89
imp 1679 1686
imp 1687 89
= 174 967
imp 1689 89
all 1690
imp 1691 89
imp 1692 934
all 1693
all 1694
+ 449 1
s 506
* 1697 5
s 1698
= 1696 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 367
= 17 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
imp 1712 89
imp 1695 1713
imp 1714 89
imp 1715 89
imp 362 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1692 1488
all 1725
all 1726
= 229 1699
imp 1728 89
all 1729
imp 1730 89
+ 1704 132
= 17 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1731 1737
imp 1738 89
imp 1739 89
imp 1727 1740
imp 1741 89
imp 1742 89
imp 362 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
= 25 132
imp 1752 89
all 1753
imp 1754 89
imp 1755 1088
= 133 17
imp 1757 89
all 1758
imp 1759 89
imp 1760 196
imp 1761 89
imp 1756 1762
imp 1763 89
= 666 5
imp 1765 89
all 1766
imp 1767 89
imp 1764 1768
imp 1751 1769
imp 1724 1770
imp 1688 1771
all 1772
= 420 506
imp 1774 89
all 1775
imp 1776 89
+ 51 230
= 1778 454
imp 1777 1779
+ 506 1
= 1781 51
imp 1782 89
all 1783
imp 1784 89
= 230 0
imp 1785 1786
imp 1787 89
imp 1780 1788
imp 1789 89
= 174 918
imp 1791 89
all 1792
imp 1793 89
v n12
* 5 1795
s 1796
+ 1797 1
= 1798 373
imp 1799 89
all 1800
imp 1801 89
+ 378 1796
= 132 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1802 1808
imp 1809 89
imp 297 1810
imp 1794 1811
all 1812
all 1813
s 565
* 1815 5
s 1816
= 938 1817
imp 1818 89
all 1819
imp 1820 89
* 1 1817
+ 1822 230
= 17 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1821 1828
imp 1829 89
imp 1830 89
imp 1814 1831
imp 1832 89
imp 1833 89
imp 362 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1794 1488
all 1843
all 1844
= 229 1817
imp 1846 89
all 1847
imp 1848 89
+ 1822 132
= 17 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1849 1855
imp 1856 89
imp 1857 89
imp 1845 1858
imp 1859 89
imp 1860 89
imp 362 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
= 822 5
imp 1870 89
all 1871
imp 1872 89
imp 881 1873
imp 1869 1874
imp 1842 1875
imp 1790 1876
all 1877
all 1878
= 420 565
imp 1880 89
all 1881
imp 1882 89
= 1611 506
imp 1883 1884
+ 565 1
= 1886 51
imp 1887 89
all 1888
imp 1889 89
imp 1890 909
imp 1891 89
imp 1885 1892
imp 1893 89
= 174 1795
imp 1895 89
all 1896
imp 1897 89
v n13
* 5 1899
s 1900
+ 1901 1
= 1902 373
imp 1903 89
all 1904
imp 1905 89
+ 378 1900
= 132 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1906 1912
imp 1913 89
imp 297 1914
imp 1898 1915
all 1916
all 1917
s 967
* 1919 5
s 1920
= 938 1921
imp 1922 89
all 1923
imp 1924 89
* 1 1921
+ 1926 230
= 17 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1925 1932
imp 1933 89
imp 1934 89
imp 1918 1935
imp 1936 89
imp 1937 89
imp 362 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1898 1488
all 1947
all 1948
= 229 1921
imp 1950 89
all 1951
imp 1952 89
+ 1926 132
= 17 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1953 1959
imp 1960 89
imp 1961 89
imp 1949 1962
imp 1963 89
imp 1964 89
imp 362 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 1011
imp 1946 1974
imp 1894 1975
all 1976
all 1977
all 1978
= 420 967
imp 1980 89
all 1981
imp 1982 89
= 1611 565
imp 1983 1984
+ 967 1
= 1986 51
imp 1987 89
all 1988
imp 1989 89
imp 1990 909
imp 1991 89
imp 1985 1992
imp 1993 89
v n14
* 5 1995
s 1996
+ 1997 1
= 1998 373
imp 1999 89
all 2000
imp 2001 89
+ 378 1996
= 132 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 297 2010
imp 917 2011
all 2012
all 2013
imp 2014 955
imp 2015 89
imp 2016 89
imp 362 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1635 999
imp 2026 89
imp 2027 89
imp 362 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 1011
imp 2025 2037
imp 1994 2038
all 2039
all 2040
all 2041
all 2042
= 896 918
imp 2044 89
all 2045
imp 2046 89
= 901 967
imp 2047 2048
+ 918 1
= 2050 367
imp 2051 89
all 2052
imp 2053 89
imp 2054 909
imp 2055 89
imp 2049 2056
imp 2057 89
v n15
* 5 2059
s 2060
+ 2061 1
= 2062 373
imp 2063 89
all 2064
imp 2065 89
+ 378 2060
= 132 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2066 2072
imp 2073 89
imp 297 2074
imp 917 2075
all 2076
all 2077
imp 2078 955
imp 2079 89
imp 2080 89
imp 362 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 1012
imp 2058 2090
all 2091
all 2092
all 2093
all 2094
all 2095
hyp
spec 1020 132 2097
spec 2096 51 2098
spec 2043 117 2099
spec 1979 17 2100
spec 1879 5 2101
spec 1773 51 2102
spec 1672 1 2103
mp 1606 2104 2097
mp 1589 2105 2097
spec 1518 117 2097
mp 1562 2106 2107
mp 1528 2108 2097
intro 2109
intro 2110
intro 2111
gen 2112
gen 2113
gen 2114
gen 2115
gen 2116
intro 2117
= 174 231
imp 2119 89
all 2120
imp 2121 89
imp 2122 1488
all 2123
all 2124
s 251
* 2126 5
s 2127
= 347 2128
imp 2129 89
all 2130
imp 2131 89
* 1 2128
+ 2133 51
= 17 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2132 2139
imp 2140 89
imp 2141 89
imp 2125 2142
imp 2143 89
imp 2144 89
imp 362 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 1518 2153
all 2154
imp 366 1488
all 2156
all 2157
imp 2158 1041
imp 2159 89
imp 2160 89
imp 362 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
ind 1518
spec 1052 51 2097
mp 2169 2170 2171
imp 453 1488
all 2173
all 2174
imp 2175 490
imp 2176 89
imp 2177 89
imp 362 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
* 51 51
spec 56 51 2097
imp 1354 1488
all 2189
all 2190
imp 2191 1430
imp 2192 89
imp 2193 89
imp 362 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
* 117 51
s 2203
+ 2204 1
= 2205 476
imp 2206 89
all 2207
imp 2208 89
+ 481 2203
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2209 2215
imp 2216 89
imp 2217 89
imp 2175 2218
imp 2219 89
imp 2220 89
imp 362 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2202 2229
all 2230
spec 1471 51 2097
spec 2231 1 2232
spec 2230 51 2233
mp 1518 2234 2097
subst 2186 2187 51 2188 2235
intro 2236
gen 2237
mp 2155 2172 2238
mp 1519 2118 2239
intro 2240
= 174 939
imp 2242 89
all 2243
imp 2244 89
imp 2245 522
all 2246
all 2247
* 132 367
s 2249
+ 2250 1
s 231
* 2252 5
s 2253
= 2251 2254
imp 2255 89
all 2256
imp 2257 89
* 1 2254
+ 2259 2249
= 17 2260
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2258 2265
imp 2266 89
imp 2267 89
imp 2248 2268
imp 2269 89
imp 2270 89
imp 362 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
= 174 1697
imp 2280 89
all 2281
imp 2282 89
imp 2283 581
all 2284
all 2285
* 230 454
s 2287
+ 2288 1
s 449
* 2290 5
s 2291
= 2289 2292
imp 2293 89
all 2294
imp 2295 89
* 1 2292
+ 2297 2287
= 17 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2296 2303
imp 2304 89
imp 2305 89
imp 2286 2306
imp 2307 89
imp 2308 89
imp 362 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
= 7 1144
imp 2318 89
all 2319
imp 2320 89
* 1 1144
+ 2322 5
= 367 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2321 2328
imp 2329 89
imp 2330 297
imp 2283 2331
all 2332
all 2333
imp 2334 89
imp 2305 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
s 939
* 2343 5
s 2344
= 391 2345
imp 2346 89
all 2347
imp 2348 89
* 1 2345
+ 2350 117
= 17 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2349 2356
imp 2357 89
= 174 1815
imp 2359 89
all 2360
imp 2361 89
imp 1274 297
imp 2362 2363
all 2364
all 2365
imp 2366 89
imp 2358 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
= 565 1362
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 1360 2380
imp 2381 89
imp 2382 297
imp 1354 2383
all 2384
all 2385
imp 2386 89
imp 1350 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
all 2395
all 2396
spec 1385 5 2097
spec 2397 1 2398
spec 1383 251 2399
spec 2375 804 2400
imp 2362 983
all 2402
all 2403
* 367 506
s 2405
+ 2406 1
= 2407 2345
imp 2408 89
all 2409
imp 2410 89
+ 2350 2405
= 17 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2411 2417
imp 2418 89
imp 2419 89
imp 2404 2420
imp 2421 89
imp 2422 89
imp 362 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
= 174 1919
imp 2432 89
all 2433
imp 2434 89
imp 2435 934
all 2436
all 2437
* 454 565
s 2439
+ 2440 1
s 1697
* 2442 5
s 2443
= 2441 2444
imp 2445 89
all 2446
imp 2447 89
* 1 2444
+ 2449 2439
= 17 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2448 2455
imp 2456 89
imp 2457 89
imp 2438 2458
imp 2459 89
imp 2460 89
imp 362 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
= 117 355
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 353 2474
imp 2475 89
= 230 290
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 288 2481
imp 2482 89
= 230 975
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 974 2488
imp 2489 89
imp 2483 2490
imp 2362 2491
all 2492
all 2493
= 117 2412
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2411 2499
imp 2500 89
imp 2501 89
imp 2494 2502
imp 2503 89
imp 2504 89
imp 2476 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
spec 2467 5 2097
spec 2508 1 2097
* 51 117
s 2513
= 347 2514
imp 2515 89
all 2516
imp 2517 89
* 1 2514
+ 2519 51
= 132 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2518 2525
imp 2526 89
= 420 449
imp 2528 89
all 2529
imp 2530 89
= 420 939
imp 2532 89
all 2533
imp 2534 89
* 51 132
s 2536
= 7 2537
imp 2538 89
all 2539
imp 2540 89
* 1 2537
+ 2542 5
= 230 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2541 2548
imp 2549 89
* 51 17
s 2551
= 7 2552
imp 2553 89
all 2554
imp 2555 89
* 1 2552
+ 2557 5
= 117 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2556 2563
imp 2564 89
imp 2550 2565
imp 2535 2566
spec 2333 0 2097
spec 2567 51 2568
spec 424 230 2097
mp 2531 2569 2570
mp 2527 2571 2097
mp 362 2097 2572
= 5 454
imp 2574 89
* 371 230
s 2576
= 568 2577
imp 2578 89
all 2579
imp 2580 89
* 1 2577
+ 2582 566
= 367 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2581 2588
imp 2589 89
+ 371 1
= 2591 1697
imp 2592 89
all 2593
imp 2594 89
+ 2126 1
= 2596 1815
imp 2597 89
all 2598
imp 2599 89
* 2126 367
s 2601
= 7 2602
imp 2603 89
all 2604
imp 2605 89
* 1 2602
+ 2607 5
= 454 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2606 2613
imp 2614 89
* 2126 132
s 2616
= 7 2617
imp 2618 89
all 2619
imp 2620 89
* 1 2617
+ 2622 5
= 230 2623
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2621 2628
imp 2629 89
imp 2615 2630
imp 2600 2631
* 1 506
imp 1369 2330
imp 2435 2634
all 2635
spec 2636 6 2097
spec 2632 2633 2637
= 391 5
imp 2639 89
all 2640
imp 2641 89
= 2596 6
imp 2643 89
all 2644
imp 2645 89
imp 2642 2646
spec 180 6 2097
spec 2647 454 2648
mp 1532 2649 2097
mp 2595 2638 2650
= 391 565
imp 2652 89
all 2653
imp 2654 89
* 251 367
s 2656
= 7 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 5
= 454 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
= 970 2602
imp 2671 89
all 2672
imp 2673 89
+ 2607 968
= 454 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2674 2680
imp 2681 89
imp 2670 2682
imp 2655 2683
* 371 454
s 2685
= 921 2686
imp 2687 89
all 2688
imp 2689 89
* 1 2686
+ 2691 919
= 506 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2690 2697
imp 2698 89
imp 1369 2699
imp 1692 2700
all 2701
spec 2702 5 2097
spec 2684 1 2703
mp 1532 2704 2097
all 2636
s 918
= 174 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 1402
all 2712
all 2713
= 391 1815
imp 2715 89
all 2716
imp 2717 89
imp 338 2670
imp 2718 2719
imp 2714 2720
s 1795
= 174 2722
imp 2723 89
all 2724
imp 2725 89
* 173 565
s 2727
= 7 2728
imp 2729 89
all 2730
imp 2731 89
* 1 2728
+ 2733 5
= 967 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2732 2739
imp 2740 89
imp 2741 1369
imp 2726 2742
all 2743
all 2744
imp 2330 1369
imp 2435 2746
imp 2745 2747
all 2748
* 173 967
s 2750
= 7 2751
imp 2752 89
all 2753
imp 2754 89
* 1 2751
+ 2756 5
= 918 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2755 2762
imp 2763 89
imp 2764 1401
imp 1259 2765
all 2766
all 2767
imp 1274 1401
imp 1409 2769
imp 2768 2770
all 2771
all 2772
* 173 918
s 2774
= 7 2775
imp 2776 89
all 2777
imp 2778 89
* 1 2775
+ 2780 5
= 1795 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2779 2786
imp 2787 89
= 967 1267
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 1265 2793
imp 2794 89
imp 2788 2795
imp 1259 2796
all 2797
all 2798
= 506 1315
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 1313 2804
imp 2805 89
imp 2806 2741
imp 1409 2807
imp 2799 2808
all 2809
all 2810
all 2811
* 173 1795
s 2813
= 7 2814
imp 2815 89
all 2816
imp 2817 89
* 1 2814
+ 2819 5
= 1899 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2818 2825
imp 2826 89
imp 2827 1274
imp 1259 2828
all 2829
all 2830
imp 1416 2764
imp 1409 2832
imp 2831 2833
all 2834
all 2835
all 2836
all 2837
= 1995 1394
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 1392 2843
imp 2844 89
imp 2845 1274
imp 1259 2846
all 2847
all 2848
= 1795 1267
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 1265 2854
imp 2855 89
imp 1416 2856
imp 1409 2857
imp 2849 2858
all 2859
all 2860
all 2861
all 2862
all 2863
spec 1425 230 2097
spec 2864 132 2865
spec 2838 117 2866
spec 2812 17 2867
spec 2773 939 2868
spec 2749 5 2869
spec 2721 1 2870
mp 2706 2871 2097
mp 2283 2872 2097
mp 297 2873 2097
mp 2330 2705 2874
mp 2590 2651 2875
intro 2876
= 25 506
imp 2878 89
all 2879
imp 2880 89
= 17 1
imp 2882 89
imp 2883 2642
imp 126 2884
spec 215 5 2097
spec 2885 454 2886
= 391 6
imp 2888 89
all 2889
imp 2890 89
imp 2891 126
spec 1079 5 2097
spec 2892 454 2893
mp 2283 2894 2097
mp 2881 2887 2895
mp 2575 2896 2097
mp 1532 2877 2897
mp 580 2097 2898
intro 2899
* 17 967
s 2901
+ 2902 1
s 6
* 2904 132
s 2905
= 2903 2906
imp 2907 89
all 2908
imp 2909 89
* 1 2906
+ 2911 2901
= 230 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2910 2917
imp 2918 89
= 1 17
refl 5
law 2921
subst 2920 5 454 2097 2922
s 1815
* 2924 132
s 2925
= 970 2926
imp 2927 89
all 2928
imp 2929 89
* 1 2926
+ 2931 968
= 230 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2930 2937
imp 2938 89
* 1697 117
s 2940
= 7 2941
imp 2942 89
all 2943
imp 2944 89
* 1 2941
+ 2946 5
= 132 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2945 2952
imp 2953 89
+ 939 1
= 2955 2941
imp 2956 89
all 2957
imp 2958 89
+ 2946 454
= 132 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2959 2965
imp 2966 89
+ 1697 1
* 1815 132
s 2969
= 2968 2970
imp 2971 89
all 2972
imp 2973 89
* 1 2970
+ 2975 506
= 230 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2974 2981
imp 2982 89
= 7 2970
imp 2984 89
all 2985
imp 2986 89
+ 2975 5
= 230 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2987 2993
imp 2994 89
= 454 1
imp 2995 2996
imp 2983 2997
* 1919 230
s 2999
= 174 3000
imp 3001 89
all 3002
imp 3003 89
* 1 3000
+ 3005 17
= 367 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3004 3011
imp 3012 89
= 7 3000
imp 3014 89
all 3015
imp 3016 89
+ 3005 5
= 367 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3017 3023
imp 3024 89
imp 3025 109
imp 3013 3026
all 3027
= 174 2657
imp 3029 89
all 3030
imp 3031 89
+ 2662 17
= 454 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3032 3038
imp 3039 89
imp 2670 109
imp 3040 3041
all 3042
all 3043
= 506 319
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 317 3049
imp 3050 89
= 506 331
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 330 3056
imp 3057 89
imp 3058 109
imp 3051 3059
all 3060
all 3061
all 3062
spec 344 117 2097
spec 3063 17 3064
spec 3044 454 3065
spec 3028 367 3066
spec 2998 1 3067
* 1697 230
s 3069
= 2955 3070
imp 3071 89
all 3072
imp 3073 89
* 1 3070
+ 3075 454
= 367 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3074 3081
imp 3082 89
= 2968 1697
imp 3084 89
all 3085
imp 3086 89
+ 1815 1
= 3088 1815
imp 3089 89
all 3090
imp 3091 89
* 1815 367
s 3093
= 7 3094
imp 3095 89
all 3096
imp 3097 89
* 1 3094
+ 3099 5
= 454 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3098 3105
imp 3106 89
imp 3107 2995
imp 3092 3108
spec 2636 454 2097
spec 3109 367 3110
spec 97 939 2097
mp 3087 3111 3112
mp 3083 3113 2097
mp 2967 3068 3114
= 174 1188
imp 3116 89
all 3117
imp 3118 89
* 1 1188
+ 3120 17
= 230 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
subst 3128 5 454 2097 2097
mp 2954 3115 3129
subst 2939 367 1 3130 2097
subst 2919 454 5 2923 3131
mp 580 2097 3132
intro 3133
mp 2575 2900 3134
intro 3135
dne 3136
intro 3137
intro 3138
gen 3139
gen 3140
mp 2286 2097 3141
mp 2305 3142 2097
intro 3143
mp 2308 2573 3144
intro 3145
mp 2311 2512 3146
intro 3147
mp 2510 2511 3148
intro 3149
intro 3150
mp 2334 2097 2097
intro 3152
intro 3153
mp 2336 2097 3154
intro 3155
dne 3156
mp 2334 3151 3157
intro 3158
mp 2305 2097 2097
intro 3160
intro 3161
mp 2336 2097 3162
intro 3163
dne 3164
mp 2305 3159 3165
intro 3166
mp 2337 3167 2097
mp 2469 2097 3168
intro 3169
gen 3170
mp 2339 2097 3171
intro 3172
dne 3173
mp 2431 2097 3174
intro 3175
gen 3176
mp 2342 2401 3177
intro 3178
dne 3179
intro 3180
mp 1350 2097 2097
intro 3182
intro 3183
mp 1431 2097 3184
intro 3185
dne 3186
mp 1350 3181 3187
intro 3188
mp 1429 2097 2097
intro 3190
intro 3191
mp 1431 2097 3192
intro 3193
dne 3194
mp 1429 3189 3195
intro 3196
mp 1432 2097 2097
intro 3198
intro 3199
mp 1434 2097 3200
intro 3201
dne 3202
mp 1432 3197 3203
intro 3204
mp 362 2097 2097
intro 3206
intro 3207
mp 1434 2097 3208
intro 3209
dne 3210
mp 362 3205 3211
intro 3212
mp 1435 3213 2097
mp 2317 2097 3214
intro 3215
gen 3216
mp 1437 2097 3217
intro 3218
dne 3219
mp 2279 2097 3220
intro 3221
gen 3222
mp 1440 2097 3223
intro 3224
dne 3225
intro 3226
gen 3227
gen 3228
gen 3229
mp 1472 2241 3230
intro 3231
* 251 454
s 3233
= 7 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 5
= 506 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
imp 3247 89
all 3248
imp 1401 89
all 3250
imp 3251 89
= 967 290
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 288 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
all 3262
spec 447 367 2097
spec 3263 230 3264
spec 3252 5 3265
= 174 3234
imp 3267 89
all 3268
imp 3269 89
+ 3239 17
= 506 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
* 228 506
s 3279
= 7 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 5
= 565 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
= 174 1147
imp 3294 89
all 3295
imp 3296 89
* 1 1147
+ 3298 17
= 367 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3297 3304
imp 3305 89
= 7 1147
imp 3307 89
all 3308
imp 3309 89
+ 3298 5
= 367 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3310 3316
imp 3317 89
* 228 367
s 3319
= 174 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 17
= 454 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
= 7 3320
imp 3334 89
all 3335
imp 3336 89
+ 3325 5
= 454 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3337 3343
imp 3344 89
imp 3345 109
imp 3333 3346
* 231 454
s 3348
= 174 3349
imp 3350 89
all 3351
imp 3352 89
* 1 3349
+ 3354 17
= 506 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3353 3360
imp 3361 89
= 7 3349
imp 3363 89
all 3364
imp 3365 89
+ 3354 5
= 506 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3366 3372
imp 3373 89
imp 3374 109
imp 3362 3375
all 3376
* 251 506
s 3378
= 174 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 17
= 565 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
= 7 3379
imp 3393 89
all 3394
imp 3395 89
+ 3384 5
= 565 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3396 3402
imp 3403 89
imp 3404 109
imp 3392 3405
all 3406
all 3407
= 967 319
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 317 3413
imp 3414 89
= 967 331
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 330 3420
imp 3421 89
imp 3422 109
imp 3415 3423
all 3424
all 3425
all 3426
spec 344 230 2097
spec 3427 132 3428
spec 3408 17 3429
spec 3377 1 3430
spec 3347 5 3431
= 391 132
imp 3433 89
all 3434
imp 3435 89
= 229 230
imp 3437 89
all 3438
imp 3439 89
imp 3293 3345
imp 3440 3441
imp 1354 2742
all 3443
spec 3444 17 2097
spec 3442 1 3445
mp 3436 3446 2097
mp 3247 3447 2097
mp 3318 3432 3448
mp 3306 3449 2097
subst 3293 1 5 3450 2097
mp 3278 2097 3451
intro 3452
gen 3453
mp 3249 3266 3454
intro 3455
dne 3456
intro 3457
intro 3458
intro 3459
gen 3460
gen 3461
gen 3462
gen 3463
gen 3464
gen 3465
gen 3466
mp 1426 3232 3467
intro 3468
imp 1135 1095
imp 1061 3470
all 3471
+ 230 17
+ 3473 1
= 3474 5
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
imp 3481 89
imp 1061 3482
imp 3483 89
imp 3484 89
all 3485
+ 367 117
+ 3487 1
= 3488 5
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 1098 3493
imp 3494 89
imp 3495 89
imp 1061 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
spec 1108 118 2097
spec 3501 5 3502
imp 1401 297
imp 505 3504
all 3505
all 3506
imp 3507 89
imp 596 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 1369 1322
imp 1354 3517
all 3518
all 3519
imp 3520 89
all 3521
= 1597 5
imp 3523 89
all 3524
imp 3525 89
= 8 230
imp 3527 89
all 3528
imp 3529 89
imp 3530 1095
imp 1061 3531
all 3532
= 896 5
imp 3534 89
all 3535
imp 3536 89
imp 1401 1322
imp 505 3538
all 3539
all 3540
imp 3541 89
all 3542
imp 3543 89
imp 3537 3544
imp 3533 3545
imp 1061 3546
= 904 5
imp 3548 89
all 3549
imp 3550 89
imp 2741 1322
imp 1259 3552
all 3553
all 3554
imp 3555 89
all 3556
imp 3557 89
imp 3551 3558
imp 1098 3559
imp 1061 3560
all 3561
= 1781 5
imp 3563 89
all 3564
imp 3565 89
= 918 1267
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 1265 3571
imp 3572 89
imp 3573 1322
imp 1259 3574
all 3575
all 3576
imp 3577 89
all 3578
imp 3579 89
imp 3566 3580
imp 1098 3581
imp 1061 3582
all 3583
all 3584
spec 1335 132 2097
spec 3585 117 3586
spec 3562 17 3587
spec 3547 1 3588
mp 1061 3589 2097
mp 3472 3590 2097
= 1597 3473
imp 3592 89
all 3593
imp 3594 89
= 896 3487
imp 3596 89
all 3597
imp 3598 89
imp 3492 3537
imp 3599 3600
= 904 17
imp 3602 89
all 3603
imp 3604 89
imp 113 3551
imp 3605 3606
all 3607
+ 132 5
spec 130 132 2097
spec 3608 3609 3610
spec 3601 1 3611
= 3609 3609
spec 3593 5 2097
refl 3609
law 3615
mp 3613 3614 3616
intro 3617
mp 3595 3612 3618
mp 3478 3619 2097
mp 3526 3591 3620
= 938 1537
imp 3622 89
all 3623
imp 3624 89
+ 1542 230
= 17 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3625 3631
imp 3632 89
imp 2741 297
imp 1532 3634
all 3635
all 3636
imp 3637 89
imp 3633 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
* 231 117
s 3647
= 229 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 132
= 5 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
= 132 2323
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 2321 3666
imp 3667 89
= 117 2323
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 2321 3673
imp 3674 89
imp 3668 3675
imp 505 3676
all 3677
all 3678
imp 3679 89
imp 3661 3680
imp 3681 89
imp 3682 89
all 3683
imp 3530 1179
imp 1061 3685
all 3686
= 8 367
imp 3688 89
all 3689
imp 3690 89
imp 3691 1245
imp 1061 3692
all 3693
* 449 132
s 3695
= 174 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 17
= 5 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
= 230 1267
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 1265 3714
imp 3715 89
imp 3716 1281
imp 1532 3717
all 3718
all 3719
imp 3720 89
imp 3709 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 1091 3726
imp 3694 3727
imp 1241 3728
imp 1091 1139
imp 1061 3730
all 3731
= 5 3299
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3297 3737
imp 3738 89
= 367 1362
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 1360 3744
imp 3745 89
= 117 1362
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 1360 3751
imp 3752 89
imp 3746 3753
imp 1259 3754
all 3755
all 3756
imp 3757 89
imp 3739 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 1135 3763
imp 3732 3764
imp 1131 3765
all 3766
spec 1297 1 2097
spec 1296 5 3768
spec 3767 117 3769
spec 3729 17 3770
mp 1057 3771 2097
mp 3687 3772 2097
= 3488 17
imp 3774 89
all 3775
imp 3776 89
= 118 3487
imp 3778 89
all 3779
imp 3780 89
+ 454 132
= 133 3782
imp 3783 89
all 3784
imp 3785 89
+ 3782 1
= 3787 5
imp 3788 89
all 3789
imp 3790 89
imp 3791 1307
imp 3786 3792
= 1597 17
imp 3794 89
all 3795
imp 3796 89
imp 113 3526
imp 3797 3798
all 3799
spec 130 17 2097
spec 3800 3473 3801
spec 3793 5 3802
+ 17 230
= 3804 3473
spec 3779 230 2097
+ 1 117
= 118 3807
spec 15 17 2097
spec 3808 230 3809
mp 3805 3806 3810
intro 3811
mp 3781 3803 3812
mp 3777 3813 2097
mp 122 3773 3814
= 1696 941
imp 3816 89
all 3817
imp 3818 89
+ 946 367
= 17 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3819 3825
imp 3826 89
imp 2764 297
imp 917 3828
all 3829
all 3830
imp 3831 89
imp 3827 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
spec 3838 1 2097
imp 1401 3675
imp 505 3842
all 3843
all 3844
imp 3845 89
imp 3661 3846
imp 3847 89
spec 3641 17 2097
mp 3661 2097 2097
= 391 506
imp 3851 89
all 3852
imp 3853 89
= 230 2663
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 2661 3859
imp 3860 89
= 132 2663
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 2661 3866
imp 3867 89
imp 3861 3868
imp 3854 3869
= 230 1362
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 1360 3875
imp 3876 89
imp 3746 3877
imp 917 3878
all 3879
spec 3880 5 2097
spec 3870 1 3881
mp 505 3882 2097
* 251 565
s 3884
= 7 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 5
= 967 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
imp 3898 3861
imp 3854 3899
imp 2764 3746
imp 917 3901
all 3902
spec 3903 5 2097
spec 3900 1 3904
mp 505 3905 2097
mp 1401 3906 2097
mp 3668 3883 3907
intro 3908
intro 3909
gen 3910
gen 3911
mp 3845 3850 3912
intro 3913
mp 3848 3849 3914
intro 3915
mp 3643 3841 3916
intro 3917
intro 3918
mp 3679 2097 2097
intro 3920
intro 3921
mp 3681 2097 3922
intro 3923
dne 3924
mp 3679 3919 3925
intro 3926
intro 3850
intro 3928
mp 3681 2097 3929
intro 3930
dne 3931
mp 3661 3927 3932
intro 3933
mp 3682 3934 2097
mp 3840 2097 3935
intro 3936
gen 3937
mp 3684 3815 3938
intro 3939
dne 3940
mp 3646 2097 3941
intro 3942
gen 3943
mp 3522 3621 3944
intro 3945
dne 3946
intro 3947
mp 3478 2097 2097
intro 3949
intro 3950
mp 3480 2097 3951
intro 3952
dne 3953
mp 3478 3948 3954
intro 3955
mp 3472 2097 2097
intro 3957
intro 3958
mp 3480 2097 3959
intro 3960
dne 3961
mp 3472 3956 3962
intro 3963
mp 3481 2097 2097
intro 3965
intro 3966
mp 3483 2097 3967
intro 3968
dne 3969
mp 3481 3964 3970
intro 3971
mp 1061 2097 2097
intro 3973
intro 3974
mp 3483 2097 3975
intro 3976
dne 3977
mp 1061 3972 3978
intro 3979
mp 3484 3980 2097
mp 3516 2097 3981
intro 3982
gen 3983
mp 3486 3503 3984
intro 3985
dne 3986
gen 3987
gen 3988
gen 3989
gen 3990
mp 1386 3469 3991
intro 3992
= 174 132
imp 3994 89
all 3995
imp 3996 89
imp 1369 3675
imp 3997 3998
all 3999
all 4000
imp 4001 89
all 4002
imp 4003 89
imp 1091 4004
all 4005
= 25 17
imp 4007 89
all 4008
imp 4009 89
spec 4005 5 2097
spec 97 5 2097
mp 4010 4011 4012
intro 4013
= 174 228
imp 4015 89
all 4016
imp 4017 89
imp 4018 3998
all 4019
all 4020
imp 4021 89
all 4022
imp 4023 89
imp 1186 4024
imp 4005 4025
all 4026
= 2 17
imp 4028 89
all 4029
imp 4030 89
imp 366 1323
all 4032
all 4033
imp 4034 89
all 4035
imp 4036 89
imp 4031 4037
ind 4005
= 0 290
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 288 4044
imp 4045 89
imp 2330 4046
imp 366 4047
all 4048
all 4049
spec 4035 0 2097
= 174 17
imp 4052 89
all 4053
imp 4054 89
spec 186 5 2097
= 391 0
imp 4057 89
all 4058
imp 4059 89
imp 102 2642
imp 4060 4061
= 229 17
imp 4063 89
all 4064
imp 4065 89
= 229 5
imp 4067 89
all 4068
imp 4069 89
imp 113 4070
imp 4066 4071
all 4072
spec 130 6 2097
spec 4073 0 4074
spec 4062 5 4075
mp 366 4076 2097
spec 102 5 2097
mp 4031 4077 4078
mp 4055 4056 4079
intro 4080
dne 4081
intro 4082
intro 4083
gen 4084
gen 4085
mp 4050 4051 4086
intro 4087
intro 4088
mp 4038 4039 4089
mp 1091 2097 2097
imp 1401 1281
imp 2122 4092
all 4093
all 4094
imp 4095 89
all 4096
imp 4097 89
imp 2670 89
all 4099
imp 1369 89
all 4101
imp 4102 89
= 565 290
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 288 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
all 4113
spec 447 230 2097
spec 4114 132 4115
spec 4103 5 4116
imp 2741 3753
imp 453 4118
all 4119
all 4120
imp 4121 89
all 4122
imp 4123 89
* 228 230
s 4125
= 174 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 17
= 5 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
imp 3877 3753
imp 1354 4140
all 4141
all 4142
imp 4143 89
imp 4139 4144
imp 4145 89
imp 4146 89
all 4147
= 59 367
imp 4149 89
all 4150
imp 4151 89
imp 3530 4152
imp 1061 4153
all 4154
* 231 367
s 4156
= 174 4157
imp 4158 89
all 4159
imp 4160 89
* 1 4157
+ 4162 17
= 5 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4161 4168
imp 4169 89
= 367 1394
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 1392 4175
imp 4176 89
= 117 1394
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 1392 4182
imp 4183 89
imp 4177 4184
imp 505 4185
all 4186
all 4187
imp 4188 89
imp 4170 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 3530 4194
imp 4155 4195
imp 1593 4196
= 59 454
imp 4198 89
all 4199
imp 4200 89
imp 1091 4201
imp 1061 4202
all 4203
= 5 3271
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 3270 4209
imp 4210 89
= 454 2734
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
imp 2732 4216
imp 4217 89
= 117 2734
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 2732 4223
imp 4224 89
imp 4218 4225
imp 1259 4226
all 4227
all 4228
imp 4229 89
imp 4211 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 3691 4235
imp 4204 4236
imp 1610 4237
all 4238
= 506 1267
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 1265 4244
imp 4245 89
imp 4246 1281
imp 1259 4247
all 4248
all 4249
imp 4250 89
imp 1255 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 1091 4256
imp 1248 4257
imp 1241 4258
all 4259
all 4260
spec 1297 5 2097
spec 4261 117 4262
spec 4239 17 4263
spec 4197 1 4264
mp 1131 4265 2097
= 8 454
imp 4267 89
all 4268
imp 4269 89
imp 4270 4152
imp 1061 4271
spec 4272 1 2097
mp 1061 4273 2097
= 133 367
imp 4275 89
all 4276
imp 4277 89
= 25 230
imp 4279 89
all 4280
imp 4281 89
imp 3526 113
imp 4282 4283
spec 130 1 2097
spec 129 117 4285
spec 4284 230 4286
mp 1135 4287 2097
mp 4278 4288 2097
mp 3691 4274 4289
intro 4290
intro 4291
gen 4292
mp 1142 4266 4293
= 904 132
imp 4295 89
all 4296
imp 4297 89
imp 3566 113
imp 2881 4299
spec 129 367 4285
spec 4300 117 4301
* 228 454
s 4303
= 7 4304
imp 4305 89
all 4306
imp 4307 89
* 1 4304
+ 4309 5
= 506 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4308 4315
imp 4316 89
= 8 506
imp 4318 89
all 4319
imp 4320 89
imp 4317 4321
= 8 565
imp 4323 89
all 4324
imp 4325 89
imp 1401 4326
all 4327
= 8 967
imp 4329 89
all 4330
imp 4331 89
imp 3259 4332
all 4333
all 4334
spec 1302 367 2097
spec 4335 230 4336
spec 4328 17 4337
spec 4322 1 4338
mp 2670 4339 2097
mp 4270 4302 4340
mp 4298 4341 2097
mp 1135 4294 4342
imp 2764 4184
imp 2245 4344
all 4345
all 4346
imp 4347 89
all 4348
imp 4349 89
spec 4348 1 2097
= 5 230
imp 4352 89
= 391 454
imp 4354 89
all 4355
imp 4356 89
= 367 3397
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 3396 4362
imp 4363 89
= 132 3397
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 3396 4369
imp 4370 89
imp 4364 4371
imp 4357 4372
= 230 2734
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 2732 4378
imp 4379 89
imp 4218 4380
imp 1532 4381
all 4382
spec 4383 5 2097
spec 4373 1 4384
mp 1354 4385 2097
* 251 967
s 4387
= 7 4388
imp 4389 89
all 4390
imp 4391 89
* 1 4388
+ 4393 5
= 918 4394
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
imp 4392 4399
imp 4400 89
imp 4401 4364
imp 4357 4402
imp 2788 4218
imp 1532 4404
all 4405
spec 4406 5 2097
spec 4403 1 4407
mp 1354 4408 2097
mp 2741 4409 2097
mp 3877 4386 4410
intro 4411
= 25 367
imp 4413 89
all 4414
imp 4415 89
spec 2885 230 2886
spec 2892 230 2893
mp 453 4418 2097
mp 4416 4417 4419
mp 4353 4420 2097
mp 1354 4412 4421
mp 3753 2097 4422
intro 4423
* 6 506
s 4425
= 174 4426
imp 4427 89
all 4428
imp 4429 89
* 1 4426
+ 4431 17
= 132 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4430 4437
imp 4438 89
subst 2920 5 230 2097 2922
* 449 565
s 4441
= 7 4442
imp 4443 89
all 4444
imp 4445 89
* 1 4442
+ 4447 5
= 967 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 4446 4453
imp 4454 89
* 939 506
s 4456
= 7 4457
imp 4458 89
all 4459
imp 4460 89
* 1 4457
+ 4462 5
= 132 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4461 4468
imp 4469 89
= 229 4442
imp 4471 89
all 4472
imp 4473 89
+ 4447 132
= 967 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4474 4480
imp 4481 89
* 939 967
s 4483
= 938 4484
imp 4485 89
all 4486
imp 4487 89
* 1 4484
+ 4489 230
= 918 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4488 4495
imp 4496 89
= 7 4484
imp 4498 89
all 4499
imp 4500 89
+ 4489 5
= 918 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4501 4507
imp 4508 89
= 132 1
imp 4509 4510
imp 4497 4511
* 1697 918
s 4513
= 174 4514
imp 4515 89
all 4516
imp 4517 89
* 1 4514
+ 4519 17
= 1795 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4518 4525
imp 4526 89
= 7 4514
imp 4528 89
all 4529
imp 4530 89
+ 4519 5
= 1795 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4531 4537
imp 4538 89
imp 4539 109
imp 4527 4540
all 4541
* 251 1795
s 4543
= 174 4544
imp 4545 89
all 4546
imp 4547 89
* 1 4544
+ 4549 17
= 1899 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4548 4555
imp 4556 89
= 7 4544
imp 4558 89
all 4559
imp 4560 89
+ 4549 5
= 1899 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4561 4567
imp 4568 89
imp 4569 109
imp 4557 4570
all 4571
all 4572
= 1995 319
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 317 4578
imp 4579 89
= 1995 331
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 330 4585
imp 4586 89
imp 4587 109
imp 4580 4588
all 4589
all 4590
all 4591
spec 344 565 2097
spec 4592 506 4593
spec 4573 230 4594
spec 4542 117 4595
spec 4512 1 4596
mp 4482 4597 2097
mp 4455 4598 2097
subst 4470 117 1 4599 2097
intro 4600
* 6 967
s 4602
= 174 4603
imp 4604 89
all 4605
imp 4606 89
* 1 4603
+ 4608 17
= 918 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4607 4614
imp 4615 89
= 1 367
refl 230
law 4618
subst 4617 230 5 4440 4619
subst 4616 5 230 4620 2097
mp 4455 4601 4621
subst 4439 230 5 4440 4622
mp 3753 2097 4623
intro 4624
mp 4353 4424 4625
intro 4626
dne 4627
intro 4628
intro 4629
gen 4630
gen 4631
mp 4121 4351 4632
intro 4633
intro 4634
mp 4143 2097 2097
intro 4636
intro 4637
mp 4145 2097 4638
intro 4639
dne 4640
mp 4143 4635 4641
intro 4642
mp 4139 2097 2097
intro 4644
intro 4645
mp 4145 2097 4646
intro 4647
dne 4648
mp 4139 4643 4649
intro 4650
mp 4146 4651 2097
mp 4350 2097 4652
intro 4653
gen 4654
mp 4148 4343 4655
intro 4656
dne 4657
mp 4124 2097 4658
intro 4659
gen 4660
mp 4100 4117 4661
intro 4662
dne 4663
mp 4098 2097 4664
intro 4665
gen 4666
mp 4003 4091 4667
intro 4668
dne 4669
intro 4670
= 25 173
imp 4672 89
all 4673
imp 4674 89
imp 191 113
imp 4675 4676
spec 129 198 4285
spec 4677 17 4678
spec 107 1 2097
mp 107 4679 4680
mp 1186 4681 2097
mp 1091 4671 4682
intro 4683
intro 4684
gen 4685
mp 4027 4090 4686
mp 4006 4014 4687
intro 4688
intro 4689
intro 4690
gen 4691
gen 4692
gen 4693
gen 4694
mp 1336 3993 4695
intro 4696
mp 294 2097 2097
intro 4698
intro 4699
mp 296 2097 4700
intro 4701
dne 4702
+ 5 289
= 4704 132
spec 4280 289 2097
* 5 313
+ 17 4707
= 4708 1
= 1 230
refl 132
law 4711
subst 4710 132 290 2097 4712
= 25 42
spec 15 5 2097
spec 4714 289 4715
subst 4709 290 132 4713 4716
mp 4705 4706 4717
intro 4718
mp 4282 2097 4719
intro 4720
gen 4721
mp 293 4703 4722
intro 4723
dne 4724
intro 4725
gen 4726
gen 4727
gen 4728
gen 4729
mp 1303 4697 4730
intro 4731
= 7 132
imp 4733 89
all 4734
imp 4735 89
* 6 230
s 4737
* 4738 1
* 4126 17
s 4740
= 4739 4741
imp 4742 89
all 4743
imp 4744 89
imp 4736 4745
all 4746
imp 4747 89
all 4748
imp 209 1139
imp 1061 4750
all 4751
* 6 367
s 4753
* 4754 1
* 2657 17
s 4756
= 4755 4757
imp 4758 89
all 4759
imp 4760 89
imp 1186 4761
all 4762
imp 4763 89
all 4764
imp 4765 89
imp 4752 4766
imp 1131 4767
spec 1203 17 2097
spec 4768 5 4769
mp 1241 4770 2097
mp 1248 4771 2097
= 391 4126
imp 4773 89
all 4774
imp 4775 89
+ 4131 117
= 5 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 1369 3753
imp 1354 4785
all 4786
all 4787
imp 4788 89
imp 4784 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
* 313 5
s 4795
* 312 230
+ 4797 17
* 4796 4798
+ 230 4799
= 4800 319
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 317 4805
imp 4806 89
* 4157 117
s 4808
* 4156 454
+ 4810 132
* 4809 4811
+ 454 4812
= 4813 1267
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 1265 4818
imp 4819 89
imp 1274 4820
imp 1259 4821
all 4822
all 4823
imp 4824 89
imp 4807 4825
imp 4826 89
s 298
* 283 132
+ 4829 5
* 4828 4830
+ 132 4831
spec 4792 4832 2097
= 25 312
imp 4834 89
all 4835
imp 4836 89
imp 126 2891
spec 180 5 2097
spec 4838 283 4839
= 133 312
imp 4841 89
all 4842
imp 4843 89
= 118 230
imp 4845 89
all 4846
imp 4847 89
imp 3526 126
imp 4848 4849
imp 113 1307
imp 1760 4851
all 4852
spec 130 5 2097
spec 4853 117 4854
spec 4850 283 4855
mp 1755 4856 2097
+ 2536 1
= 4858 312
imp 4859 89
all 4860
imp 4861 89
= 133 2536
imp 4863 89
all 4864
imp 4865 89
* 51 230
= 1597 4867
imp 4868 89
all 4869
imp 4870 89
+ 4867 1
= 4872 5
imp 4873 89
all 4874
imp 4875 89
imp 4876 3526
imp 4871 4877
= 896 17
imp 4879 89
all 4880
imp 4881 89
imp 113 3537
imp 4882 4883
all 4884
spec 130 117 2097
spec 4885 2513 4886
spec 4878 283 4887
= 117 2513
imp 4510 3526
spec 115 117 2097
spec 4890 2513 4891
= 1 2536
spec 56 117 2097
refl 2513
law 4895
subst 4893 2513 117 4894 4896
mp 4889 4892 4897
mp 4866 4888 4898
= 133 132
imp 4900 89
all 4901
imp 4902 89
= 420 251
imp 4904 89
all 4905
imp 4906 89
= 420 228
imp 4908 89
all 4909
imp 4910 89
= 4872 236
imp 4912 89
all 4913
imp 4914 89
imp 3526 4915
imp 4911 4916
= 420 231
imp 4918 89
all 4919
imp 4920 89
+ 2551 1
= 4922 526
imp 4923 89
all 4924
imp 4925 89
imp 113 4926
imp 4921 4927
all 4928
= 4922 153
imp 4930 89
all 4931
imp 4932 89
imp 113 4933
imp 1241 4934
all 4935
all 4936
spec 162 51 2097
spec 4937 173 4938
spec 4929 117 4939
spec 4917 117 4940
spec 424 17 2097
mp 4907 4941 4942
spec 97 117 2097
mp 4903 4943 4944
mp 4862 4899 4945
mp 4844 4857 4946
mp 4837 4840 4947
mp 317 2097 4948
* 1 4830
+ 4950 132
* 4951 284
+ 4952 5
= 4832 4953
spec 4802 4951 2097
s 1218
* 4956 4798
+ 230 4957
* 1 4798
+ 4959 230
* 4960 313
+ 4961 17
= 4958 4962
* 4126 1
s 4964
* 4125 367
+ 4966 5
* 4965 4967
+ 367 4968
* 1 4967
+ 4970 367
* 4971 4126
+ 4972 5
= 4969 4973
all 4974
* 4157 1
s 4976
* 4156 17
+ 4978 5
* 4977 4979
+ 17 4980
* 1 4979
+ 4982 17
* 4983 4157
+ 4984 5
= 4981 4985
all 4986
all 4987
spec 1216 283 2097
spec 4988 132 4989
spec 4975 5 4990
spec 4963 1 4991
mp 4954 4955 4992
intro 4993
mp 4804 4949 4994
intro 4995
mp 4807 2097 4996
* 1261 1
= 4998 4812
imp 4999 89
all 5000
imp 5001 89
* 3234 1
= 5003 5
imp 5004 89
all 5005
imp 5006 89
+ 506 5
= 5008 3271
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 3270 5013
imp 5014 89
imp 5007 5015
imp 3278 5016
+ 4966 117
* 4741 5018
= 174 3280
imp 5020 89
all 5021
imp 5022 89
+ 3285 17
= 565 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5023 5029
imp 5030 89
* 3280 1
= 5032 5
imp 5033 89
all 5034
imp 5035 89
+ 565 5
= 5037 5024
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5023 5042
imp 5043 89
imp 5036 5044
imp 5031 5045
all 5046
= 174 3885
imp 5048 89
all 5049
imp 5050 89
+ 3890 17
= 967 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5051 5057
imp 5058 89
* 3885 1
= 5060 5
imp 5061 89
all 5062
imp 5063 89
+ 967 5
= 5065 5052
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5051 5070
imp 5071 89
imp 5064 5072
imp 5059 5073
all 5074
all 5075
= 918 319
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 317 5081
imp 5082 89
+ 918 5
= 5084 319
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 317 5089
imp 5090 89
imp 1222 5091
imp 5083 5092
all 5093
all 5094
all 5095
spec 1236 367 2097
spec 5096 230 5097
spec 5076 5 5098
spec 5047 1 5099
spec 5017 5019 5100
mp 1274 5101 2097
= 4998 4809
imp 5103 89
all 5104
imp 5105 89
* 449 454
s 5107
* 5108 132
s 5109
= 5003 5110
imp 5111 89
all 5112
imp 5113 89
* 5110 5
= 5003 5115
imp 5116 89
all 5117
imp 5118 89
imp 5114 5119
= 5032 17
imp 5121 89
all 5122
imp 5123 89
= 5032 69
imp 5125 89
all 5126
imp 5127 89
imp 5124 5128
all 5129
spec 1076 4738 2097
spec 5130 4741 5131
spec 5120 5018 5132
= 7 367
imp 5134 89
all 5135
imp 5136 89
* 6 454
s 5138
* 5139 1
= 5140 5110
imp 5141 89
all 5142
imp 5143 89
imp 5137 5144
spec 5145 5 2097
mp 1259 5146 2097
mp 5106 5133 5147
mp 5002 5102 5148
intro 5149
intro 5150
gen 5151
gen 5152
mp 4824 4997 5153
intro 5154
mp 4827 4833 5155
intro 5156
mp 4794 2097 5157
intro 5158
gen 5159
mp 4749 4772 5160
intro 5161
dne 5162
intro 5163
intro 5164
intro 5165
gen 5166
gen 5167
gen 5168
gen 5169
mp 1298 4732 5170
intro 5171
mp 317 2097 2097
intro 5173
intro 5174
mp 325 2097 5175
intro 5176
dne 5177
mp 317 2097 5178
mp 323 2097 2097
intro 5180
intro 5181
mp 325 2097 5182
intro 5183
dne 5184
+ 367 17
= 5186 4777
imp 5187 89
all 5188
imp 5189 89
= 4964 17
imp 5191 89
all 5192
+ 454 117
+ 4162 132
= 5194 5195
imp 5196 89
all 5197
imp 5198 89
* 8 4126
+ 5200 117
= 5186 5201
spec 5197 8 2097
* 18 4157
+ 5204 132
= 3807 5205
* 5 4126
+ 5207 117
= 1 454
refl 367
law 5210
subst 5209 367 5208 2097 5211
* 17 4157
+ 5213 132
+ 5214 1
= 5215 5205
= 1 117
* 4157 5
= 1 5218
refl 4964
law 5220
subst 5219 4964 17 2097 5221
refl 17
law 5223
subst 5217 17 4964 5222 5224
+ 5214 5218
= 5226 1
* 132 230
* 1 5228
* 1 230
* 5 5228
+ 1022 117
+ 5231 5232
+ 5 5233
+ 5230 5234
+ 5229 5235
+ 1 5236
= 1 5205
= 5205 1
+ 5231 1022
+ 5 5240
+ 5230 5241
+ 5229 5242
+ 1 5243
+ 5244 117
* 230 367
* 5 5246
* 17 5246
* 17 367
+ 5248 5249
+ 17 5250
+ 368 5251
+ 5247 5252
+ 5 5253
+ 5254 132
= 5255 1
+ 5243 117
+ 1 5257
+ 5253 132
+ 5 5259
= 5260 8
= 5259 1
+ 5242 117
+ 5229 5263
+ 5252 132
+ 5247 5265
+ 5247 1
= 5266 5267
= 5265 1
+ 5241 117
+ 5230 5270
+ 5251 132
+ 368 5272
+ 368 1
= 5273 5274
= 5272 1
+ 5240 117
+ 5 5277
+ 5250 132
+ 17 5279
= 5280 25
+ 5250 1
+ 5249 1
+ 5248 5283
= 5282 5284
* 367 454
* 117 5286
+ 5287 5
+ 5288 1
+ 5287 8
= 5289 5290
all 5291
spec 23 5231 2097
spec 5292 1022 5293
spec 5285 117 5294
refl 5278
law 5296
subst 5281 5277 5233 5295 5297
+ 5251 1
+ 17 5282
= 5299 5300
+ 117 8
= 164 5302
all 5303
spec 23 5 2097
spec 5304 5240 5305
spec 5301 117 5306
subst 5276 5278 5234 5298 5307
refl 5271
law 5309
subst 5275 5270 5234 5308 5310
+ 5252 1
+ 368 5299
= 5312 5313
* 17 454
+ 5315 5
+ 5316 1
+ 5315 8
= 5317 5318
all 5319
spec 23 5230 2097
spec 5320 5241 5321
spec 5314 117 5322
subst 5269 5271 5235 5311 5323
refl 5264
law 5325
subst 5268 5263 5235 5324 5326
+ 5253 1
+ 5247 5312
= 5328 5329
* 17 5286
+ 5331 5
+ 5332 1
+ 5331 8
= 5333 5334
all 5335
spec 23 5229 2097
spec 5336 5242 5337
spec 5330 117 5338
subst 5262 5264 5236 5327 5339
refl 5258
law 5341
subst 5261 5257 5236 5340 5342
+ 5254 1
+ 5 5328
= 5344 5345
spec 23 1 2097
spec 22 5243 5347
spec 5346 117 5348
subst 5256 5258 5237 5343 5349
+ 1 132
= 5205 5351
= 5204 1
+ 5228 230
+ 51 5354
* 13 5355
+ 5 17
+ 5246 367
+ 51 5358
* 5357 5359
= 5360 1
+ 5229 5230
+ 1 5362
+ 5363 5241
+ 5247 368
+ 5 5365
+ 5366 5251
= 5367 1
+ 5362 5241
+ 1 5369
+ 5365 5251
+ 5 5371
= 5372 8
+ 5365 1
+ 5247 5274
= 5374 5375
spec 5336 5230 5337
spec 5376 5241 5377
refl 5370
law 5379
subst 5373 5369 5243 5378 5380
+ 5366 1
+ 5 5374
= 5382 5383
spec 22 5362 5347
spec 5384 5241 5385
subst 5368 5370 5244 5381 5386
* 1 5355
* 5 5355
+ 5388 5389
* 5 5359
* 17 5359
+ 5391 5392
= 5393 1
+ 5363 5389
+ 5366 5392
= 5396 5382
= 5392 1
* 5 5354
+ 1473 5399
* 17 51
* 17 5358
+ 5401 5402
= 5403 1
+ 5 5399
+ 17 5402
= 5406 25
+ 5246 1
* 17 5408
+ 5248 70
= 5409 5410
* 117 8
+ 153 623
= 5412 5413
all 5414
spec 74 5 2097
spec 5415 5228 5416
spec 5411 230 5417
refl 5405
law 5419
subst 5407 5399 5240 5418 5420
+ 1 5402
= 5403 5422
spec 53 5 2097
refl 5400
law 5425
subst 5423 1473 5 5424 5426
subst 5404 5405 5241 5421 5427
* 17 420
+ 5401 70
= 5429 5430
spec 5415 51 5416
spec 5431 5354 5432
subst 5398 5400 5241 5428 5433
refl 5395
law 5435
subst 5397 5389 5241 5434 5436
+ 1 5392
= 5393 5438
= 5391 1
* 1 5354
+ 52 5441
* 5 5358
+ 1473 5443
= 5444 1
+ 1 5441
+ 5 5443
= 5447 8
* 5 5408
+ 5247 59
= 5449 5450
spec 74 1 2097
spec 73 5228 5452
spec 5451 230 5453
refl 5446
law 5455
subst 5448 5441 5362 5454 5456
+ 1 5443
= 5444 5458
spec 53 1 2097
refl 5442
law 5461
subst 5459 52 1 5460 5462
subst 5445 5446 5363 5457 5463
* 5 420
+ 1473 59
= 5465 5466
spec 73 51 5452
spec 5467 5354 5468
subst 5440 5442 5363 5464 5469
refl 5390
law 5471
subst 5439 5388 5363 5470 5472
subst 5394 5395 5364 5437 5473
* 5357 1
+ 59 70
= 5475 5476
spec 80 1 2097
spec 79 5 5478
spec 5477 5355 5479
subst 5361 5390 5364 5474 5480
subst 5361 5364 5244 5387 5481
* 13 4126
* 5357 4157
= 5484 5475
= 4157 1
+ 5354 51
+ 5358 51
= 5488 1
+ 5228 1778
+ 5246 420
+ 51 5408
= 5491 5492
+ 5286 8
+ 5286 1
+ 5 5495
= 5494 5496
all 5497
spec 34 5228 2097
spec 5498 51 5499
spec 5493 230 5500
+ 230 51
+ 5228 5502
+ 367 51
+ 5246 5504
= 5505 5408
+ 1 367
= 896 5507
spec 15 230 2097
spec 5508 51 5509
refl 5503
law 5511
subst 5506 5502 1778 5510 5512
+ 5358 1
+ 5246 896
= 5514 5515
+ 5286 5
+ 5517 1
= 5518 5494
all 5519
spec 23 5228 2097
spec 5520 230 5521
spec 5516 51 5522
subst 5489 5503 5490 5513 5523
subst 5489 5490 5355 5501 5524
s 5354
= 1 5488
+ 5354 0
s 5528
+ 5358 0
s 5530
= 5531 198
add0 5354
law 5533
refl 5529
law 5535
subst 5532 5528 5354 5534 5536
addS 5354 0
law 5538
subst 5489 5529 5526 5537 5539
refl 5487
law 5541
subst 5527 5487 5526 5540 5542
= 4157 198
= 4156 1
* 1677 230
* 1778 367
= 5547 1
+ 230 5228
spec 5508 5228 5509
+ 4867 5228
* 51 367
+ 5552 5246
+ 1 5246
= 5553 5554
spec 56 230 2097
refl 5551
law 5557
subst 5555 4867 230 5556 5558
* 1778 1
+ 55 666
= 5560 5561
+ 51 5
* 5563 1
+ 55 59
= 5564 5565
all 5566
spec 80 51 2097
spec 5567 132 5568
spec 5562 230 5569
subst 5548 5551 5549 5559 5570
subst 5548 5549 5354 5550 5571
* 1 367
= 4156 5573
= 231 1
+ 132 51
+ 1 230
= 1597 5577
spec 15 132 2097
spec 5578 51 5579
= 1 5502
= 5502 1
+ 132 0
s 5583
+ 230 0
s 5585
= 5586 198
add0 132
law 5588
refl 5584
law 5590
subst 5587 5583 132 5589 5591
addS 132 0
law 5593
subst 5582 5584 228 5592 5594
refl 5576
law 5596
subst 5581 5576 228 5595 5597
subst 5575 5576 1677 5580 5598
refl 4125
law 5600
subst 5574 228 1677 5599 5601
subst 5545 5546 5354 5572 5602
refl 4126
law 5604
subst 5544 4125 5354 5603 5605
subst 5486 5526 5487 5543 5606
subst 5486 5487 5355 5525 5607
refl 5483
law 5609
subst 5485 4126 5355 5608 5610
= 5204 4162
spec 4714 1 4715
refl 5200
law 5614
subst 5612 8 13 5613 5615
subst 5353 5483 5356 5611 5616
subst 5353 5356 5244 5482 5617
refl 5201
law 5619
subst 5352 5200 5244 5618 5620
subst 5239 5245 5237 5350 5621
subst 5238 5201 5237 5622 5620
+ 5234 5363
+ 5249 132
+ 5248 5625
+ 17 5626
+ 5627 5366
= 5628 1
+ 5230 5233
+ 5229 5630
+ 1 5631
+ 5 5632
+ 368 5626
+ 5247 5634
+ 5 5635
+ 17 5636
= 5637 1
+ 5 5631
+ 1 5639
+ 17 5635
+ 5 5641
= 5642 8
= 5641 1
+ 5 5630
+ 5229 5645
+ 17 5634
+ 5247 5647
= 5648 5267
+ 17 5274
+ 368 25
= 5650 5651
+ 5 118
= 5302 5653
all 5654
spec 34 5 2097
spec 5655 5230 5656
spec 5652 5233 5657
refl 5646
law 5659
subst 5649 5645 5235 5658 5660
+ 17 5267
+ 5247 25
= 5662 5663
spec 5655 5229 5656
spec 5664 5630 5665
subst 5644 5646 5236 5661 5666
refl 5640
law 5668
subst 5643 5639 5236 5667 5669
spec 5655 1 5656
spec 32 5631 5671
subst 5638 5640 5237 5670 5672
+ 5233 5363
+ 5 5674
+ 5626 5366
+ 17 5676
= 5677 25
= 5676 1
+ 5230 5232
+ 5229 5680
+ 1 5681
+ 5231 5682
+ 368 5625
+ 5247 5684
+ 5 5685
+ 5248 5686
= 5687 1
+ 5231 5681
+ 1 5689
+ 5248 5685
+ 5 5691
= 5692 8
= 5691 1
+ 5231 5680
+ 5229 5695
+ 5248 5684
+ 5247 5697
= 5698 5267
+ 5248 5274
+ 5248 1
+ 368 5701
= 5700 5702
+ 5287 1
+ 5 5704
= 5290 5705
all 5706
spec 34 5231 2097
spec 5707 5230 5708
spec 5703 5232 5709
refl 5696
law 5711
subst 5699 5695 5630 5710 5712
+ 5248 5267
+ 5247 5701
= 5714 5715
spec 5707 5229 5708
spec 5716 5680 5717
subst 5694 5696 5631 5713 5718
refl 5690
law 5720
subst 5693 5689 5631 5719 5721
+ 5248 8
+ 5 5701
= 5723 5724
spec 5707 1 5708
spec 5725 5681 5726
subst 5688 5690 5632 5722 5727
+ 5232 5363
+ 5231 5729
+ 5625 5366
+ 5248 5731
= 5732 5701
= 5731 1
+ 5230 117
+ 5229 5735
+ 1 5736
+ 1022 5737
+ 368 132
+ 5247 5739
+ 5 5740
+ 5249 5741
= 5742 1
+ 1022 5736
+ 1 5744
+ 5249 5740
+ 5 5746
= 5747 8
= 5746 1
+ 1022 5735
+ 5229 5750
+ 5249 5739
+ 5247 5752
= 5753 5267
+ 5249 5274
+ 368 5283
= 5755 5756
* 117 454
+ 5758 8
+ 5758 1
+ 5 5760
= 5759 5761
all 5762
spec 34 1022 2097
spec 5763 5230 5764
spec 5757 117 5765
refl 5751
law 5767
subst 5754 5750 5680 5766 5768
+ 5249 5267
+ 5247 5283
= 5770 5771
spec 5763 5229 5764
spec 5772 5735 5773
subst 5749 5751 5681 5769 5774
refl 5745
law 5776
subst 5748 5744 5681 5775 5777
+ 5249 8
+ 5 5283
= 5779 5780
spec 5763 1 5764
spec 5781 5736 5782
subst 5743 5745 5682 5778 5783
+ 117 5363
+ 1022 5785
+ 132 5366
+ 5249 5787
= 5788 5283
= 5787 1
+ 117 5362
+ 1 5791
+ 132 5365
+ 5 5793
= 5794 8
= 5793 1
+ 117 5230
+ 5229 5797
+ 132 368
+ 5247 5799
= 5800 5267
= 133 5351
spec 15 117 2097
spec 5802 5230 5803
refl 5798
law 5805
subst 5801 5797 5735 5804 5806
+ 132 5267
+ 5247 133
= 5808 5809
+ 230 8
+ 5 1597
= 5811 5812
all 5813
spec 34 117 2097
spec 5814 5229 5815
spec 5810 5230 5816
subst 5796 5798 5736 5807 5817
refl 5792
law 5819
subst 5795 5791 5736 5818 5820
+ 132 8
+ 5 133
= 5822 5823
spec 5814 1 5815
spec 5824 5362 5825
subst 5790 5792 5737 5821 5826
refl 5786
law 5828
subst 5789 5785 5737 5827 5829
+ 5625 1
+ 5249 133
= 5831 5832
+ 5758 5
+ 5834 1
= 5835 5759
all 5836
spec 23 1022 2097
spec 5837 117 5838
spec 5833 5363 5839
subst 5734 5786 5738 5830 5840
subst 5734 5738 5682 5784 5841
refl 5730
law 5843
subst 5733 5729 5682 5842 5844
+ 5626 1
+ 5248 5831
= 5846 5847
spec 5292 5232 5293
spec 5848 5363 5849
subst 5679 5730 5683 5845 5850
subst 5679 5683 5632 5728 5851
refl 5675
law 5853
subst 5678 5674 5632 5852 5854
+ 5627 1
+ 17 5846
= 5856 5857
spec 5304 5233 5305
spec 5858 5363 5859
subst 5629 5675 5633 5855 5860
subst 5629 5633 5237 5673 5861
+ 5234 4964
+ 5627 5218
= 5864 5856
= 5218 1
* 5355 1
* 5359 5
= 5868 1
* 5354 1
+ 55 5870
* 5358 5
+ 348 5872
= 5873 1
+ 1 5870
+ 5 5872
= 5876 8
= 5872 1
* 5228 1
+ 5879 666
* 5246 5
+ 5881 820
= 5882 1
+ 5229 666
+ 5247 820
= 5885 5267
= 822 5573
spec 66 230 2097
spec 5887 1 5888
refl 5884
law 5890
subst 5886 666 5230 5889 5891
+ 1 820
= 5882 5893
= 5881 1
* 132 5230
* 230 368
= 5897 1
* 1 132
* 5899 230
* 1022 1
* 5 666
= 5901 5902
spec 86 1 2097
spec 85 132 5904
spec 5903 230 5905
* 691 230
* 663 367
= 5908 5573
= 666 5230
spec 66 132 2097
spec 5910 1 5911
refl 5907
law 5913
subst 5909 691 5899 5912 5914
= 1 5908
* 663 1
* 230 59
= 5917 5918
* 820 1
* 367 59
= 5920 5921
all 5922
spec 86 132 2097
spec 5923 1 5924
spec 5919 230 5925
subst 5916 5907 5896 5926 5914
subst 5898 5907 5900 5915 5927
subst 5898 5900 5229 5906 5928
* 132 666
* 230 820
= 5931 666
refl 5930
law 5933
subst 5932 666 5230 5889 5934
* 5246 1
* 230 822
= 5936 5937
spec 5923 230 5924
spec 5938 1 5939
subst 5895 5930 5896 5935 5940
subst 5895 5896 5229 5929 5941
refl 5880
law 5943
subst 5894 5879 5229 5942 5944
subst 5883 5884 5362 5892 5945
* 5358 1
+ 5936 822
= 5947 5948
* 5517 1
* 5286 1
+ 5951 59
= 5950 5952
all 5953
spec 80 5228 2097
spec 5954 230 5955
spec 5949 1 5956
subst 5878 5880 5362 5946 5957
refl 5875
law 5959
subst 5877 5870 5362 5958 5960
+ 1 5872
= 5873 5962
spec 56 1 2097
refl 5871
law 5965
subst 5963 55 1 5964 5966
subst 5874 5875 5363 5961 5967
* 5359 1
+ 55 5947
= 5969 5970
spec 5567 5354 5568
spec 5971 1 5972
subst 5869 5871 5363 5968 5973
= 5218 64
subst 5975 4126 5355 5608 5221
subst 5866 5867 5363 5974 5976
refl 5863
law 5978
subst 5865 4964 5363 5977 5979
+ 1 5218
= 5226 5981
= 5214 1
= 5214 5351
= 5213 1
= 5213 70
refl 5207
law 5987
subst 5986 4126 5355 5608 5988
subst 5985 5389 5241 5434 5989
refl 5208
law 5991
subst 5984 5207 5241 5990 5992
subst 5983 5270 5234 5308 5993
+ 5208 4964
refl 5995
law 5996
subst 5982 5208 5234 5994 5997
subst 5227 5863 5624 5980 5998
subst 5227 5624 5237 5862 5999
subst 5227 5237 5201 5623 6000
subst 5216 4964 17 5225 6001
subst 5206 5208 367 5212 6002
mp 5202 5203 6003
intro 6004
mp 5199 2097 6005
intro 6006
gen 6007
mp 5193 2097 6008
intro 6009
dne 6010
mp 5190 2097 6011
intro 6012
gen 6013
mp 322 5185 6014
intro 6015
dne 6016
mp 1227 5179 6017
intro 6018
intro 6019
intro 6020
gen 6021
gen 6022
gen 6023
gen 6024
gen 6025
mp 1237 5172 6026
intro 6027
* 132 117
+ 6029 17
* 1337 6030
+ 117 6031
= 6032 1
* 5 117
* 1 6034
* 1 806
* 117 117
* 17 6037
* 1 6038
+ 17 806
+ 5 6040
+ 6039 6041
+ 6036 6042
+ 6035 6043
+ 64 6044
* 5 6030
+ 6046 117
* 6047 228
+ 6048 17
= 1 6049
= 6049 1
+ 6039 6040
+ 6036 6052
+ 6035 6053
+ 64 6054
+ 6055 5
* 5 17
* 5 804
* 117 132
* 5 6059
* 132 132
* 117 6061
* 5 6062
+ 117 6059
+ 6063 6064
+ 6060 6065
+ 6058 6066
+ 6057 6067
+ 6068 17
= 6069 1
+ 6054 5
+ 64 6071
+ 6067 17
+ 6057 6073
+ 6057 1
= 6074 6075
= 6073 1
+ 6053 5
+ 6035 6078
+ 6066 17
+ 6058 6080
+ 6058 1
= 6081 6082
= 6080 1
+ 6052 5
+ 6036 6085
+ 6065 17
+ 6060 6087
+ 6060 1
= 6088 6089
= 6087 1
+ 6040 5
+ 6039 6092
+ 6064 17
+ 6063 6094
+ 6063 1
= 6095 6096
= 6094 1
+ 5 806
+ 17 6099
+ 117 25
+ 17 118
= 6101 6102
all 5824
spec 34 17 2097
spec 6104 5 6105
spec 6103 806 6106
+ 806 5
+ 17 6108
+ 6059 17
+ 117 6110
= 6111 118
+ 6059 1
+ 1 6059
= 6113 6114
spec 15 806 2097
spec 6115 5 6116
refl 6109
law 6118
subst 6112 6108 6099 6117 6119
+ 6064 1
+ 117 6113
= 6121 6122
+ 3609 1
= 6124 5822
all 6125
spec 23 17 2097
spec 6126 806 6127
spec 6123 5 6128
subst 6098 6109 6100 6120 6129
subst 6098 6100 6041 6107 6130
refl 6093
law 6132
subst 6097 6092 6041 6131 6133
+ 6065 1
+ 6063 6121
= 6135 6136
* 230 230
* 132 6138
* 17 6139
+ 6140 5
+ 6141 1
+ 6140 8
= 6142 6143
all 6144
spec 23 6039 2097
spec 6145 6040 6146
spec 6137 5 6147
subst 6091 6093 6042 6134 6148
refl 6086
law 6150
subst 6090 6085 6042 6149 6151
+ 6066 1
+ 6060 6135
= 6153 6154
* 17 5228
+ 6156 5
+ 6157 1
+ 6156 8
= 6158 6159
all 6160
spec 23 6036 2097
spec 6161 6052 6162
spec 6155 5 6163
subst 6084 6086 6043 6152 6164
refl 6079
law 6166
subst 6083 6078 6043 6165 6167
+ 6067 1
+ 6058 6153
= 6169 6170
* 17 1442
+ 6172 5
+ 6173 1
+ 6172 8
= 6174 6175
all 6176
spec 23 6035 2097
spec 6177 6053 6178
spec 6171 5 6179
subst 6077 6079 6044 6168 6180
refl 6072
law 6182
subst 6076 6071 6044 6181 6183
+ 6068 1
+ 6057 6169
= 6185 6186
+ 6108 1
+ 806 8
= 6188 6189
all 6190
spec 23 64 2097
spec 6191 6054 6192
spec 6187 5 6193
subst 6070 6072 6045 6184 6194
= 6049 42
= 6048 1
+ 6036 17
+ 64 6198
* 6199 1611
+ 6060 117
+ 6057 6201
* 6202 1677
= 6203 1
+ 64 6035
+ 6205 6053
+ 6057 6058
+ 6207 1
+ 6057 6082
= 6208 6209
spec 6191 6035 6192
spec 6210 6053 6211
* 64 1611
* 6198 1611
+ 6213 6214
* 6057 1677
* 6201 1677
+ 6216 6217
= 6218 1
+ 6205 6214
+ 6207 6217
= 6221 6208
= 6217 1
+ 6036 6039
+ 6224 6040
+ 6060 6063
+ 6226 1
+ 6060 6096
= 6227 6228
spec 6161 6039 6162
spec 6229 6040 6230
* 6036 1611
* 17 1611
+ 6232 6233
* 6060 1677
* 117 1677
+ 6235 6236
= 6237 1
+ 6224 6233
+ 6226 6236
= 6240 6227
= 6236 1
+ 5401 806
+ 2203 6059
= 6244 6114
spec 53 17 2097
refl 6243
law 6247
subst 6245 5401 17 6246 6248
* 117 420
+ 2203 623
= 6250 6251
* 132 8
+ 689 691
= 6253 6254
all 6255
spec 74 17 2097
spec 6256 51 6257
spec 6252 117 6258
subst 6242 6243 6040 6249 6259
refl 6239
law 6261
subst 6241 6233 6040 6260 6262
+ 1 6236
= 6237 6264
= 6235 1
* 6036 51
* 6036 117
+ 6267 6268
* 6060 51
* 6060 132
+ 6270 6271
= 6272 1
+ 6036 6268
+ 6060 6271
= 6275 6089
= 6271 1
* 806 117
* 1 6278
* 6059 132
* 5 6280
= 6281 59
* 6059 1
* 117 691
= 6283 6284
* 689 1
* 132 59
= 6286 6287
all 6288
spec 86 17 2097
spec 6289 117 6290
spec 6285 117 6291
refl 6279
law 6293
subst 6282 6278 6038 6292 6294
* 6060 1
* 5 6283
= 6296 6297
spec 85 806 5904
spec 6298 117 6299
subst 6277 6279 6039 6295 6300
refl 6274
law 6302
subst 6276 6268 6039 6301 6303
+ 1 6271
= 6272 6305
spec 53 6036 2097
refl 6269
law 6308
subst 6306 6267 6036 6307 6309
subst 6273 6274 6224 6304 6310
* 6060 420
+ 6270 6296
= 6312 6313
* 6156 8
* 6156 5
* 6156 1
+ 6316 6317
= 6315 6318
all 6319
spec 74 6036 2097
spec 6320 51 6321
spec 6314 117 6322
subst 6266 6269 6224 6311 6323
refl 6234
law 6325
subst 6265 6232 6224 6324 6326
subst 6238 6239 6225 6263 6327
* 6201 1
+ 6296 623
= 6329 6330
* 6157 1
+ 6317 59
= 6332 6333
all 6334
spec 80 6036 2097
spec 6335 17 6336
spec 6331 1611 6337
subst 6223 6234 6225 6328 6338
subst 6223 6225 6053 6231 6339
refl 6220
law 6341
subst 6222 6214 6053 6340 6342
+ 1 6217
= 6218 6344
= 6216 1
* 64 51
* 64 117
+ 6347 6348
* 6057 51
* 6057 132
+ 6350 6351
= 6352 1
+ 64 6348
+ 6057 6351
= 6355 6075
* 6057 1
* 5 70
= 6357 6358
spec 85 5 5904
spec 6359 117 6360
refl 6354
law 6362
subst 6356 6348 6035 6361 6363
+ 1 6351
= 6352 6365
spec 53 64 2097
refl 6349
law 6368
subst 6366 6347 64 6367 6369
subst 6353 6354 6205 6364 6370
* 6057 420
+ 6350 6357
= 6372 6373
* 806 8
* 806 5
* 806 1
+ 6376 6377
= 6375 6378
all 6379
spec 74 64 2097
spec 6380 51 6381
spec 6374 117 6382
subst 6346 6349 6205 6371 6383
refl 6215
law 6385
subst 6345 6213 6205 6384 6386
subst 6219 6220 6206 6343 6387
* 6202 1
+ 6357 6329
= 6389 6390
* 6108 1
+ 6377 59
= 6392 6393
all 6394
spec 80 64 2097
spec 6395 6198 6396
spec 6391 1611 6397
subst 6204 6215 6206 6388 6398
subst 6204 6206 6055 6212 6399
* 6199 251
* 6202 228
= 6402 6389
= 228 1
+ 117 51
spec 5802 51 5803
= 1 5576
= 5576 1
+ 117 0
s 6409
= 5584 198
add0 117
law 6412
refl 6410
law 6414
subst 6411 6409 117 6413 6415
addS 117 0
law 6417
subst 6408 6410 251 6416 6418
refl 6405
law 6420
subst 6407 6405 251 6419 6421
subst 6404 6405 1611 6406 6422
refl 6401
law 6424
subst 6403 251 1611 6423 6425
* 1 228
= 6048 6427
= 6047 1
+ 64 6036
+ 6430 17
+ 6057 6060
+ 6432 1
+ 6057 6089
= 6433 6434
spec 6191 6036 6192
spec 6435 17 6436
= 6047 3807
= 6046 1
* 1 6099
* 5 25
+ 6057 59
= 6441 6442
spec 73 5 5452
spec 6443 806 6444
= 6046 59
= 6030 1
= 6030 42
= 691 5899
spec 66 117 2097
spec 6449 17 6450
refl 1206
law 6452
subst 6448 790 806 6451 6453
subst 6447 6108 6099 6117 6454
refl 1209
law 6456
subst 6446 1206 6099 6455 6457
subst 6439 6440 6430 6445 6458
refl 1210
law 6460
subst 6438 1209 6430 6459 6461
subst 6429 6431 6199 6437 6462
refl 1211
law 6464
subst 6428 1210 6199 6463 6465
subst 6197 6401 6200 6426 6466
subst 6197 6200 6055 6400 6467
refl 1212
law 6469
subst 6196 1211 6055 6468 6470
subst 6051 6056 6045 6195 6471
subst 6050 1212 6045 6472 6470
+ 6039 6099
+ 6036 6474
+ 6035 6475
+ 64 6476
+ 17 6477
+ 17 6059
+ 6063 6479
+ 6060 6480
+ 6058 6481
+ 6057 6482
+ 117 6483
= 6484 1
+ 17 6476
+ 64 6486
+ 117 6482
+ 6057 6488
= 6489 6075
= 6488 1
+ 17 6475
+ 6035 6492
+ 117 6481
+ 6058 6494
= 6495 6082
= 6494 1
+ 17 6474
+ 6036 6498
+ 117 6480
+ 6060 6500
= 6501 6089
= 6500 1
+ 6039 6100
+ 117 6479
+ 6063 6505
= 6506 6096
refl 6504
law 6508
subst 6507 6100 6041 6107 6509
+ 117 6096
+ 6063 118
= 6511 6512
spec 6104 6039 6105
spec 6513 6099 6514
subst 6503 6504 6042 6510 6515
refl 6499
law 6517
subst 6502 6498 6042 6516 6518
+ 117 6089
+ 6060 118
= 6520 6521
spec 6104 6036 6105
spec 6522 6474 6523
subst 6497 6499 6043 6519 6524
refl 6493
law 6526
subst 6496 6492 6043 6525 6527
+ 117 6082
+ 6058 118
= 6529 6530
spec 6104 6035 6105
spec 6531 6475 6532
subst 6491 6493 6044 6528 6533
refl 6487
law 6535
subst 6490 6486 6044 6534 6536
+ 117 6075
+ 6057 118
= 6538 6539
spec 6104 64 6105
spec 6540 6476 6541
subst 6485 6487 6045 6537 6542
= 6032 118
= 6031 1
+ 1 553
+ 51 6546
* 6547 6099
* 5 132
+ 5 6549
+ 51 6550
* 6551 6479
= 6552 1
+ 6035 6224
+ 64 6554
+ 6099 6555
+ 6058 6226
+ 6057 6557
+ 6479 6558
= 6559 1
+ 6039 806
+ 6036 6561
+ 6035 6562
+ 64 6563
+ 5 6564
+ 6063 6059
+ 6060 6566
+ 6058 6567
+ 6057 6568
+ 17 6569
= 6570 1
+ 5 6563
+ 64 6572
+ 17 6568
+ 6057 6574
= 6575 6075
= 6574 1
+ 5 6562
+ 6035 6578
+ 17 6567
+ 6058 6580
= 6581 6082
= 6580 1
+ 5 6561
+ 6036 6584
+ 17 6566
+ 6060 6586
= 6587 6089
+ 17 6096
+ 6063 25
= 6589 6590
spec 5655 6039 5656
spec 6591 806 6592
refl 6585
law 6594
subst 6588 6584 6474 6593 6595
+ 17 6089
+ 6060 25
= 6597 6598
spec 5655 6036 5656
spec 6599 6561 6600
subst 6583 6585 6475 6596 6601
refl 6579
law 6603
subst 6582 6578 6475 6602 6604
+ 17 6082
+ 6058 25
= 6606 6607
spec 5655 6035 5656
spec 6608 6562 6609
subst 6577 6579 6476 6605 6610
refl 6573
law 6612
subst 6576 6572 6476 6611 6613
+ 17 6075
+ 6057 25
= 6615 6616
spec 5655 64 5656
spec 6617 6563 6618
subst 6571 6573 6477 6614 6619
+ 806 6555
+ 5 6621
+ 6059 6558
+ 17 6623
= 6624 25
= 6623 1
+ 806 6554
+ 64 6627
+ 6059 6557
+ 6057 6629
= 6630 6075
= 6629 1
+ 806 6224
+ 6035 6633
+ 6059 6226
+ 6058 6635
= 6636 6082
= 6635 1
+ 806 6039
+ 6036 6639
+ 6059 6063
+ 6060 6641
= 6642 6089
spec 6115 6039 6116
refl 6640
law 6645
subst 6643 6639 6561 6644 6646
+ 6059 6089
+ 6060 6113
= 6648 6649
+ 5228 8
+ 5228 1
+ 5 6652
= 6651 6653
all 6654
spec 34 806 2097
spec 6655 6036 6656
spec 6650 6039 6657
subst 6638 6640 6562 6647 6658
refl 6634
law 6660
subst 6637 6633 6562 6659 6661
+ 6059 6082
+ 6058 6113
= 6663 6664
spec 6655 6035 6656
spec 6665 6224 6666
subst 6632 6634 6563 6662 6667
refl 6628
law 6669
subst 6631 6627 6563 6668 6670
+ 6059 6075
+ 6057 6113
= 6672 6673
spec 6655 64 6656
spec 6674 6554 6675
subst 6626 6628 6564 6671 6676
refl 6622
law 6678
subst 6625 6621 6564 6677 6679
+ 6479 1
+ 17 6113
= 6681 6682
spec 5304 806 5305
spec 6683 6555 6684
subst 6560 6622 6565 6680 6685
subst 6560 6565 6477 6620 6686
* 51 6099
* 6546 6099
+ 6688 6689
* 51 6479
* 6550 6479
+ 6691 6692
= 6693 1
+ 6099 6689
+ 6479 6692
= 6696 6681
= 6692 1
+ 6035 6039
+ 6430 6699
+ 6058 6063
+ 6432 6701
= 6702 1
+ 6036 6699
+ 64 6704
+ 6060 6701
+ 6057 6706
= 6707 6075
+ 6060 6082
+ 6058 6089
= 6709 6710
+ 6156 1
+ 5 6712
= 6159 6713
all 6714
spec 34 6036 2097
spec 6715 6035 6716
spec 6711 6039 6717
refl 6705
law 6719
subst 6708 6704 6554 6718 6720
spec 6435 6699 6436
subst 6703 6705 6555 6721 6722
* 553 6099
+ 6440 6724
* 5 6479
* 6549 6479
+ 6726 6727
= 6728 1
+ 6430 6724
+ 6432 6727
= 6731 6433
= 6727 1
* 553 5
* 553 806
+ 6734 6735
* 6549 17
* 6549 6059
+ 6737 6738
= 6739 1
+ 6035 6735
+ 6058 6738
= 6742 6082
= 6738 1
* 117 806
* 1 6745
* 132 6059
* 5 6747
= 6748 59
= 6747 1
* 790 117
* 6029 132
= 6752 5899
refl 6751
law 6754
subst 6753 790 806 6451 6755
= 1 6752
* 6029 1
* 132 623
= 6758 6759
all 5919
spec 86 117 2097
spec 6761 17 6762
spec 6760 117 6763
subst 6757 6751 6745 6764 6755
subst 6750 6751 6278 6756 6765
subst 6750 6278 6038 6292 6766
refl 6746
law 6768
subst 6749 6745 6038 6767 6769
* 6549 1
* 5 691
= 6771 6772
spec 85 117 5904
spec 6773 806 6774
subst 6744 6746 6039 6770 6775
refl 6741
law 6777
subst 6743 6735 6039 6776 6778
+ 1 6738
= 6739 6780
= 6737 1
* 1 153
* 5 151
= 6784 59
spec 6449 5 6450
refl 6783
law 6787
subst 6785 153 6034 6786 6788
spec 6773 5 6774
subst 6782 6783 6035 6789 6790
refl 6736
law 6792
subst 6781 6734 6035 6791 6793
subst 6740 6741 6699 6779 6794
* 6549 25
+ 6737 6771
= 6796 6797
* 17 230
* 6799 8
* 6799 5
* 6799 1
+ 6801 6802
= 6800 6803
all 6804
spec 74 553 2097
spec 6805 5 6806
spec 6798 806 6807
subst 6733 6736 6699 6795 6808
refl 6730
law 6810
subst 6732 6724 6699 6809 6811
+ 1 6727
= 6728 6813
refl 6725
law 6815
subst 6814 6440 6430 6445 6816
subst 6729 6730 6700 6812 6817
* 6550 1
+ 59 6771
= 6819 6820
spec 79 553 5478
spec 6821 6099 6822
subst 6698 6725 6700 6818 6823
subst 6698 6700 6555 6723 6824
refl 6695
law 6826
subst 6697 6689 6555 6825 6827
+ 1 6692
= 6693 6829
= 6691 1
* 51 806
+ 348 6832
* 51 6059
+ 2551 6834
= 6835 1
+ 5 6832
+ 17 6834
= 6838 25
spec 56 806 2097
refl 6837
law 6841
subst 6839 6832 806 6840 6842
+ 1 6834
= 6835 6844
spec 56 5 2097
refl 6833
law 6847
subst 6845 348 5 6846 6848
subst 6836 6837 6099 6843 6849
* 51 25
+ 2551 55
= 6851 6852
* 51 8
+ 348 55
= 6854 6855
all 6856
spec 74 51 2097
spec 6857 5 6858
spec 6853 806 6859
subst 6831 6833 6099 6850 6860
refl 6690
law 6862
subst 6830 6688 6099 6861 6863
subst 6694 6695 6556 6828 6864
* 6551 1
+ 55 6819
= 6866 6867
spec 5567 6546 5568
spec 6868 6099 6869
subst 6553 6690 6556 6865 6870
subst 6553 6556 6477 6687 6871
* 6547 1206
* 6551 6030
= 6874 6866
refl 6873
law 6876
subst 6875 1206 6099 6455 6877
* 1 6030
= 6031 6879
= 1337 1
+ 6546 51
+ 6550 51
= 6883 1
+ 51 553
+ 1 6885
+ 5 420
+ 51 8
= 6887 6888
spec 34 1 2097
spec 33 51 6890
spec 6889 553 6891
+ 553 51
+ 1 6893
+ 6549 51
+ 5 6895
= 6896 8
+ 6549 1
+ 1 6549
= 6898 6899
spec 15 553 2097
spec 6900 51 6901
refl 6894
law 6903
subst 6897 6893 6885 6902 6904
+ 6550 1
+ 5 6898
= 6906 6907
spec 22 553 5347
spec 6908 51 6909
subst 6884 6894 6886 6905 6910
subst 6884 6886 6547 6892 6911
s 6546
= 1 6883
+ 6546 0
s 6915
+ 6550 0
s 6917
= 6918 198
add0 6546
law 6920
refl 6916
law 6922
subst 6919 6915 6546 6921 6923
addS 6546 0
law 6925
subst 6884 6916 6913 6924 6926
refl 6882
law 6928
subst 6914 6882 6913 6927 6929
= 1337 198
= 236 1
* 1611 1
* 1677 5
= 6934 1
+ 55 623
+ 348 689
= 6937 1
+ 1 623
+ 5 689
= 6940 8
spec 6449 1 6450
refl 6939
law 6943
subst 6941 623 553 6942 6944
+ 1 689
= 6937 6946
refl 6936
law 6948
subst 6947 55 1 5964 6949
subst 6938 6939 6546 6945 6950
* 1677 1
+ 55 691
= 6952 6953
spec 5567 117 5568
spec 6954 1 6955
subst 6935 6936 6546 6951 6956
= 236 64
refl 256
law 6959
subst 6958 251 1611 6423 6960
subst 6932 6933 6546 6957 6961
refl 1205
law 6963
subst 6931 256 6546 6962 6964
subst 6881 6913 6882 6930 6965
subst 6881 6882 6547 6912 6966
refl 1207
law 6968
subst 6880 1205 6547 6967 6969
subst 6545 6873 6548 6878 6970
subst 6545 6548 6477 6872 6971
refl 1208
law 6973
subst 6544 1207 6477 6972 6974
subst 6033 6478 6045 6543 6975
subst 6033 6045 1212 6473 6976
gen 6977
gen 6978
gen 6979
gen 6980
mp 1217 6028 6981
intro 6982
imp 1186 4745
all 6984
imp 6985 89
all 6986
imp 6987 89
imp 209 6988
all 6989
spec 6989 1 2097
spec 97 1 2097
mp 97 6991 6992
intro 6993
imp 268 4745
all 6995
imp 6996 89
all 6997
imp 6998 89
imp 224 6999
imp 6989 7000
all 7001
= 7 0
imp 7003 89
all 7004
imp 7005 89
imp 7006 1195
all 7007
imp 7008 89
all 7009
imp 7010 89
imp 102 7011
ind 6989
* 6 117
s 7014
* 7015 1
* 284 0
s 7017
= 7016 7018
imp 7019 89
all 7020
imp 7021 89
imp 7006 7022
all 7023
spec 7009 0 2097
spec 186 1 2097
imp 102 191
imp 366 7027
= 391 17
imp 7029 89
all 7030
imp 7031 89
imp 113 2642
imp 7032 7033
all 7034
spec 130 198 2097
spec 7035 0 7036
spec 7028 1 7037
mp 7006 7038 2097
spec 102 1 2097
mp 102 7039 7040
mp 185 7026 7041
intro 7042
dne 7043
intro 7044
gen 7045
mp 7024 7025 7046
intro 7047
intro 7048
mp 7012 7013 7049
spec 4677 5 4678
mp 107 7051 4680
mp 224 7052 2097
mp 209 2097 7053
= 7 228
imp 7055 89
all 7056
imp 7057 89
* 4157 17
s 7059
= 4755 7060
imp 7061 89
all 7062
imp 7063 89
imp 7058 7064
all 7065
imp 7066 89
all 7067
imp 7068 89
* 1147 5
= 7070 4965
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
= 118 117
imp 7077 89
all 7078
imp 7079 89
* 1261 5
= 7081 4977
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 4736 7088
imp 4903 7089
imp 4155 7090
imp 1593 7091
imp 3691 4201
imp 1061 7093
all 7094
* 1356 5
s 5003
= 7096 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 224 7104
imp 4282 7105
imp 7095 7106
imp 1610 7107
all 7108
= 59 506
imp 7110 89
all 7111
imp 7112 89
imp 1135 7113
imp 1061 7114
all 7115
* 1388 5
* 3379 1
s 7118
= 7117 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 224 7126
imp 742 7127
imp 7116 7128
imp 1676 7129
all 7130
all 7131
spec 1163 117 2097
spec 7132 17 7133
spec 7109 17 7134
spec 7092 5 7135
mp 1131 7136 2097
mp 1142 7137 2097
spec 97 17 2097
mp 7080 7138 7139
mp 1409 7140 2097
= 7 231
imp 7142 89
all 7143
imp 7144 89
* 5108 17
s 7146
= 5140 7147
imp 7148 89
all 7149
imp 7150 89
imp 7145 7151
all 7152
imp 7153 89
all 7154
imp 7155 89
= 7 449
imp 7157 89
all 7158
imp 7159 89
* 4426 1
* 4457 17
s 7162
= 7161 7163
imp 7164 89
all 7165
imp 7166 89
imp 7160 7167
all 7168
imp 7169 89
all 7170
imp 7171 89
* 132 7147
+ 7173 17
* 5108 7174
s 7175
= 5140 7176
imp 7177 89
all 7178
imp 7179 89
imp 7145 7180
all 7181
* 17 4965
+ 7183 1
spec 7170 7184 2097
* 1388 1
= 7186 5
imp 7187 89
all 7188
imp 7189 89
s 5218
* 4809 7191
* 117 7191
+ 7193 5
* 4157 7194
s 7195
= 1 7176
* 5108 1
s 7198
* 132 7199
+ 7200 1
* 5108 7201
s 7202
* 5110 7199
= 7203 7204
* 4457 1
s 7206
* 5 7207
+ 7208 1
* 4457 7209
s 7210
* 4457 5
s 7212
* 7213 7207
= 7211 7214
all 7215
spec 1174 4157 2097
spec 7216 117 7217
spec 7205 5 7218
refl 7196
law 7220
subst 7197 7196 7192 7219 7221
= 1 132
imp 7223 89
* 5110 7147
= 5140 7225
imp 7226 89
all 7227
imp 7228 89
* 4457 230
s 7230
= 7186 7231
imp 7232 89
all 7233
imp 7234 89
* 7231 5
= 7186 7236
imp 7237 89
all 7238
imp 7239 89
imp 7235 7240
= 5060 17
imp 7242 89
all 7243
imp 7244 89
= 5060 69
imp 7246 89
all 7247
imp 7248 89
imp 7245 7249
all 7250
* 198 367
s 7252
spec 1076 7253 2097
spec 7251 4809 7254
spec 7241 7191 7255
= 7 230
imp 7257 89
all 7258
imp 7259 89
= 7161 7231
imp 7261 89
all 7262
imp 7263 89
imp 5137 7264
spec 7265 1 2097
spec 215 1 2097
spec 214 132 7267
spec 1079 1 2097
spec 1078 132 7269
mp 7145 7270 2097
mp 3530 7268 7271
mp 7224 7272 2097
mp 7260 7266 7273
mp 5144 7256 7274
mp 7229 2097 7275
intro 7276
* 4457 117
s 7278
* 7231 7279
= 7161 7280
imp 7281 89
all 7282
imp 7283 89
= 1 5
refl 1
law 7286
subst 7285 1 132 2097 7287
* 449 506
s 7289
* 7290 1
= 7291 5
imp 7292 89
all 7293
imp 7294 89
* 7191 4809
= 1 7225
* 5110 1
* 1 5110
= 7298 7299
spec 66 4809 2097
spec 7300 7191 7301
refl 7192
law 7303
subst 7297 7192 7296 7302 7304
* 3349 1
= 7306 7147
imp 7307 89
all 7308
imp 7309 89
= 7291 7279
imp 7311 89
all 7312
imp 7313 89
* 7279 5
= 7291 7315
imp 7316 89
all 7317
imp 7318 89
imp 7314 7319
* 939 565
s 7321
* 7322 1
= 7323 17
imp 7324 89
all 7325
imp 7326 89
= 7323 69
imp 7328 89
all 7329
imp 7330 89
imp 7327 7331
all 7332
spec 1076 3320 2097
spec 7333 7191 7334
spec 7320 4809 7335
* 3320 17
= 7337 7191
spec 7308 17 2097
mp 7338 7339 2097
intro 7340
mp 7310 7336 7341
subst 7295 7296 7192 7305 7342
subst 7284 132 1 7288 7343
mp 7229 2097 7344
intro 7345
mp 7224 7277 7346
intro 7347
dne 7348
subst 7190 7192 7196 7222 7349
intro 7350
gen 7351
mp 7182 7185 7352
intro 7353
mp 7172 2097 7354
intro 7355
gen 7356
mp 7073 2097 7357
intro 7358
dne 7359
mp 7156 2097 7360
intro 7361
gen 7362
mp 7076 7141 7363
intro 7364
dne 7365
mp 7069 2097 7366
intro 7367
gen 7368
mp 6987 7054 7369
intro 7370
dne 7371
intro 7372
intro 7373
gen 7374
mp 7002 7050 7375
mp 6990 6994 7376
intro 7377
intro 7378
gen 7379
gen 7380
mp 1204 6983 7381
intro 7382
s 153
* 17 7384
+ 7385 5
* 117 7386
s 7387
= 7388 1
* 17 17
* 5 7390
* 1 7391
* 1 17
+ 7393 6057
+ 7392 7394
+ 51 7395
s 790
* 7397 7384
= 1 7398
= 7398 1
+ 51 6057
+ 51 7393
* 7401 7402
+ 51 806
+ 51 6034
* 7404 7405
= 7406 1
+ 7392 6057
+ 7402 7408
* 5 6038
+ 7410 806
+ 7405 7411
= 7412 1
+ 7393 7408
+ 51 7414
+ 6034 7411
+ 51 7416
= 7417 420
+ 7410 1
+ 6034 7419
+ 6034 1
+ 7410 7421
= 7420 7422
+ 804 8
+ 804 1
+ 5 7425
= 7424 7426
all 7427
spec 34 7393 2097
spec 7428 7392 7429
spec 7423 6057 7430
refl 7415
law 7432
subst 7418 7414 7395 7431 7433
+ 7405 1
+ 51 7421
= 7435 7436
+ 5563 1
= 7438 6888
all 7439
spec 23 51 2097
spec 7440 7393 7441
spec 7437 7408 7442
subst 7413 7415 7396 7434 7443
* 51 7402
* 6057 7402
+ 7445 7446
* 51 7405
* 806 7405
+ 7448 7449
= 7450 1
+ 7402 7446
+ 7405 7449
= 7453 7435
= 7449 1
+ 6057 7392
+ 806 1
+ 1 806
= 7457 7458
spec 15 6057 2097
spec 7459 7392 7460
* 6057 7393
+ 6350 7462
* 806 51
* 806 6034
+ 7464 7465
= 7466 1
+ 6057 7462
+ 806 7465
= 7469 7457
= 7465 1
* 1 7390
* 5 7472
* 5 6037
* 17 7474
= 7475 1
* 64 7390
spec 6359 7390 6360
* 59 7390
* 69 6037
* 1 6037
= 7480 7481
= 70 7393
spec 66 5 2097
spec 7483 1 7484
refl 7479
law 7486
subst 7482 59 64 7485 7487
= 1 7480
* 153 1
* 117 59
= 7490 7491
all 7492
spec 86 5 2097
spec 7493 1 7494
spec 84 7390 7495
subst 7489 7479 7473 7496 7487
subst 7476 7479 7477 7488 7497
subst 7476 7477 7392 7478 7498
* 17 7393
* 5 7500
* 117 6034
* 17 7502
= 7503 70
= 7502 1
* 7393 17
* 6034 1
* 5 623
= 7507 7508
spec 85 17 5904
spec 7509 17 7510
* 70 17
* 153 117
= 7513 553
= 623 553
spec 66 17 2097
spec 7515 1 7516
refl 7512
law 7518
subst 7514 70 7393 7517 7519
= 1 7513
spec 6289 1 6290
spec 7492 17 7522
subst 7521 7512 7500 7523 7519
subst 7505 7512 7506 7520 7524
subst 7505 7506 7472 7511 7525
refl 7501
law 7527
subst 7504 7500 7472 7526 7528
* 17 623
= 6377 7530
spec 7493 17 7494
spec 7531 7393 7532
subst 7471 7501 7473 7529 7533
subst 7471 7473 7392 7499 7534
refl 7468
law 7536
subst 7470 7462 7392 7535 7537
+ 1 7465
= 7466 7539
spec 53 6057 2097
refl 7463
law 7542
subst 7540 6350 6057 7541 7543
subst 7467 7468 7456 7538 7544
* 806 420
+ 7464 6377
= 7546 7547
* 6059 8
* 6059 5
+ 7550 6283
= 7549 7551
all 7552
spec 74 6057 2097
spec 7553 51 7554
spec 7548 7393 7555
subst 7455 7463 7456 7545 7556
subst 7455 7456 7408 7461 7557
refl 7452
law 7559
subst 7454 7446 7408 7558 7560
+ 1 7449
= 7450 7562
= 7448 1
* 51 7393
+ 2187 7565
* 51 6034
+ 2187 7567
= 7568 1
+ 51 7565
+ 51 7567
= 7571 420
spec 56 7393 2097
refl 7570
law 7574
subst 7572 7565 7393 7573 7575
+ 1 7567
= 7568 7577
refl 7566
law 7579
subst 7578 2187 51 2188 7580
subst 7569 7570 7402 7576 7581
* 51 420
+ 2187 55
= 7583 7584
spec 6857 51 6858
spec 7585 7393 7586
subst 7564 7566 7402 7582 7587
refl 7447
law 7589
subst 7563 7445 7402 7588 7590
subst 7451 7452 7409 7561 7591
* 7404 1
+ 55 6377
= 7593 7594
spec 5567 6057 5568
spec 7595 7402 7596
subst 7407 7447 7409 7592 7597
subst 7407 7409 7396 7444 7598
* 7401 1165
* 7404 7384
= 7601 7593
= 7384 1
+ 7393 51
+ 1 6034
= 7421 7605
spec 15 7393 2097
spec 7606 51 7607
s 7393
+ 6034 51
= 1 7610
= 7610 1
+ 7393 0
s 7613
+ 6034 0
s 7615
= 7616 198
add0 7393
law 7618
refl 7614
law 7620
subst 7617 7613 7393 7619 7621
addS 7393 0
law 7623
subst 7612 7614 7609 7622 7624
refl 7604
law 7626
subst 7611 7604 7609 7625 7627
= 7384 198
refl 1165
law 7630
subst 7629 70 7393 7517 7631
subst 7603 7609 7604 7628 7632
subst 7603 7604 7402 7608 7633
refl 7600
law 7635
subst 7602 1165 7402 7634 7636
* 1 7384
= 7398 7638
= 7397 1
+ 6057 51
spec 7459 51 7460
s 6057
+ 806 51
= 1 7644
= 7644 1
+ 6057 0
s 7647
+ 806 0
s 7649
= 7650 198
add0 6057
law 7652
refl 7648
law 7654
subst 7651 7647 6057 7653 7655
addS 6057 0
law 7657
subst 7646 7648 7643 7656 7658
refl 7641
law 7660
subst 7645 7641 7643 7659 7661
= 7397 198
spec 7515 5 7516
refl 1170
law 7665
subst 7663 69 6057 7664 7666
subst 7640 7643 7641 7662 7667
subst 7640 7641 7401 7642 7668
refl 1171
law 7670
subst 7639 1170 7401 7669 7671
subst 7400 7600 7403 7637 7672
subst 7400 7403 7396 7599 7673
subst 7399 1171 7396 7674 7671
+ 7395 51
+ 6034 806
+ 7410 7677
+ 7678 51
= 7679 1
+ 51 7394
+ 7392 7681
+ 7410 420
+ 51 7419
= 7683 7684
* 17 6062
+ 7686 8
+ 7686 1
+ 5 7688
= 7687 7689
all 7690
spec 34 7392 2097
spec 7691 51 7692
spec 7685 7394 7693
+ 7394 51
+ 7392 7695
+ 7677 51
+ 7410 7697
= 7698 7419
= 7697 1
+ 7393 7401
+ 6034 420
= 7702 7436
spec 7428 51 7429
spec 7703 6057 7704
+ 7393 7641
+ 6034 7644
= 7707 7421
refl 7706
law 7709
subst 7708 7641 7401 7642 7710
+ 7677 1
+ 6034 7457
= 7712 7713
+ 804 5
+ 7715 1
= 7716 7424
all 7717
spec 23 7393 2097
spec 7718 6057 7719
spec 7714 51 7720
subst 7700 7706 7701 7711 7721
subst 7700 7701 7681 7705 7722
refl 7696
law 7724
subst 7699 7695 7681 7723 7725
+ 7678 1
+ 7410 7712
= 7727 7728
+ 7686 5
+ 7730 1
= 7731 7687
all 7732
spec 23 7392 2097
spec 7733 7394 7734
spec 7729 51 7735
subst 7680 7696 7682 7726 7736
subst 7680 7682 7396 7694 7737
s 7395
= 1 7679
+ 7395 0
s 7741
+ 7678 0
s 7743
= 7744 198
add0 7395
law 7746
refl 7742
law 7748
subst 7745 7741 7395 7747 7749
addS 7395 0
law 7751
subst 7680 7742 7739 7750 7752
refl 7676
law 7754
subst 7740 7676 7739 7753 7755
= 7388 198
= 7387 1
* 1 6057
+ 7759 5
+ 1 7760
* 17 7761
* 5 806
+ 7763 17
+ 5 7764
* 117 7765
= 7766 1
* 17 7760
+ 70 7768
* 117 7764
+ 153 7770
= 7771 1
+ 7393 7768
+ 6034 7770
= 7774 7421
= 7770 1
* 17 7759
+ 7777 69
* 117 7763
+ 7779 790
= 7780 1
+ 7392 69
+ 7410 790
= 7783 7419
refl 7782
law 7785
subst 7784 69 6057 7664 7786
+ 1 790
= 7780 7788
= 7779 1
* 17 6057
* 1 7791
* 5 6745
= 7793 59
= 6745 1
* 6057 17
spec 7531 17 7532
* 69 17
= 6751 553
refl 7798
law 7800
subst 7799 69 6057 7664 7801
= 1 6751
* 790 1
* 117 70
= 7804 7805
spec 6289 5 6290
spec 7806 17 7807
subst 7803 7798 7791 7808 7801
subst 7795 7798 7796 7802 7809
subst 7795 7796 7391 7797 7810
refl 7792
law 7812
subst 7794 7791 7391 7811 7813
* 7393 6057
spec 7509 6057 7510
* 70 6057
* 153 806
= 7818 6036
refl 7817
law 7820
subst 7819 70 7393 7517 7821
= 1 7818
spec 7492 6057 7522
subst 7823 7817 7777 7824 7821
subst 7790 7817 7815 7822 7825
subst 7790 7815 7792 7816 7826
subst 7790 7792 7392 7814 7827
refl 7778
law 7829
subst 7789 7777 7392 7828 7830
subst 7781 7782 7408 7787 7831
+ 7763 1
* 117 7833
+ 7779 623
= 7834 7835
spec 6256 7759 6257
spec 7836 5 7837
subst 7776 7778 7408 7832 7838
refl 7773
law 7840
subst 7775 7768 7408 7839 7841
+ 1 7770
= 7771 7843
refl 7769
law 7845
subst 7844 70 7393 7517 7846
subst 7772 7773 7414 7842 7847
spec 6256 1 6257
spec 5414 7760 7849
subst 7767 7769 7414 7848 7850
subst 7767 7414 7395 7431 7851
= 7387 623
= 7386 1
+ 7760 1
+ 7764 5
= 7856 1
+ 7759 13
+ 7763 8
+ 5 7833
= 7859 7860
* 17 6059
+ 7862 8
+ 7862 1
+ 5 7864
= 7863 7865
all 7866
spec 34 7759 2097
spec 7867 1 7868
spec 7861 5 7869
+ 7759 8
+ 7763 18
= 7872 7833
refl 7871
law 7874
subst 7873 8 13 5613 7875
+ 7764 1
+ 7763 25
= 7877 7878
+ 7862 5
+ 7880 1
= 7881 7863
all 7882
spec 23 7759 2097
spec 7883 5 7884
spec 7879 1 7885
subst 7857 7871 7858 7876 7886
subst 7857 7858 7761 7870 7887
= 7386 13
= 7385 1
* 5 7402
* 17 7405
= 7892 1
+ 5 7759
spec 4714 7759 4715
* 5 7393
+ 1473 7896
* 17 6034
+ 5401 7898
= 7899 1
+ 5 7896
+ 17 7898
= 7902 25
= 7898 1
* 64 17
spec 6359 17 6360
* 59 17
* 69 117
= 7908 553
refl 7907
law 7910
subst 7909 59 64 7485 7911
= 1 7908
spec 84 17 7495
subst 7913 7907 7896 7914 7911
subst 7904 7907 7905 7912 7915
subst 7904 7905 7759 7906 7916
refl 7901
law 7918
subst 7903 7896 7759 7917 7919
+ 1 7898
= 7899 7921
refl 7897
law 7923
subst 7922 1473 5 5424 7924
subst 7900 7901 7894 7920 7925
spec 5431 7393 5432
subst 7893 7897 7894 7926 7927
subst 7893 7894 7760 7895 7928
= 7385 70
refl 1166
law 7931
subst 7930 1165 7402 7634 7932
subst 7890 7891 7760 7929 7933
refl 1167
law 7935
subst 7889 1166 7760 7934 7936
subst 7854 7855 7761 7888 7937
refl 1168
law 7939
subst 7853 1167 7761 7938 7940
subst 7758 7762 7395 7852 7941
refl 1169
law 7943
subst 7757 1168 7395 7942 7944
subst 7389 7739 7676 7756 7945
subst 7389 7676 7396 7738 7946
subst 7389 7396 1171 7675 7947
gen 7948
gen 7949
gen 7950
mp 1175 7383 7951
intro 7952
* 2657 5
* 3320 1
s 7955
= 7954 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
= 58 230
imp 7964 89
all 7965
spec 4154 198 2097
spec 424 1 2097
mp 424 7967 7968
= 118 132
imp 7970 89
all 7971
imp 7972 89
imp 1307 191
imp 3997 7974
spec 7035 17 7036
spec 7975 117 7976
+ 198 5
= 7978 17
spec 1184 5 2097
+ 6 17
= 7981 1
+ 51 13
+ 173 5
= 1 7984
= 7984 1
+ 1594 5
= 7987 1
+ 51 18
= 7989 420
refl 6888
law 7991
subst 7990 8 13 5613 7992
+ 1594 1
+ 51 25
= 7994 7995
spec 7440 5 7441
spec 7996 1 7997
subst 7988 6888 7983 7993 7998
= 7984 13
= 173 1
+ 5 51
spec 4714 51 4715
+ 17 51
= 1 8004
= 8004 1
+ 5 0
s 8007
+ 17 0
s 8009
= 8010 198
add0 5
law 8012
refl 8008
law 8014
subst 8011 8007 5 8013 8015
addS 5 0
law 8017
subst 8006 8008 6 8016 8018
refl 8002
law 8020
subst 8005 8002 6 8019 8021
subst 8001 8002 5563 8003 8022
refl 7
law 8024
subst 8000 6 5563 8023 8025
subst 7986 7438 7983 7999 8026
subst 7985 7 7983 8027 8025
+ 420 5
spec 7440 1 7441
spec 7439 5 8030
= 7981 42
= 6 1
+ 1 51
spec 15 1 2097
spec 14 51 8035
= 1 8002
= 8002 1
+ 1 0
s 8039
= 8008 198
add0 1
law 8042
refl 8040
law 8044
subst 8041 8039 1 8043 8045
addS 1 0
law 8047
subst 8038 8040 198 8046 8048
refl 8034
law 8050
subst 8037 8034 198 8049 8051
subst 8033 8034 420 8036 8052
refl 7978
law 8054
subst 8032 198 420 8053 8055
subst 7982 8029 7983 8031 8056
subst 7982 7983 7 8028 8057
subst 7982 7 17 2097 8058
mp 7979 7980 8059
intro 8060
mp 1186 7977 8061
mp 7973 8062 2097
mp 4736 7969 8063
* 4304 5
s 7306
= 8065 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
* 2657 1
* 2656 2656
* 2656 8075
s 8076
= 8074 8077
imp 8078 89
all 8079
= 420 2656
imp 8081 89
all 8082
imp 8083 89
spec 1119 1143 2097
= 420 236
imp 8086 89
all 8087
imp 8088 89
imp 1061 8089
imp 4911 8090
spec 1068 173 2097
spec 8091 230 8092
mp 4907 8093 4942
mp 1610 8094 2097
mp 8084 8085 8095
* 231 506
s 8097
* 8098 5
s 7291
= 8099 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
* 228 17
* 228 4303
* 8108 8109
+ 8110 5
* 4304 8111
= 8112 8066
imp 8113 89
all 8114
imp 8115 89
* 251 2656
* 1492 8117
+ 8118 1
spec 8105 8119 2097
* 2657 8119
* 3320 8118
s 8122
= 8121 8123
spec 8114 8118 2097
= 8112 1
* 2657 8118
+ 8127 8074
* 4304 8110
+ 8129 8065
= 8130 1
+ 8127 8077
* 4303 4303
* 4303 8133
s 8134
+ 8129 8135
= 8136 1
* 1260 8118
s 8138
+ 8127 8139
* 3233 8110
s 8141
+ 8129 8142
= 8143 1
+ 2657 1260
* 8145 8118
s 8146
+ 4304 3233
* 8148 8110
s 8149
* 1 8110
s 8151
= 8150 8152
= 1 3349
= 3349 1
+ 251 173
* 8156 367
s 8157
+ 228 251
* 8159 454
s 8160
= 8161 1
+ 2656 1260
s 8163
= 1 8148
+ 4304 1
+ 4303 1
s 8167
= 8166 8168
spec 11 2656 2097
spec 8169 1260 8170
refl 8145
law 8172
subst 8165 8145 8164 8171 8173
= 8161 198
* 8159 1
+ 239 256
= 8176 8177
+ 231 5
* 8179 1
* 231 1
+ 8181 59
= 8180 8182
all 8183
spec 80 251 2097
spec 8184 173 8185
spec 8178 367 8186
refl 8158
law 8188
subst 8175 8157 8163 8187 8189
subst 8162 8164 8145 8174 8190
* 1 454
s 8192
= 3349 8193
+ 251 17
s 8195
= 1 8159
addS 251 17
law 8198
refl 8156
law 8200
subst 8197 8156 8196 8199 8201
= 231 198
+ 228 117
= 1 8204
refl 8195
law 8206
subst 8205 8195 132 2097 8207
refl 228
law 8209
subst 8203 132 8195 8208 8210
subst 5575 8196 8156 8202 8211
refl 3320
law 8213
subst 8194 228 8156 8212 8214
subst 8155 8158 8145 8191 8215
subst 8154 3320 8145 8216 8214
refl 8147
law 8218
subst 8153 8145 3320 8217 8219
+ 8127 8138
s 8221
+ 8129 8141
s 8223
= 8224 198
= 1 8149
* 8148 1
* 4304 1
* 3233 1
+ 8228 8229
= 8227 8230
+ 8098 5
* 8232 1
* 8098 1
+ 8234 59
= 8233 8235
all 8236
spec 80 2657 2097
spec 8237 1260 8238
spec 8231 8118 8239
refl 8146
law 8241
subst 8226 8146 8221 8240 8242
refl 8222
law 8244
subst 8225 8221 8146 8243 8245
addS 8127 8138
law 8247
subst 8144 8222 8147 8246 8248
subst 8144 8147 8123 8220 8249
+ 8129 198
= 8136 8251
= 1 8141
= 8141 1
* 173 1492
* 367 8117
* 8255 8256
* 454 8109
* 1 8258
= 8259 8134
* 251 8108
= 1 8261
= 8261 1
* 173 5
* 251 8264
* 251 17
* 228 8266
= 8267 239
refl 8265
law 8269
subst 8268 8264 367 2097 8270
+ 7763 6034
+ 6057 8272
+ 5 8273
= 1 8267
= 8267 1
+ 5 6057
* 1611 8277
* 1677 6040
= 8279 1
+ 8277 8272
+ 6040 1
+ 17 7457
= 8282 8283
spec 5304 6057 5305
spec 8284 8272 8285
* 51 8277
* 117 8277
+ 8287 8288
* 51 6040
* 132 6040
+ 8290 8291
= 8292 1
+ 8277 8288
+ 6040 8291
= 8295 8282
= 8291 1
+ 6034 7763
+ 1 804
= 7425 8299
spec 15 6034 2097
spec 8300 7763 8301
* 117 6057
+ 153 8303
* 132 806
+ 151 8305
= 8306 1
+ 6034 8303
+ 804 8305
= 8309 7425
= 8305 1
* 5 790
* 17 6029
= 8313 70
refl 8312
law 8315
subst 8314 790 806 6451 8316
* 6034 17
* 804 1
* 17 691
= 8319 8320
spec 7493 117 7494
spec 8321 17 8322
* 153 17
* 151 117
= 8325 553
refl 8324
law 8327
subst 8326 153 6034 6786 8328
= 1 8325
* 151 1
* 132 70
= 8331 8332
spec 6761 5 6762
spec 8333 17 8334
subst 8330 8324 8303 8335 8328
subst 8311 8324 8318 8329 8336
subst 8311 8318 8312 8323 8337
subst 8311 8312 7763 8317 8338
refl 8308
law 8340
subst 8310 8303 7763 8339 8341
+ 1 8305
= 8306 8343
refl 8304
law 8345
subst 8344 153 6034 6786 8346
subst 8307 8308 8298 8342 8347
* 132 25
+ 151 691
= 8349 8350
* 230 8
+ 663 666
= 8352 8353
all 8354
spec 74 117 2097
spec 8355 5 8356
spec 8351 6057 8357
subst 8297 8304 8298 8348 8358
subst 8297 8298 8272 8302 8359
refl 8294
law 8361
subst 8296 8288 8272 8360 8362
+ 1 8291
= 8292 8364
= 8290 1
* 51 6057
+ 348 8367
+ 2551 6832
= 8369 1
+ 5 8367
+ 17 6832
= 8372 25
spec 56 6057 2097
refl 8371
law 8375
subst 8373 8367 6057 8374 8376
+ 1 6832
= 8369 8378
refl 8368
law 8380
subst 8379 348 5 6846 8381
subst 8370 8371 8277 8377 8382
spec 6853 6057 6859
subst 8366 8368 8277 8383 8384
refl 8289
law 8386
subst 8365 8287 8277 8385 8387
subst 8293 8294 8281 8363 8388
spec 6954 8277 6955
subst 8280 8289 8281 8389 8390
subst 8280 8281 8274 8286 8391
* 1611 8264
* 1677 8266
= 8394 6952
= 8266 1
* 1594 5
* 1611 17
= 8398 1
+ 348 69
+ 2551 790
= 8401 1
+ 5 69
+ 17 790
= 8404 25
refl 8403
law 8406
subst 8405 69 6057 7664 8407
= 8401 7788
refl 8400
law 8410
subst 8409 348 5 6846 8411
subst 8402 8403 8277 8408 8412
= 6933 6936
spec 5567 17 5568
spec 8414 5 8415
subst 8399 8400 8277 8413 8416
= 8266 7393
= 251 1
spec 3808 51 3809
= 1 6405
= 6405 1
= 6410 198
add0 17
law 8424
refl 8010
law 8426
subst 8423 8009 17 8425 8427
addS 17 0
law 8429
subst 8422 8010 173 8428 8430
refl 8004
law 8432
subst 8421 8004 173 8431 8433
subst 8419 8004 1594 8420 8434
refl 8264
law 8436
subst 8418 173 1594 8435 8437
subst 8396 8397 8277 8417 8438
refl 8393
law 8440
subst 8395 8264 8277 8439 8441
* 1 8266
= 8267 8443
subst 8444 251 1611 6423 8270
subst 8276 8393 8278 8442 8445
subst 8276 8278 8274 8392 8446
subst 8275 8265 8274 8447 8270
+ 5 6034
* 1594 8449
+ 17 804
* 1611 8451
= 8452 1
+ 6057 7763
+ 8449 8454
+ 806 7862
+ 8451 8456
= 8457 1
+ 6034 8454
+ 5 8459
+ 804 8456
+ 17 8461
= 8462 25
= 8461 1
+ 6057 8298
+ 804 7862
+ 806 8466
= 8467 7457
refl 8465
law 8469
subst 8468 8298 8272 8302 8470
+ 804 7457
+ 806 7425
= 8472 8473
+ 1442 8
+ 1442 1
+ 5 8476
= 8475 8477
all 8478
spec 34 6034 2097
spec 8479 6057 8480
spec 8474 7763 8481
subst 8464 8465 8273 8471 8482
refl 8460
law 8484
subst 8463 8459 8273 8483 8485
+ 8451 1
+ 17 7425
= 8487 8488
spec 5304 6034 5305
spec 8489 8454 8490
subst 8458 8460 8274 8486 8491
* 51 8449
* 17 8449
+ 8493 8494
* 51 8451
* 117 8451
+ 8496 8497
= 8498 1
+ 8449 8494
+ 8451 8497
= 8501 8487
= 8497 1
+ 69 7898
* 117 804
+ 790 8505
= 8506 1
+ 6057 7898
+ 806 8505
= 8509 7457
= 8505 1
* 6057 117
spec 7531 117 7532
* 790 132
= 8514 5899
refl 7908
law 8516
subst 8515 69 6057 7664 8517
= 1 8514
spec 7806 117 7807
subst 8519 7908 7898 8520 8517
subst 8511 7908 8512 8518 8521
subst 8511 8512 7763 8513 8522
refl 8508
law 8524
subst 8510 7898 7763 8523 8525
+ 1 8505
= 8506 8527
refl 8504
law 8529
subst 8528 69 6057 7664 8530
subst 8507 8508 8454 8526 8531
* 117 25
+ 790 623
= 8533 8534
spec 6256 5 6257
spec 8535 6034 8536
subst 8503 8504 8454 8532 8537
refl 8500
law 8539
subst 8502 8494 8454 8538 8540
+ 1 8497
= 8498 8542
= 8496 1
+ 348 7567
* 51 804
+ 2551 8546
= 8547 1
+ 5 7567
+ 17 8546
= 8550 25
spec 56 6034 2097
refl 8549
law 8553
subst 8551 7567 6034 8552 8554
+ 1 8546
= 8547 8556
refl 8545
law 8558
subst 8557 348 5 6846 8559
subst 8548 8549 8449 8555 8560
spec 6853 6034 6859
subst 8544 8545 8449 8561 8562
refl 8495
law 8564
subst 8543 8493 8449 8563 8565
subst 8499 8500 8455 8541 8566
spec 8414 8449 8415
subst 8453 8495 8455 8567 8568
subst 8453 8455 8274 8492 8569
* 1594 1492
* 1611 8108
= 8572 6933
= 8108 1
* 1611 5
* 1677 17
= 8576 1
+ 348 153
+ 2551 151
= 8579 1
+ 5 153
+ 17 151
= 8582 25
refl 8581
law 8584
subst 8583 153 6034 6786 8585
+ 1 151
= 8579 8587
refl 8578
law 8589
subst 8588 348 5 6846 8590
subst 8580 8581 8449 8586 8591
spec 6954 5 6955
subst 8577 8578 8449 8592 8593
= 8108 7393
refl 1492
law 8596
subst 8595 251 1611 6423 8597
subst 8574 8575 8449 8594 8598
refl 8571
law 8600
subst 8573 1492 8449 8599 8601
* 1 8108
= 8261 8603
refl 8255
law 8605
subst 8604 173 1594 8435 8606
subst 8263 8571 8450 8602 8607
subst 8263 8450 8274 8570 8608
subst 8263 8274 8265 8448 8609
subst 8263 8265 2656 8271 8610
subst 8262 8255 2656 8611 8606
* 4303 1
= 8613 8134
= 1 8258
= 8258 1
* 367 251
* 8617 2656
* 454 228
* 8619 4303
* 1 4303
= 8620 8621
= 859 8192
spec 66 367 2097
spec 8623 251 8624
refl 8618
law 8626
subst 8622 8617 2656 8625 8627
= 1 8620
* 8619 1
* 454 239
= 8630 8631
* 506 5
* 8633 1
* 506 59
= 8634 8635
all 8636
spec 86 367 2097
spec 8637 251 8638
spec 8632 2656 8639
subst 8629 8618 8256 8640 8627
subst 8616 8618 8075 8628 8641
refl 8256
law 8643
subst 8615 8256 8075 8642 8644
refl 8076
law 8646
subst 8614 8075 8256 8645 8647
subst 8260 2656 8255 8612 8648
* 8108 1
* 3233 8650
* 8261 859
= 8651 8652
* 3279 59
* 506 1
* 236 8655
= 8654 8656
all 8657
* 231 17
* 8659 59
* 526 70
= 8660 8661
all 8662
all 8663
spec 1126 173 2097
spec 8664 367 8665
spec 8658 1492 8666
spec 8653 8117 8667
subst 8254 8257 8076 8649 8668
refl 8138
law 8670
subst 8253 8138 8076 8669 8671
refl 8132
law 8673
subst 8252 8076 8138 8672 8674
subst 8137 8140 8123 8250 8675
+ 8129 1
= 8130 8677
refl 8128
law 8679
subst 8678 8074 8077 2097 8680
subst 8131 8132 8123 8676 8681
+ 8110 1
* 4304 8683
+ 8129 8228
= 8684 8685
* 8098 8
+ 8099 8234
= 8687 8688
all 8689
spec 74 2657 2097
spec 8690 8118 8691
spec 8686 1 8692
subst 8126 8128 8123 8682 8693
mp 8124 8125 8694
intro 8695
mp 8116 8120 8696
intro 8697
mp 8107 2097 8698
intro 8699
gen 8700
mp 8080 8096 8701
intro 8702
dne 8703
mp 8073 2097 8704
intro 8705
gen 8706
mp 7966 8064 8707
intro 8708
dne 8709
mp 7963 2097 8710
intro 8711
gen 8712
mp 223 2097 8713
intro 8714
dne 8715
intro 8716
intro 8717
intro 8718
intro 8719
gen 8720
gen 8721
gen 8722
gen 8723
mp 1164 7953 8724
intro 8725
* 6029 69
= 8727 1
* 117 83
* 117 69
* 132 8730
= 8731 1
* 117 6358
* 151 153
= 1 8734
spec 8333 70 8334
refl 1122
law 8737
subst 8735 1122 8733 8736 8738
= 8731 691
= 8730 1
* 17 153
= 1 8742
= 8742 1
= 8742 70
refl 6358
law 8746
subst 8745 70 7393 7517 8747
subst 8744 7896 7759 7917 8748
subst 8743 6358 7759 8749 8747
* 17 64
= 8303 1
* 1 69
= 8312 59
refl 8753
law 8755
subst 8754 69 6057 7664 8756
* 7393 5
spec 7509 5 7510
* 70 5
= 8324 7393
refl 8760
law 8762
subst 8761 70 7393 7517 8763
= 1 8324
spec 7492 5 7522
subst 8765 8760 8751 8766 8763
subst 8752 8760 8758 8764 8767
subst 8752 8758 8753 8759 8768
subst 8752 8753 7759 8757 8769
= 8730 623
refl 83
law 8772
subst 8771 59 64 7485 8773
subst 8741 8751 7759 8770 8774
subst 8741 7759 6358 8750 8775
refl 8729
law 8777
subst 8740 83 6358 8776 8778
subst 8732 8733 1122 8739 8779
spec 6760 59 6763
subst 8728 8729 1122 8780 8781
gen 8782
gen 8783
gen 8784
gen 8785
mp 1127 8726 8786
intro 8787
spec 1110 1 2097
mp 1061 8789 2097
* 173 1
* 17 7390
s 8792
= 8791 8793
imp 8794 89
all 8795
imp 8796 89
s 59
* 6 8798
= 8799 1114
spec 8795 8798 2097
s 64
* 198 8802
* 1 1
* 1 8804
s 8805
= 8803 8806
subst 2920 5 198 2097 2922
* 6 5
s 8809
* 2904 8810
= 8811 1
+ 8804 8805
+ 8804 8813
+ 8804 8814
+ 1 8815
+ 1 8816
+ 1 8817
+ 51 8818
+ 51 8819
* 198 198
* 198 8821
s 8822
* 6 6
* 6 8824
s 8825
= 1 8826
= 8826 1
+ 8819 51
+ 1112 1113
+ 1112 8830
+ 1112 8831
+ 5 8832
+ 5 8833
+ 5 8834
+ 51 8835
+ 8836 51
= 8837 1
+ 8818 51
+ 51 8839
+ 8835 51
+ 51 8841
= 8842 420
= 8841 1
+ 51 8817
+ 1 8845
spec 6889 8817 6891
+ 8817 51
+ 1 8848
+ 8834 51
+ 5 8850
= 8851 8
= 8850 1
+ 51 8816
+ 1 8854
spec 6889 8816 6891
+ 8816 51
+ 1 8857
+ 8833 51
+ 5 8859
= 8860 8
= 8859 1
+ 51 8815
+ 1 8863
spec 6889 8815 6891
+ 8815 51
+ 1 8866
+ 8832 51
+ 5 8868
= 8869 8
= 8868 1
+ 51 8814
+ 8804 8872
+ 1112 420
+ 1112 1
+ 51 8875
= 8874 8876
+ 7390 8
+ 7390 1
+ 5 8879
= 8878 8880
all 8881
spec 34 8804 2097
spec 8882 51 8883
spec 8877 8814 8884
+ 8814 51
+ 8804 8886
+ 8831 51
+ 1112 8888
= 8889 8875
= 8888 1
+ 51 8813
+ 8804 8892
spec 8877 8813 8884
+ 8813 51
+ 8804 8895
+ 8830 51
+ 1112 8897
= 8898 8875
= 8897 1
+ 51 8805
+ 8804 8901
spec 8877 8805 8884
+ 8805 51
+ 8804 8904
+ 1113 51
+ 1112 8906
= 8907 8875
+ 1113 1
+ 1 1113
= 8909 8910
spec 15 8805 2097
spec 8911 51 8912
refl 8905
law 8914
subst 8908 8904 8901 8913 8915
+ 8830 1
+ 1112 8909
= 8917 8918
+ 7390 5
+ 8920 1
= 8921 8878
all 8922
spec 23 8804 2097
spec 8923 8805 8924
spec 8919 51 8925
subst 8900 8905 8902 8916 8926
subst 8900 8902 8892 8903 8927
refl 8896
law 8929
subst 8899 8895 8892 8928 8930
+ 8831 1
+ 1112 8917
= 8932 8933
spec 8923 8813 8924
spec 8934 51 8935
subst 8891 8896 8893 8931 8936
subst 8891 8893 8872 8894 8937
refl 8887
law 8939
subst 8890 8886 8872 8938 8940
+ 8832 1
+ 1112 8932
= 8942 8943
spec 8923 8814 8924
spec 8944 51 8945
subst 8871 8887 8873 8941 8946
subst 8871 8873 8863 8885 8947
refl 8867
law 8949
subst 8870 8866 8863 8948 8950
+ 8833 1
+ 5 8942
= 8952 8953
spec 22 8815 5347
spec 8954 51 8955
subst 8862 8867 8864 8951 8956
subst 8862 8864 8854 8865 8957
refl 8858
law 8959
subst 8861 8857 8854 8958 8960
+ 8834 1
+ 5 8952
= 8962 8963
spec 22 8816 5347
spec 8964 51 8965
subst 8853 8858 8855 8961 8966
subst 8853 8855 8845 8856 8967
refl 8849
law 8969
subst 8852 8848 8845 8968 8970
+ 8835 1
+ 5 8962
= 8972 8973
spec 22 8817 5347
spec 8974 51 8975
subst 8844 8849 8846 8971 8976
subst 8844 8846 8819 8847 8977
refl 8840
law 8979
subst 8843 8839 8819 8978 8980
+ 8836 1
+ 51 8972
= 8982 8983
spec 7440 8818 7441
spec 8984 51 8985
subst 8838 8840 8820 8981 8986
s 8819
= 1 8837
+ 8819 0
s 8990
+ 8836 0
s 8992
= 8993 198
add0 8819
law 8995
refl 8991
law 8997
subst 8994 8990 8819 8996 8998
addS 8819 0
law 9000
subst 8838 8991 8988 8999 9001
refl 8829
law 9003
subst 8989 8829 8988 9002 9004
= 8826 198
= 8825 1
+ 1 8804
+ 1 9008
+ 51 9009
* 420 9010
+ 5 1112
+ 5 9012
+ 51 9013
* 5563 9014
= 9015 1
+ 1 8814
+ 9010 9017
+ 5 8831
+ 9014 9019
= 9020 1
+ 9009 9017
+ 51 9022
+ 9013 9019
+ 51 9024
= 9025 420
= 9024 1
+ 9008 9017
+ 1 9028
+ 9012 9019
+ 5 9030
= 9031 8
= 9030 1
+ 8804 9017
+ 1 9034
+ 1112 9019
+ 5 9036
= 9037 8
+ 1112 8
+ 5 8875
= 9039 9040
spec 8882 1 8883
spec 9041 8814 9042
refl 9035
law 9044
subst 9038 9034 8816 9043 9045
+ 9012 1
= 9047 9040
spec 22 8804 5347
spec 9048 9017 9049
subst 9033 9035 8817 9046 9050
refl 9029
law 9052
subst 9032 9028 8817 9051 9053
+ 9013 1
+ 5 9047
= 9055 9056
spec 22 9008 5347
spec 9057 9017 9058
subst 9027 9029 8818 9054 9059
refl 9023
law 9061
subst 9026 9022 8818 9060 9062
+ 9014 1
+ 51 9055
= 9064 9065
spec 7440 9009 7441
spec 9066 9017 9067
subst 9021 9023 8819 9063 9068
* 51 9010
* 1 9010
+ 9070 9071
* 51 9014
* 5 9014
+ 9073 9074
= 9075 1
+ 9010 9071
+ 9014 9074
= 9078 9064
= 9074 1
* 1 9009
+ 52 9081
* 5 9013
+ 1473 9083
= 9084 1
+ 1 9081
+ 5 9083
= 9087 8
= 9083 1
* 1 9008
+ 8804 9090
* 5 9012
+ 1112 9092
= 9093 8875
* 5 8
+ 1112 59
= 9095 9096
spec 73 1 5452
spec 9097 8804 9098
refl 9091
law 9100
subst 9094 9090 8813 9099 9101
spec 9097 9008 9098
subst 9089 9091 8814 9102 9103
refl 9086
law 9105
subst 9088 9081 8814 9104 9106
+ 1 9083
= 9084 9108
refl 9082
law 9110
subst 9109 52 1 5460 9111
subst 9085 9086 9017 9107 9112
spec 5467 9009 5468
subst 9080 9082 9017 9113 9114
refl 9077
law 9116
subst 9079 9071 9017 9115 9117
+ 1 9074
= 9075 9119
= 9073 1
* 51 9009
+ 2187 9122
* 51 9013
+ 2187 9124
= 9125 1
+ 51 9122
+ 51 9124
= 9128 420
= 9124 1
* 51 9008
+ 55 9131
* 51 9012
+ 348 9133
= 9134 1
+ 1 9131
+ 5 9133
= 9137 8
= 9133 1
* 51 8804
+ 55 9140
* 51 1112
+ 348 9142
= 9143 1
+ 1 9140
+ 5 9142
= 9146 8
spec 56 8804 2097
refl 9145
law 9149
subst 9147 9140 8804 9148 9150
+ 1 9142
= 9143 9152
refl 9141
law 9154
subst 9153 55 1 5964 9155
subst 9144 9145 9008 9151 9156
spec 6857 1 6858
spec 6856 8804 9158
subst 9139 9141 9008 9157 9159
refl 9136
law 9161
subst 9138 9131 9008 9160 9162
+ 1 9133
= 9134 9164
refl 9132
law 9166
subst 9165 55 1 5964 9167
subst 9135 9136 9009 9163 9168
spec 6856 9008 9158
subst 9130 9132 9009 9169 9170
refl 9127
law 9172
subst 9129 9122 9009 9171 9173
+ 1 9124
= 9125 9175
refl 9123
law 9177
subst 9176 2187 51 2188 9178
subst 9126 9127 9010 9174 9179
spec 7585 9009 7586
subst 9121 9123 9010 9180 9181
refl 9072
law 9183
subst 9120 9070 9010 9182 9184
subst 9076 9077 9018 9118 9185
spec 5567 1 5568
spec 5566 9010 9187
subst 9016 9072 9018 9186 9188
subst 9016 9018 8819 9069 9189
* 420 8821
* 5563 8824
= 9192 5564
= 8824 1
* 420 420
* 5563 5563
= 9196 1
+ 420 9008
spec 7439 9008 8030
* 1 420
+ 7583 9200
* 51 5563
* 5 5563
+ 9202 9203
= 9204 1
+ 420 9200
+ 5563 9203
= 9207 7438
= 9203 1
+ 52 8804
+ 1473 1112
+ 1 1112
= 9211 9212
refl 9210
law 9214
subst 9213 52 1 5460 9215
spec 5467 1 5468
subst 9209 9210 9008 9216 9217
refl 9206
law 9219
subst 9208 9200 9008 9218 9220
+ 1 9203
= 9204 9222
= 9202 1
+ 2187 348
= 9225 1
+ 51 55
+ 51 348
= 9228 420
refl 9227
law 9230
subst 9229 55 1 5964 9231
+ 1 348
= 9225 9233
refl 7584
law 9235
subst 9234 2187 51 2188 9236
subst 9226 9227 420 9232 9237
spec 7585 1 7586
subst 9224 7584 420 9238 9239
refl 9201
law 9241
subst 9223 7583 420 9240 9242
subst 9205 9206 9198 9221 9243
spec 5566 420 9187
subst 9197 9201 9198 9244 9245
subst 9197 9198 9010 9199 9246
* 420 198
* 5563 6
= 9249 5564
refl 9248
law 9251
subst 9250 198 420 8053 9252
* 1 6
= 8824 9254
refl 8821
law 9256
subst 9255 198 420 8053 9257
subst 9194 9248 9195 9253 9258
subst 9194 9195 9010 9247 9259
refl 9191
law 9261
subst 9193 8821 9010 9260 9262
* 1 8824
= 8825 9264
refl 8822
law 9266
subst 9265 198 420 8053 9267
subst 9007 9191 9011 9263 9268
subst 9007 9011 8819 9190 9269
refl 8823
law 9271
subst 9006 8822 8819 9270 9272
subst 8828 8988 8829 9005 9273
subst 8828 8829 8820 8987 9274
subst 8827 8823 8820 9275 9272
+ 51 420
+ 51 9008
* 9277 9278
+ 51 5563
+ 51 9012
* 9280 9281
= 9282 1
+ 1 9017
+ 51 9284
+ 9278 9285
+ 5 9019
+ 51 9287
+ 9281 9288
= 9289 1
+ 9008 9285
+ 51 9291
+ 9012 9288
+ 51 9293
= 9294 420
= 9293 1
+ 8804 9285
+ 1 9297
+ 1112 9288
+ 5 9299
= 9300 8
= 9299 1
+ 8804 9284
+ 51 9303
+ 1112 9287
+ 51 9305
= 9306 420
= 9305 1
spec 9041 9017 9042
subst 9308 9035 8817 9046 9309
refl 9304
law 9311
subst 9307 9303 8817 9310 9312
spec 8877 9284 8884
subst 9302 9304 8845 9313 9314
refl 9298
law 9316
subst 9301 9297 8845 9315 9317
spec 9048 9285 9049
subst 9296 9298 8846 9318 9319
subst 9296 8846 8819 8847 9320
refl 9292
law 9322
subst 9295 9291 8819 9321 9323
+ 9281 1
+ 51 9047
= 9325 9326
spec 7440 9008 7441
spec 9327 9285 9328
subst 9290 9292 8820 9324 9329
* 51 9278
* 420 9278
+ 9331 9332
* 51 9281
* 5563 9281
+ 9334 9335
= 9336 1
+ 9278 9332
+ 9281 9335
= 9339 9325
= 9335 1
+ 1 8813
+ 9278 9342
+ 5 8830
+ 9281 9344
= 9345 1
+ 9008 9342
+ 51 9347
+ 9012 9344
+ 51 9349
= 9350 420
= 9349 1
+ 8804 9342
+ 1 9353
+ 1112 9344
+ 5 9355
= 9356 8
spec 9041 8813 9042
refl 9354
law 9359
subst 9357 9353 9017 9358 9360
spec 9048 9342 9049
subst 9352 9354 9284 9361 9362
refl 9348
law 9364
subst 9351 9347 9284 9363 9365
spec 9327 9342 9328
subst 9346 9348 9285 9366 9367
* 1 9278
+ 9331 9369
* 5 9281
+ 9334 9371
= 9372 1
+ 9278 9369
+ 9281 9371
= 9375 9325
= 9371 1
+ 52 9090
+ 1473 9092
= 9379 1
+ 1 9090
+ 5 9092
= 9382 8
refl 9381
law 9384
subst 9383 9090 8813 9099 9385
+ 1 9092
= 9379 9387
refl 9378
law 9389
subst 9388 52 1 5460 9390
subst 9380 9381 9342 9386 9391
spec 5467 9008 5468
subst 9377 9378 9342 9392 9393
refl 9374
law 9395
subst 9376 9369 9342 9394 9396
+ 1 9371
= 9372 9398
= 9334 1
+ 2187 9131
+ 2187 9133
= 9402 1
+ 51 9131
+ 51 9133
= 9405 420
refl 9404
law 9407
subst 9406 9131 9008 9160 9408
= 9402 9164
refl 9401
law 9411
subst 9410 2187 51 2188 9412
subst 9403 9404 9278 9409 9413
spec 7585 9008 7586
subst 9400 9401 9278 9414 9415
refl 9370
law 9417
subst 9399 9331 9278 9416 9418
subst 9373 9374 9343 9397 9419
spec 5566 9278 9187
subst 9341 9370 9343 9420 9421
subst 9341 9343 9285 9368 9422
refl 9338
law 9424
subst 9340 9332 9285 9423 9425
+ 1 9335
= 9336 9427
refl 9333
law 9429
subst 9428 9331 9278 9416 9430
subst 9337 9338 9286 9426 9431
* 9280 1
+ 55 5564
= 9433 9434
spec 5567 420 5568
spec 9435 9278 9436
subst 9283 9333 9286 9432 9437
subst 9283 9286 8820 9330 9438
* 198 1
s 9440
* 9277 9441
* 9280 8810
= 9443 9433
= 8810 1
+ 9008 51
+ 9012 51
= 9447 1
+ 51 8804
+ 1 9449
spec 6889 8804 6891
+ 8804 51
+ 1 9452
+ 1112 51
+ 5 9454
= 9455 8
= 8875 9212
spec 15 8804 2097
spec 9457 51 9458
refl 9453
law 9460
subst 9456 9452 9449 9459 9461
spec 9048 51 9049
subst 9448 9453 9450 9462 9463
subst 9448 9450 9278 9451 9464
s 9008
= 1 9447
+ 9008 0
s 9468
+ 9012 0
s 9470
= 9471 198
add0 9008
law 9473
refl 9469
law 9475
subst 9472 9468 9008 9474 9476
addS 9008 0
law 9478
subst 9448 9469 9466 9477 9479
refl 9446
law 9481
subst 9467 9446 9466 9480 9482
= 8810 198
= 8809 1
* 420 1
* 5563 5
= 9487 1
+ 55 8804
+ 348 1112
= 9490 9212
refl 9489
law 9492
subst 9491 55 1 5964 9493
spec 5566 1 9187
subst 9488 9489 9008 9494 9495
= 8809 64
refl 9440
law 9498
subst 9497 198 420 8053 9499
subst 9485 9486 9008 9496 9500
refl 9441
law 9502
subst 9484 9440 9008 9501 9503
subst 9445 9466 9446 9483 9504
subst 9445 9446 9278 9465 9505
refl 9442
law 9507
subst 9444 9441 9278 9506 9508
* 1 8810
= 8811 9510
s 198
= 2904 1
+ 420 51
+ 5563 51
= 9515 1
+ 51 8034
+ 51 8002
= 9518 420
refl 9517
law 9520
subst 9519 8034 420 8036 9521
spec 7439 51 8030
subst 9516 9517 9277 9522 9523
s 420
= 1 9515
+ 420 0
s 9527
+ 5563 0
s 9529
= 9530 198
add0 420
law 9532
refl 9528
law 9534
subst 9531 9527 420 9533 9535
addS 420 0
law 9537
subst 9516 9528 9525 9536 9538
refl 9514
law 9540
subst 9526 9514 9525 9539 9541
= 2904 198
refl 9512
law 9544
subst 9543 198 420 8053 9545
subst 9513 9525 9514 9542 9546
subst 9513 9514 9277 9524 9547
* 9512 9441
refl 9549
law 9550
subst 9511 9512 9277 9548 9551
subst 8812 9442 9279 9509 9552
subst 8812 9279 8820 9439 9553
subst 8812 8820 8823 9276 9554
subst 8807 198 5 8808 9555
mp 8800 8801 9556
intro 9557
mp 8797 2097 9558
intro 9559
gen 9560
mp 201 8790 9561
intro 9562
dne 9563
intro 9564
gen 9565
mp 1120 8788 9566
intro 9567
spec 203 1 2097
= 0 1
imp 9570 89
imp 1061 9571
spec 194 0 2097
spec 9572 1 9573
mp 1061 9574 2097
subst 7285 1 0 2097 7287
mp 9570 9575 9576
intro 9577
mp 197 9569 9578
intro 9579
gen 9580
mp 1111 9568 9581
intro 9582
= 8 251
imp 9584 89
all 9585
imp 9586 89
imp 9587 1095
imp 1061 9588
all 9589
imp 9590 1099
imp 9591 89
imp 9592 89
imp 1061 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 1107 9598
all 9599
imp 620 1095
imp 1061 9601
all 9602
imp 9603 205
imp 9604 89
imp 9605 89
imp 1061 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
ind 1107
= 59 173
imp 9613 89
all 9614
imp 9615 89
imp 620 9616
imp 1061 9617
all 9618
imp 107 89
imp 9619 9620
imp 9621 89
imp 9622 89
imp 424 9623
imp 9624 89
spec 9609 198 2097
mp 424 2097 7968
= 420 0
imp 9628 89
all 9629
imp 9630 89
spec 186 0 2097
imp 113 1061
imp 1057 9633
all 9634
spec 130 51 2097
spec 9635 1 9636
spec 9634 0 9637
mp 1061 9638 2097
mp 620 9639 2097
mp 9631 9632 9640
intro 9641
dne 9642
intro 9643
intro 9644
gen 9645
mp 9619 2097 9646
mp 107 9647 4680
intro 9648
mp 9622 9627 9649
intro 9650
mp 9625 9626 9651
intro 9652
mp 9611 9612 9653
= 8 228
imp 9655 89
all 9656
imp 9657 89
imp 9658 1095
imp 1061 9659
all 9660
imp 1307 89
imp 9661 9662
imp 9663 89
imp 9664 89
imp 1061 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
* 5 173
= 420 9671
imp 9672 89
all 9673
imp 9674 89
* 17 251
= 59 9676
imp 9677 89
all 9678
imp 9679 89
imp 9587 9680
imp 1061 9681
all 9682
= 118 9671
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 9683 9688
imp 9689 89
imp 9690 89
imp 9675 9691
imp 9692 89
spec 9668 9254 2097
= 420 173
imp 9695 89
all 9696
imp 9697 89
spec 1068 1 2097
spec 1067 6 9699
mp 1061 9700 2097
spec 424 5 2097
mp 9698 9701 9702
mp 9675 2097 9703
= 1 173
imp 9705 89
= 70 117
imp 9707 89
all 9708
imp 9709 89
= 70 153
imp 9711 89
all 9712
imp 9713 89
imp 9710 9714
spec 1076 1 2097
spec 1075 5 9716
spec 9715 173 9717
imp 1135 1179
imp 1061 9719
spec 9720 1 2097
mp 1061 9721 2097
spec 1078 17 7269
spec 214 173 7267
mp 9587 9724 2097
mp 9706 9725 2097
mp 268 9723 9726
mp 1091 9722 9727
mp 1095 9718 9728
mp 9680 2097 9729
intro 9730
= 64 9671
spec 9678 5 2097
= 7393 9676
subst 7285 1 173 2097 7287
* 1 251
= 256 9736
spec 66 173 2097
spec 9737 5 9738
subst 9734 173 1 9735 9739
mp 9732 9733 9740
intro 9741
mp 9680 2097 9742
intro 9743
mp 9706 9731 9744
intro 9745
dne 9746
intro 9747
intro 9748
gen 9749
mp 9683 2097 9750
= 8 9671
imp 9752 89
all 9753
imp 9754 89
spec 3800 1 3801
spec 4852 9254 9756
mp 126 9757 2097
spec 1086 1 2097
spec 1085 6 9759
mp 9698 9760 9702
mp 9755 9758 9761
mp 9687 9751 9762
intro 9763
mp 9690 9704 9764
intro 9765
mp 9693 9694 9766
intro 9767
intro 9768
mp 126 2097 2097
intro 9770
intro 9771
mp 1100 2097 9772
intro 9773
dne 9774
mp 126 9769 9775
intro 9776
mp 1098 2097 2097
intro 9778
intro 9779
mp 1100 2097 9780
intro 9781
dne 9782
mp 1098 9777 9783
intro 9784
mp 1101 2097 2097
intro 9786
intro 9787
mp 1103 2097 9788
intro 9789
dne 9790
mp 1101 9785 9791
intro 9792
mp 1103 2097 3975
intro 9794
dne 9795
mp 1061 9793 9796
intro 9797
mp 1104 9798 2097
mp 9670 2097 9799
intro 9800
gen 9801
mp 1106 2097 9802
intro 9803
dne 9804
intro 9805
gen 9806
mp 9600 9654 9807
gen 9808
mp 1109 9583 9809
intro 9810
+ 5401 1
= 9812 69
imp 9813 89
all 9814
imp 9815 89
= 25 5401
imp 9817 89
all 9818
imp 9819 89
= 118 2203
imp 9821 89
all 9822
imp 9823 89
+ 2203 1
= 9825 5
imp 9826 89
all 9827
imp 9828 89
imp 9829 126
imp 9824 9830
spec 4853 1473 4854
spec 9831 59 9832
= 5 1473
imp 2882 126
spec 115 5 2097
spec 9835 1473 9836
= 1 5401
refl 1473
law 9839
subst 9838 1473 5 5424 9840
mp 9834 9837 9841
mp 9820 9833 9842
= 9825 153
imp 9844 89
all 9845
imp 9846 89
imp 1061 9847
imp 7080 9848
= 152 689
imp 9850 89
all 9851
imp 9852 89
imp 113 9853
imp 4903 9854
all 9855
= 1597 117
imp 9857 89
all 9858
imp 9859 89
* 230 17
+ 9861 1
= 9862 153
imp 9863 89
all 9864
imp 9865 89
imp 113 9866
imp 9860 9867
all 9868
all 9869
spec 162 5 2097
spec 9870 5 9871
spec 9856 51 9872
spec 9849 1 9873
mp 4010 9874 4012
mp 1061 9875 2097
mp 9816 9843 9876
intro 9877
gen 9878
gen 9879
mp 1087 9811 9880
intro 9881
+ 8004 1
= 9883 8002
imp 9884 89
all 9885
imp 9886 89
= 6124 18
imp 9888 89
all 9889
imp 9890 89
imp 9891 1760
all 9892
spec 171 5 2097
spec 9893 1 9894
spec 169 51 9895
= 174 8002
imp 9897 89
all 9898
imp 9899 89
= 9883 173
imp 9901 89
all 9902
imp 9903 89
+ 6405 1
= 9905 251
imp 9906 89
all 9907
imp 9908 89
= 9905 5
imp 9910 89
all 9911
imp 9912 89
imp 2642 9913
imp 9909 9914
+ 5576 1
= 9916 17
imp 9917 89
all 9918
imp 9919 89
= 9916 5
imp 9921 89
all 9922
imp 9923 89
imp 113 9924
imp 9920 9925
all 9926
spec 130 8002 2097
spec 9927 6 9928
spec 9915 8034 9929
= 8002 6
imp 8006 9913
spec 115 8002 2097
spec 9932 6 9933
refl 6
law 9935
subst 9705 6 5563 8023 9936
subst 8006 5563 6 9937 8003
mp 9931 9934 9938
mp 9904 9930 9939
= 7 8002
imp 9941 89
all 9942
imp 9943 89
= 391 173
imp 9945 89
all 9946
imp 9947 89
imp 191 2642
imp 9948 9949
spec 4073 198 4074
spec 9950 8034 9951
mp 178 9952 2097
= 198 8034
imp 8033 191
spec 115 198 2097
spec 9955 8034 9956
subst 8037 8034 420 8036 8051
subst 8033 420 8034 9958 8053
mp 9954 9957 9959
mp 9944 9953 9960
mp 9900 9940 9961
mp 9887 9896 9962
intro 9963
gen 9964
gen 9965
mp 1080 9882 9966
intro 9967
= 691 790
imp 9969 89
all 9970
imp 9971 89
* 117 64
= 9973 69
spec 9970 64 2097
* 132 6057
= 9976 1
* 623 5
* 689 17
= 9979 7393
refl 9978
law 9981
subst 9980 623 17 2097 9982
= 1 9979
spec 6761 1 6762
spec 6288 5 9985
subst 9984 9978 9973 9986 9982
subst 9977 9978 69 9983 9987
mp 9974 9975 9988
intro 9989
mp 9972 2097 9990
intro 9991
gen 9992
mp 626 2097 9993
intro 9994
dne 9995
intro 9996
gen 9997
gen 9998
gen 9999
mp 1077 9968 10000
intro 10001
+ 2187 1
= 10003 69
imp 10004 89
all 10005
imp 10006 89
= 420 2187
imp 10008 89
all 10009
imp 10010 89
= 10003 5
imp 10012 89
all 10013
imp 10014 89
imp 10015 1061
imp 10011 10016
spec 9635 2187 9636
spec 10017 59 10018
= 51 2187
= 51 1
imp 10021 1061
spec 115 51 2097
spec 10022 2187 10023
= 1 2187
refl 2187
law 10026
subst 10025 2187 51 2188 10027
mp 10020 10024 10028
mp 10011 10019 10029
= 10003 153
imp 10031 89
all 10032
imp 10033 89
imp 1061 10034
imp 1241 10035
= 4922 689
imp 10037 89
all 10038
imp 10039 89
imp 113 10040
imp 1131 10041
all 10042
spec 4937 5 4938
spec 10043 51 10044
spec 10036 1 10045
mp 1057 10046 2097
mp 1061 10047 2097
mp 10007 10030 10048
intro 10049
intro 10050
gen 10051
gen 10052
mp 1069 10002 10053
intro 10054
= 51 355
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 353 10060
imp 10061 89
= 51 290
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 288 10067
imp 10068 89
s 6549
+ 10070 1
= 10071 373
imp 10072 89
all 10073
imp 10074 89
+ 378 6549
= 51 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 10075 10081
imp 10082 89
imp 10069 10083
imp 366 10084
all 10085
all 10086
imp 10062 89
imp 10087 10088
imp 10089 89
imp 10090 89
imp 10062 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
spec 1050 51 2097
s 2187
= 347 10098
imp 10099 89
all 10100
imp 10101 89
* 1 10098
+ 10103 51
= 51 10104
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 10102 10109
imp 10110 89
* 173 51
s 10112
= 7 10113
imp 10114 89
all 10115
imp 10116 89
* 1 10113
+ 10118 5
= 51 10119
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 10117 10124
imp 10125 89
s 6034
+ 10127 1
* 371 51
s 10129
= 10128 10130
imp 10131 89
all 10132
imp 10133 89
* 1 10130
+ 10135 6034
= 51 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10134 10141
imp 10142 89
imp 10126 10143
imp 366 10144
all 10145
all 10146
imp 10111 89
imp 10147 10148
imp 10149 89
imp 10150 89
imp 10111 10151
imp 10152 89
spec 10094 51 2097
+ 346 0
= 10155 10098
spec 10100 0 2097
= 10155 1
+ 51 51
= 1 10098
= 10098 1
= 1 10159
= 10159 1
+ 51 0
s 10164
= 10165 198
add0 51
law 10167
refl 10165
law 10169
subst 10166 10164 51 10168 10170
addS 51 0
law 10172
subst 10163 10165 346 10171 10173
refl 10159
law 10175
subst 10162 10159 346 10174 10176
= 10098 198
refl 10098
law 10179
subst 10178 2187 51 2188 10180
subst 10161 346 10159 10177 10181
subst 10160 10098 10159 10182 10180
+ 10159 0
add0 10159
law 10185
= 10155 8039
refl 10155
law 10188
subst 10187 346 10159 10177 10189
subst 10158 10184 10159 10186 10190
subst 10158 10159 10098 10183 10191
mp 10156 10157 10192
intro 10193
mp 10102 2097 10194
* 0 10098
+ 10196 51
= 51 10197
spec 10106 0 2097
= 1 10197
= 10197 1
+ 0 51
spec 3 51 2097
= 10197 8034
= 10196 1
* 0 10159
spec 49 10159 2097
= 10196 48
refl 10196
law 10209
subst 10208 10098 10159 10182 10210
subst 10205 10206 0 10207 10211
refl 10197
law 10213
subst 10204 10196 0 10212 10214
subst 10201 10202 51 10203 10215
subst 10200 10197 51 10216 10214
mp 10198 10199 10217
intro 10218
mp 10108 10195 10219
intro 10220
mp 10111 2097 10221
mp 10147 2097 4086
mp 10111 10223 10221
intro 10224
mp 10150 10222 10225
intro 10226
mp 10153 10154 10227
intro 10228
mp 10096 10097 10229
intro 10230
gen 10231
mp 1053 10055 10232
intro 10233
imp 900 89
mp 878 2097 2097
intro 10236
intro 10237
mp 880 2097 10238
intro 10239
dne 10240
imp 1692 1811
all 10242
all 10243
imp 10244 1713
imp 10245 89
imp 10246 89
imp 362 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
= 391 1699
imp 10256 89
all 10257
imp 10258 89
+ 1704 117
= 17 10260
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 10259 10265
imp 10266 89
imp 10267 89
imp 1695 10268
imp 10269 89
imp 10270 89
imp 362 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 1307
imp 10255 10280
imp 1794 1915
all 10282
all 10283
imp 10284 1858
imp 10285 89
imp 10286 89
imp 362 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
= 391 1817
imp 10296 89
all 10297
imp 10298 89
+ 1822 117
= 17 10300
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
imp 10299 10305
imp 10306 89
imp 10307 89
imp 1814 10308
imp 10309 89
imp 10310 89
imp 362 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 113
imp 10295 10320
all 10321
imp 505 2011
all 10323
all 10324
imp 10325 597
imp 10326 89
imp 10327 89
imp 362 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 505 1915
all 10337
all 10338
imp 10339 541
imp 10340 89
imp 10341 89
imp 362 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 113
imp 10336 10351
all 10352
all 10353
imp 505 2075
all 10355
all 10356
imp 10357 597
imp 10358 89
imp 10359 89
imp 362 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10368 609
all 10369
all 10370
all 10371
imp 3566 10372
spec 615 367 2097
spec 10373 230 10374
= 2955 367
imp 10376 89
all 10377
imp 10378 89
= 904 939
imp 10380 89
all 10381
imp 10382 89
= 1781 1697
imp 10384 89
all 10385
imp 10386 89
= 2968 5
imp 10388 89
all 10389
imp 10390 89
imp 10391 3566
imp 10387 10392
= 1886 17
imp 10394 89
all 10395
imp 10396 89
= 1886 5
imp 10398 89
all 10399
imp 10400 89
imp 113 10401
imp 10397 10402
all 10403
spec 130 367 2097
spec 10404 449 10405
spec 10393 230 10406
spec 107 367 2097
mp 10383 10407 10408
imp 3551 89
= 7 454
imp 10411 89
all 10412
imp 10413 89
imp 10410 10414
spec 226 230 2097
spec 10415 367 10416
mp 10235 10417 2097
mp 10379 10409 10418
mp 908 10375 10419
spec 10354 132 10420
spec 10322 17 10421
spec 10281 5 10422
mp 966 10423 2097
mp 1010 10424 2097
mp 122 10241 10425
subst 7285 1 0 10426 7287
spec 92 117 2097
subst 1768 0 1 10427 10428
mp 750 2097 10429
intro 10430
imp 7973 739
imp 137 196
imp 10433 89
imp 10432 10434
imp 10435 89
imp 10436 1768
+ 132 666
= 767 10438
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
+ 132 820
= 10446 832
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 1760 123
imp 1755 196
imp 10455 89
imp 10454 10456
imp 10457 89
imp 10458 1873
all 10459
imp 10453 10460
= 859 5
imp 10462 89
all 10463
imp 10464 89
imp 746 10465
all 10466
imp 867 10467
all 10468
spec 755 117 2097
spec 10469 5 10470
spec 10461 17 10471
= 821 832
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
+ 17 820
+ 230 822
= 10480 10481
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10479 10488
+ 17 857
+ 117 859
= 10490 10491
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 867 10498
all 10499
spec 711 117 2097
spec 10500 17 10501
spec 10489 5 10502
imp 10279 10479
imp 10255 10504
imp 10319 867
imp 10295 10506
all 10507
+ 117 8633
+ 17 8655
= 10509 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10350 10517
imp 10336 10518
all 10519
all 10520
+ 506 663
+ 454 666
= 10522 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
+ 565 820
= 10531 832
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
* 565 5
+ 117 10539
* 565 1
+ 17 10541
= 10540 10542
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
imp 552 10549
imp 10368 10550
all 10551
all 10552
all 10553
imp 10538 10554
* 967 5
+ 117 10556
* 967 1
+ 17 10558
= 10557 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 552 10566
imp 608 10567
all 10568
all 10569
all 10570
imp 867 10571
all 10572
spec 875 117 2097
spec 10573 367 10574
spec 10555 230 10575
= 904 506
imp 10577 89
all 10578
imp 10579 89
imp 10580 897
= 1781 454
imp 10582 89
all 10583
imp 10584 89
imp 10585 196
imp 10586 89
imp 10581 10587
imp 10588 89
+ 565 69
+ 506 70
= 10590 10591
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10589 10598
= 25 565
imp 10600 89
all 10601
imp 10602 89
imp 10603 4318
imp 10397 196
imp 10605 89
imp 10604 10606
imp 10607 89
+ 967 69
= 10609 883
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10608 10616
all 10617
imp 4321 10618
spec 894 367 2097
spec 10619 230 10620
mp 900 10621 2097
spec 10599 117 10622
mp 913 10623 2097
mp 10530 10576 10624
spec 10521 132 10625
spec 10508 17 10626
spec 10505 5 10627
mp 966 10628 2097
mp 1010 10629 2097
mp 683 10503 10630
mp 10445 10472 10631
spec 10437 1 10632
mp 881 10633 2097
mp 750 2097 10634
intro 10635
mp 10235 10431 10636
intro 10637
dne 10638
intro 10639
intro 10640
intro 10641
intro 10642
gen 10643
gen 10644
gen 10645
gen 10646
gen 10647
gen 10648
gen 10649
mp 1021 10234 10650
intro 10651
* 5 0
+ 117 10653
+ 17 59
= 10654 10655
imp 10656 89
all 10657
imp 10658 89
spec 888 0 2097
* 1 0
+ 17 10661
+ 5 52
= 10662 10663
spec 10657 51 2097
= 10654 1
= 117 1
= 18 1
+ 17 1473
= 1 10669
= 10669 1
= 10669 25
refl 10663
law 10673
subst 10672 52 1 5460 10674
subst 10671 8 13 5613 10675
subst 10670 10663 13 10676 10674
subst 10668 13 10663 10677 5613
= 1 18
mp 877 2097 2097
intro 10680
intro 10681
mp 880 2097 10682
intro 10683
dne 10684
mp 742 10685 2097
refl 8
law 10687
subst 10679 8 17 10686 10688
subst 10667 8 10663 10678 10689
= 10654 118
mul0 1
law 10692
refl 10662
law 10694
subst 10691 10661 0 10693 10695
subst 10666 8009 17 8425 10696
subst 10666 17 10663 10690 10697
mp 10664 10665 10698
intro 10699
mp 10659 10660 10700
intro 10701
intro 10702
gen 10703
intro 10704
gen 10705
gen 10706
mp 895 10652 10707
intro 10708
imp 2245 581
all 10710
all 10711
= 229 2254
imp 10713 89
all 10714
imp 10715 89
+ 2259 132
= 17 10717
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 10716 10722
imp 10723 89
imp 10724 89
imp 10712 10725
imp 10726 89
imp 10727 89
imp 362 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
= 391 2254
imp 10737 89
all 10738
imp 10739 89
+ 2259 117
= 17 10741
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 10740 10746
imp 10747 89
imp 10748 89
imp 2248 10749
imp 10750 89
imp 10751 89
imp 362 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 867
imp 10736 10761
all 10762
all 10763
imp 871 10764
all 10765
imp 366 522
all 10767
all 10768
= 229 349
imp 10770 89
all 10771
imp 10772 89
+ 354 132
= 17 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 10773 10779
imp 10780 89
imp 10781 89
imp 10769 10782
imp 10783 89
imp 10784 89
imp 362 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 366 470
all 10794
all 10795
imp 10796 404
imp 10797 89
imp 10798 89
imp 362 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 839
imp 10793 10808
all 10809
all 10810
ind 871
imp 366 581
all 10813
all 10814
imp 10815 404
imp 10816 89
imp 10817 89
imp 362 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 416
spec 418 117 2097
spec 10827 5 10828
mp 10793 10829 2097
subst 2920 5 51 10830 2922
+ 51 857
= 10832 860
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10769 404
imp 10840 89
imp 10841 89
imp 362 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 416
spec 418 17 2097
spec 10851 1 10852
mp 10807 10853 2097
subst 7285 1 51 10854 7287
= 10490 860
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
spec 765 132 2097
spec 10862 51 10863
subst 10839 51 1 10855 10864
subst 10498 51 5 10831 10865
intro 10866
intro 10867
gen 10868
gen 10869
mp 10811 10812 10870
imp 1532 983
all 10872
all 10873
= 391 1537
imp 10875 89
all 10876
imp 10877 89
+ 1542 117
= 17 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 10878 10884
imp 10885 89
imp 10886 89
imp 10874 10887
imp 10888 89
imp 10889 89
imp 362 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
= 17 5230
imp 10899 89
imp 10898 10900
imp 10901 89
imp 10902 89
all 10903
imp 2283 983
all 10905
all 10906
= 391 2292
imp 10908 89
all 10909
imp 10910 89
+ 2297 117
= 17 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10911 10917
imp 10918 89
imp 10919 89
imp 10907 10920
imp 10921 89
imp 10922 89
imp 362 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
= 391 941
imp 10932 89
all 10933
imp 10934 89
+ 946 117
= 17 10936
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
imp 10935 10941
imp 10942 89
imp 10943 89
imp 937 10944
imp 10945 89
imp 10946 89
imp 362 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
= 5 5573
imp 10956 89
imp 10955 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10931 10962
imp 453 934
all 10964
all 10965
imp 10966 490
imp 10967 89
imp 10968 89
imp 362 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 505 1811
all 10978
all 10979
imp 10980 541
imp 10981 89
imp 10982 89
imp 362 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
= 5 8192
imp 10992 89
imp 10991 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 10977 10998
all 10999
spec 563 132 2097
spec 11000 17 11001
spec 10963 5 11002
mp 10736 11003 2097
+ 132 8633
+ 117 8655
= 11005 11006
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 986 10944
imp 11014 89
imp 11015 89
imp 362 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 10900
imp 11025 89
imp 11026 89
all 11027
= 229 2292
imp 11029 89
all 11030
imp 11031 89
+ 2297 132
= 17 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11032 11038
imp 11039 89
imp 11040 89
imp 2286 11041
imp 11042 89
imp 11043 89
imp 362 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 2358 89
imp 2404 11053
imp 11054 89
imp 11055 89
imp 362 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 10279 10957
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11064 11069
spec 11000 117 11001
spec 11070 5 11071
mp 11052 11072 2097
+ 230 10539
+ 132 10541
= 11074 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
+ 17 10556
+ 230 10558
= 11083 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
refl 117
law 11092
subst 7223 117 368 2097 11093
* 132 565
+ 11095 10556
= 11096 10559
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
subst 5217 17 5230 2097 5224
+ 506 10539
+ 454 10541
= 11105 11106
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
+ 132 10556
+ 117 10558
= 11114 11115
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
+ 565 10556
= 11123 10559
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
+ 790 10558
= 11096 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11130 11138
imp 11122 11139
* 918 5
+ 230 11141
* 918 1
+ 132 11143
= 11142 11144
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
+ 117 11141
+ 17 11143
= 11152 11153
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
+ 840 11141
+ 151 11143
= 11161 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
all 11167
imp 11168 89
imp 11160 11169
imp 11151 11170
all 11171
* 1795 5
+ 367 11173
* 1795 1
+ 132 11175
= 11174 11176
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
+ 117 11173
+ 17 11175
= 11184 11185
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
* 367 117
+ 11193 11173
+ 151 11175
= 11194 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11192 11202
imp 11183 11203
all 11204
all 11205
* 1899 5
+ 230 11207
* 1899 1
+ 132 11209
= 11208 11210
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
+ 117 11207
+ 17 11209
= 11218 11219
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
+ 840 11207
+ 151 11209
= 11227 11228
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
imp 11226 11235
imp 11217 11236
all 11237
all 11238
all 11239
spec 855 454 2097
spec 11240 5 11241
spec 11206 1 11242
spec 11172 367 11243
spec 11140 230 11244
imp 937 999
imp 11246 89
imp 11247 89
imp 362 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
= 938 1699
imp 11257 89
all 11258
imp 11259 89
+ 1704 230
= 17 11261
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
imp 11260 11266
imp 11267 89
imp 11268 89
imp 10244 11269
imp 11270 89
imp 11271 89
imp 362 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
= 11114 10559
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 10279 11287
imp 11280 11288
imp 10319 11160
imp 10295 11290
all 11291
spec 11292 5 2097
spec 11289 1 11293
mp 11256 11294 2097
mp 11024 11295 2097
mp 10549 11245 11296
mp 11113 11297 2097
subst 11103 5230 17 11104 11298
subst 11091 368 117 11094 11299
intro 11300
mp 10899 2097 2097
intro 11302
intro 11303
mp 11025 2097 11304
intro 11305
dne 11306
mp 10899 11301 11307
intro 11308
mp 11024 2097 2097
intro 11310
intro 11311
mp 11025 2097 11312
intro 11313
dne 11314
mp 11024 11309 11315
intro 11316
mp 11026 11317 2097
mp 11082 2097 11318
intro 11319
gen 11320
mp 11028 11073 11321
intro 11322
dne 11323
intro 11324
mp 10901 2097 11304
intro 11326
dne 11327
mp 10899 11325 11328
intro 11329
mp 10898 2097 2097
intro 11331
intro 11332
mp 10901 2097 11333
intro 11334
dne 11335
mp 10898 11330 11336
intro 11337
mp 10902 11338 2097
mp 11013 2097 11339
intro 11340
gen 11341
mp 10904 11004 11342
intro 11343
dne 11344
intro 11345
intro 11346
gen 11347
gen 11348
intro 11349
gen 11350
mp 10766 10871 11351
intro 11352
gen 11353
gen 11354
gen 11355
mp 876 10709 11356
intro 11357
+ 6029 820
= 11359 842
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
+ 6029 822
= 841 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
* 367 132
+ 11375 857
* 230 132
+ 11377 859
= 11376 11378
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
+ 11377 857
= 11386 860
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
= 11376 860
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 11393 11400
imp 11385 11401
* 454 230
+ 11403 8633
= 11404 11006
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
= 11404 10510
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 10517 11418
imp 11411 11419
all 11420
+ 132 10539
+ 117 10541
= 11422 11423
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
= 11422 10542
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 10549 11437
imp 11430 11438
all 11439
all 11440
spec 787 132 2097
spec 11441 153 11442
spec 11421 69 11443
spec 11402 70 11444
+ 367 857
+ 230 859
= 11446 11447
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
* 367 17
+ 11455 857
+ 9861 859
= 11456 11457
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11454 11464
+ 454 8633
= 11466 11006
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
* 454 17
+ 11474 8633
+ 790 8655
= 11475 11476
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 11473 11483
all 11484
+ 151 10539
+ 790 10541
= 11486 11487
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11430 11494
all 11495
all 11496
spec 802 132 2097
spec 11497 117 11498
spec 11485 17 11499
spec 11465 5 11500
mp 830 11501 2097
mp 11374 11445 11502
+ 132 857
= 11504 10491
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
+ 804 857
+ 806 859
= 11512 11513
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11511 11520
+ 230 8633
= 11522 11006
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
+ 6799 8633
+ 806 8655
= 11530 11531
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11529 11538
all 11539
+ 804 10539
+ 806 10541
= 11541 11542
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 11430 11549
all 11550
all 11551
spec 818 132 2097
spec 11552 5 11553
spec 11540 1 11554
spec 11521 17 11555
mp 839 11556 2097
mp 11366 11503 11557
intro 11558
intro 11559
gen 11560
gen 11561
gen 11562
gen 11563
gen 11564
mp 856 11358 11565
intro 11566
+ 1442 820
+ 6059 822
= 11568 11569
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
+ 2249 857
+ 5228 859
= 11577 11578
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
* 367 790
+ 1442 11586
= 11587 11569
imp 11588 89
all 11589
imp 11590 89
spec 11583 69 2097
* 230 69
+ 804 11593
* 230 70
+ 806 11595
= 11594 11596
spec 11589 70 2097
= 11587 1
* 17 675
+ 230 11455
* 117 11601
= 11602 1
* 17 676
* 117 10446
= 11605 1
* 1 6799
+ 11607 806
* 367 153
+ 6059 11609
= 1 11610
= 11610 1
+ 806 11607
spec 6115 11607 6116
= 11610 6113
= 11609 1
* 230 7393
* 367 6034
= 11618 1
* 1 9861
* 5 11193
= 11621 59
spec 5887 17 5888
refl 11620
law 11624
subst 11622 9861 6799 11623 11625
* 5230 17
* 368 1
* 5 822
= 11628 11629
spec 85 230 5904
spec 11630 17 11631
* 666 17
* 820 117
= 11634 553
refl 11633
law 11636
subst 11635 666 5230 5889 11637
= 1 11634
* 857 1
* 454 59
= 11640 11641
all 11642
spec 86 230 2097
spec 11643 1 11644
spec 5922 17 11645
subst 11639 11633 11617 11646 11637
subst 11619 11633 11627 11638 11647
subst 11619 11627 11620 11632 11648
subst 11619 11620 11607 11626 11649
= 11609 822
refl 11595
law 11652
subst 11651 70 7393 7517 11653
subst 11616 11617 11607 11650 11654
refl 11596
law 11656
subst 11615 11595 11607 11655 11657
subst 11612 11613 11608 11614 11658
subst 11611 11596 11608 11659 11657
* 17 5735
* 117 5739
= 11662 1
* 17 5230
+ 11664 806
* 117 368
+ 11666 6059
= 11667 6114
= 11666 1
* 7393 230
spec 7509 230 7510
* 70 230
* 153 367
= 11673 5573
refl 11672
law 11675
subst 11674 70 7393 7517 11676
= 1 11673
spec 7492 230 7522
subst 11678 11672 11664 11679 11676
subst 11669 11672 11670 11677 11680
subst 11669 11670 11607 11671 11681
refl 11665
law 11683
subst 11668 11664 11607 11682 11684
* 117 5274
+ 11666 623
= 11686 11687
spec 6256 5230 6257
spec 11688 117 11689
subst 11663 11665 11608 11685 11690
= 11605 623
= 10446 1
= 10446 133
refl 676
law 11695
subst 11694 666 5230 5889 11696
subst 11693 5797 5735 5804 11697
refl 11604
law 11699
subst 11692 676 5735 11698 11700
subst 11606 11661 11608 11691 11701
subst 11606 11608 11596 11660 11702
= 11602 623
refl 11600
law 11705
subst 11704 675 676 2097 11706
subst 11603 11604 11596 11703 11707
* 5 6799
+ 11709 804
= 1 11602
+ 1022 132
* 17 11712
+ 5249 230
* 117 11714
= 11715 1
* 17 1022
+ 11717 804
* 117 5249
+ 11719 1442
+ 1 1442
= 11720 11721
= 11719 1
* 6057 230
spec 7531 230 7532
* 69 230
* 790 367
= 11727 5573
refl 11726
law 11729
subst 11728 69 6057 7664 11730
= 1 11727
spec 7806 230 7807
subst 11732 11726 11717 11733 11730
subst 11723 11726 11724 11731 11734
subst 11723 11724 11709 11725 11735
refl 11718
law 11737
subst 11722 11717 11709 11736 11738
* 117 5283
+ 11719 623
= 11740 11741
spec 6256 1022 6257
spec 11742 132 11743
subst 11716 11718 11710 11739 11744
= 11601 1
+ 132 1022
spec 5578 1022 5579
= 11601 1597
spec 5887 5 5888
refl 675
law 11751
subst 11749 663 1022 11750 11752
subst 11746 11747 11712 11748 11753
subst 11704 675 11712 11754 11706
subst 11603 11713 11710 11745 11755
subst 11711 11600 11710 11756 11706
+ 804 11709
= 8476 11721
spec 15 804 2097
spec 11759 11709 11760
= 11587 8476
= 11586 1
* 230 6057
* 367 806
= 11765 1
* 5 9861
* 17 11193
= 11768 70
refl 11767
law 11770
subst 11769 9861 6799 11623 11771
* 1022 17
* 5249 1
* 17 822
= 11774 11775
spec 7493 230 7494
spec 11776 17 11777
* 663 17
* 11455 117
= 11780 553
refl 11779
law 11782
subst 11781 663 1022 11750 11783
= 1 11780
* 11455 1
* 367 70
= 11786 11787
spec 11643 5 11644
spec 11788 17 11789
subst 11785 11779 11764 11790 11783
subst 11766 11779 11773 11784 11791
subst 11766 11773 11767 11778 11792
subst 11766 11767 11709 11772 11793
= 11586 822
refl 11593
law 11796
subst 11795 69 6057 7664 11797
subst 11763 11764 11709 11794 11798
refl 11594
law 11800
subst 11762 11593 11709 11799 11801
subst 11599 11758 11710 11761 11802
subst 11599 11710 11600 11757 11803
subst 11599 11600 11596 11708 11804
mp 11597 11598 11805
intro 11806
mp 11591 11592 11807
intro 11808
mp 11585 2097 11809
intro 11810
gen 11811
mp 679 2097 11812
intro 11813
dne 11814
mp 11576 2097 11815
intro 11816
gen 11817
mp 682 2097 11818
intro 11819
dne 11820
intro 11821
gen 11822
gen 11823
gen 11824
gen 11825
mp 819 11567 11826
intro 11827
+ 840 11586
= 11829 11367
imp 11830 89
all 11831
imp 11832 89
spec 11383 69 2097
+ 151 11593
+ 790 11595
= 11835 11836
spec 11831 70 2097
= 11829 1
* 675 17
* 11601 117
= 11841 1
* 676 17
* 10446 117
= 11844 1
+ 6029 11609
= 1 11846
= 11846 1
+ 1 11609
= 11846 11849
refl 11836
law 11851
subst 11850 790 806 6451 11852
subst 11848 11596 11613 11658 11853
subst 11848 11613 11608 11614 11854
subst 11847 11836 11608 11855 11852
* 5735 17
* 5739 117
= 11858 1
+ 11627 790
* 368 117
+ 11861 6029
= 11862 1
+ 11607 790
* 117 367
* 5 11865
+ 11866 6029
+ 11866 1
= 11867 11868
refl 11864
law 11870
subst 11869 790 806 6451 11871
+ 1 6029
= 11862 11873
= 11861 1
subst 11875 11620 11607 11626 11632
refl 11860
law 11877
subst 11874 11627 11607 11876 11878
subst 11863 11864 11608 11872 11879
* 5739 1
+ 11628 691
= 11881 11882
* 5316 1
* 5315 1
+ 11885 59
= 11884 11886
all 11887
spec 80 5230 2097
spec 11888 117 11889
spec 11883 17 11890
subst 11859 11860 11608 11880 11891
= 11844 553
refl 11843
law 11894
subst 11893 676 5735 11698 11895
subst 11845 11857 11608 11892 11896
subst 11845 11608 11836 11856 11897
= 11841 553
refl 11840
law 11900
subst 11899 675 676 2097 11901
subst 11842 11843 11836 11898 11902
= 1 11841
* 11712 17
* 11714 117
= 11906 1
+ 11773 151
* 5249 117
+ 11909 840
= 11910 1
+ 11709 151
* 17 11865
+ 11913 840
+ 11913 1
= 11914 11915
spec 5910 17 5911
refl 11912
law 11918
subst 11916 151 804 11917 11919
+ 1 840
= 11910 11921
= 11909 1
subst 11923 11767 11709 11772 11778
refl 11908
law 11925
subst 11922 11773 11709 11924 11926
subst 11911 11912 11710 11920 11927
* 11714 1
+ 11774 666
= 11929 11930
* 5834 1
* 5758 1
+ 11933 59
= 11932 11934
all 11935
spec 80 1022 2097
spec 11936 132 11937
spec 11931 17 11938
subst 11907 11908 11710 11928 11939
subst 11899 675 11712 11754 11901
subst 11842 11905 11710 11940 11941
subst 11904 11840 11710 11942 11901
+ 1 11586
= 11829 11944
refl 11835
law 11946
subst 11945 151 804 11917 11947
subst 11839 11594 11758 11802 11948
subst 11839 11758 11710 11761 11949
subst 11839 11710 11840 11943 11950
subst 11839 11840 11836 11903 11951
mp 11837 11838 11952
intro 11953
mp 11833 11834 11954
intro 11955
mp 11385 2097 11956
intro 11957
gen 11958
mp 679 2097 11959
intro 11960
dne 11961
mp 11374 2097 11962
intro 11963
gen 11964
mp 682 2097 11965
intro 11966
dne 11967
intro 11968
gen 11969
gen 11970
gen 11971
gen 11972
mp 803 11828 11973
intro 11974
+ 117 822
= 821 11976
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
+ 132 859
= 11446 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
+ 230 857
= 11992 11984
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
all 11997
+ 230 8655
= 11466 11999
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
+ 367 10541
= 11105 12007
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
* 506 138
+ 454 12015
= 12016 11999
imp 12017 89
all 12018
imp 12019 89
spec 12012 140 2097
* 454 140
+ 367 12022
* 454 25
+ 132 12024
= 12023 12025
spec 12018 25 2097
= 12016 1
* 454 117
+ 367 12029
+ 12030 857
* 506 132
+ 454 12032
* 506 17
+ 12033 12034
= 12035 1
+ 230 11474
+ 12037 857
* 506 117
+ 367 12039
+ 12040 12034
= 12041 1
+ 11992 11474
+ 367 12034
+ 12044 12039
= 12045 1
+ 11984 11474
+ 11522 12039
= 12048 1
+ 5315 132
+ 8192 12050
* 506 140
+ 230 12052
= 1 12053
= 12053 1
+ 8192 5315
+ 132 12056
* 117 506
+ 507 12058
+ 230 12059
= 12060 1
+ 132 5315
+ 8192 12062
+ 230 12058
+ 507 12064
+ 507 1
= 12065 12066
spec 5578 5315 5579
refl 12063
law 12069
subst 12067 12062 12050 12068 12070
+ 230 12066
+ 507 1597
= 12072 12073
+ 367 8
+ 5 896
= 12075 12076
all 12077
spec 34 132 2097
spec 12078 8192 12079
spec 12074 5315 12080
subst 12061 12063 12051 12071 12081
= 12053 1597
= 12052 1
* 454 42
+ 5 117
* 506 12086
= 12087 1
+ 859 11474
+ 8633 12039
= 12090 1
+ 8192 11474
+ 507 12039
= 12093 12066
= 8655 2633
spec 66 454 2097
spec 12095 17 12096
refl 12092
law 12098
subst 12094 11474 5315 12097 12099
+ 1 12039
= 12090 12101
spec 12095 1 12096
refl 12089
law 12104
subst 12102 859 8192 12103 12105
subst 12091 12092 12056 12100 12106
* 506 8
+ 8633 8655
= 12108 12109
* 565 8
+ 10539 10541
= 12111 12112
all 12113
spec 74 454 2097
spec 12114 1 12115
spec 12110 17 12116
subst 12088 12089 12056 12107 12117
= 12052 8655
spec 3808 1 3809
refl 12024
law 12121
subst 12119 25 42 12120 12122
subst 12084 12085 12056 12118 12123
refl 12025
law 12125
subst 12083 12024 12056 12124 12126
subst 12055 12057 12051 12082 12127
subst 12054 12025 12051 12128 12126
+ 8192 132
+ 12130 5315
+ 507 230
+ 12132 12058
= 12133 1
+ 12132 1
= 12135 12073
* 17 565
+ 12137 5
+ 12138 1
+ 12137 8
= 12139 12140
all 12141
spec 23 8192 2097
spec 12142 132 12143
spec 12136 5315 12144
subst 12134 12063 12051 12071 12145
+ 12130 11474
+ 12132 12039
= 12148 12135
refl 12147
law 12150
subst 12149 11474 5315 12097 12151
= 12048 12101
= 11522 1
+ 132 8192
spec 5578 8192 5579
= 11522 1597
refl 11984
law 12158
subst 12157 859 8192 12103 12159
subst 12154 12155 12130 12156 12160
refl 12047
law 12162
subst 12153 11984 12130 12161 12163
subst 12049 12147 12131 12152 12164
subst 12049 12131 12051 12146 12165
subst 12049 12051 12025 12129 12166
= 12045 12101
refl 12043
law 12169
subst 12168 11992 11984 2097 12170
subst 12046 12047 12025 12167 12171
+ 5315 230
+ 455 12173
= 1 12045
+ 455 230
+ 12176 5315
* 17 506
+ 12178 367
+ 12179 12058
= 12180 1
+ 230 5315
+ 455 12182
+ 367 12058
+ 12178 12184
+ 12178 1
= 12185 12186
spec 5508 5315 5509
refl 12183
law 12189
subst 12187 12182 12173 12188 12190
+ 12179 1
+ 12178 896
= 12192 12193
* 117 565
+ 12195 5
+ 12196 1
+ 12195 8
= 12197 12198
all 12199
spec 23 455 2097
spec 12200 230 12201
spec 12194 5315 12202
subst 12181 12183 12174 12191 12203
+ 12176 11474
+ 12179 12039
= 12206 12192
refl 12205
law 12208
subst 12207 11474 5315 12097 12209
= 12044 1
+ 230 455
spec 5508 455 5509
= 12044 896
spec 12095 5 12096
refl 11992
law 12216
subst 12214 857 455 12215 12217
subst 12211 12212 12176 12213 12218
subst 12168 11992 12176 12219 12170
subst 12046 12205 12177 12210 12220
subst 12046 12177 12174 12204 12221
subst 12175 12043 12174 12222 12170
+ 12173 455
+ 12058 367
+ 12225 12178
= 12226 1
+ 5315 12176
+ 12058 12186
+ 12058 1
+ 12178 12230
= 12229 12231
+ 11095 8
+ 11095 1
+ 5 12234
= 12233 12235
all 12236
spec 34 5315 2097
spec 12237 455 12238
spec 12232 230 12239
+ 5315 12212
+ 367 12178
+ 12058 12242
= 12243 12230
refl 12241
law 12245
subst 12244 12212 12176 12213 12246
+ 12225 1
+ 12058 896
= 12248 12249
+ 11095 5
+ 12251 1
= 12252 12233
all 12253
spec 23 5315 2097
spec 12254 230 12255
spec 12250 455 12256
subst 12227 12241 12228 12247 12257
subst 12227 12228 12174 12240 12258
+ 12173 857
+ 12225 12034
= 12261 12248
refl 12260
law 12263
subst 12262 857 455 12215 12264
+ 1 12034
= 12041 12266
= 12040 1
= 12040 896
refl 12037
law 12270
subst 12269 11474 5315 12097 12271
subst 12268 12182 12173 12188 12272
refl 12038
law 12274
subst 12267 12037 12173 12273 12275
subst 12042 12260 12224 12265 12276
subst 12042 12224 12174 12259 12277
subst 12042 12174 12043 12223 12278
subst 12042 12043 12025 12172 12279
= 12035 12266
refl 12031
law 12282
subst 12281 12030 12037 2097 12283
subst 12036 12038 12025 12280 12284
+ 5758 367
+ 455 12286
= 1 12035
+ 12286 455
* 132 506
+ 12290 454
+ 12291 12178
= 12292 1
+ 455 367
+ 5758 12294
+ 12290 12186
+ 12290 1
+ 12178 12297
= 12296 12298
* 230 565
+ 12300 8
+ 12300 1
+ 5 12302
= 12301 12303
all 12304
spec 34 5758 2097
spec 12305 455 12306
spec 12299 367 12307
+ 367 455
+ 5758 12309
+ 454 12178
+ 12290 12311
= 12312 12297
+ 1 454
= 904 12314
spec 15 367 2097
spec 12315 455 12316
refl 12310
law 12318
subst 12313 12309 12294 12317 12319
+ 12291 1
+ 12290 904
= 12321 12322
+ 12300 5
+ 12324 1
= 12325 12301
all 12326
spec 23 5758 2097
spec 12327 367 12328
spec 12323 455 12329
subst 12293 12310 12295 12320 12330
subst 12293 12295 12287 12308 12331
+ 12286 857
+ 12291 12034
= 12334 12321
refl 12333
law 12336
subst 12335 857 455 12215 12337
= 12033 1
+ 367 5758
spec 12315 5758 12316
= 12033 904
spec 12095 117 12096
refl 12030
law 12344
subst 12342 12029 5758 12343 12345
subst 12339 12340 12286 12341 12346
subst 12281 12030 12286 12347 12283
subst 12036 12333 12289 12338 12348
subst 12036 12289 12287 12332 12349
subst 12288 12031 12287 12350 12283
+ 455 5758
+ 367 12352
+ 12178 12290
+ 454 12354
= 12355 1
+ 455 12340
+ 454 12290
+ 12178 12358
= 12359 12186
refl 12357
law 12361
subst 12360 12340 12286 12341 12362
+ 454 12186
+ 12178 904
= 12364 12365
+ 506 8
+ 5 1781
= 12367 12368
all 12369
spec 34 367 2097
spec 12370 455 12371
spec 12366 5758 12372
subst 12356 12357 12287 12363 12373
= 12016 904
= 12015 1
* 454 12086
* 506 662
= 12378 1
+ 857 12029
+ 12034 12032
= 12381 1
+ 455 12029
+ 12178 12032
= 12384 12186
refl 12383
law 12386
subst 12385 12029 5758 12343 12387
+ 1 12032
= 12381 12389
refl 12380
law 12391
subst 12390 857 455 12215 12392
subst 12382 12383 12352 12388 12393
* 506 25
+ 12034 8655
= 12395 12396
spec 12114 5 12115
spec 12397 117 12398
subst 12379 12380 12352 12394 12399
= 12015 8655
spec 5802 5 5803
refl 12022
law 12403
subst 12401 140 12086 12402 12404
subst 12376 12377 12352 12400 12405
refl 12023
law 12407
subst 12375 12022 12352 12406 12408
subst 12028 12353 12287 12374 12409
subst 12028 12287 12031 12351 12410
subst 12028 12031 12025 12285 12411
mp 12026 12027 12412
intro 12413
mp 12020 12021 12414
intro 12415
mp 12014 2097 12416
intro 12417
gen 12418
mp 11995 2097 12419
intro 12420
dne 12421
mp 12006 2097 12422
intro 12423
gen 12424
mp 11998 2097 12425
intro 12426
dne 12427
mp 11991 2097 12428
intro 12429
gen 12430
mp 679 2097 12431
intro 12432
dne 12433
mp 11983 2097 12434
intro 12435
gen 12436
mp 682 2097 12437
intro 12438
dne 12439
intro 12440
intro 12441
gen 12442
gen 12443
gen 12444
gen 12445
mp 788 11975 12446
intro 12447
* 17 0
+ 5 12449
+ 5 70
= 12450 12451
imp 12452 89
all 12453
imp 12454 89
spec 762 0 2097
+ 1 10653
= 12457 12457
spec 12453 0 2097
refl 12457
law 12460
mp 12458 12459 12461
intro 12462
mp 12455 12456 12463
intro 12464
gen 12465
gen 12466
mp 766 12448 12467
intro 12468
imp 122 89
mp 743 2097 2097
intro 12471
intro 12472
mp 745 2097 12473
intro 12474
dne 12475
imp 9662 1135
spec 211 17 2097
spec 12477 5 12478
mp 12470 12479 2097
mp 742 12476 12480
subst 7285 1 0 12481 7287
subst 1768 0 1 12482 10428
mp 750 2097 12483
intro 12484
+ 138 666
= 675 12486
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 750
imp 750 12493
imp 12495 89
imp 12494 12496
+ 3473 822
= 821 12498
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 1768
imp 1768 12505
imp 12507 89
imp 12506 12508
imp 12509 89
+ 721 859
= 858 12511
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 1873
imp 1873 12518
imp 12520 89
imp 12519 12521
imp 12522 89
all 12523
spec 736 117 2097
spec 12524 17 12525
spec 12510 1 12526
mp 12494 2097 2097
intro 12528
intro 12529
mp 12497 12527 12530
intro 12531
dne 12532
= 1 140
mp 738 2097 2097
intro 12535
intro 12536
mp 745 2097 12537
intro 12538
dne 12539
mp 122 12540 2097
refl 25
law 12542
subst 12534 25 5 12541 12543
subst 10479 5 25 12544 2097
mp 12493 12533 12545
mp 750 2097 12546
intro 12547
mp 12470 12485 12548
intro 12549
dne 12550
intro 12551
gen 12552
intro 12553
gen 12554
gen 12555
gen 12556
mp 756 12469 12557
intro 12558
+ 0 691
= 700 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
+ 17 663
+ 0 666
= 12568 12569
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12576 750
spec 660 17 2097
spec 12577 1 12578
+ 721 689
+ 6409 691
= 12580 12581
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
+ 665 663
+ 8009 666
= 12589 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
= 767 12569
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12597 12604
+ 662 820
+ 665 822
= 12606 12607
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
= 10446 11976
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12614 12621
all 12622
+ 662 857
+ 665 859
= 12624 12625
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 12632 11511
all 12633
all 12634
spec 687 17 2097
spec 12635 1 12636
spec 12623 0 12637
spec 12605 5 12638
+ 132 117
+ 12640 663
= 12641 768
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
= 1 8009
refl 8007
law 12650
subst 12649 8007 5 8013 12651
= 12568 10438
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 782 12659
= 10480 11976
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 839 12667
all 12668
spec 711 17 2097
spec 12669 5 12670
spec 12660 8 12671
mp 729 12672 2097
subst 12659 8 8 10688 12673
subst 12648 5 8007 12652 12674
mp 12588 12639 12675
mp 12567 12579 12676
intro 12677
mp 730 2097 12678
= 12580 701
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
+ 12640 666
= 12568 12687
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12648 12694
spec 12669 8 12670
spec 12695 5 12696
+ 5583 666
= 12568 12698
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12604 12597
imp 12621 12614
all 12707
imp 11511 12632
all 12709
all 12710
spec 716 17 2097
spec 12711 1 12712
spec 12708 0 12713
spec 12706 5 12714
imp 750 12576
spec 719 17 2097
spec 12716 1 12717
mp 635 12718 2097
mp 12567 12715 12719
subst 12705 8 8 10688 12720
subst 12648 8007 5 8013 12721
mp 12686 12697 12722
intro 12723
mp 731 12679 12724
intro 12725
gen 12726
gen 12727
gen 12728
mp 737 12559 12729
intro 12730
= 690 12560
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
* 117 0
+ 17 12739
= 12740 647
imp 12741 89
all 12742
imp 12743 89
spec 12736 0 2097
+ 0 70
= 12450 12746
spec 12742 1 2097
= 12740 1
= 153 1
+ 0 153
= 1 12751
= 12751 1
+ 0 7393
spec 3 7393 2097
= 12751 2
refl 12746
law 12757
subst 12756 70 7393 7517 12758
subst 12753 12754 7393 12755 12759
subst 12752 12746 7393 12760 12758
subst 12750 7393 12746 12761 7517
= 1 153
refl 70
law 12764
subst 12763 70 5 2097 12765
subst 2882 70 12746 12762 12766
= 12740 25
mul0 17
law 12769
refl 12450
law 12771
subst 12768 12449 0 12770 12772
subst 12749 8007 5 8013 12773
subst 12749 5 12746 12767 12774
mp 12747 12748 12775
intro 12776
mp 12744 12745 12777
intro 12778
mp 12738 2097 12779
intro 12780
gen 12781
mp 657 2097 12782
intro 12783
dne 12784
intro 12785
gen 12786
gen 12787
mp 720 12731 12788
intro 12789
+ 117 230
+ 12791 820
+ 117 132
+ 12793 822
= 12792 12794
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
+ 132 367
+ 12802 857
+ 132 230
+ 12804 859
= 12803 12805
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
+ 12791 11455
= 12813 12794
imp 12814 89
all 12815
imp 12816 89
spec 12810 5 2097
spec 12815 1 2097
= 12813 1
+ 17 675
+ 117 11601
= 12822 1
+ 17 676
+ 117 10446
= 12825 1
+ 5230 665
+ 12793 820
= 1 12828
= 12828 1
+ 665 5230
+ 12793 368
= 12832 1
+ 17 5735
+ 117 5274
+ 368 118
= 12835 12836
spec 6104 5230 6105
spec 12837 117 12838
+ 17 5797
+ 117 5799
= 12841 118
refl 12840
law 12843
subst 12842 5797 5735 5804 12844
+ 12793 1
+ 117 133
= 12846 12847
spec 6126 117 6127
spec 12848 5230 12849
subst 12833 12840 12834 12845 12850
subst 12833 12834 12827 12839 12851
= 12828 12846
refl 667
law 12854
subst 12853 666 5230 5889 12855
subst 12830 12831 12827 12852 12856
subst 12829 667 12827 12857 12855
= 12825 118
refl 12824
law 12860
subst 12859 676 5735 11698 12861
subst 12826 12834 12827 12839 12862
subst 12826 12827 667 12858 12863
= 12822 118
refl 12821
law 12866
subst 12865 675 676 2097 12867
subst 12823 12824 667 12864 12868
+ 1022 662
= 1 12822
+ 17 11712
+ 117 5283
+ 5249 118
= 12873 12874
spec 6104 1022 6105
spec 12875 132 12876
subst 12865 675 11712 11754 12867
subst 12823 12872 12870 12877 12878
subst 12871 12821 12870 12879 12867
+ 662 1022
+ 12791 5249
= 12882 1
+ 17 11747
+ 230 5249
+ 117 12885
= 12886 118
refl 12884
law 12888
subst 12887 11747 11712 11748 12889
+ 12791 1
+ 117 1597
= 12891 12892
spec 6126 132 6127
spec 12893 1022 12894
subst 12883 12884 12872 12890 12895
subst 12883 12872 12870 12877 12896
= 12813 12891
refl 664
law 12899
subst 12898 663 1022 11750 12900
subst 12820 12881 12870 12897 12901
subst 12820 12870 12821 12880 12902
subst 12820 12821 667 12869 12903
mp 668 12819 12904
intro 12905
mp 12817 12818 12906
intro 12907
mp 12812 2097 12908
intro 12909
gen 12910
mp 679 2097 12911
intro 12912
dne 12913
mp 12801 2097 12914
intro 12915
gen 12916
mp 682 2097 12917
intro 12918
dne 12919
intro 12920
gen 12921
gen 12922
gen 12923
gen 12924
mp 717 12790 12925
intro 12926
= 10446 10481
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
spec 12932 1 2097
= 692 690
spec 10440 5 2097
+ 132 9861
= 1 12938
refl 690
law 12940
subst 12939 690 692 2097 12941
mp 12936 12937 12942
intro 12943
mp 10442 12935 12944
intro 12945
mp 12934 2097 12946
intro 12947
gen 12948
mp 695 2097 12949
intro 12950
dne 12951
mp 10445 2097 12952
intro 12953
gen 12954
mp 698 2097 12955
intro 12956
dne 12957
intro 12958
gen 12959
gen 12960
gen 12961
mp 712 12927 12962
intro 12963
= 11601 823
imp 12965 89
all 12966
imp 12967 89
spec 11452 5 2097
spec 12966 1 2097
= 12821 12824
+ 1 11601
+ 1 10446
= 12972 12973
= 11601 10446
imp 12974 12975
+ 1 12030
= 12977 13
= 12030 5
imp 12978 12979
all 12980
spec 46 675 2097
spec 12981 676 12982
spec 12976 17 12983
= 1 12825
subst 12985 12824 12827 12863 12861
subst 12830 12827 12824 12986 12857
subst 12820 667 12824 12987 2097
= 1 12813
subst 12989 664 12870 12902 12900
subst 12823 12870 664 12990 12879
subst 12823 664 12824 12988 12991
mp 12971 12984 12992
mp 677 12970 12993
intro 12994
mp 12968 12969 12995
intro 12996
mp 11454 2097 12997
intro 12998
gen 12999
mp 670 2097 13000
intro 13001
dne 13002
mp 830 2097 13003
intro 13004
gen 13005
mp 673 2097 13006
intro 13007
dne 13008
intro 13009
gen 13010
gen 13011
gen 13012
gen 13013
mp 688 12964 13014
intro 13015
= 691 117
imp 13017 89
all 13018
imp 13019 89
+ 117 151
= 691 13021
imp 13022 89
all 13023
imp 13024 89
= 691 151
imp 13026 89
all 13027
imp 13028 89
= 666 3609
imp 13030 89
all 13031
imp 13032 89
= 666 132
imp 13034 89
all 13035
imp 13036 89
imp 13033 13037
imp 1768 13038
= 822 18
imp 13040 89
all 13041
imp 13042 89
= 822 17
imp 13044 89
all 13045
imp 13046 89
imp 13043 13047
imp 1873 13048
all 13049
spec 644 117 2097
spec 13050 17 13051
spec 13039 153 13052
= 153 153
spec 13027 5 2097
refl 153
law 13056
mp 13054 13055 13057
intro 13058
mp 13029 13053 13059
= 623 646
spec 13023 1 2097
= 689 1
= 1 13021
refl 646
law 13065
subst 13064 646 647 2097 13066
+ 0 689
= 1 13068
= 13068 1
+ 0 553
spec 3 553 2097
= 13068 2
refl 647
law 13074
subst 13073 623 553 6942 13075
subst 13070 13071 553 13072 13076
subst 13069 647 553 13077 13075
subst 13063 553 647 13078 6942
subst 13063 647 646 13067 13079
mp 13061 13062 13080
intro 13081
mp 13025 13060 13082
mp 13020 2097 13083
intro 13084
gen 13085
mp 650 2097 13086
intro 13087
dne 13088
mp 627 2097 13089
intro 13090
gen 13091
mp 653 2097 13092
intro 13093
dne 13094
intro 13095
gen 13096
gen 13097
mp 661 13016 13098
intro 13099
= 623 5357
imp 13101 89
all 13102
imp 13103 89
= 691 17
imp 13105 89
all 13106
imp 13107 89
= 691 18
imp 13109 89
all 13110
imp 13111 89
imp 13112 750
imp 13108 13113
= 666 17
imp 13115 89
all 13116
imp 13117 89
= 666 18
imp 13119 89
all 13120
imp 13121 89
imp 13122 1768
imp 13118 13123
all 13124
spec 639 17 2097
spec 13125 1 13126
spec 13114 5 13127
mp 635 13128 2097
subst 750 8 13 5613 2097
mp 13104 13129 13130
intro 13131
intro 13132
gen 13133
gen 13134
gen 13135
mp 645 13100 13136
intro 13137
= 691 721
imp 13139 89
all 13140
= 666 117
imp 13142 89
all 13143
imp 13144 89
+ 12640 1
= 13146 132
imp 13147 89
all 13148
imp 13149 89
subst 5217 17 0 2097 5224
spec 92 132 2097
subst 1873 0 17 13151 13152
intro 13153
= 118 0
imp 13155 89
all 13156
imp 13157 89
spec 621 17 2097
+ 0 132
= 12846 13160
imp 13161 89
all 13162
imp 13163 89
+ 0 5
= 6124 13165
imp 13166 89
all 13167
imp 13168 89
= 133 0
imp 13170 89
all 13171
imp 13172 89
imp 13169 13173
+ 1223 1
= 13175 18
imp 13176 89
all 13177
imp 13178 89
imp 13179 3797
all 13180
spec 171 17 2097
spec 13181 0 13182
spec 13174 117 13183
= 13146 13160
imp 13185 89
all 13186
imp 13187 89
= 12846 12640
imp 13189 89
all 13190
imp 13191 89
+ 12804 1
+ 230 132
= 13193 13194
imp 13195 89
all 13196
imp 13197 89
+ 13194 1
= 13199 5
imp 13200 89
all 13201
imp 13202 89
= 13193 5
imp 13204 89
all 13205
imp 13206 89
imp 13203 13207
imp 13198 13208
+ 0 117
+ 230 367
+ 13211 1
= 13212 17
imp 13213 89
all 13214
imp 13215 89
= 13212 5
imp 13217 89
all 13218
imp 13219 89
imp 113 13220
imp 13216 13221
all 13222
spec 130 665 2097
spec 13223 721 13224
spec 13209 13210 13225
= 665 721
= 12793 1
imp 13228 13207
spec 115 665 2097
spec 13229 721 13230
= 1 12640
spec 5802 17 5803
refl 721
law 13234
subst 13232 721 665 13233 13235
mp 13227 13231 13236
mp 13192 13226 13237
= 133 13160
imp 13239 89
all 13240
imp 13241 89
= 13199 230
imp 13243 89
all 13244
imp 13245 89
imp 3526 13203
imp 13246 13247
+ 367 230
+ 13249 1
= 13250 17
imp 13251 89
all 13252
imp 13253 89
= 13250 5
imp 13255 89
all 13256
imp 13257 89
imp 113 13258
imp 13254 13259
all 13260
spec 130 721 2097
spec 13261 117 13262
spec 13248 13210 13263
mp 13150 13264 2097
= 117 13210
spec 4890 13210 4891
= 1 13160
spec 3 117 2097
refl 13210
law 13270
subst 13268 13210 117 13269 13271
mp 13266 13267 13272
mp 13242 13265 13273
mp 13188 13238 13274
mp 13164 13184 13275
mp 13158 13159 13276
mp 1602 13154 13277
intro 13278
+ 663 1
= 13280 132
imp 13281 89
all 13282
imp 13283 89
= 13146 663
imp 13285 89
all 13286
imp 13287 89
= 13199 11455
imp 13289 89
all 13290
imp 13291 89
+ 11455 1
= 13293 5
imp 13294 89
all 13295
imp 13296 89
imp 13297 13203
imp 13292 13298
spec 13261 691 13262
spec 13299 117 13300
= 721 691
= 12640 1
imp 13303 13203
spec 115 721 2097
spec 13304 691 13305
= 1 663
refl 691
law 13308
subst 13307 691 721 2097 13309
mp 13302 13306 13310
mp 13288 13301 13311
= 9862 132
imp 13313 89
all 13314
imp 13315 89
= 13280 9861
imp 13317 89
all 13318
imp 13319 89
= 13293 11193
imp 13321 89
all 13322
imp 13323 89
+ 11193 1
= 13325 5
imp 13326 89
all 13327
imp 13328 89
imp 13329 13297
imp 13324 13330
+ 12029 1
= 13332 17
imp 13333 89
all 13334
imp 13335 89
= 13332 5
imp 13337 89
all 13338
imp 13339 89
imp 113 13340
imp 13336 13341
all 13342
spec 130 691 2097
spec 13343 689 13344
spec 13331 117 13345
= 1597 230
imp 13347 89
all 13348
imp 13349 89
= 896 367
imp 13351 89
all 13352
imp 13353 89
= 13293 820
imp 13355 89
all 13356
imp 13357 89
imp 113 13358
imp 13354 13359
= 904 454
imp 13361 89
all 13362
imp 13363 89
+ 11474 1
= 13365 857
imp 13366 89
all 13367
imp 13368 89
imp 113 13369
imp 13364 13370
all 13371
= 1781 117
imp 13373 89
all 13374
imp 13375 89
+ 12034 1
= 13377 153
imp 13378 89
all 13379
imp 13380 89
imp 113 13381
imp 13376 13382
all 13383
all 13384
spec 162 132 2097
spec 13385 132 13386
spec 13372 1 13387
spec 13360 5 13388
spec 97 132 2097
mp 13350 13389 13390
imp 1099 1091
spec 211 5 2097
spec 13392 1 13393
mp 205 13394 2097
mp 209 13391 13395
mp 13320 13346 13396
= 689 117
= 9861 1
imp 13399 13329
spec 115 689 2097
spec 13400 117 13401
mp 13398 13402 2097
mp 13316 13397 13403
mp 13284 13312 13404
mp 13150 13279 13405
mp 13145 2097 13406
intro 13407
= 822 132
imp 13409 89
all 13410
imp 13411 89
spec 13410 1 2097
= 10438 12640
= 5893 5351
= 820 132
imp 13415 13416
+ 1 11474
= 13418 13
= 11474 5
imp 13419 13420
all 13421
spec 46 666 2097
spec 13422 117 13423
spec 13417 132 13424
= 821 1
+ 9861 666
+ 11193 820
= 13428 1
* 230 25
* 367 140
= 13431 1
= 13431 822
refl 13430
law 13434
subst 13433 25 5 2097 13435
subst 13432 663 12640 2097 13436
= 1 13431
* 367 118
+ 11193 822
= 13439 13440
* 454 8
+ 857 859
= 13442 13443
all 13444
spec 74 230 2097
spec 13445 17 13446
spec 13441 1 13447
subst 13438 13430 13427 13448 13435
subst 13429 13430 12640 13437 13449
= 821 5893
= 1 11193
refl 9861
law 13453
subst 13452 9861 132 2097 13454
refl 10438
law 13456
subst 13451 132 9861 13455 13457
subst 13426 13427 12640 13450 13458
mp 13414 13425 13459
mp 13142 13413 13460
intro 13461
mp 13412 2097 13462
intro 13463
gen 13464
mp 112 2097 13465
intro 13466
dne 13467
mp 13145 2097 13468
intro 13469
mp 205 13408 13470
intro 13471
dne 13472
mp 13145 2097 13473
intro 13474
gen 13475
mp 13141 2097 13476
intro 13477
dne 13478
mp 13108 2097 13479
intro 13480
gen 13481
mp 626 2097 13482
intro 13483
dne 13484
intro 13485
intro 13486
gen 13487
gen 13488
gen 13489
mp 640 13138 13490
intro 13491
spec 219 1 2097
spec 218 0 13493
mp 620 13494 2097
mp 102 13495 7040
intro 13496
gen 13497
mp 622 13492 13498
intro 13499
imp 10760 113
imp 10736 13501
all 13502
all 13503
imp 612 13504
all 13505
imp 10807 113
imp 10793 13507
all 13508
all 13509
ind 612
spec 9835 1 9836
refl 51
law 13513
subst 10021 51 1 10855 13514
subst 7285 51 5 10831 13515
mp 109 13512 13516
intro 13517
intro 13518
gen 13519
gen 13520
mp 13510 13511 13521
+ 5315 1
= 13523 117
imp 13524 89
all 13525
imp 13526 89
= 133 5315
imp 13528 89
all 13529
imp 13530 89
= 1597 12058
imp 13532 89
all 13533
imp 13534 89
= 12230 5
imp 13536 89
all 13537
imp 13538 89
imp 13539 3526
imp 13535 13540
spec 4885 368 4886
spec 13541 17 13542
= 117 368
spec 4890 368 4891
mp 13544 13545 2097
mp 13531 13543 13546
= 5274 117
imp 13548 89
all 13549
imp 13550 89
= 13523 368
imp 13552 89
all 13553
imp 13554 89
= 12230 5315
imp 13556 89
all 13557
imp 13558 89
= 13523 5
imp 13560 89
all 13561
imp 13562 89
imp 13563 13539
imp 13559 13564
= 12234 17
imp 13566 89
all 13567
imp 13568 89
= 12234 5
imp 13570 89
all 13571
imp 13572 89
imp 113 13573
imp 13569 13574
all 13575
spec 130 368 2097
spec 13576 5230 13577
spec 13565 17 13578
= 12230 69
imp 13580 89
all 13581
imp 13582 89
imp 3566 13583
imp 122 13584
spec 9870 1 9871
spec 160 367 13586
spec 13585 230 13587
imp 10279 126
imp 11280 13589
spec 10322 5 2097
spec 13590 1 13591
mp 11256 13592 2097
mp 11024 13593 2097
mp 113 13588 13594
mp 908 13595 2097
mp 13555 13579 13596
= 5230 17
= 368 1
imp 13599 13563
spec 115 5230 2097
spec 13600 17 13601
mp 13598 13602 11104
mp 13551 13597 13603
mp 13527 13547 13604
intro 13605
mp 10899 13606 11307
intro 13607
mp 11024 13608 11315
intro 13609
mp 11026 13610 2097
mp 137 2097 13611
intro 13612
gen 13613
mp 11028 11073 13614
intro 13615
dne 13616
intro 13617
mp 10899 13618 11328
intro 13619
mp 10898 13620 11336
intro 13621
mp 10902 13622 2097
mp 122 2097 13623
intro 13624
gen 13625
mp 10904 11004 13626
intro 13627
dne 13628
intro 13629
intro 13630
gen 13631
gen 13632
intro 13633
gen 13634
mp 13506 13522 13635
intro 13636
gen 13637
gen 13638
mp 616 13500 13639
intro 13640
imp 1565 10887
imp 13642 89
imp 13643 89
imp 362 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
= 17 5899
imp 13653 89
imp 13652 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
= 117 5230
imp 13660 89
imp 11024 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
s 8659
= 7 13667
imp 13668 89
all 13669
imp 13670 89
* 1 13667
+ 13672 5
= 117 13673
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 13671 13678
imp 13679 89
imp 13680 89
all 13681
imp 2483 89
all 13683
imp 13684 89
all 13685
spec 447 5 2097
spec 13686 1 13687
spec 445 117 13688
= 132 5573
imp 13690 89
imp 10279 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
spec 13694 1 2097
= 132 355
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
imp 353 13702
imp 13703 89
= 367 290
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
imp 288 13709
imp 13710 89
= 367 573
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
imp 572 13716
imp 13717 89
imp 13711 13718
imp 1532 13719
all 13720
all 13721
= 174 1537
imp 13723 89
all 13724
imp 13725 89
+ 1542 17
= 132 13727
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 13726 13732
imp 13733 89
imp 13734 89
imp 13722 13735
imp 13736 89
imp 13737 89
imp 13704 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
spec 11022 17 2097
= 347 2552
imp 13745 89
all 13746
imp 13747 89
+ 2557 51
= 117 13749
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 13748 13754
imp 13755 89
* 371 132
s 13757
= 509 13758
imp 13759 89
all 13760
imp 13761 89
* 1 13758
+ 13763 507
= 230 13764
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
imp 13762 13769
imp 13770 89
imp 1416 13771
imp 505 13772
all 13773
all 13774
imp 13775 13681
imp 13776 89
imp 13777 89
imp 13756 13778
imp 13779 89
spec 13741 5 2097
mp 13756 2097 2097
= 391 1697
imp 13783 89
all 13784
imp 13785 89
* 2126 230
s 13787
= 568 13788
imp 13789 89
all 13790
imp 13791 89
* 1 13788
+ 13793 566
= 367 13794
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 13792 13799
imp 13800 89
imp 3318 13801
imp 13786 13802
* 371 367
s 13804
= 970 13805
imp 13806 89
all 13807
imp 13808 89
* 1 13805
+ 13810 968
= 454 13811
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 13809 13816
imp 13817 89
imp 1274 13818
imp 2362 13819
all 13820
spec 13821 5 2097
spec 13803 1 13822
imp 3566 2642
imp 3854 13824
spec 4073 367 4074
spec 13825 449 13826
mp 505 13827 2097
mp 10383 13828 10408
mp 2245 13823 13829
mp 1416 13830 2097
intro 13831
intro 13832
gen 13833
gen 13834
mp 13775 2097 13835
mp 13680 13836 2097
intro 13837
mp 13777 13782 13838
intro 13839
mp 13780 13781 13840
intro 13841
mp 13743 13744 13842
intro 13843
mp 11024 2097 13844
* 2252 17
s 13846
= 370 13847
imp 13848 89
all 13849
imp 13850 89
* 1 13847
+ 13852 368
= 117 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13851 13858
imp 13859 89
= 229 13847
imp 13861 89
all 13862
imp 13863 89
+ 13852 132
= 117 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
imp 13864 13870
imp 13871 89
* 2290 117
s 13873
= 938 13874
imp 13875 89
all 13876
imp 13877 89
* 1 13874
+ 13879 230
= 132 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13878 13885
imp 13886 89
= 7 13874
imp 13888 89
all 13889
imp 13890 89
+ 13879 5
= 132 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 13891 13897
imp 13898 89
imp 13899 4510
imp 13887 13900
* 2343 132
s 13902
= 174 13903
imp 13904 89
all 13905
imp 13906 89
* 1 13903
+ 13908 17
= 230 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13907 13914
imp 13915 89
= 7 13903
imp 13917 89
all 13918
imp 13919 89
+ 13908 5
= 230 13921
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
imp 13920 13926
imp 13927 89
imp 13928 109
imp 13916 13929
all 13930
imp 3318 109
imp 3306 13932
all 13933
all 13934
= 454 319
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 317 13940
imp 13941 89
= 454 331
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
imp 330 13947
imp 13948 89
imp 13949 109
imp 13942 13950
all 13951
all 13952
all 13953
spec 344 17 2097
spec 13954 5 13955
spec 13935 228 13956
spec 13931 117 13957
spec 13901 5230 13958
mp 13872 13959 2097
= 938 231
imp 13961 89
all 13962
imp 13963 89
= 1696 449
imp 13965 89
all 13966
imp 13967 89
* 449 117
s 13969
= 7 13970
imp 13971 89
all 13972
imp 13973 89
* 1 13970
+ 13975 5
= 132 13976
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 13974 13981
imp 13982 89
= 457 13874
imp 13984 89
all 13985
imp 13986 89
+ 13879 455
= 132 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13987 13993
imp 13994 89
imp 13983 13995
imp 13968 13996
imp 2245 13772
all 13998
spec 13999 132 2097
spec 13997 1 14000
spec 97 228 2097
mp 13964 14001 14002
mp 13680 14003 2097
mp 13860 13960 14004
mp 13660 13845 14005
intro 14006
mp 13663 13697 14007
intro 14008
mp 13696 2097 14009
intro 14010
gen 14011
mp 13682 13689 14012
intro 14013
dne 14014
intro 14015
mp 489 2097 2097
intro 14017
intro 14018
mp 491 2097 14019
intro 14020
dne 14021
mp 489 14016 14022
intro 14023
mp 473 2097 2097
intro 14025
intro 14026
mp 491 2097 14027
intro 14028
dne 14029
mp 473 14024 14030
intro 14031
mp 492 2097 2097
intro 14033
intro 14034
mp 494 2097 14035
intro 14036
dne 14037
mp 492 14032 14038
intro 14039
mp 494 2097 3208
intro 14041
dne 14042
mp 362 14040 14043
intro 14044
mp 495 14045 2097
mp 13666 2097 14046
intro 14047
gen 14048
mp 497 2097 14049
intro 14050
dne 14051
mp 13659 2097 14052
intro 14053
gen 14054
mp 500 2097 14055
intro 14056
dne 14057
intro 14058
gen 14059
gen 14060
gen 14061
mp 564 13641 14062
intro 14063
imp 306 89
all 14065
+ 1218 5
= 14067 17
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
imp 330 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
* 198 5
spec 436 14078 2097
spec 14077 17 14079
imp 338 89
all 14081
imp 14082 89
spec 14081 1 2097
= 14067 230
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
imp 330 14089
imp 14090 89
imp 14091 338
* 1144 1
+ 14093 5
= 14094 367
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 2321 14099
imp 14100 89
imp 14101 2330
all 14102
= 299 454
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 288 14108
imp 14109 89
= 454 290
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 288 14115
imp 14116 89
imp 14110 14117
all 14118
all 14119
spec 441 117 2097
spec 14120 17 14121
spec 14103 5 14122
spec 14092 1 14123
mp 306 14124 2097
mp 297 14084 14125
intro 14126
mp 14083 2097 14127
intro 14128
gen 14129
mp 14066 14080 14130
intro 14131
dne 14132
gen 14133
gen 14134
gen 14135
mp 448 14064 14136
intro 14137
mp 288 2097 2097
intro 14139
intro 14140
mp 305 2097 14141
intro 14142
dne 14143
mp 288 2097 14144
mp 303 2097 2097
intro 14146
intro 14147
mp 305 2097 14148
intro 14149
dne 14150
spec 321 1 2097
= 230 1
+ 4795 17
= 14154 42
= 1218 318
spec 66 284 2097
spec 14156 1 14157
refl 299
law 14159
subst 14155 298 289 14158 14160
= 1 14154
subst 14162 299 132 2097 14160
subst 14153 299 290 14161 14163
mp 291 14152 14164
intro 14165
mp 323 2097 14166
intro 14167
gen 14168
mp 302 14151 14169
intro 14170
dne 14171
mp 294 14145 14172
intro 14173
intro 14174
gen 14175
gen 14176
gen 14177
gen 14178
mp 442 14138 14179
intro 14180
= 269 173
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
imp 268 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 435 14191
all 14192
= 7 173
imp 14194 89
all 14195
imp 14196 89
+ 8791 5
= 14198 0
imp 14199 89
all 14200
imp 14201 89
imp 14202 89
imp 14197 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
ind 435
+ 58 0
= 14210 0
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
imp 424 14215
imp 14216 89
spec 14206 0 2097
* 198 0
+ 14219 0
= 14220 0
spec 14212 0 2097
* 6 0
+ 14223 0
= 14224 1
mul0 198
law 14226
add0 14219
law 14228
subst 14225 14219 0 14227 14229
mp 14221 14222 14230
intro 14231
mp 14214 9627 14232
intro 14233
mp 14217 14218 14234
intro 14235
mp 14208 14209 14236
+ 239 5
= 14238 251
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 7058 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
mp 429 2097 2097
intro 14249
intro 14250
mp 431 2097 14251
intro 14252
dne 14253
+ 8181 5
= 14255 228
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
imp 7145 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
= 6 251
imp 14266 89
= 2591 228
imp 14268 89
all 14269
imp 14270 89
+ 239 173
= 14272 251
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 14271 14277
imp 14278 89
spec 14263 6 2097
imp 8001 89
= 2596 5
imp 14282 89
all 14283
imp 14284 89
imp 14281 14285
imp 2642 14286
spec 215 6 2097
spec 14287 251 14288
mp 4018 14289 2097
mp 14267 14290 2097
mp 14271 2097 14291
+ 256 6
= 14293 173
spec 14274 1 2097
+ 236 173
= 14296 1
s 269
+ 236 17
s 14299
= 14300 198
refl 14298
law 14302
subst 14301 269 17 2097 14303
addS 256 5
law 14305
subst 14297 14298 173 14304 14306
mp 14294 14295 14307
intro 14308
mp 14276 14292 14309
intro 14310
mp 14279 14280 14311
intro 14312
mp 14265 2097 14313
intro 14314
+ 239 0
= 14316 251
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 4911 14321
imp 14322 89
spec 14263 0 2097
spec 424 117 2097
mp 4911 2097 14325
* 251 198
+ 14327 0
= 14328 173
spec 14318 198 2097
* 228 6
+ 14331 0
= 14332 1
+ 256 251
+ 236 228
= 14335 1
+ 64 1
+ 64 173
= 14337 14338
= 1 228
subst 9705 6 251 2097 9936
refl 251
law 14342
subst 14340 251 6 14341 14343
+ 58 6
refl 14345
law 14346
subst 14339 6 251 14344 14347
subst 14336 14293 173 14307 14348
mulS 251 1
law 14350
add0 14327
law 14352
subst 14333 14327 14334 14351 14353
subst 14333 14334 173 14349 14354
mp 14329 14330 14355
intro 14356
mp 14320 14326 14357
intro 14358
mp 14323 14324 14359
intro 14360
mp 14265 2097 14361
intro 14362
mp 14267 14315 14363
intro 14364
dne 14365
mp 14265 2097 14366
intro 14367
gen 14368
mp 428 14254 14369
intro 14370
dne 14371
intro 14372
mp 268 2097 2097
intro 14374
intro 14375
mp 431 2097 14376
intro 14377
dne 14378
mp 268 14373 14379
mp 14248 2097 14380
intro 14381
gen 14382
mp 434 2097 14383
intro 14384
dne 14385
intro 14386
gen 14387
mp 14193 14237 14388
gen 14389
mp 437 14181 14390
intro 14391
imp 102 424
spec 180 0 2097
spec 14393 1 14394
mp 102 14395 7040
gen 14396
mp 425 14392 14397
intro 14398
= 5 51
= 17 51
= 229 2552
imp 14402 89
all 14403
imp 14404 89
+ 2557 132
= 117 14406
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
imp 14405 14411
imp 14412 89
imp 2565 10667
imp 14413 14414
= 174 2514
imp 14416 89
all 14417
imp 14418 89
+ 2519 17
= 132 14420
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 14419 14425
imp 14426 89
= 7 2514
imp 14428 89
all 14429
imp 14430 89
+ 2519 5
= 132 14432
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
imp 14431 14437
imp 14438 89
imp 14439 109
imp 14427 14440
all 14441
= 367 319
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
imp 317 14447
imp 14448 89
= 367 331
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 330 14454
imp 14455 89
imp 14456 109
imp 14449 14457
all 14458
all 14459
all 14460
spec 344 5 2097
spec 14461 1 14462
spec 342 0 14463
spec 14442 17 14464
spec 14415 51 14465
mp 403 14466 2097
mp 362 14467 2097
intro 14468
mp 403 2097 2097
intro 14470
intro 14471
mp 405 2097 14472
intro 14473
dne 14474
mp 403 14469 14475
intro 14476
mp 390 2097 2097
intro 14478
intro 14479
mp 405 2097 14480
intro 14481
dne 14482
mp 390 14477 14483
intro 14484
mp 406 2097 2097
intro 14486
intro 14487
mp 408 2097 14488
intro 14489
dne 14490
mp 406 14485 14491
intro 14492
mp 408 2097 3208
intro 14494
dne 14495
mp 362 14493 14496
intro 14497
mp 409 14498 2097
mp 14401 2097 14499
intro 14500
gen 14501
mp 411 2097 14502
intro 14503
dne 14504
mp 14400 2097 14505
intro 14506
gen 14507
mp 414 2097 14508
intro 14509
dne 14510
intro 14511
gen 14512
gen 14513
mp 419 14399 14514
intro 14515
+ 1218 17
= 14517 230
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
imp 317 14522
imp 14523 89
+ 4964 117
= 14525 367
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 4776 14530
imp 14531 89
= 7 4126
imp 14533 89
all 14534
imp 14535 89
+ 4964 5
= 14537 367
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 14536 14542
imp 14543 89
imp 14544 2882
imp 14532 14545
+ 4976 17
= 14547 454
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 4161 14552
imp 14553 89
= 7 4157
imp 14555 89
all 14556
imp 14557 89
+ 4976 5
= 14559 454
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 14558 14564
imp 14565 89
imp 14566 109
imp 14554 14567
all 14568
= 257 506
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
imp 255 14574
imp 14575 89
= 269 506
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
imp 268 14581
imp 14582 89
imp 14583 109
imp 14576 14584
all 14585
all 14586
spec 281 132 2097
spec 14587 283 14588
spec 14569 5 14589
spec 14546 1 14590
+ 4131 5
= 367 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14536 14597
imp 14598 89
imp 14599 14544
+ 4998 5
= 14601 454
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 1265 14606
imp 14607 89
imp 1274 14608
all 14609
= 506 290
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 288 14615
imp 14616 89
= 299 506
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
imp 288 14622
imp 14623 89
imp 14617 14624
all 14625
all 14626
spec 310 132 2097
spec 14627 117 14628
spec 14610 17 14629
spec 14600 5 14630
mp 326 14631 2097
mp 14524 14591 14632
spec 14600 1 14630
mp 338 14634 2097
mp 14091 14633 14635
intro 14636
intro 14637
gen 14638
gen 14639
gen 14640
gen 14641
gen 14642
mp 345 14516 14643
intro 14644
mp 296 2097 14141
intro 14646
dne 14647
mp 288 2097 14648
spec 14519 1 2097
= 14154 1
subst 14651 290 132 4713 14161
mp 300 14650 14652
intro 14653
mp 14521 2097 14654
intro 14655
gen 14656
mp 293 4703 14657
intro 14658
dne 14659
mp 303 14649 14660
intro 14661
intro 14662
gen 14663
gen 14664
gen 14665
gen 14666
mp 311 14645 14667
intro 14668
imp 241 89
all 14670
= 117 17
= 237 14299
= 5351 3807
= 132 117
imp 14674 14675
= 5577 13
= 230 5
imp 14677 14678
all 14679
spec 46 117 2097
spec 14680 17 14681
spec 14676 236 14682
+ 8659 132
= 14684 1
= 367 1
+ 8181 117
+ 8659 117
= 14687 14688
imp 1091 2882
imp 126 14690
spec 219 5 2097
spec 14691 1 14692
= 391 231
imp 14694 89
all 14695
imp 14696 89
= 229 449
imp 14698 89
all 14699
imp 14700 89
+ 526 117
= 14702 367
+ 8181 132
= 14704 367
imp 14705 209
imp 14703 14706
imp 14701 14707
= 938 939
imp 14709 89
all 14710
imp 14711 89
+ 1536 132
= 14713 454
* 449 1
+ 14715 230
= 14716 454
imp 14717 209
imp 14714 14718
imp 14712 14719
all 14720
= 1696 1697
imp 14722 89
all 14723
imp 14724 89
+ 940 230
= 14726 506
* 939 1
+ 14728 17
= 14729 506
imp 14730 209
imp 14727 14731
imp 14725 14732
all 14733
all 14734
= 229 1815
imp 14736 89
all 14737
imp 14738 89
+ 1698 117
= 14740 565
* 1697 1
+ 14742 17
= 14743 565
imp 14744 209
imp 14741 14745
imp 14739 14746
all 14747
all 14748
all 14749
= 237 967
= 240 967
imp 14752 209
imp 14751 14753
imp 235 14754
all 14755
all 14756
all 14757
all 14758
spec 249 230 2097
spec 14759 132 14760
spec 14750 17 14761
spec 14735 117 14762
spec 14721 1 14763
spec 14708 5 14764
mp 14697 14765 2097
mp 241 14766 2097
mp 238 14767 2097
mp 113 14693 14768
= 938 449
imp 14770 89
all 14771
imp 14772 89
= 14684 367
= 14687 367
imp 14775 1091
imp 14774 14776
imp 14773 14777
= 1696 939
imp 14779 89
all 14780
imp 14781 89
+ 1536 230
= 14783 454
+ 14715 132
= 14785 454
imp 14786 209
imp 14784 14787
imp 14782 14788
all 14789
= 2955 1697
imp 14791 89
all 14792
imp 14793 89
+ 940 367
= 14795 506
imp 14796 14731
imp 14794 14797
all 14798
all 14799
spec 14750 117 14761
spec 14800 17 14801
spec 14790 5 14802
spec 14778 1 14803
mp 235 14804 2097
mp 238 14805 2097
mp 241 14806 2097
mp 209 14769 14807
subst 2920 5 1 14808 2922
subst 7285 1 5 14809 7287
refl 14299
law 14811
subst 14689 5 1 14810 14812
= 1 14702
refl 240
law 14815
subst 14814 240 230 2097 14816
subst 14686 240 14299 14813 14817
subst 14685 230 14299 14818 2097
mp 14673 14683 14819
mp 14672 2097 14820
intro 14821
gen 14822
mp 14671 2097 14823
intro 14824
dne 14825
mp 37 2097 14826
intro 14827
gen 14828
mp 260 2097 14829
intro 14830
dne 14831
intro 14832
mp 273 2097 2097
intro 14834
intro 14835
mp 275 2097 14836
intro 14837
dne 14838
mp 273 14833 14839
intro 14840
mp 275 2097 14376
intro 14842
dne 14843
mp 268 14841 14844
intro 14845
mp 276 14846 2097
intro 14847
mp 261 2097 2097
intro 14849
intro 14850
mp 263 2097 14851
intro 14852
dne 14853
mp 261 14848 14854
intro 14855
mp 255 2097 2097
intro 14857
intro 14858
mp 263 2097 14859
intro 14860
dne 14861
mp 255 14856 14862
intro 14863
mp 264 14864 2097
intro 14865
intro 14866
gen 14867
gen 14868
gen 14869
gen 14870
mp 282 14669 14871
intro 14872
s 14684
+ 14874 1
= 14875 14684
imp 14876 89
all 14877
imp 14878 89
spec 186 237 2097
+ 14702 1
= 14881 14684
imp 14882 89
all 14883
imp 14884 89
= 14875 14702
imp 14886 89
all 14887
imp 14888 89
+ 13969 230
s 14890
+ 14891 1
* 449 17
+ 14893 132
= 14892 14894
imp 14895 89
all 14896
imp 14897 89
+ 14894 1
= 14899 5
imp 14900 89
all 14901
imp 14902 89
= 14892 5
imp 14904 89
all 14905
imp 14906 89
imp 14903 14907
imp 14898 14908
* 939 132
+ 14910 367
s 14911
+ 14912 1
= 14913 17
imp 14914 89
all 14915
imp 14916 89
= 14913 5
imp 14918 89
all 14919
imp 14920 89
imp 113 14921
imp 14917 14922
all 14923
s 237
spec 130 14925 2097
spec 14924 240 14926
spec 14909 237 14927
+ 8659 231
+ 14929 1
= 14930 14702
imp 14931 89
all 14932
imp 14933 89
= 14875 14929
imp 14935 89
all 14936
imp 14937 89
+ 13969 449
= 14892 14939
imp 14940 89
all 14941
imp 14942 89
+ 14939 1
= 14944 5
imp 14945 89
all 14946
imp 14947 89
imp 14948 14907
imp 14943 14949
spec 14924 14335 14926
spec 14950 240 14951
+ 8659 228
+ 14953 1
= 14954 14929
imp 14955 89
all 14956
imp 14957 89
= 14875 14953
imp 14959 89
all 14960
imp 14961 89
+ 13969 231
= 14892 14963
imp 14964 89
all 14965
imp 14966 89
+ 14963 1
= 14968 5
imp 14969 89
all 14970
imp 14971 89
imp 14972 14907
imp 14967 14973
+ 236 251
spec 14924 14975 14926
spec 14974 14335 14976
= 14925 14975
= 14874 1
imp 14979 14907
spec 115 14925 2097
spec 14980 14975 14981
= 1 14953
addS 236 117
law 14984
refl 14975
law 14986
subst 14983 14975 14925 14985 14987
mp 14978 14982 14988
mp 14962 14977 14989
+ 8659 1
= 14991 8659
imp 14992 89
all 14993
imp 14994 89
+ 13969 1
= 14996 13969
imp 14997 89
all 14998
imp 14999 89
= 938 5
imp 15001 89
all 15002
imp 15003 89
+ 13969 5
= 14968 15005
imp 15006 89
all 15007
imp 15008 89
imp 15004 15009
imp 15000 15010
+ 14910 1
= 15012 14910
imp 15013 89
all 15014
imp 15015 89
+ 14910 17
+ 15017 1
+ 14910 5
= 15018 15019
imp 15020 89
all 15021
imp 15022 89
imp 113 15023
imp 15016 15024
all 15025
+ 3069 1
= 15027 117
imp 15028 89
all 15029
imp 15030 89
+ 3069 17
+ 15032 1
= 15033 140
imp 15034 89
all 15035
imp 15036 89
imp 113 15037
imp 15031 15038
all 15039
all 15040
spec 149 236 2097
spec 15041 236 15042
spec 15026 251 15043
spec 15011 228 15044
spec 97 236 2097
mp 14995 15045 15046
mp 235 15047 2097
mp 14958 14990 15048
mp 14938 14952 15049
+ 526 1
= 15051 14702
imp 15052 89
all 15053
imp 15054 89
= 14930 526
imp 15056 89
all 15057
imp 15058 89
= 14944 14893
imp 15060 89
all 15061
imp 15062 89
+ 14893 1
= 15064 5
imp 15065 89
all 15066
imp 15067 89
imp 15068 14948
imp 15063 15069
+ 14910 939
+ 15071 1
= 15072 17
imp 15073 89
all 15074
imp 15075 89
= 15072 5
imp 15077 89
all 15078
imp 15079 89
imp 113 15080
imp 15076 15081
all 15082
spec 130 14335 2097
spec 15083 239 15084
spec 15070 240 15085
* 231 173
+ 15087 1
= 15088 526
imp 15089 89
all 15090
imp 15091 89
= 14930 15087
imp 15093 89
all 15094
imp 15095 89
* 449 251
= 14944 15097
imp 15098 89
all 15099
imp 15100 89
+ 15097 1
= 15102 5
imp 15103 89
all 15104
imp 15105 89
imp 15106 14948
imp 15101 15107
spec 15083 14331 15084
spec 15108 239 15109
= 14335 14331
= 14929 1
imp 15112 14948
spec 115 14335 2097
spec 15113 14331 15114
= 1 15087
mulS 228 5
law 15117
refl 14331
law 15119
subst 15116 14331 14335 15118 15120
mp 15111 15115 15121
mp 15096 15110 15122
= 15102 1536
imp 15124 89
all 15125
imp 15126 89
imp 2642 15127
imp 13968 15128
= 2955 939
imp 15130 89
all 15131
imp 15132 89
* 939 17
+ 15134 1
= 15135 940
imp 15136 89
all 15137
imp 15138 89
imp 113 15139
imp 15133 15140
all 15141
= 2968 117
imp 15143 89
all 15144
imp 15145 89
* 1697 17
+ 15147 1
= 15148 153
imp 15149 89
all 15150
imp 15151 89
imp 113 15152
imp 15146 15153
all 15154
all 15155
spec 162 228 2097
spec 15156 228 15157
spec 15142 6 15158
spec 15129 1 15159
mp 13964 15160 14002
mp 191 15161 2097
mp 15092 15123 15162
mp 15059 15086 15163
= 240 240
spec 15053 17 2097
mp 15165 15166 14816
intro 15167
mp 15055 15164 15168
mp 14934 15050 15169
mp 14889 14928 15170
= 240 237
= 14702 1
imp 15173 14903
spec 115 240 2097
spec 15174 237 15175
= 1 14684
refl 237
law 15178
subst 15177 237 230 2097 15179
subst 15173 230 237 15180 2097
mp 15172 15176 15181
mp 14885 15171 15182
mp 14879 14880 15183
intro 15184
imp 209 89
spec 226 1 2097
spec 225 5 15187
mp 15186 15188 2097
mp 191 15185 15189
intro 15190
dne 15191
intro 15192
intro 15193
intro 15194
gen 15195
gen 15196
gen 15197
gen 15198
gen 15199
gen 15200
mp 250 14873 15201
intro 15202
imp 7285 89
spec 214 5 7267
mp 209 15205 13395
subst 7285 1 5 2097 7287
mp 109 13512 15207
mp 113 2097 15208
intro 15209
mp 15204 15206 15210
intro 15211
gen 15212
gen 15213
mp 227 15203 15214
intro 15215
spec 4073 1 4074
spec 7034 5 15217
spec 2885 1 2886
mp 113 15219 2097
mp 192 15220 2097
mp 191 15218 15221
mp 209 15222 2097
mp 4055 4056 15223
intro 15224
dne 15225
intro 15226
intro 15227
gen 15228
gen 15229
mp 220 15216 15230
intro 15231
mp 197 9569 2097
= 229 117
imp 15234 89
all 15235
imp 15236 89
spec 15235 1 2097
+ 228 5
= 15239 1
= 1 138
refl 140
law 15242
subst 15241 140 17 2097 15243
subst 5217 17 140 15244 5224
= 15239 133
+ 51 3807
+ 117 198
+ 132 6
= 1 15249
= 15249 1
+ 117 420
+ 132 5563
= 15253 1
+ 51 118
+ 51 3609
= 15256 420
spec 5802 1 5803
refl 15255
law 15259
subst 15257 118 3807 15258 15260
+ 132 420
+ 51 133
= 15262 15263
spec 5814 51 5815
spec 15264 1 15265
subst 15254 15255 15247 15261 15266
= 15249 133
refl 15248
law 15269
subst 15268 198 420 8053 15270
subst 15251 15252 15247 15267 15271
subst 15250 15248 15247 15272 15270
+ 1611 1
+ 1677 5
= 15275 1
+ 1677 1
= 15277 15263
spec 7440 117 7441
spec 15278 1 15279
subst 15276 15255 15247 15261 15280
= 15239 13
refl 391
law 15283
subst 15282 251 1611 6423 15284
subst 15240 15274 15247 15281 15285
subst 15240 15247 15248 15273 15286
subst 15246 198 5 8808 15287
subst 15240 140 17 15245 15288
mp 7029 15238 15289
intro 15290
mp 15237 2097 15291
intro 15292
gen 15293
mp 201 15233 15294
intro 15295
dne 15296
mp 7032 2097 15297
intro 15298
= 117 118
= 1 6409
refl 8009
law 15302
subst 15301 8009 17 8425 15303
subst 15300 0 1 9576 15304
subst 10667 25 5 2097 15305
mp 37 2097 15306
intro 15307
dne 15308
mp 7032 2097 15309
intro 15310
mp 197 15299 15311
intro 15312
dne 15313
mp 7032 2097 15314
intro 15315
gen 15316
mp 112 2097 15317
intro 15318
dne 15319
intro 15320
intro 15321
gen 15322
gen 15323
mp 216 15232 15324
intro 15325
imp 191 89
= 8 173
imp 15328 89
all 15329
imp 15330 89
imp 15327 15331
all 15332
imp 211 15333
all 15334
imp 102 89
imp 15336 620
all 15337
ind 211
mp 102 2097 7040
intro 15340
dne 15341
intro 15342
gen 15343
mp 15338 15339 15344
= 25 251
imp 15346 89
all 15347
imp 15348 89
spec 180 1 2097
spec 179 17 15350
spec 12477 1 2097
= 229 6
imp 15353 89
all 15354
imp 15355 89
imp 1307 15356
spec 180 17 2097
spec 15357 1 15358
mp 126 15359 2097
subst 4070 198 5 8808 15360
mp 7032 2097 15361
intro 15362
mp 1099 15352 15363
mp 1091 15351 15364
subst 9658 198 5 8808 15365
mp 15349 2097 15366
intro 15367
gen 15368
mp 201 15233 15369
intro 15370
dne 15371
mp 15331 2097 15372
intro 15373
spec 102 6 2097
subst 9587 0 1 9576 15375
mp 15331 2097 15376
intro 15377
mp 197 15374 15378
intro 15379
dne 15380
intro 15381
gen 15382
intro 15383
gen 15384
mp 15335 15345 15385
mp 212 15326 15386
intro 15387
= 198 0
imp 15389 89
= 6 198
imp 15391 89
all 15392
imp 15393 89
imp 15390 15394
imp 203 15395
all 15396
= 0 0
imp 15398 89
= 0 198
imp 15400 89
all 15401
imp 15402 89
imp 15399 15403
ind 203
refl 0
law 15406
mp 15398 2097 15407
intro 15408
dne 15409
intro 15410
mp 15404 15405 15411
= 198 198
spec 15392 1 2097
refl 198
law 15415
mp 15413 15414 15416
intro 15417
intro 15418
intro 15419
gen 15420
mp 15397 15412 15421
mp 204 15388 15422
intro 15423
mp 191 15218 2097
spec 115 1 2097
spec 114 5 15426
subst 2920 5 1 2097 2922
mp 7285 15427 15428
mp 209 15425 15429
mp 4055 4056 15430
intro 15431
intro 15432
gen 15433
gen 15434
mp 195 15424 15435
intro 15436
nz 1
law 15438
+ 5 198
= 15440 8007
+ 1 6
= 15442 8039
= 6 0
imp 15443 15444
+ 1 173
= 15446 13
= 173 5
imp 15447 15448
all 15449
spec 46 198 2097
spec 15450 0 15451
spec 15445 5 15452
+ 17 6
= 15454 1
subst 7986 5 8007 12652 2097
+ 17 5563
= 15457 1
+ 17 420
= 15459 7995
spec 5655 51 5656
spec 15460 1 15461
subst 15458 6888 7983 7993 15462
= 15454 25
refl 15440
law 15465
subst 15464 198 420 8053 15466
subst 15455 6887 7983 15463 15467
subst 15455 7983 7 8028 15468
subst 15455 7 8007 15456 15469
mp 15441 15453 15470
mp 15389 15439 15471
mp 89 2097 15472
intro 15473
gen 15474
mp 184 2097 15475
intro 15476
dne 15477
intro 15478
gen 15479
mp 187 15437 15480
intro 15481
spec 9946 1 2097
+ 251 5
= 15484 198
subst 12534 25 5 2097 12543
subst 2920 5 25 15486 2922
= 15484 1
+ 51 42
s 25
s 140
= 1 15491
= 15491 1
+ 42 51
+ 12086 51
= 15495 1
+ 1 1594
spec 6889 17 6891
+ 1 8004
+ 5 6405
= 15500 8
refl 15499
law 15502
subst 15501 8004 1594 8420 15503
+ 12086 1
= 15505 5653
spec 22 17 5347
spec 15506 51 15507
subst 15496 15499 15497 15504 15508
subst 15496 15497 15489 15498 15509
s 42
= 1 15495
+ 42 0
s 15513
+ 12086 0
s 15515
= 15516 198
add0 42
law 15518
refl 15514
law 15520
subst 15517 15513 42 15519 15521
addS 42 0
law 15523
subst 15496 15514 15511 15522 15524
refl 15494
law 15526
subst 15512 15494 15511 15525 15527
= 15491 198
refl 15490
law 15530
subst 15529 25 42 12120 15531
subst 15493 15511 15494 15528 15532
subst 15493 15494 15489 15510 15533
subst 15492 15490 15489 15534 15531
+ 1611 5
= 15536 1
+ 51 140
= 15538 420
refl 7995
law 15540
subst 15539 25 42 12120 15541
= 15274 15255
spec 7440 17 7441
spec 15543 1 15544
subst 15537 7995 15489 15542 15545
= 15484 13
refl 174
law 15548
subst 15547 173 1594 8435 15549
subst 15488 7994 15489 15546 15550
subst 15488 15489 15490 15535 15551
subst 15485 25 5 15487 15552
mp 175 15483 15553
intro 15554
mp 9948 2097 15555
intro 15556
gen 15557
mp 112 2097 15558
intro 15559
dne 15560
intro 15561
gen 15562
gen 15563
mp 181 15482 15564
intro 15565
spec 135 1 2097
+ 118 5
= 15568 18
= 6124 118
= 3609 117
imp 15570 15571
= 3474 8
= 3473 5
imp 15573 15574
all 15575
spec 40 118 2097
spec 15576 17 15577
spec 15572 5 15578
+ 3609 17
= 15580 1
+ 1 12086
+ 138 5
= 1 15583
= 15583 1
+ 662 5
= 15586 1
+ 5 3807
spec 32 117 5671
+ 17 3609
= 15590 25
refl 5653
law 15592
subst 15591 118 3807 15258 15593
+ 662 1
+ 17 133
= 15595 15596
spec 5304 117 5305
spec 15597 1 15598
subst 15587 5653 15588 15594 15599
subst 15587 15588 15582 15589 15600
= 15583 13
refl 164
law 15603
subst 15602 140 12086 12402 15604
subst 15585 15505 15582 15601 15605
subst 15584 164 15582 15606 15604
+ 3807 5
+ 5 132
+ 15609 17
= 15610 1
+ 1 140
+ 5 138
= 15613 8
refl 15612
law 15615
subst 15614 140 12086 12402 15616
+ 15609 1
= 15618 5823
spec 22 117 5347
spec 15619 5 15620
subst 15611 15612 15582 15617 15621
= 15580 42
refl 15568
law 15624
subst 15623 118 3807 15258 15625
subst 15581 15608 15582 15622 15626
subst 15581 15582 164 15607 15627
subst 15581 164 18 2097 15628
mp 15569 15579 15629
mp 119 15567 15630
intro 15631
mp 137 2097 15632
intro 15633
gen 15634
mp 167 2097 15635
intro 15636
dne 15637
intro 15638
gen 15639
gen 15640
gen 15641
mp 172 15566 15642
intro 15643
+ 840 1
= 15645 151
imp 15646 89
all 15647
imp 15648 89
+ 11375 1
= 15650 840
imp 15651 89
all 15652
imp 15653 89
+ 6034 691
+ 840 15655
= 15656 151
spec 15652 15655 2097
+ 804 64
+ 11375 15659
= 15660 553
= 1 5186
refl 1223
law 15663
subst 15662 1223 132 2097 15664
subst 4710 132 1223 15665 4712
* 5186 5
+ 804 15667
+ 11375 15668
* 5186 1
= 15669 15670
= 1 3609
refl 118
law 15673
subst 15672 118 17 2097 15674
subst 5217 17 118 15675 5224
= 15669 1
+ 6034 1442
+ 5230 15678
+ 64 15679
* 1223 118
* 5186 3609
= 1 15682
= 15682 1
+ 5 230
* 15685 3807
+ 17 367
* 15687 15609
= 15688 1
+ 64 6034
+ 5230 1442
+ 15690 15691
+ 6057 804
+ 368 2249
+ 15693 15694
= 15695 1
+ 6034 15691
+ 64 15697
+ 804 15694
+ 6057 15699
= 15700 6075
+ 804 5274
+ 368 7425
= 15702 15703
spec 8479 5230 8480
spec 15704 1442 15705
refl 15698
law 15707
subst 15701 15697 15679 15706 15708
+ 15693 1
+ 6057 7425
= 15710 15711
spec 6191 6034 6192
spec 15712 15691 15713
subst 15696 15698 15680 15709 15714
* 5 3807
* 230 3807
+ 15716 15717
* 17 15609
* 367 15609
+ 15719 15720
= 15721 1
+ 15690 15717
+ 15693 15720
= 15724 15710
= 15720 1
+ 666 840
+ 820 11375
= 15728 1
+ 5230 840
+ 368 11375
= 15731 5274
spec 5887 117 5888
refl 15730
law 15734
subst 15732 840 1442 15733 15735
+ 1 11375
= 15728 15737
refl 15727
law 15739
subst 15738 666 5230 5889 15740
subst 15729 15730 15691 15736 15741
* 367 8
+ 820 822
= 15743 15744
spec 13445 1 13446
spec 15745 117 15746
subst 15726 15727 15691 15742 15747
refl 15723
law 15749
subst 15725 15717 15691 15748 15750
+ 1 15720
= 15721 15752
= 15719 1
+ 59 6034
+ 69 804
= 15756 8299
refl 15755
law 15758
subst 15757 59 64 7485 15759
spec 5415 1 5416
spec 72 117 15761
subst 15754 15755 15690 15760 15762
refl 15718
law 15764
subst 15753 15716 15690 15763 15765
subst 15722 15723 15692 15751 15766
* 15687 1
+ 70 822
= 15768 15769
* 140 1
+ 623 59
= 15771 15772
all 15773
spec 80 5 2097
spec 15774 230 15775
spec 15770 3807 15776
subst 15689 15718 15692 15767 15777
subst 15689 15692 15680 15715 15778
* 15685 118
* 15687 3609
= 15781 15768
refl 15780
law 15783
subst 15782 118 3807 15258 15784
* 1 3609
= 15682 15786
spec 5508 5 5509
refl 15681
law 15789
subst 15787 1223 15685 15788 15790
subst 15684 15780 15686 15785 15791
subst 15684 15686 15680 15779 15792
subst 15683 15681 15680 15793 15790
+ 5230 6034
+ 64 15795
+ 1442 15796
+ 368 804
+ 6057 15798
+ 2249 15799
= 15800 1
+ 1442 15795
+ 64 15802
+ 2249 15798
+ 6057 15804
= 15805 6075
= 15804 1
+ 1442 6034
+ 5230 15808
+ 2249 804
+ 368 15810
= 15811 5274
+ 2249 1
+ 1 2249
= 15813 15814
spec 15 1442 2097
spec 15815 6034 15816
refl 15809
law 15818
subst 15812 15808 15678 15817 15819
+ 2249 5274
+ 368 15813
= 15821 15822
+ 2287 8
+ 2287 1
+ 5 15825
= 15824 15826
all 15827
spec 34 1442 2097
spec 15828 5230 15829
spec 15823 6034 15830
subst 15807 15809 15679 15820 15831
refl 15803
law 15833
subst 15806 15802 15679 15832 15834
+ 2249 6075
+ 6057 15813
= 15836 15837
spec 15828 64 15829
spec 15838 15795 15839
subst 15801 15803 15680 15835 15840
* 1223 1
+ 6034 15842
+ 1442 15843
+ 2249 15668
= 15845 15813
= 15668 1
+ 64 5230
+ 6034 15848
+ 6057 368
+ 804 15850
= 15851 1
+ 6034 5230
+ 64 15853
+ 804 368
+ 6057 15855
= 15856 6075
spec 8300 5230 8301
refl 15854
law 15859
subst 15857 15853 15795 15858 15860
+ 804 6075
= 15862 15711
spec 8479 64 8480
spec 15863 5230 15864
subst 15852 15854 15796 15861 15865
= 15668 7425
= 15667 1
* 15685 1
* 15687 5
= 15870 1
+ 59 666
+ 69 820
= 15873 1
+ 64 666
+ 6057 820
= 15876 6075
refl 15875
law 15878
subst 15877 666 5230 5889 15879
= 15873 5893
refl 15872
law 15882
subst 15881 59 64 7485 15883
subst 15874 15875 15848 15880 15884
spec 15770 1 15776
subst 15871 15872 15848 15885 15886
= 15667 64
refl 15842
law 15889
subst 15888 1223 15685 15788 15890
subst 15868 15869 15848 15887 15891
refl 15843
law 15893
subst 15867 15842 15848 15892 15894
subst 15847 15849 15796 15866 15895
refl 15844
law 15897
subst 15846 15843 15796 15896 15898
+ 1 15668
= 15669 15900
+ 840 15843
refl 15902
law 15903
subst 15901 840 1442 15733 15904
subst 15677 15844 15797 15899 15905
subst 15677 15797 15680 15841 15906
subst 15677 15680 15681 15794 15907
subst 15671 118 17 15676 15908
subst 15661 1223 132 15666 15909
mp 15657 15658 15910
intro 15911
mp 15654 2097 15912
intro 15913
gen 15914
mp 121 2097 15915
intro 15916
dne 15917
mp 15649 2097 15918
intro 15919
gen 15920
mp 136 2097 15921
intro 15922
dne 15923
intro 15924
intro 15925
gen 15926
gen 15927
gen 15928
gen 15929
mp 163 15644 15930
intro 15931
+ 901 1
= 15933 138
imp 15934 89
all 15935
imp 15936 89
+ 367 132
+ 15938 1
= 15939 901
imp 15940 89
all 15941
imp 15942 89
+ 901 8
= 15944 138
spec 15941 8 2097
+ 15938 18
= 15947 3807
+ 5186 1
= 15947 15949
= 15947 1
+ 5 12791
+ 1 15952
+ 1223 118
+ 5186 3609
= 1 15955
= 15955 1
+ 15685 3807
+ 15687 15609
= 15959 1
+ 1 12791
+ 5 15961
spec 32 12791 5671
+ 230 3807
+ 5 15964
+ 367 15609
+ 17 15966
= 15967 25
= 15966 1
+ 1 901
+ 5 15938
= 15971 8
spec 5508 117 5509
refl 15970
law 15974
subst 15972 901 12791 15973 15975
+ 454 8
+ 5 904
= 15977 15978
all 15979
spec 34 230 2097
spec 15980 1 15981
spec 12077 117 15982
subst 15969 15970 15961 15976 15983
refl 15965
law 15985
subst 15968 15964 15961 15984 15986
+ 15687 1
+ 17 896
= 15988 15989
spec 5304 230 5305
spec 15990 3807 15991
subst 15960 15965 15962 15987 15992
subst 15960 15962 15953 15963 15993
+ 15685 118
+ 15687 3609
= 15996 15988
refl 15995
law 15998
subst 15997 118 3807 15258 15999
+ 1 3609
= 15955 16001
refl 15954
law 16003
subst 16002 1223 15685 15788 16004
subst 15957 15995 15958 16000 16005
subst 15957 15958 15953 15994 16006
subst 15956 15954 15953 16007 16004
+ 12791 13
+ 12802 5357
= 16010 1
+ 1 15685
+ 117 16012
+ 5 15687
+ 132 16014
= 16015 1
+ 117 15685
+ 1 16017
+ 132 15687
+ 5 16019
= 16020 8
+ 132 25
= 16022 15596
spec 5814 5 5815
spec 16023 230 16024
refl 16018
law 16026
subst 16021 16017 15952 16025 16027
spec 5824 15685 5825
subst 16016 16018 15953 16028 16029
+ 230 13
+ 117 16031
+ 367 5357
+ 132 16033
= 16034 133
= 16033 1
+ 1 1223
+ 5 5186
= 16038 8
refl 16037
law 16040
subst 16039 1223 15685 15788 16041
spec 12077 5 15982
subst 16036 16037 16012 16042 16043
refl 16032
law 16045
subst 16035 16031 16012 16044 16046
+ 12802 1
+ 132 896
= 16048 16049
= 13175 5811
all 16051
spec 23 117 2097
spec 16052 230 16053
spec 16050 13 16054
subst 16011 16032 16013 16047 16055
subst 16011 16013 15953 16030 16056
+ 12791 8
+ 12802 18
= 16059 16048
refl 16058
law 16061
subst 16060 8 13 5613 16062
+ 1 18
= 15947 16064
refl 15944
law 16066
subst 16065 901 12791 15973 16067
subst 15951 16058 16009 16063 16068
subst 15951 16009 15953 16057 16069
subst 15951 15953 15954 16008 16070
subst 15950 118 17 15676 16071
subst 15948 1223 132 15666 16072
mp 15945 15946 16073
intro 16074
mp 15943 2097 16075
intro 16076
gen 16077
mp 121 2097 16078
intro 16079
dne 16080
mp 15937 2097 16081
intro 16082
gen 16083
mp 136 2097 16084
intro 16085
dne 16086
intro 16087
intro 16088
gen 16089
gen 16090
gen 16091
gen 16092
mp 150 15932 16093
intro 16094
= 5822 17
spec 9858 8 2097
+ 230 18
= 16098 1
= 16098 13
= 1 3473
subst 16101 3609 117 2097 3616
subst 7223 117 3609 16102 11093
+ 1 15609
+ 3473 5
= 1 16105
= 16105 1
+ 3804 5
= 16108 1
+ 5 5351
spec 32 132 5671
+ 17 1223
= 16112 25
spec 5578 1 5579
refl 5823
law 16115
subst 16113 133 5351 16114 16116
+ 3804 1
+ 17 1597
= 16118 16119
spec 5304 132 5305
spec 16120 1 16121
subst 16109 5823 16110 16117 16122
subst 16109 16110 16104 16111 16123
= 16105 13
spec 5578 5 5579
refl 6124
law 16127
subst 16125 3609 15609 16126 16128
subst 16107 15618 16104 16124 16129
subst 16106 6124 16104 16130 16128
+ 132 13
+ 230 5357
= 16133 1
+ 5 3473
= 16135 8
refl 16001
law 16137
subst 16136 3609 15609 16126 16138
spec 12078 1 12079
spec 5813 5 16140
subst 16134 16001 16104 16139 16141
= 16098 1597
refl 5822
law 16144
subst 16143 8 13 5613 16145
subst 16099 16132 16104 16142 16146
subst 16099 16104 6124 16131 16147
subst 16100 3609 117 16103 16148
subst 16099 118 17 15676 16149
mp 16096 16097 16150
intro 16151
mp 9860 2097 16152
intro 16153
gen 16154
mp 121 2097 16155
intro 16156
dne 16157
mp 1760 2097 16158
intro 16159
gen 16160
mp 121 2097 16161
intro 16162
dne 16163
intro 16164
intro 16165
gen 16166
gen 16167
gen 16168
mp 131 16095 16169
intro 16170
= 8007 1
spec 111 0 2097
= 8009 1
subst 16174 5 1 2097 8013
mp 16172 16173 16175
intro 16176
intro 16177
gen 16178
gen 16179
mp 116 16171 16180
intro 16181
= 8034 198
spec 105 51 2097
= 1 6
subst 16185 198 420 8053 15416
subst 8038 420 198 16186 8036
mp 16183 16184 16187
intro 16188
gen 16189
mp 108 16182 16190
intro 16191
spec 100 1 2097
spec 3 1 2097
mp 3 16193 16194
intro 16195
gen 16196
mp 103 16192 16197
intro 16198
= 8039 1
spec 95 0 2097
mp 16200 16201 8043
intro 16202
gen 16203
mp 98 16199 16204
intro 16205
= 10661 0
spec 90 0 2097
mp 16207 16208 10693
intro 16209
gen 16210
mp 93 16206 16211
intro 16212
* 69 198
* 5 198
* 17 16215
= 16214 16216
imp 84 16217
all 16218
* 59 0
* 5 10661
= 16220 16221
ind 84
* 69 0
= 16224 1
= 12449 70
= 1 10653
refl 10661
law 16228
subst 16227 10661 0 10693 16229
refl 10653
law 16231
subst 16226 0 10661 16230 16232
= 1 12449
mul0 5
law 16235
subst 16234 10653 0 16236 16232
subst 9570 10653 16221 16233 16237
mul0 59
law 16239
subst 16225 0 16221 16238 16240
mp 16222 16223 16241
* 790 6
= 16243 1
+ 82 69
* 790 5
+ 16246 790
= 16247 1
+ 83 69
+ 8730 790
= 16250 1
+ 59 5
* 17 16252
+ 69 17
* 117 16254
= 16255 623
* 17 6
= 1 16257
mulS 5 1
law 16259
refl 16215
law 16261
subst 16258 16215 16252 16260 16262
refl 16253
law 16264
subst 16256 16252 16215 16263 16265
= 1 16255
+ 69 1
* 117 16268
+ 8730 623
= 16269 16270
spec 6256 59 6257
spec 16271 5 16272
subst 16267 16253 16249 16273 16265
subst 16251 16253 16216 16266 16274
= 16247 7788
refl 16245
law 16277
subst 16276 82 83 2097 16278
subst 16248 16249 16216 16275 16279
mulS 69 1
law 16281
subst 16244 16245 16216 16280 16282
intro 16283
gen 16284
mp 16219 16242 16285
gen 16286
gen 16287
mp 87 16213 16288
intro 16289
* 721 5
= 16291 1
* 1 18
* 5 721
= 16294 1
+ 7393 64
+ 6034 6057
= 16297 1
+ 70 64
+ 153 6057
+ 153 1
= 16300 16301
spec 66 1 2097
spec 65 5 16303
refl 16299
law 16305
subst 16302 64 59 16304 16306
+ 1 6057
= 16297 16308
spec 65 17 16303
refl 16296
law 16311
subst 16309 7393 70 16310 16312
subst 16298 16299 77 16307 16313
* 5 118
+ 6034 59
= 16315 16316
spec 73 17 5452
spec 16317 5 16318
subst 16295 16296 77 16314 16319
* 721 1
* 1 721
= 16321 16322
spec 66 18 2097
spec 16323 1 16324
subst 16292 16293 77 16320 16325
gen 16326
gen 16327
gen 16328
mp 81 16290 16329
intro 16330
* 17 15440
* 17 198
+ 69 16333
= 16332 16334
imp 72 16335
all 16336
* 5 8039
+ 59 10653
= 16338 16339
ind 72
* 17 8007
= 16342 1
= 69 1
+ 59 0
+ 69 0
= 16346 16268
refl 16345
law 16348
subst 16347 0 10653 16237 16349
= 1 16346
add0 59
law 16352
subst 16351 16345 59 16353 16349
subst 16344 16345 16339 16350 16354
= 16342 70
refl 16338
law 16357
subst 16356 8039 1 8043 16358
subst 16343 59 16339 16355 16359
mp 16340 16341 16360
* 117 15454
= 16362 1
* 17 9
s 18
* 117 16365
= 16366 1
+ 68 17
* 117 18
+ 16369 117
= 16370 1
+ 71 17
+ 790 153
+ 16373 117
= 16374 1
+ 70 17
+ 69 16376
+ 153 117
+ 790 16378
+ 790 1
= 16379 16380
* 117 6
= 1 16382
mulS 17 1
law 16384
refl 16333
law 16386
subst 16383 16333 16376 16385 16387
refl 16377
law 16389
subst 16381 16376 16333 16388 16390
+ 16373 1
+ 790 16301
= 16392 16393
+ 6029 5
+ 16395 1
+ 6029 8
= 16396 16397
all 16398
spec 23 69 2097
spec 16399 70 16400
spec 16394 17 16401
subst 16375 16377 16334 16391 16402
= 16370 3807
refl 16368
law 16405
subst 16404 68 71 2097 16406
subst 16371 16372 16334 16403 16407
mulS 17 8
law 16409
subst 16367 16368 16334 16408 16410
= 16362 623
addS 5 1
law 16413
refl 16332
law 16415
subst 16412 15440 9 16414 16416
subst 16363 16364 16334 16411 16417
intro 16418
gen 16419
mp 16337 16361 16420
gen 16421
gen 16422
mp 75 16331 16423
intro 16424
= 16215 14078
imp 65 16426
all 16427
= 10661 48
ind 65
= 10653 1
* 0 5
= 1 16432
spec 49 1 2097
refl 48
law 16435
subst 16433 48 0 16434 16436
subst 16431 0 48 16437 10693
mp 16429 16430 16438
= 16257 1
= 16254 1
+ 64 5
* 6 17
= 1 16443
spec 62 1 2097
spec 61 5 16445
refl 14078
law 16447
subst 16444 14078 16442 16446 16448
= 16254 42
refl 16252
law 16451
subst 16450 59 64 2097 16452
subst 16441 16442 14078 16449 16453
subst 16440 16252 14078 16454 16260
intro 16455
gen 16456
mp 16428 16439 16457
gen 16458
mp 67 16425 16459
intro 16460
* 6 198
+ 16215 198
= 16462 16463
imp 61 16464
all 16465
+ 10661 0
= 14219 16467
ind 61
= 14223 1
+ 10653 0
= 1 16471
add0 10661
law 16473
refl 16467
law 16475
subst 16472 16467 10661 16474 16476
subst 9570 10661 16467 16477 16230
subst 16470 0 16467 16478 14227
mp 16468 16469 16479
* 173 6
= 16481 1
+ 8264 173
= 16483 1
+ 60 6
+ 69 5
+ 16486 173
= 16487 1
+ 60 5
s 16489
+ 16486 17
s 16491
= 16492 1
+ 16252 1
s 16494
+ 16254 5
s 16496
= 16497 1
+ 16252 198
+ 16254 6
= 16500 15442
refl 16499
law 16502
subst 16501 16252 16215 16263 16503
= 1 16500
addS 16252 1
law 16506
subst 16505 16499 16495 16507 16503
subst 16498 16499 16463 16504 16508
= 16492 198
+ 16486 1
+ 16268 5
= 16511 16512
+ 1206 1
+ 16380 5
= 16514 16515
all 16516
spec 29 59 2097
spec 16517 1 16518
spec 16513 5 16519
refl 16490
law 16521
subst 16510 16489 16494 16520 16522
subst 16493 16495 16463 16509 16523
addS 60 5
law 16525
subst 16488 16490 16463 16524 16526
= 16483 15446
subst 16528 58 60 2097 14347
subst 16484 16485 16463 16527 16529
mulS 6 1
law 16531
subst 16482 14345 16463 16530 16532
intro 16533
gen 16534
mp 16466 16480 16535
gen 16536
mp 63 16461 16537
intro 16538
* 51 198
= 16540 198
imp 56 16541
all 16542
* 51 0
= 16544 0
ind 56
mul0 51
law 16547
mp 16545 16546 16548
* 51 6
= 16550 1
+ 55 51
+ 348 51
= 16553 1
+ 55 0
s 16555
+ 348 0
s 16557
= 16558 1
s 55
= 349 198
refl 16560
law 16562
subst 16561 55 1 2097 16563
= 16558 198
add0 55
law 16566
refl 16556
law 16568
subst 16565 16555 55 16567 16569
subst 16559 16560 198 16564 16570
addS 55 0
law 16572
subst 16554 16556 198 16571 16573
mulS 51 1
law 16575
subst 16551 16552 198 16574 16576
intro 16577
gen 16578
mp 16543 16549 16579
mp 57 16539 16580
intro 16581
= 1473 1
+ 10661 1
+ 10653 5
= 16585 1
= 16585 13
refl 16584
law 16588
subst 16587 10661 0 10693 16589
subst 16586 2 1 16194 16590
mulS 1 0
law 16592
subst 16583 16584 1 16591 16593
gen 16594
mp 54 16582 16595
intro 16596
* 0 198
= 16598 0
imp 49 16599
all 16600
* 0 0
= 16602 0
ind 49
mul0 0
law 16605
mp 16603 16604 16606
* 0 6
= 16608 1
+ 48 0
+ 16432 0
= 16611 1
add0 48
law 16613
subst 16612 48 0 2097 16614
mulS 0 1
law 16616
subst 16609 16610 0 16615 16617
intro 16618
gen 16619
mp 16601 16607 16620
mp 50 16597 16621
intro 16622
= 118 25
imp 16624 14672
= 133 8
= 132 5
imp 16626 16627
all 16628
spec 40 17 2097
spec 16629 5 16630
spec 16625 1 16631
= 140 1
= 12086 1
spec 14 5 8035
subst 16634 13 8 16635 2097
subst 16633 42 8 16636 12120
mp 36 16632 16637
intro 16638
gen 16639
gen 16640
gen 16641
mp 47 16623 16642
intro 16643
+ 17 198
= 16645 15440
imp 16646 37
imp 38 16647
all 16648
= 8007 8039
imp 16650 109
ind 38
subst 16174 8039 1 8043 2097
subst 2882 8007 1 16653 12652
intro 16654
mp 16651 16652 16655
= 15490 9
inj 25 8
law 16658
+ 117 6
= 16660 1
subst 16661 15440 9 16414 2097
= 1 16660
addS 17 1
law 16664
refl 16645
law 16666
subst 16663 16645 15490 16665 16667
subst 15493 16645 9 16662 16668
mp 16657 16659 16669
mp 36 2097 16670
intro 16671
intro 16672
gen 16673
mp 16649 16656 16674
gen 16675
gen 16676
mp 41 16644 16677
intro 16678
+ 117 18
= 16680 1
+ 721 5
= 16682 1
+ 5357 1
+ 665 1
= 16685 6102
spec 5304 17 5305
spec 16686 1 16687
= 16682 13
spec 3808 5 3809
refl 19
law 16691
subst 16689 18 5357 16690 16692
subst 16683 16684 31 16688 16693
= 1 16682
+ 721 1
= 16696 6101
spec 6126 5 6127
spec 16697 1 16698
subst 16695 19 20 16699 16692
subst 16681 19 31 16694 16700
gen 16701
gen 16702
gen 16703
mp 35 16679 16704
intro 16705
+ 17 13
+ 140 17
= 1 16708
spec 6126 1 6127
spec 5303 5 16710
refl 26
law 16712
subst 16709 26 16707 16711 16713
= 16680 118
refl 20
law 16716
subst 16715 8 13 5613 16717
subst 16681 16707 26 16714 16718
subst 16683 20 26 16719 16699
gen 16720
gen 16721
gen 16722
mp 30 16706 16723
intro 16724
+ 18 198
+ 17 15440
= 16726 16727
imp 21 16728
all 16729
+ 8 0
+ 5 8039
= 16731 16732
ind 21
+ 18 0
= 16735 1
= 18 25
= 1 8007
refl 8039
law 16739
subst 16738 8039 1 8043 16740
subst 16737 1 8039 16741 10688
add0 8
law 16743
subst 16736 8 16732 16742 16744
mp 16733 16734 16745
+ 721 6
= 16747 1
s 19
s 16682
= 16750 1
s 20
s 16680
= 16753 1
+ 17 9
+ 117 16365
= 16756 118
= 1 15454
subst 16758 15440 9 16414 15466
refl 16755
law 16760
subst 16757 9 15440 16759 16761
= 1 16756
addS 17 8
law 16764
subst 16763 16755 16752 16765 16761
subst 16754 16755 16727 16762 16766
= 16750 198
refl 16749
law 16769
subst 16768 19 20 2097 16770
subst 16751 16752 16727 16767 16771
addS 18 1
law 16773
subst 16748 16749 16727 16772 16774
intro 16775
gen 16776
mp 16730 16746 16777
gen 16778
gen 16779
mp 24 16725 16780
intro 16781
= 15440 7978
imp 14 16783
all 16784
= 8039 2
ind 14
= 1 13165
refl 2
law 16789
subst 16788 2 1 16194 16790
subst 16172 1 2 16791 8043
mp 16786 16787 16792
= 16365 1
s 13
= 1 7981
spec 11 1 2097
spec 10 5 16797
subst 16796 7978 16795 16798 8055
= 16365 198
refl 9
law 16801
subst 16800 8 13 2097 16802
subst 16794 16795 7978 16799 16803
subst 15455 9 7978 16804 16414
intro 16805
gen 16806
mp 16785 16793 16807
gen 16808
mp 16 16782 16809
intro 16810
+ 6 198
s 15440
= 16812 16813
imp 10 16814
all 16815
+ 198 0
= 16817 8040
ind 10
+ 6 0
= 16820 1
subst 15391 1 8039 16741 15416
add0 198
law 16823
subst 16821 198 8040 16822 16824
mp 16818 16819 16825
+ 173 6
= 16827 1
s 7
s 7984
= 16830 1
s 9
s 16365
= 16833 198
refl 16832
law 16835
subst 16834 9 15440 16759 16836
= 16830 198
refl 16829
law 16839
subst 16838 7 9 2097 16840
subst 16831 16832 16813 16837 16841
addS 6 1
law 16843
subst 16828 16829 16813 16842 16844
intro 16845
gen 16846
mp 16816 16826 16847
gen 16848
mp 12 16811 16849
intro 16850
+ 0 198
= 16852 198
imp 3 16853
all 16854
+ 0 0
= 16856 0
ind 3
add0 0
law 16859
mp 16857 16858 16860
+ 0 6
= 16862 1
s 2
s 13165
= 16865 198
refl 16864
law 16867
subst 16866 2 1 2097 16868
addS 0 1
law 16870
subst 16863 16864 198 16869 16871
intro 16872
gen 16873
mp 16855 16861 16874
mp 4 16851 16875"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 5 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → (((Nat.succ 0) + n4) = n3)) → ((((∀ n5 : Nat, (((n3 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (((Nat.succ 0) + n4) = n3)) ∧ ((∃ n5 : Nat, ((n3 + n5) = (Nat.succ 0))) → (n4 = 0))) → (∃ n5 : Nat, ((n2 * n5) = n4)))))))))) :=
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
