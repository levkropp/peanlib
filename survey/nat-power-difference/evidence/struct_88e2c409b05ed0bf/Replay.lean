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
  peanis_table% "v n3
v n0
* 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
v n1
* 10 13
s 14
= 12 15
imp 16 5
all 17
imp 18 5
* 1 15
+ 20 10
= 3 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 19 26
imp 27 5
s 3
+ 29 1
v n11
= 30 31
imp 32 5
all 33
imp 34 5
s 13
+ 36 1
* 29 0
s 38
= 37 39
imp 40 5
all 41
imp 42 5
v n4
* 1 39
+ 45 13
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 43 51
imp 52 5
v n9
* 13 54
s 55
+ 56 1
s 29
* 58 0
s 59
= 57 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 55
= 44 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
imp 53 73
imp 35 74
all 75
all 76
v n6
s 78
+ 79 1
s 54
* 81 13
s 82
= 80 83
imp 84 5
all 85
imp 86 5
* 1 83
+ 88 78
= 3 89
imp 90 5
all 91
imp 92 5
imp 93 5
imp 87 94
imp 95 5
imp 96 5
imp 77 97
imp 98 5
imp 99 5
imp 28 100
imp 101 5
imp 102 5
all 103
imp 104 5
imp 105 5
all 106
imp 107 5
+ 10 1
= 109 44
imp 110 5
all 111
imp 112 5
+ 10 3
= 114 0
imp 113 115
+ 44 1
= 117 10
imp 118 5
all 119
imp 120 5
= 3 9
imp 121 122
imp 123 5
imp 116 124
imp 125 5
v n10
= 30 127
imp 128 5
all 129
imp 130 5
imp 131 74
all 132
all 133
s 44
+ 135 1
v n8
s 137
* 138 13
s 139
= 136 140
imp 141 5
all 142
imp 143 5
* 1 140
+ 145 44
= 3 146
imp 147 5
all 148
imp 149 5
imp 150 5
imp 144 151
imp 152 5
imp 153 5
imp 134 154
imp 155 5
imp 156 5
imp 28 157
imp 158 5
imp 159 5
all 160
imp 161 5
imp 162 5
all 163
imp 164 5
= 109 3
imp 166 5
all 167
imp 168 5
= 109 13
imp 169 170
+ 3 1
= 172 10
imp 173 5
all 174
imp 175 5
= 1 9
imp 176 177
imp 178 5
imp 171 179
imp 180 5
= 2 13
imp 182 5
all 183
imp 184 5
imp 181 185
imp 165 186
imp 126 187
imp 108 188
all 189
all 190
all 191
all 192
imp 8 193
all 194
all 195
all 196"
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
imp 1441 89
all 1473
imp 1474 89
all 1475
all 1476
imp 525 597
imp 1478 89
imp 1479 89
imp 362 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 552 109
imp 1488 1489
all 1490
all 1491
all 1492
all 1493
imp 1354 581
all 1495
all 1496
imp 1497 1430
imp 1498 89
imp 1499 89
imp 362 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
+ 506 367
= 174 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 581
all 1514
all 1515
s 840
+ 1517 1
+ 367 132
s 1519
* 1520 5
s 1521
= 1518 1522
imp 1523 89
all 1524
imp 1525 89
* 1 1522
+ 1527 840
= 17 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1526 1533
imp 1534 89
imp 1535 89
imp 1516 1536
imp 1537 89
imp 1538 89
imp 362 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1508 1547
all 1548
all 1549
imp 1441 1550
all 1551
all 1552
all 1553
* 506 367
= 174 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 581
all 1560
all 1561
* 367 132
s 1563
* 1564 5
s 1565
= 391 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 117
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
imp 1579 89
imp 1562 1580
imp 1581 89
imp 1582 89
imp 362 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1441 1591
all 1592
all 1593
imp 1441 1594
all 1595
all 1596
all 1597
= 691 117
imp 1599 89
all 1600
imp 1601 89
v n14
= 174 1603
imp 1604 89
all 1605
imp 1606 89
v n12
* 5 1608
s 1609
+ 1610 1
= 1611 373
imp 1612 89
all 1613
imp 1614 89
+ 378 1609
= 132 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1615 1621
imp 1622 89
imp 297 1623
imp 1607 1624
all 1625
all 1626
s 506
+ 1628 1
s 1608
* 1630 5
s 1631
= 1629 1632
imp 1633 89
all 1634
imp 1635 89
* 1 1632
+ 1637 506
= 17 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1636 1643
imp 1644 89
imp 1645 89
imp 1627 1646
imp 1647 89
imp 1648 89
imp 362 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1607 934
all 1658
all 1659
+ 939 1
= 1661 1632
imp 1662 89
all 1663
imp 1664 89
+ 1637 454
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1665 1671
imp 1672 89
imp 1673 89
imp 1660 1674
imp 1675 89
imp 1676 89
imp 362 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 230 1
= 1686 367
imp 1687 89
all 1688
imp 1689 89
+ 132 117
= 1691 230
imp 1690 1692
= 896 230
imp 1694 89
all 1695
imp 1696 89
imp 1697 909
imp 1698 89
imp 1693 1699
imp 1700 89
v n13
= 174 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 1624
all 1707
all 1708
s 918
* 1710 5
s 1711
= 938 1712
imp 1713 89
all 1714
imp 1715 89
* 1 1712
+ 1717 230
= 17 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1716 1723
imp 1724 89
imp 1725 89
imp 1709 1726
imp 1727 89
imp 1728 89
imp 362 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1706 934
all 1738
all 1739
= 229 1712
imp 1741 89
all 1742
imp 1743 89
+ 1717 132
= 17 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1744 1750
imp 1751 89
imp 1752 89
imp 1740 1753
imp 1754 89
imp 1755 89
imp 362 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 1011
imp 1737 1765
imp 1701 1766
imp 1685 1767
imp 1657 1768
all 1769
all 1770
all 1771
all 1772
all 1773
all 1774
imp 1602 1775
all 1776
all 1777
all 1778
all 1779
* 5 51
s 1781
+ 1782 1
= 1783 373
imp 1784 89
all 1785
imp 1786 89
+ 378 1781
= 132 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1787 1793
imp 1794 89
imp 297 1795
imp 1259 1796
all 1797
all 1798
* 251 5
s 1800
= 347 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 51
= 17 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
imp 1814 89
imp 1799 1815
imp 1816 89
imp 1817 89
imp 362 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
all 1826
imp 1057 1058
= 25 51
imp 1829 89
all 1830
imp 1831 89
imp 1832 196
imp 1833 89
imp 1828 1834
imp 1835 89
= 174 967
imp 1837 89
all 1838
imp 1839 89
imp 1840 1796
all 1841
all 1842
* 1628 5
s 1844
= 347 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 51
= 17 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
imp 1858 89
imp 1843 1859
imp 1860 89
imp 1861 89
imp 362 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1840 581
all 1871
all 1872
= 229 1845
imp 1874 89
all 1875
imp 1876 89
+ 1850 132
= 17 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
imp 1873 1886
imp 1887 89
imp 1888 89
imp 362 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
+ 51 17
= 1898 117
imp 1131 1899
= 133 51
imp 1901 89
all 1902
imp 1903 89
= 17 0
imp 1904 1905
imp 1906 89
imp 1900 1907
imp 1908 89
= 174 918
imp 1910 89
all 1911
imp 1912 89
imp 1913 1796
all 1914
all 1915
s 565
* 1917 5
s 1918
= 347 1919
imp 1920 89
all 1921
imp 1922 89
* 1 1919
+ 1924 51
= 17 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1923 1930
imp 1931 89
imp 1932 89
imp 1916 1933
imp 1934 89
imp 1935 89
imp 362 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1913 581
all 1945
all 1946
+ 449 1
= 1948 1919
imp 1949 89
all 1950
imp 1951 89
+ 1924 367
= 17 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1952 1958
imp 1959 89
imp 1960 89
imp 1947 1961
imp 1962 89
imp 1963 89
imp 362 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
= 174 1608
imp 1973 89
all 1974
imp 1975 89
imp 1976 983
all 1977
all 1978
s 967
* 1980 5
s 1981
= 1661 1982
imp 1983 89
all 1984
imp 1985 89
* 1 1982
+ 1987 454
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1986 1993
imp 1994 89
imp 1995 89
imp 1979 1996
imp 1997 89
imp 1998 89
imp 362 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1976 1796
all 2008
all 2009
= 347 1982
imp 2011 89
all 2012
imp 2013 89
+ 1987 51
= 17 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2014 2020
imp 2021 89
imp 2022 89
imp 2010 2023
imp 2024 89
imp 2025 89
imp 362 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
= 420 230
imp 2035 89
all 2036
imp 2037 89
+ 51 117
= 2039 132
imp 2038 2040
= 1686 51
imp 2042 89
all 2043
imp 2044 89
imp 2045 909
imp 2046 89
imp 2041 2047
imp 2048 89
imp 1913 983
all 2050
all 2051
= 938 1919
imp 2053 89
all 2054
imp 2055 89
+ 1924 230
= 17 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2056 2062
imp 2063 89
imp 2064 89
imp 2052 2065
imp 2066 89
imp 2067 89
imp 362 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 1241 1054
= 118 51
imp 2078 89
all 2079
imp 2080 89
imp 2081 196
imp 2082 89
imp 2077 2083
imp 2084 89
imp 2085 750
imp 1944 2086
imp 2076 2087
imp 2049 2088
imp 2034 2089
imp 2007 2090
= 1629 1712
imp 2092 89
all 2093
imp 2094 89
+ 1717 506
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
imp 2103 89
imp 1740 2104
imp 2105 89
imp 2106 89
imp 362 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 1706 1796
all 2116
all 2117
= 347 1712
imp 2119 89
all 2120
imp 2121 89
+ 1717 51
= 17 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
imp 2130 89
imp 2118 2131
imp 2132 89
imp 2133 89
imp 362 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
= 420 367
imp 2143 89
all 2144
imp 2145 89
+ 51 132
= 2147 230
imp 2146 2148
= 896 51
imp 2150 89
all 2151
imp 2152 89
= 132 0
imp 2153 2154
imp 2155 89
imp 2149 2156
imp 2157 89
imp 1976 934
all 2159
all 2160
= 1948 1982
imp 2162 89
all 2163
imp 2164 89
+ 1987 367
= 17 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2165 2171
imp 2172 89
imp 2173 89
imp 2161 2174
imp 2175 89
imp 2176 89
imp 362 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
= 229 1982
imp 2186 89
all 2187
imp 2188 89
+ 1987 132
= 17 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2189 2195
imp 2196 89
imp 2197 89
imp 2010 2198
imp 2199 89
imp 2200 89
imp 362 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
= 25 132
imp 2210 89
all 2211
imp 2212 89
imp 2213 1088
= 133 17
imp 2215 89
all 2216
imp 2217 89
imp 2218 196
imp 2219 89
imp 2214 2220
imp 2221 89
= 666 5
imp 2223 89
all 2224
imp 2225 89
imp 2222 2226
imp 2209 2227
imp 2185 2228
imp 2158 2229
imp 2142 2230
imp 2115 2231
all 2232
+ 1917 1
= 2234 1632
imp 2235 89
all 2236
imp 2237 89
+ 1637 565
= 17 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2238 2244
imp 2245 89
imp 2246 89
imp 1627 2247
imp 2248 89
imp 2249 89
imp 362 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 1607 1796
all 2259
all 2260
= 347 1632
imp 2262 89
all 2263
imp 2264 89
+ 1637 51
= 17 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 2265 2271
imp 2272 89
imp 2273 89
imp 2261 2274
imp 2275 89
imp 2276 89
imp 362 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
= 420 454
imp 2286 89
all 2287
imp 2288 89
+ 51 230
= 2290 367
imp 2289 2291
= 904 51
imp 2293 89
all 2294
imp 2295 89
= 230 0
imp 2296 2297
imp 2298 89
imp 2292 2299
imp 2300 89
imp 2118 1753
imp 2302 89
imp 2303 89
imp 362 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
= 822 5
imp 2313 89
all 2314
imp 2315 89
imp 881 2316
imp 2312 2317
imp 1737 2318
imp 2301 2319
imp 2285 2320
imp 2258 2321
all 2322
all 2323
v n15
= 174 2325
imp 2326 89
all 2327
imp 2328 89
* 5 1702
s 2330
+ 2331 1
= 2332 373
imp 2333 89
all 2334
imp 2335 89
+ 378 2330
= 132 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2336 2342
imp 2343 89
imp 297 2344
imp 2329 2345
all 2346
all 2347
+ 1980 1
s 1702
* 2350 5
s 2351
= 2349 2352
imp 2353 89
all 2354
imp 2355 89
* 1 2352
+ 2357 967
= 17 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2356 2363
imp 2364 89
imp 2365 89
imp 2348 2366
imp 2367 89
imp 2368 89
imp 362 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2329 1796
all 2378
all 2379
= 347 2352
imp 2381 89
all 2382
imp 2383 89
+ 2357 51
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2384 2390
imp 2391 89
imp 2392 89
imp 2380 2393
imp 2394 89
imp 2395 89
imp 362 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
= 420 506
imp 2405 89
all 2406
imp 2407 89
= 2039 454
imp 2408 2409
+ 506 1
= 2411 51
imp 2412 89
all 2413
imp 2414 89
imp 2415 909
imp 2416 89
imp 2410 2417
imp 2418 89
imp 1607 2345
all 2420
all 2421
= 938 1632
imp 2423 89
all 2424
imp 2425 89
+ 1637 230
= 17 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2426 2432
imp 2433 89
imp 2434 89
imp 2422 2435
imp 2436 89
imp 2437 89
imp 362 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
= 229 1632
imp 2447 89
all 2448
imp 2449 89
+ 1637 132
= 17 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2450 2456
imp 2457 89
imp 2458 89
imp 2261 2459
imp 2460 89
imp 2461 89
imp 362 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 1011
imp 2446 2471
imp 2419 2472
imp 2404 2473
imp 2377 2474
all 2475
all 2476
all 2477
v n16
= 174 2479
imp 2480 89
all 2481
imp 2482 89
* 5 1603
s 2484
+ 2485 1
= 2486 373
imp 2487 89
all 2488
imp 2489 89
+ 378 2484
= 132 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2490 2496
imp 2497 89
imp 297 2498
imp 2483 2499
all 2500
all 2501
+ 1710 1
s 1603
* 2504 5
s 2505
= 2503 2506
imp 2507 89
all 2508
imp 2509 89
* 1 2506
+ 2511 918
= 17 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2510 2517
imp 2518 89
imp 2519 89
imp 2502 2520
imp 2521 89
imp 2522 89
imp 362 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2483 1796
all 2532
all 2533
= 1661 2506
imp 2535 89
all 2536
imp 2537 89
+ 2511 454
= 17 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2538 2544
imp 2545 89
imp 2546 89
imp 2534 2547
imp 2548 89
imp 2549 89
imp 362 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
= 1686 565
imp 2559 89
all 2560
imp 2561 89
= 1691 506
imp 2562 2563
+ 565 1
= 2565 230
imp 2566 89
all 2567
imp 2568 89
imp 2569 909
imp 2570 89
imp 2564 2571
imp 2572 89
imp 2329 2499
all 2574
all 2575
= 938 2352
imp 2577 89
all 2578
imp 2579 89
+ 2357 230
= 17 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2580 2586
imp 2587 89
imp 2588 89
imp 2576 2589
imp 2590 89
imp 2591 89
imp 362 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
= 229 2352
imp 2601 89
all 2602
imp 2603 89
+ 2357 132
= 17 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2604 2610
imp 2611 89
imp 2612 89
imp 2380 2613
imp 2614 89
imp 2615 89
imp 362 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 1011
imp 2600 2625
imp 2573 2626
imp 2558 2627
imp 2531 2628
all 2629
all 2630
all 2631
all 2632
v n17
= 174 2634
imp 2635 89
all 2636
imp 2637 89
* 5 2325
s 2639
+ 2640 1
= 2641 373
imp 2642 89
all 2643
imp 2644 89
+ 378 2639
= 132 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2652 89
imp 297 2653
imp 2638 2654
all 2655
all 2656
s 2325
* 2658 5
s 2659
= 1629 2660
imp 2661 89
all 2662
imp 2663 89
* 1 2660
+ 2665 506
= 17 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2664 2671
imp 2672 89
imp 2673 89
imp 2657 2674
imp 2675 89
imp 2676 89
imp 362 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2638 1796
all 2686
all 2687
= 1661 2660
imp 2689 89
all 2690
imp 2691 89
+ 2665 454
= 17 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2692 2698
imp 2699 89
imp 2700 89
imp 2688 2701
imp 2702 89
imp 2703 89
imp 362 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2483 2654
all 2713
all 2714
= 938 2506
imp 2716 89
all 2717
imp 2718 89
+ 2511 230
= 17 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2719 2725
imp 2726 89
imp 2727 89
imp 2715 2728
imp 2729 89
imp 2730 89
imp 362 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
= 229 2506
imp 2740 89
all 2741
imp 2742 89
+ 2511 132
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2743 2749
imp 2750 89
imp 2751 89
imp 2534 2752
imp 2753 89
imp 2754 89
imp 362 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 1011
imp 2739 2764
imp 1701 2765
imp 2712 2766
imp 2685 2767
all 2768
all 2769
all 2770
all 2771
all 2772
= 859 367
imp 2774 89
all 2775
imp 2776 89
* 506 1
= 2778 454
imp 2779 89
all 2780
imp 2781 89
v n18
= 174 2783
imp 2784 89
all 2785
imp 2786 89
* 5 2479
s 2788
+ 2789 1
= 2790 373
imp 2791 89
all 2792
imp 2793 89
+ 378 2788
= 132 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2794 2800
imp 2801 89
imp 297 2802
imp 2787 2803
all 2804
all 2805
s 2479
* 2807 5
s 2808
= 1629 2809
imp 2810 89
all 2811
imp 2812 89
* 1 2809
+ 2814 506
= 17 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
imp 2822 89
imp 2806 2823
imp 2824 89
imp 2825 89
imp 362 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2787 934
all 2835
all 2836
= 1661 2809
imp 2838 89
all 2839
imp 2840 89
+ 2814 454
= 17 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2841 2847
imp 2848 89
imp 2849 89
imp 2837 2850
imp 2851 89
imp 2852 89
imp 362 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2638 2803
all 2862
all 2863
= 938 2660
imp 2865 89
all 2866
imp 2867 89
+ 2665 230
= 17 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2868 2874
imp 2875 89
imp 2876 89
imp 2864 2877
imp 2878 89
imp 2879 89
imp 362 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2638 934
all 2889
all 2890
= 229 2660
imp 2892 89
all 2893
imp 2894 89
+ 2665 132
= 17 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2895 2901
imp 2902 89
imp 2903 89
imp 2891 2904
imp 2905 89
imp 2906 89
imp 362 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 1011
imp 2888 2916
imp 1701 2917
imp 2861 2918
imp 2834 2919
all 2920
all 2921
all 2922
all 2923
all 2924
all 2925
imp 2782 2926
* 565 1
= 2928 506
imp 2929 89
all 2930
imp 2931 89
v n19
= 174 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 1624
all 2938
all 2939
s 2634
* 2941 5
s 2942
= 1629 2943
imp 2944 89
all 2945
imp 2946 89
* 1 2943
+ 2948 506
= 17 2949
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 2947 2954
imp 2955 89
imp 2956 89
imp 2940 2957
imp 2958 89
imp 2959 89
imp 362 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2937 934
all 2969
all 2970
= 1661 2943
imp 2972 89
all 2973
imp 2974 89
+ 2948 454
= 17 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2975 2981
imp 2982 89
imp 2983 89
imp 2971 2984
imp 2985 89
imp 2986 89
imp 362 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2787 1624
all 2996
all 2997
= 938 2809
imp 2999 89
all 3000
imp 3001 89
+ 2814 230
= 17 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3002 3008
imp 3009 89
imp 3010 89
imp 2998 3011
imp 3012 89
imp 3013 89
imp 362 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
= 229 2809
imp 3023 89
all 3024
imp 3025 89
+ 2814 132
= 17 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3026 3032
imp 3033 89
imp 3034 89
imp 2837 3035
imp 3036 89
imp 3037 89
imp 362 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 1011
imp 3022 3047
imp 1701 3048
imp 2995 3049
imp 2968 3050
all 3051
all 3052
all 3053
all 3054
all 3055
all 3056
imp 2932 3057
all 3058
* 967 1
= 3060 117
imp 3061 89
all 3062
imp 3063 89
v n20
= 174 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 1624
all 3070
all 3071
s 2783
* 3073 5
s 3074
= 1629 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 506
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 89
imp 3072 3089
imp 3090 89
imp 3091 89
imp 362 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3069 934
all 3101
all 3102
= 1661 3075
imp 3104 89
all 3105
imp 3106 89
+ 3080 454
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
imp 3115 89
imp 3103 3116
imp 3117 89
imp 3118 89
imp 362 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 1767
imp 3100 3128
all 3129
all 3130
all 3131
all 3132
all 3133
all 3134
imp 3064 3135
all 3136
all 3137
hyp
spec 1779 367 3139
spec 3138 230 3140
spec 3059 132 3141
spec 2927 51 3142
mp 2777 3143 3139
spec 2773 117 3144
spec 2633 51 3145
spec 2478 17 3146
spec 2324 5 3147
spec 2233 51 3148
spec 2091 1 3149
mp 1972 3150 3139
spec 1826 367 3139
mp 1944 3151 3152
mp 1909 3153 3139
mp 1897 3154 3139
spec 1826 230 3139
mp 1870 3155 3156
mp 1836 3157 3139
intro 3158
intro 3159
intro 3160
intro 3161
gen 3162
gen 3163
gen 3164
gen 3165
intro 3166
gen 3167
gen 3168
gen 3169
intro 3170
= 174 231
imp 3172 89
all 3173
imp 3174 89
imp 3175 1796
all 3176
all 3177
s 251
* 3179 5
s 3180
= 347 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 51
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3178 3195
imp 3196 89
imp 3197 89
imp 362 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 1826 3206
all 3207
imp 366 1796
all 3209
all 3210
imp 3211 1041
imp 3212 89
imp 3213 89
imp 362 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
ind 1826
spec 1052 51 3139
mp 3222 3223 3224
imp 453 1796
all 3226
all 3227
imp 3228 490
imp 3229 89
imp 3230 89
imp 362 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
* 51 51
spec 56 51 3139
imp 1354 1796
all 3242
all 3243
imp 3244 1430
imp 3245 89
imp 3246 89
imp 362 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
* 117 51
s 3256
+ 3257 1
= 3258 476
imp 3259 89
all 3260
imp 3261 89
+ 481 3256
= 17 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3262 3268
imp 3269 89
imp 3270 89
imp 3228 3271
imp 3272 89
imp 3273 89
imp 362 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3255 3282
all 3283
spec 1471 51 3139
spec 3284 1 3285
spec 3283 51 3286
mp 1826 3287 3139
subst 3239 3240 51 3241 3288
intro 3289
gen 3290
mp 3208 3225 3291
mp 1827 3171 3292
intro 3293
= 3060 565
imp 3295 89
all 3296
= 666 17
imp 3298 89
all 3299
imp 3300 89
= 118 132
imp 3302 89
all 3303
imp 3304 89
= 18 117
imp 3305 3306
= 5 0
imp 137 3308
imp 3309 89
imp 3307 3310
imp 3311 89
imp 1259 983
all 3313
all 3314
= 938 1801
imp 3316 89
all 3317
imp 3318 89
+ 1806 230
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3319 3325
imp 3326 89
imp 3327 89
imp 3315 3328
imp 3329 89
imp 3330 89
imp 362 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 1259 934
all 3340
all 3341
= 1948 1801
imp 3343 89
all 3344
imp 3345 89
+ 1806 367
= 17 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3346 3352
imp 3353 89
imp 3354 89
imp 3342 3355
imp 3356 89
imp 3357 89
imp 362 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
+ 230 132
= 3367 367
imp 900 3368
imp 908 2154
imp 3370 89
imp 3369 3371
imp 3372 89
= 904 506
imp 3374 89
all 3375
imp 3376 89
+ 367 230
= 3378 454
imp 3377 3379
= 2411 454
imp 3381 89
all 3382
imp 3383 89
imp 3384 2297
imp 3385 89
imp 3380 3386
imp 3387 89
imp 1354 1624
all 3389
all 3390
= 1661 1337
imp 3392 89
all 3393
imp 3394 89
+ 1342 454
= 17 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 3403 89
imp 3391 3404
imp 3405 89
imp 3406 89
imp 362 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 1354 934
all 3416
all 3417
= 1948 1337
imp 3419 89
all 3420
imp 3421 89
+ 1342 367
= 17 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3422 3428
imp 3429 89
imp 3430 89
imp 3418 3431
imp 3432 89
imp 3433 89
imp 362 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
= 133 230
imp 3443 89
all 3444
imp 3445 89
imp 3446 3302
= 1686 132
imp 3448 89
all 3449
imp 3450 89
imp 3451 196
imp 3452 89
imp 3447 3453
imp 3454 89
imp 3455 2316
imp 3442 3456
imp 3415 3457
imp 3388 3458
= 2411 565
imp 3460 89
all 3461
imp 3462 89
+ 454 367
= 3464 506
imp 3463 3465
= 2565 506
imp 3467 89
all 3468
imp 3469 89
= 367 0
imp 3470 3471
imp 3472 89
imp 3466 3473
imp 3474 89
imp 505 2345
all 3476
all 3477
= 1629 527
imp 3479 89
all 3480
imp 3481 89
+ 532 506
= 17 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3482 3488
imp 3489 89
imp 3490 89
imp 3478 3491
imp 3492 89
imp 3493 89
imp 362 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 505 1624
all 3503
all 3504
imp 3505 597
imp 3506 89
imp 3507 89
imp 362 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
= 25 367
imp 3517 89
all 3518
imp 3519 89
= 8 230
imp 3520 3521
= 896 17
imp 3523 89
all 3524
imp 3525 89
imp 3526 196
imp 3527 89
imp 3522 3528
imp 3529 89
= 859 5
imp 3531 89
all 3532
imp 3533 89
imp 3530 3534
imp 3516 3535
imp 3502 3536
imp 3475 3537
all 3538
= 2565 967
imp 3540 89
all 3541
imp 3542 89
+ 506 454
= 3544 565
imp 3543 3545
+ 967 1
= 3547 565
imp 3548 89
all 3549
imp 3550 89
= 454 0
imp 3551 3552
imp 3553 89
imp 3546 3554
imp 3555 89
= 174 506
imp 3557 89
all 3558
imp 3559 89
imp 3560 2499
all 3561
all 3562
* 449 5
s 3564
= 938 3565
imp 3566 89
all 3567
imp 3568 89
* 1 3565
+ 3570 230
= 17 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3569 3576
imp 3577 89
imp 3578 89
imp 3563 3579
imp 3580 89
imp 3581 89
imp 362 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3560 2345
all 3591
all 3592
= 229 3565
imp 3594 89
all 3595
imp 3596 89
+ 3570 132
= 17 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3597 3603
imp 3604 89
imp 3605 89
imp 3593 3606
imp 3607 89
imp 3608 89
imp 362 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
= 2778 5
imp 3618 89
all 3619
imp 3620 89
imp 881 3621
imp 3617 3622
imp 3590 3623
imp 3556 3624
all 3625
all 3626
= 3547 918
imp 3628 89
all 3629
imp 3630 89
+ 565 117
= 3632 967
imp 3631 3633
+ 918 1
= 3635 967
imp 3636 89
all 3637
imp 3638 89
imp 3639 909
imp 3640 89
imp 3634 3641
imp 3642 89
imp 917 2654
all 3644
all 3645
imp 3646 955
imp 3647 89
imp 3648 89
imp 362 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 917 2499
all 3658
all 3659
imp 3660 999
imp 3661 89
imp 3662 89
imp 362 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 1011
imp 3657 3672
imp 3643 3673
all 3674
all 3675
all 3676
= 3635 1608
imp 3678 89
all 3679
imp 3680 89
+ 967 117
= 3682 918
imp 3681 3683
+ 1608 1
= 3685 918
imp 3686 89
all 3687
imp 3688 89
imp 3689 909
imp 3690 89
imp 3684 3691
imp 3692 89
imp 917 2803
all 3694
all 3695
imp 3696 955
imp 3697 89
imp 3698 89
imp 362 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3646 999
imp 3708 89
imp 3709 89
imp 362 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 1011
imp 3707 3719
imp 3693 3720
all 3721
all 3722
all 3723
all 3724
= 896 1702
imp 3726 89
all 3727
imp 3728 89
= 901 1608
imp 3729 3730
+ 1702 1
= 3732 367
imp 3733 89
all 3734
imp 3735 89
imp 3736 909
imp 3737 89
imp 3731 3738
imp 3739 89
* 5 2634
s 3741
+ 3742 1
= 3743 373
imp 3744 89
all 3745
imp 3746 89
+ 378 3741
= 132 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3747 3753
imp 3754 89
imp 297 3755
imp 917 3756
all 3757
all 3758
imp 3759 955
imp 3760 89
imp 3761 89
imp 362 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 1012
imp 3740 3771
all 3772
all 3773
all 3774
all 3775
all 3776
spec 1020 367 3139
spec 3777 230 3778
spec 3725 1 3779
spec 3677 132 3780
spec 3627 117 3781
spec 3539 17 3782
spec 3459 5 3783
mp 3373 3784 3139
imp 3391 1430
imp 3786 89
imp 3787 89
imp 362 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 1354 2345
all 3799
all 3800
imp 3801 1430
imp 3802 89
imp 3803 89
imp 362 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
spec 1476 367 3139
spec 3815 1 3816
imp 3478 541
imp 3818 89
imp 3819 89
imp 362 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
= 1661 2352
imp 3829 89
all 3830
imp 3831 89
+ 2357 454
= 17 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3832 3838
imp 3839 89
imp 3840 89
imp 2576 3841
imp 3842 89
imp 3843 89
imp 362 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
= 391 2352
imp 3853 89
all 3854
imp 3855 89
+ 2357 117
= 17 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3856 3862
imp 3863 89
imp 3864 89
imp 2576 3865
imp 3866 89
imp 3867 89
imp 362 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 2715 2752
imp 3877 89
imp 3878 89
imp 362 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
= 391 2506
imp 3888 89
all 3889
imp 3890 89
+ 2511 117
= 17 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3891 3897
imp 3898 89
imp 3899 89
imp 2715 3900
imp 3901 89
imp 3902 89
imp 362 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 109
imp 3887 3912
imp 2864 2904
imp 3914 89
imp 3915 89
imp 362 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
= 391 2660
imp 3925 89
all 3926
imp 3927 89
+ 2665 117
= 17 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3928 3934
imp 3935 89
imp 3936 89
imp 2864 3937
imp 3938 89
imp 3939 89
imp 362 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 109
imp 3924 3949
all 3950
imp 505 3756
all 3952
all 3953
imp 3954 597
imp 3955 89
imp 3956 89
imp 362 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3954 541
imp 3966 89
imp 3967 89
imp 362 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 109
imp 3965 3977
all 3978
all 3979
spec 1493 565 3139
spec 3980 967 3981
spec 3951 1 3982
spec 3913 132 3983
imp 1259 2654
all 3985
all 3986
= 229 1801
imp 3988 89
all 3989
imp 3990 89
+ 1806 132
= 17 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3991 3997
imp 3998 89
imp 3999 89
imp 3987 4000
imp 4001 89
imp 4002 89
imp 362 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
* 918 5
* 2634 454
= 174 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 2654
all 4018
all 4019
* 2325 230
s 4021
* 4022 5
s 4023
= 391 4024
imp 4025 89
all 4026
imp 4027 89
* 1 4024
+ 4029 117
= 17 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 4028 4035
imp 4036 89
imp 4037 89
imp 4020 4038
imp 4039 89
imp 4040 89
imp 362 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 3828 4049
imp 1354 2499
all 4051
all 4052
imp 4053 1430
imp 4054 89
imp 4055 89
imp 362 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
* 2783 367
= 174 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 2803
all 4070
all 4071
* 2479 132
s 4073
* 4074 5
s 4075
= 391 4076
imp 4077 89
all 4078
imp 4079 89
* 1 4076
+ 4081 117
= 17 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 4080 4087
imp 4088 89
imp 4089 89
imp 4072 4090
imp 4091 89
imp 4092 89
imp 362 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4064 4101
all 4102
= 2349 2506
imp 4104 89
all 4105
imp 4106 89
+ 2511 967
= 17 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 4107 4113
imp 4114 89
imp 4115 89
imp 2502 4116
imp 4117 89
imp 4118 89
imp 362 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 2657 3937
imp 4128 89
imp 4129 89
imp 362 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
* 2933 367
= 174 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 3756
all 4144
all 4145
* 2634 132
s 4147
* 4148 5
s 4149
= 391 4150
imp 4151 89
all 4152
imp 4153 89
* 1 4150
+ 4155 117
= 17 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
imp 4163 89
imp 4146 4164
imp 4165 89
imp 4166 89
imp 362 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 1441 4175
all 4176
all 4177
imp 4138 4178
imp 1354 2803
all 4180
all 4181
imp 4182 1430
imp 4183 89
imp 4184 89
imp 362 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
* 5 2783
s 4194
+ 4195 1
= 4196 373
imp 4197 89
all 4198
imp 4199 89
+ 378 4194
= 132 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
imp 297 4208
imp 1559 4209
all 4210
all 4211
imp 4212 1580
imp 4213 89
imp 4214 89
imp 362 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 1441 4223
all 4224
all 4225
imp 4193 4226
all 4227
spec 1597 565 3139
spec 4228 918 4229
spec 4179 454 4230
mp 4127 4231 3139
spec 4103 5 4232
spec 4050 1 4233
mp 3796 4234 3139
subst 4011 4012 967 3139 4235
mp 3876 3984 4236
mp 3852 4237 3139
subst 3828 1 132 4238 3139
mp 3415 3139 4239
intro 4240
gen 4241
mp 3798 3817 4242
intro 4243
dne 4244
mp 3366 3785 4245
imp 3418 1430
imp 4247 89
imp 4248 89
imp 362 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 3798 89
spec 1476 230 3139
spec 4260 1 4261
imp 3505 541
imp 4263 89
imp 4264 89
imp 362 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
= 1948 2352
imp 4274 89
all 4275
imp 4276 89
+ 2357 367
= 17 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4277 4283
imp 4284 89
imp 4285 89
imp 2348 4286
imp 4287 89
imp 4288 89
imp 362 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 2348 3865
imp 4298 89
imp 4299 89
imp 362 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 2502 2752
imp 4309 89
imp 4310 89
imp 362 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 2502 3900
imp 4320 89
imp 4321 89
imp 362 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 109
imp 4319 4331
imp 2657 2904
imp 4333 89
imp 4334 89
imp 362 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4138 109
imp 4343 4344
all 4345
imp 505 2803
all 4347
all 4348
imp 4349 597
imp 4350 89
imp 4351 89
imp 362 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4349 541
imp 4361 89
imp 4362 89
imp 362 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 109
imp 4360 4372
all 4373
all 4374
spec 1493 506 3139
spec 4375 967 4376
spec 4346 1 4377
spec 4332 117 4378
imp 1259 2499
all 4380
all 4381
imp 4382 4000
imp 4383 89
imp 4384 89
imp 362 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4017 2499
all 4394
all 4395
imp 4396 4038
imp 4397 89
imp 4398 89
imp 362 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4273 4407
imp 4069 2654
all 4409
all 4410
imp 4411 4090
imp 4412 89
imp 4413 89
imp 362 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 3812 4422
all 4423
imp 2483 2345
all 4425
all 4426
= 2234 2506
imp 4428 89
all 4429
imp 4430 89
+ 2511 565
= 17 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4431 4437
imp 4438 89
imp 4439 89
imp 4427 4440
imp 4441 89
imp 4442 89
imp 362 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 2638 2499
all 4452
all 4453
imp 4454 3937
imp 4455 89
imp 4456 89
imp 362 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4143 2803
all 4466
all 4467
imp 4468 4164
imp 4469 89
imp 4470 89
imp 362 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 1441 4479
all 4480
all 4481
imp 4465 4482
imp 1354 2654
all 4484
all 4485
imp 4486 1430
imp 4487 89
imp 4488 89
imp 362 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 1559 3756
all 4498
all 4499
imp 4500 1580
imp 4501 89
imp 4502 89
imp 362 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 1441 4511
all 4512
all 4513
imp 4497 4514
all 4515
spec 1597 506 3139
spec 4516 918 4517
spec 4483 367 4518
mp 4451 4519 3139
spec 4424 5 4520
spec 4408 1 4521
mp 4257 4522 3139
subst 4393 4012 967 3139 4523
mp 4308 4379 4524
mp 4297 4525 3139
subst 4273 1 117 4526 3139
mp 3442 3139 4527
intro 4528
gen 4529
mp 4259 4262 4530
intro 4531
dne 4532
mp 3339 4246 4533
mp 3312 4534 3139
mp 3301 3139 4535
intro 4536
gen 4537
mp 3297 3139 4538
intro 4539
dne 4540
intro 4541
intro 4542
intro 4543
intro 4544
intro 4545
intro 4546
gen 4547
gen 4548
gen 4549
gen 4550
gen 4551
gen 4552
intro 4553
gen 4554
gen 4555
gen 4556
gen 4557
mp 1780 3294 4558
intro 4559
* 506 449
= 174 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 581
all 4566
all 4567
* 367 228
s 4569
* 4570 5
s 4571
= 391 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 117
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
imp 4585 89
imp 4568 4586
imp 4587 89
imp 4588 89
imp 362 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 501 4597
all 4598
imp 1593 4599
all 4600
* 454 0
= 174 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 522
all 4607
all 4608
* 230 0
s 4610
* 4611 5
s 4612
= 391 4613
imp 4614 89
all 4615
imp 4616 89
* 1 4613
+ 4618 117
= 17 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4617 4624
imp 4625 89
imp 4626 89
imp 4609 4627
imp 4628 89
imp 4629 89
imp 362 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 415 4638
all 4639
ind 1593
* 506 0
= 174 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 581
all 4647
all 4648
* 367 0
s 4650
* 4651 5
s 4652
= 391 4653
imp 4654 89
all 4655
imp 4656 89
* 1 4653
+ 4658 117
= 17 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4657 4664
imp 4665 89
imp 4666 89
imp 4649 4667
imp 4668 89
imp 4669 89
imp 362 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
= 1 5
imp 366 470
all 4680
all 4681
imp 4682 404
imp 4683 89
imp 4684 89
imp 362 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 416
spec 418 5 3139
spec 4694 1 4695
mp 415 4696 3139
refl 1
law 4698
subst 4679 1 51 4697 4699
imp 1259 581
all 4701
all 4702
imp 4703 1815
imp 4704 89
imp 4705 89
imp 362 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
* 17 0
* 117 0
= 1 4716
mul0 17
law 4718
refl 4715
law 4720
subst 4717 4715 0 4719 4721
spec 1052 117 3139
subst 4714 0 4715 4722 4723
subst 4678 51 1 4700 4724
intro 4725
gen 4726
mp 4640 4641 4727
= 174 939
imp 4729 89
all 4730
imp 4731 89
imp 4732 522
all 4733
all 4734
s 231
* 4736 5
s 4737
= 391 4738
imp 4739 89
all 4740
imp 4741 89
* 1 4738
+ 4743 117
= 17 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4742 4749
imp 4750 89
imp 4751 89
imp 4735 4752
imp 4753 89
imp 4754 89
imp 362 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 3560 581
all 4764
all 4765
= 391 3565
imp 4767 89
all 4768
imp 4769 89
+ 3570 117
= 17 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4770 4776
imp 4777 89
imp 4778 89
imp 4766 4779
imp 4780 89
imp 4781 89
imp 362 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
* 1 132
= 5 4791
imp 4792 89
imp 4790 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4763 4798
imp 453 581
all 4800
all 4801
imp 4802 490
imp 4803 89
imp 4804 89
imp 362 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 505 983
all 4814
all 4815
imp 4816 541
imp 4817 89
imp 4818 89
imp 362 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
* 1 230
= 5 4828
imp 4829 89
imp 4827 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4813 4835
all 4836
spec 563 17 3139
spec 4837 5 4838
spec 4799 1 4839
mp 501 4840 3139
* 565 939
= 174 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 983
all 4847
all 4848
* 454 231
s 4850
* 4851 5
s 4852
= 229 4853
imp 4854 89
all 4855
imp 4856 89
* 1 4853
+ 4858 132
= 17 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4857 4864
imp 4865 89
imp 4866 89
imp 4849 4867
imp 4868 89
imp 4869 89
imp 362 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
* 967 1628
= 174 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 934
all 4884
all 4885
s 4561
* 4887 5
s 4888
= 391 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 117
= 17 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
imp 4902 89
imp 4886 4903
imp 4904 89
imp 4905 89
imp 362 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
= 1 17
refl 5
law 4916
subst 4915 5 553 3139 4917
* 132 454
s 4919
+ 4920 1
= 4921 1801
imp 4922 89
all 4923
imp 4924 89
+ 1806 4919
= 17 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4925 4931
imp 4932 89
imp 4933 89
imp 3342 4934
imp 4935 89
imp 4936 89
imp 362 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
+ 151 132
* 132 173
+ 840 230
= 4948 1
+ 804 132
* 230 251
= 1 4951
= 4951 1
* 132 1898
* 230 2039
= 4955 1
+ 132 804
+ 1 230
= 1686 4958
spec 15 132 3139
spec 4959 804 4960
* 132 51
+ 4962 151
* 230 51
+ 4964 840
= 4965 1
+ 132 151
+ 230 840
= 4968 1686
= 666 4828
spec 66 132 3139
spec 4970 17 4971
refl 4967
law 4973
subst 4969 151 804 4972 4974
+ 1 840
= 4965 4976
spec 53 132 3139
refl 4963
law 4979
subst 4977 4962 132 4978 4980
subst 4966 4967 4957 4975 4981
* 230 420
+ 4964 666
= 4983 4984
* 367 8
+ 820 822
= 4986 4987
all 4988
spec 74 132 3139
spec 4989 51 4990
spec 4985 17 4991
subst 4956 4963 4957 4982 4992
subst 4956 4957 4950 4961 4993
= 4951 666
= 251 1
+ 17 51
+ 1 117
= 118 4998
spec 15 17 3139
spec 4999 51 5000
+ 117 51
= 1 5002
= 5002 1
+ 17 0
s 5005
+ 117 0
s 5007
= 5008 198
add0 17
law 5010
refl 5006
law 5012
subst 5009 5005 17 5011 5013
addS 17 0
law 5015
subst 5004 5006 173 5014 5016
refl 4997
law 5018
subst 5003 4997 173 5017 5019
subst 4996 4997 1898 5001 5020
refl 4947
law 5022
subst 4995 173 1898 5021 5023
subst 4953 4954 4950 4994 5024
subst 4952 4947 4950 5025 5023
= 4948 4958
refl 4946
law 5028
subst 5027 151 804 4972 5029
subst 4949 4950 4947 5026 5030
= 1948 941
imp 5032 89
all 5033
imp 5034 89
+ 946 367
= 17 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5035 5041
imp 5042 89
imp 5043 89
imp 986 5044
imp 5045 89
imp 5046 89
imp 362 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 1840 934
all 5056
all 5057
= 391 1845
imp 5059 89
all 5060
imp 5061 89
+ 1850 117
= 17 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5062 5068
imp 5069 89
imp 5070 89
imp 5058 5071
imp 5072 89
imp 5073 89
imp 362 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
* 967 506
+ 5083 967
= 174 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 934
all 5089
all 5090
* 132 117
s 5092
+ 5093 1
+ 1555 506
s 5095
* 5096 5
s 5097
= 5094 5098
imp 5099 89
all 5100
imp 5101 89
* 1 5098
+ 5103 5092
= 17 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5102 5109
imp 5110 89
imp 5111 89
imp 5091 5112
imp 5113 89
imp 5114 89
imp 362 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5082 5123
* 918 565
+ 5125 367
= 174 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 1624
all 5131
all 5132
* 565 454
+ 5134 132
s 5135
* 5136 5
s 5137
= 1518 5138
imp 5139 89
all 5140
imp 5141 89
* 1 5138
+ 5143 840
= 17 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5142 5149
imp 5150 89
imp 5151 89
imp 5133 5152
imp 5153 89
imp 5154 89
imp 362 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 3796 5163
all 5164
= 174 5134
imp 5166 89
all 5167
imp 5168 89
imp 5169 983
all 5170
all 5171
* 454 230
s 5173
* 5174 5
s 5175
= 391 5176
imp 5177 89
all 5178
imp 5179 89
* 1 5176
+ 5181 117
= 17 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5180 5187
imp 5188 89
imp 5189 89
imp 5172 5190
imp 5191 89
imp 5192 89
imp 362 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
= 174 5083
imp 5202 89
all 5203
imp 5204 89
imp 5205 934
all 5206
all 5207
s 1555
* 5209 5
s 5210
= 391 5211
imp 5212 89
all 5213
imp 5214 89
* 1 5211
+ 5216 117
= 17 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5215 5222
imp 5223 89
imp 5224 89
imp 5208 5225
imp 5226 89
imp 5227 89
imp 362 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
* 1608 967
+ 5237 367
= 174 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 2345
all 5243
all 5244
+ 5083 132
s 5246
* 5247 5
s 5248
= 1518 5249
imp 5250 89
all 5251
imp 5252 89
* 1 5249
+ 5254 840
= 17 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5253 5260
imp 5261 89
imp 5262 89
imp 5245 5263
imp 5264 89
imp 5265 89
imp 362 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 3812 5274
all 5275
all 5276
imp 5236 5277
imp 1513 2499
all 5279
all 5280
imp 5281 1536
imp 5282 89
imp 5283 89
imp 362 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 4064 5292
all 5293
all 5294
imp 3796 5295
all 5296
spec 1553 230 3139
spec 5297 151 5298
spec 5278 1 5299
imp 4790 5236
spec 5301 1 3139
mp 552 5302 3139
mp 5201 5300 5303
spec 5165 132 5304
spec 5124 117 5305
mp 5055 5306 3139
subst 4945 4946 4947 5031 5307
subst 4914 553 5 4918 5308
intro 5309
mp 554 3139 3139
intro 5311
intro 5312
mp 556 3139 5313
intro 5314
dne 5315
mp 554 5310 5316
intro 5317
mp 552 3139 3139
intro 5319
intro 5320
mp 556 3139 5321
intro 5322
dne 5323
mp 552 5318 5324
intro 5325
mp 557 5326 3139
mp 4878 3139 5327
intro 5328
gen 5329
mp 559 4841 5330
intro 5331
dne 5332
intro 5333
gen 5334
intro 5335
gen 5336
mp 4601 4728 5337
intro 5338
gen 5339
gen 5340
gen 5341
mp 1598 4560 5342
intro 5343
+ 506 449
= 174 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 581
all 5350
all 5351
+ 367 228
s 5353
* 5354 5
s 5355
= 1518 5356
imp 5357 89
all 5358
imp 5359 89
* 1 5356
+ 5361 840
= 17 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5360 5367
imp 5368 89
imp 5369 89
imp 5352 5370
imp 5371 89
imp 5372 89
imp 362 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 4813 5381
all 5382
imp 1549 5383
all 5384
imp 366 522
all 5386
all 5387
imp 5388 404
imp 5389 89
imp 5390 89
imp 362 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
+ 454 0
= 174 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 522
all 5405
all 5406
+ 230 0
s 5408
* 5409 5
s 5410
= 5094 5411
imp 5412 89
all 5413
imp 5414 89
* 1 5411
+ 5416 5092
= 17 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5415 5422
imp 5423 89
imp 5424 89
imp 5407 5425
imp 5426 89
imp 5427 89
imp 362 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5399 5436
all 5437
ind 1549
+ 506 0
= 174 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 581
all 5445
all 5446
+ 367 0
s 5448
* 5449 5
s 5450
= 391 5451
imp 5452 89
all 5453
imp 5454 89
* 1 5451
+ 5456 117
= 17 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5455 5462
imp 5463 89
imp 5464 89
imp 5447 5465
imp 5466 89
imp 5467 89
imp 362 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
= 1 69
= 70 17
imp 366 581
all 5479
all 5480
imp 5481 404
imp 5482 89
imp 5483 89
imp 362 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 416
spec 418 117 3139
spec 5493 1 5494
mp 5399 5495 3139
subst 4679 1 51 5496 4699
spec 53 5 3139
subst 5478 51 1 5497 5498
refl 59
law 5500
subst 5477 59 5 5499 5501
imp 4703 3328
imp 5503 89
imp 5504 89
imp 362 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
= 1 5007
refl 5005
law 5515
subst 5514 5005 17 5011 5516
subst 5513 17 5005 5517 3139
subst 5476 5 59 5502 5518
intro 5519
gen 5520
mp 5438 5439 5521
imp 4732 983
all 5523
all 5524
imp 5525 4752
imp 5526 89
imp 5527 89
imp 362 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 3560 934
all 5537
all 5538
imp 5539 4779
imp 5540 89
imp 5541 89
imp 362 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
* 1 367
= 5 5551
imp 5552 89
imp 5550 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5536 5558
imp 453 934
all 5560
all 5561
imp 5562 490
imp 5563 89
imp 5564 89
imp 362 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
* 1 454
= 5 5574
imp 5575 89
imp 4273 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5573 5581
all 5582
spec 563 132 3139
spec 5583 5 5584
spec 5559 1 5585
mp 4813 5586 3139
+ 565 939
= 174 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 983
all 5593
all 5594
+ 1564 1
+ 454 231
s 5597
* 5598 5
s 5599
= 5596 5600
imp 5601 89
all 5602
imp 5603 89
* 1 5600
+ 5605 1563
= 17 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5604 5611
imp 5612 89
imp 5613 89
imp 5595 5614
imp 5615 89
imp 5616 89
imp 362 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
+ 967 1628
= 174 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 934
all 5631
all 5632
s 5345
* 5634 5
s 5635
= 391 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 117
= 17 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
imp 5649 89
imp 5633 5650
imp 5651 89
imp 5652 89
imp 362 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
* 623 230
* 689 367
= 5663 1
* 117 4828
* 132 368
= 5666 691
subst 4915 5 4828 3139 4917
refl 5665
law 5669
subst 5667 4828 5 5668 5670
* 1 1442
= 1 5666
= 5666 1
* 553 230
* 5 132
* 5676 1
* 5 691
= 5677 5678
spec 86 1 3139
spec 85 117 5680
spec 5679 230 5681
= 5663 5551
= 691 4791
spec 66 117 3139
spec 5684 1 5685
refl 5662
law 5687
subst 5683 623 553 5686 5688
= 1 5663
* 689 1
* 132 59
= 5691 5692
* 663 1
* 230 59
= 5694 5695
all 5696
spec 86 117 3139
spec 5697 1 5698
spec 5693 230 5699
subst 5690 5662 5665 5700 5688
subst 5674 5662 5675 5689 5701
subst 5674 5675 5672 5682 5702
subst 5673 5665 5672 5703 5670
subst 5664 5675 5672 5682 5689
subst 5664 5672 5665 5704 5705
subst 5664 5665 153 5671 5706
* 454 132
* 5708 565
s 5709
+ 5710 1
= 5711 1801
imp 5712 89
all 5713
imp 5714 89
+ 1806 5709
= 17 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5715 5721
imp 5722 89
imp 5723 89
imp 3342 5724
imp 5725 89
imp 5726 89
imp 362 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
s 138
+ 132 173
s 901
= 5738 1
+ 51 662
+ 230 251
= 1 5741
= 5741 1
+ 132 1898
+ 230 2039
= 5745 1
+ 51 138
+ 51 901
= 5748 420
spec 4959 17 4960
refl 5747
law 5751
subst 5749 138 662 5750 5752
+ 230 420
+ 51 1686
= 5754 5755
+ 367 8
+ 5 896
= 5757 5758
all 5759
spec 34 132 3139
spec 5760 51 5761
spec 5756 17 5762
subst 5746 5747 5740 5753 5763
= 5741 1686
refl 5737
law 5766
subst 5765 173 1898 5021 5767
subst 5743 5744 5740 5764 5768
subst 5742 5737 5740 5769 5767
+ 662 51
+ 117 230
+ 5772 51
= 5773 1
+ 17 2147
+ 117 420
+ 51 118
= 5776 5777
+ 132 8
+ 5 133
= 5779 5780
all 5781
spec 34 17 3139
spec 5782 51 5783
spec 5778 132 5784
+ 132 51
+ 17 5786
+ 230 51
+ 117 5788
= 5789 118
spec 4959 51 4960
refl 5787
law 5792
subst 5790 5786 2147 5791 5793
+ 5772 1
+ 117 1686
= 5795 5796
+ 132 5
+ 5798 1
= 5799 5779
all 5800
spec 23 17 3139
spec 5801 132 5802
spec 5797 51 5803
subst 5774 5787 5775 5794 5804
subst 5774 5775 5740 5785 5805
s 662
= 1 5773
+ 662 0
s 5809
+ 5772 0
s 5811
= 5812 198
add0 662
law 5814
refl 5810
law 5816
subst 5813 5809 662 5815 5817
addS 662 0
law 5819
subst 5774 5810 5807 5818 5820
refl 5771
law 5822
subst 5808 5771 5807 5821 5823
= 5738 198
refl 5736
law 5826
subst 5825 138 662 5750 5827
subst 5739 5807 5771 5824 5828
subst 5739 5771 5740 5806 5829
subst 5739 5740 5737 5770 5830
+ 565 454
= 174 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 983
all 5837
all 5838
* 367 117
s 5840
+ 5841 1
+ 454 230
s 5843
* 5844 5
s 5845
= 5842 5846
imp 5847 89
all 5848
imp 5849 89
* 1 5846
+ 5851 5840
= 17 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5850 5857
imp 5858 89
imp 5859 89
imp 5839 5860
imp 5861 89
imp 5862 89
imp 362 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
+ 967 506
= 174 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 934
all 5877
all 5878
s 1509
* 5880 5
s 5881
= 391 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 117
= 17 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
imp 5895 89
imp 5879 5896
imp 5897 89
imp 5898 89
imp 362 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
s 5872
= 174 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 934
all 5913
all 5914
* 117 565
s 5916
+ 5917 1
s 5880
* 5919 5
s 5920
= 5918 5921
imp 5922 89
all 5923
imp 5924 89
* 1 5921
+ 5926 5916
= 17 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5925 5932
imp 5933 89
imp 5934 89
imp 5915 5935
imp 5936 89
imp 5937 89
imp 362 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5907 5946
imp 453 1624
all 5948
all 5949
* 117 967
s 5951
+ 5952 1
= 5953 476
imp 5954 89
all 5955
imp 5956 89
+ 481 5951
= 17 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5957 5963
imp 5964 89
imp 5965 89
imp 5950 5966
imp 5967 89
imp 5968 89
imp 362 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 3796 5977
all 5978
spec 1471 230 3139
spec 5979 138 5980
spec 5947 623 5981
* 454 117
s 5983
+ 5984 1
= 5985 5882
imp 5986 89
all 5987
imp 5988 89
+ 5887 5983
= 17 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5989 5995
imp 5996 89
imp 5997 89
imp 5879 5998
imp 5999 89
imp 6000 89
imp 362 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 5550 6009
spec 6010 1 3139
mp 4827 6011 3139
mp 5871 5982 6012
subst 5735 5736 5737 5831 6013
subst 5661 5662 153 5707 6014
intro 6015
mp 4829 3139 3139
intro 6017
intro 6018
mp 4831 3139 6019
intro 6020
dne 6021
mp 4829 6016 6022
intro 6023
mp 4827 3139 3139
intro 6025
intro 6026
mp 4831 3139 6027
intro 6028
dne 6029
mp 4827 6024 6030
intro 6031
mp 4832 6032 3139
mp 5625 3139 6033
intro 6034
gen 6035
mp 4834 5587 6036
intro 6037
dne 6038
intro 6039
gen 6040
intro 6041
gen 6042
mp 5385 5522 6043
intro 6044
gen 6045
gen 6046
gen 6047
mp 1554 5344 6048
intro 6049
= 229 4738
imp 6051 89
all 6052
imp 6053 89
+ 4743 132
= 17 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6054 6060
imp 6061 89
imp 6062 89
imp 4735 6063
imp 6064 89
imp 6065 89
imp 362 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 4763 109
imp 6074 6075
all 6076
all 6077
imp 1492 6078
all 6079
= 229 349
imp 6081 89
all 6082
imp 6083 89
+ 354 132
= 17 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6084 6090
imp 6091 89
imp 6092 89
imp 4682 6093
imp 6094 89
imp 6095 89
imp 362 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 4693 109
imp 6104 6105
all 6106
all 6107
ind 1492
= 17 1
imp 5399 416
spec 418 17 3139
spec 6111 1 6112
mp 4693 6113 3139
subst 4679 1 51 6114 4699
spec 6111 5 6112
mp 6104 6116 3139
subst 6110 51 1 6115 6117
intro 6118
intro 6119
gen 6120
gen 6121
mp 6108 6109 6122
= 17 4791
imp 6124 89
imp 4790 6125
imp 6126 89
imp 6127 89
all 6128
= 174 1628
imp 6130 89
all 6131
imp 6132 89
imp 6133 581
all 6134
all 6135
s 449
* 6137 5
s 6138
= 391 6139
imp 6140 89
all 6141
imp 6142 89
* 1 6139
+ 6144 117
= 17 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 6143 6150
imp 6151 89
imp 6152 89
imp 6136 6153
imp 6154 89
imp 6155 89
imp 362 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
= 391 941
imp 6165 89
all 6166
imp 6167 89
+ 946 117
= 17 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6168 6174
imp 6175 89
imp 6176 89
imp 986 6177
imp 6178 89
imp 6179 89
imp 362 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 4830
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6164 6193
imp 453 983
all 6195
all 6196
imp 6197 490
imp 6198 89
imp 6199 89
imp 362 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 505 934
all 6209
all 6210
imp 6211 541
imp 6212 89
imp 6213 89
imp 362 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 5553
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6208 6227
all 6228
spec 563 117 3139
spec 6229 17 6230
spec 6194 5 6231
mp 6074 6232 3139
= 17 4828
imp 6234 89
imp 6188 6235
imp 6236 89
imp 6237 89
all 6238
= 229 6139
imp 6240 89
all 6241
imp 6242 89
+ 6144 132
= 17 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6243 6249
imp 6250 89
imp 6251 89
imp 6136 6252
imp 6253 89
imp 6254 89
imp 362 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
= 174 1917
imp 6264 89
all 6265
imp 6266 89
imp 6267 983
all 6268
all 6269
s 939
* 6271 5
s 6272
= 391 6273
imp 6274 89
all 6275
imp 6276 89
* 1 6273
+ 6278 117
= 17 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6277 6284
imp 6285 89
imp 6286 89
imp 6270 6287
imp 6288 89
imp 6289 89
imp 362 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 5082 5553
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6298 6303
spec 5583 117 5584
spec 6304 5 6305
mp 6263 6306 3139
= 117 17
= 132 1
* 17 367
= 6310 1
= 1 117
mp 6234 3139 3139
intro 6313
intro 6314
mp 6236 3139 6315
intro 6316
dne 6317
refl 17
law 6319
subst 6312 17 4828 6318 6320
= 6310 5551
= 938 1845
imp 6323 89
all 6324
imp 6325 89
+ 1850 230
= 17 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6326 6332
imp 6333 89
imp 6334 89
imp 5058 6335
imp 6336 89
imp 6337 89
imp 362 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 5082 6110
imp 6346 6347
imp 1913 1624
all 6349
all 6350
= 229 1919
imp 6352 89
all 6353
imp 6354 89
+ 1924 132
= 17 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6355 6361
imp 6362 89
imp 6363 89
imp 6351 6364
imp 6365 89
imp 6366 89
imp 362 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
= 391 1919
imp 6376 89
all 6377
imp 6378 89
+ 1924 117
= 17 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6379 6385
imp 6386 89
imp 6387 89
imp 6351 6388
imp 6389 89
imp 6390 89
imp 362 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 109
imp 6375 6400
all 6401
spec 6402 5 3139
spec 6348 1 6403
= 117 1022
imp 6405 89
imp 1010 6406
mp 1010 3139 3139
intro 6408
intro 6409
mp 6407 3139 6410
intro 6411
dne 6412
mp 1010 6404 6413
mp 6188 3139 3139
intro 6415
intro 6416
mp 6236 3139 6417
intro 6418
dne 6419
mp 6188 6414 6420
refl 1022
law 6422
subst 6322 5 1 6421 6423
subst 6311 4828 17 6321 6424
mp 6405 3139 3139
intro 6426
intro 6427
mp 6407 3139 6428
intro 6429
dne 6430
subst 6309 1022 17 6425 6431
mp 6308 3139 6432
intro 6433
gen 6434
mp 6239 6307 6435
intro 6436
dne 6437
mp 37 3139 6438
intro 6439
gen 6440
mp 6129 6233 6441
intro 6442
dne 6443
intro 6444
intro 6445
gen 6446
gen 6447
intro 6448
gen 6449
mp 6080 6123 6450
gen 6451
mp 1494 6050 6452
intro 6453
imp 501 89
all 6455
imp 6456 89
imp 1475 6457
all 6458
imp 415 89
all 6460
imp 6461 89
ind 1475
spec 6460 51 3139
spec 1052 1 3139
mp 1052 6464 6465
intro 6466
mp 6462 6463 6467
imp 4763 89
all 6469
imp 6470 89
* 1 17
spec 6469 6472 3139
* 117 367
s 6474
+ 6475 1
= 6476 4738
imp 6477 89
all 6478
imp 6479 89
+ 4743 6474
= 17 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6480 6486
imp 6487 89
imp 6488 89
imp 4735 6489
imp 6490 89
imp 6491 89
imp 362 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 552 6500
* 117 454
s 6502
+ 6503 1
= 6504 476
imp 6505 89
all 6506
imp 6507 89
+ 481 6502
= 17 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6508 6514
imp 6515 89
imp 6516 89
imp 4802 6517
imp 6518 89
imp 6519 89
imp 362 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 1508 6528
all 6529
spec 1471 17 3139
spec 6530 5 6531
spec 6501 1 6532
mp 1441 6533 3139
mp 1468 6473 6534
intro 6535
mp 6471 3139 6536
intro 6537
gen 6538
mp 1474 3139 6539
intro 6540
dne 6541
intro 6542
gen 6543
mp 6459 6468 6544
gen 6545
mp 1477 6454 6546
intro 6547
* 132 367
s 6549
+ 6550 1
= 6551 4738
imp 6552 89
all 6553
imp 6554 89
+ 4743 6549
= 17 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6555 6561
imp 6562 89
imp 6563 89
imp 4735 6564
imp 6565 89
imp 6566 89
imp 362 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
* 230 454
s 6576
+ 6577 1
= 6578 6139
imp 6579 89
all 6580
imp 6581 89
+ 6144 6576
= 17 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6582 6588
imp 6589 89
imp 6590 89
imp 6136 6591
imp 6592 89
imp 6593 89
imp 362 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
= 7 1144
imp 6603 89
all 6604
imp 6605 89
* 1 1144
+ 6607 5
= 367 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6606 6613
imp 6614 89
imp 6615 297
imp 6133 6616
all 6617
all 6618
imp 6619 89
imp 6590 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 1274 297
imp 6267 6628
all 6629
all 6630
imp 6631 89
imp 6286 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
= 565 1362
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 1360 6645
imp 6646 89
imp 6647 297
imp 1354 6648
all 6649
all 6650
imp 6651 89
imp 1350 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
all 6660
all 6661
spec 1385 5 3139
spec 6662 1 6663
spec 1383 251 6664
spec 6640 804 6665
* 367 506
s 6667
+ 6668 1
= 6669 6273
imp 6670 89
all 6671
imp 6672 89
+ 6278 6667
= 17 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6673 6679
imp 6680 89
imp 6681 89
imp 6270 6682
imp 6683 89
imp 6684 89
imp 362 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
= 174 1980
imp 6694 89
all 6695
imp 6696 89
imp 6697 934
all 6698
all 6699
* 454 565
s 6701
+ 6702 1
s 1628
* 6704 5
s 6705
= 6703 6706
imp 6707 89
all 6708
imp 6709 89
* 1 6706
+ 6711 6701
= 17 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6710 6717
imp 6718 89
imp 6719 89
imp 6700 6720
imp 6721 89
imp 6722 89
imp 362 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
= 117 355
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 353 6736
imp 6737 89
= 230 290
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 288 6743
imp 6744 89
= 230 975
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 974 6750
imp 6751 89
imp 6745 6752
imp 6267 6753
all 6754
all 6755
= 117 6674
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6673 6761
imp 6762 89
imp 6763 89
imp 6756 6764
imp 6765 89
imp 6766 89
imp 6738 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
spec 6729 5 3139
spec 6770 1 3139
* 51 117
s 6775
= 347 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 51
= 132 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
= 420 449
imp 6790 89
all 6791
imp 6792 89
= 420 939
imp 6794 89
all 6795
imp 6796 89
* 51 132
s 6798
= 7 6799
imp 6800 89
all 6801
imp 6802 89
* 1 6799
+ 6804 5
= 230 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6803 6810
imp 6811 89
* 51 17
s 6813
= 7 6814
imp 6815 89
all 6816
imp 6817 89
* 1 6814
+ 6819 5
= 117 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6818 6825
imp 6826 89
imp 6812 6827
imp 6797 6828
spec 6618 0 3139
spec 6829 51 6830
spec 424 230 3139
mp 6793 6831 6832
mp 6789 6833 3139
mp 362 3139 6834
= 5 454
imp 6836 89
* 371 230
s 6838
= 568 6839
imp 6840 89
all 6841
imp 6842 89
* 1 6839
+ 6844 566
= 367 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6843 6850
imp 6851 89
+ 371 1
= 6853 1628
imp 6854 89
all 6855
imp 6856 89
+ 3179 1
= 6858 1917
imp 6859 89
all 6860
imp 6861 89
* 3179 367
s 6863
= 7 6864
imp 6865 89
all 6866
imp 6867 89
* 1 6864
+ 6869 5
= 454 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6868 6875
imp 6876 89
* 3179 132
s 6878
= 7 6879
imp 6880 89
all 6881
imp 6882 89
* 1 6879
+ 6884 5
= 230 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 6883 6890
imp 6891 89
imp 6877 6892
imp 6862 6893
* 1 506
imp 1369 6615
imp 6697 6896
all 6897
spec 6898 6 3139
spec 6894 6895 6899
= 391 5
imp 6901 89
all 6902
imp 6903 89
= 6858 6
imp 6905 89
all 6906
imp 6907 89
imp 6904 6908
spec 180 6 3139
spec 6909 454 6910
mp 3560 6911 3139
mp 6857 6900 6912
= 391 565
imp 6914 89
all 6915
imp 6916 89
* 251 367
s 6918
= 7 6919
imp 6920 89
all 6921
imp 6922 89
* 1 6919
+ 6924 5
= 454 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6923 6930
imp 6931 89
= 970 6864
imp 6933 89
all 6934
imp 6935 89
+ 6869 968
= 454 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6936 6942
imp 6943 89
imp 6932 6944
imp 6917 6945
* 371 454
s 6947
= 921 6948
imp 6949 89
all 6950
imp 6951 89
* 1 6948
+ 6953 919
= 506 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6952 6959
imp 6960 89
imp 1369 6961
imp 1840 6962
all 6963
spec 6964 5 3139
spec 6946 1 6965
mp 3560 6966 3139
all 6898
= 174 1710
imp 6969 89
all 6970
imp 6971 89
imp 6972 1402
all 6973
all 6974
= 391 1917
imp 6976 89
all 6977
imp 6978 89
imp 338 6932
imp 6979 6980
imp 6975 6981
= 174 1630
imp 6983 89
all 6984
imp 6985 89
* 173 565
s 6987
= 7 6988
imp 6989 89
all 6990
imp 6991 89
* 1 6988
+ 6993 5
= 967 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6992 6999
imp 7000 89
imp 7001 1369
imp 6986 7002
all 7003
all 7004
imp 6615 1369
imp 6697 7006
imp 7005 7007
all 7008
* 173 967
s 7010
= 7 7011
imp 7012 89
all 7013
imp 7014 89
* 1 7011
+ 7016 5
= 918 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7015 7022
imp 7023 89
imp 7024 1401
imp 1259 7025
all 7026
all 7027
imp 1274 1401
imp 1409 7029
imp 7028 7030
all 7031
all 7032
* 173 918
s 7034
= 7 7035
imp 7036 89
all 7037
imp 7038 89
* 1 7035
+ 7040 5
= 1608 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7039 7046
imp 7047 89
= 967 1267
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 1265 7053
imp 7054 89
imp 7048 7055
imp 1259 7056
all 7057
all 7058
= 506 1315
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 1313 7064
imp 7065 89
imp 7066 7001
imp 1409 7067
imp 7059 7068
all 7069
all 7070
all 7071
* 173 1608
s 7073
= 7 7074
imp 7075 89
all 7076
imp 7077 89
* 1 7074
+ 7079 5
= 1702 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7078 7085
imp 7086 89
imp 7087 1274
imp 1259 7088
all 7089
all 7090
imp 1416 7024
imp 1409 7092
imp 7091 7093
all 7094
all 7095
all 7096
all 7097
= 1603 1394
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 1392 7103
imp 7104 89
imp 7105 1274
imp 1259 7106
all 7107
all 7108
= 1608 1267
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 1265 7114
imp 7115 89
imp 1416 7116
imp 1409 7117
imp 7109 7118
all 7119
all 7120
all 7121
all 7122
all 7123
spec 1425 230 3139
spec 7124 132 7125
spec 7098 117 7126
spec 7072 17 7127
spec 7033 939 7128
spec 7009 5 7129
spec 6982 1 7130
mp 6968 7131 3139
mp 6133 7132 3139
mp 297 7133 3139
mp 6615 6967 7134
mp 6852 6913 7135
intro 7136
= 25 506
imp 7138 89
all 7139
imp 7140 89
imp 6110 89
imp 7142 6904
imp 126 7143
spec 215 5 3139
spec 7144 454 7145
= 391 6
imp 7147 89
all 7148
imp 7149 89
imp 7150 126
spec 1079 5 3139
spec 7151 454 7152
mp 6133 7153 3139
mp 7141 7146 7154
mp 6837 7155 3139
mp 3560 7137 7156
mp 580 3139 7157
intro 7158
* 17 967
s 7160
+ 7161 1
s 6
* 7163 132
s 7164
= 7162 7165
imp 7166 89
all 7167
imp 7168 89
* 1 7165
+ 7170 7160
= 230 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7169 7176
imp 7177 89
subst 4915 5 454 3139 4917
s 1917
* 7180 132
s 7181
= 970 7182
imp 7183 89
all 7184
imp 7185 89
* 1 7182
+ 7187 968
= 230 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 7186 7193
imp 7194 89
* 1628 117
s 7196
= 7 7197
imp 7198 89
all 7199
imp 7200 89
* 1 7197
+ 7202 5
= 132 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7201 7208
imp 7209 89
= 1661 7197
imp 7211 89
all 7212
imp 7213 89
+ 7202 454
= 132 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7214 7220
imp 7221 89
* 1917 132
s 7223
= 1629 7224
imp 7225 89
all 7226
imp 7227 89
* 1 7224
+ 7229 506
= 230 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7228 7235
imp 7236 89
= 7 7224
imp 7238 89
all 7239
imp 7240 89
+ 7229 5
= 230 7242
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 7241 7247
imp 7248 89
= 454 1
imp 7249 7250
imp 7237 7251
* 1980 230
s 7253
= 174 7254
imp 7255 89
all 7256
imp 7257 89
* 1 7254
+ 7259 17
= 367 7260
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 7258 7265
imp 7266 89
= 7 7254
imp 7268 89
all 7269
imp 7270 89
+ 7259 5
= 367 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7271 7277
imp 7278 89
imp 7279 109
imp 7267 7280
all 7281
= 174 6919
imp 7283 89
all 7284
imp 7285 89
+ 6924 17
= 454 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7286 7292
imp 7293 89
imp 6932 109
imp 7294 7295
all 7296
all 7297
= 506 319
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 317 7303
imp 7304 89
= 506 331
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 330 7310
imp 7311 89
imp 7312 109
imp 7305 7313
all 7314
all 7315
all 7316
spec 344 117 3139
spec 7317 17 7318
spec 7298 454 7319
spec 7282 367 7320
spec 7252 1 7321
* 1628 230
s 7323
= 1661 7324
imp 7325 89
all 7326
imp 7327 89
* 1 7324
+ 7329 454
= 367 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7328 7335
imp 7336 89
= 1629 1628
imp 7338 89
all 7339
imp 7340 89
= 2234 1917
imp 7342 89
all 7343
imp 7344 89
* 1917 367
s 7346
= 7 7347
imp 7348 89
all 7349
imp 7350 89
* 1 7347
+ 7352 5
= 454 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7351 7358
imp 7359 89
imp 7360 7249
imp 7345 7361
spec 6898 454 3139
spec 7362 367 7363
spec 97 939 3139
mp 7341 7364 7365
mp 7337 7366 3139
mp 7222 7322 7367
= 174 1188
imp 7369 89
all 7370
imp 7371 89
* 1 1188
+ 7373 17
= 230 7374
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 7372 7379
imp 7380 89
subst 7381 5 454 3139 3139
mp 7210 7368 7382
subst 7195 367 1 7383 3139
subst 7178 454 5 7179 7384
mp 580 3139 7385
intro 7386
mp 6837 7159 7387
intro 7388
dne 7389
intro 7390
intro 7391
gen 7392
gen 7393
mp 6136 3139 7394
mp 6590 7395 3139
intro 7396
mp 6593 6835 7397
intro 7398
mp 6596 6774 7399
intro 7400
mp 6772 6773 7401
intro 7402
intro 7403
mp 6619 3139 3139
intro 7405
intro 7406
mp 6621 3139 7407
intro 7408
dne 7409
mp 6619 7404 7410
intro 7411
mp 6590 3139 3139
intro 7413
intro 7414
mp 6621 3139 7415
intro 7416
dne 7417
mp 6590 7412 7418
intro 7419
mp 6622 7420 3139
mp 6731 3139 7421
intro 7422
gen 7423
mp 6624 3139 7424
intro 7425
dne 7426
mp 6693 3139 7427
intro 7428
gen 7429
mp 6627 6666 7430
intro 7431
dne 7432
intro 7433
mp 1350 3139 3139
intro 7435
intro 7436
mp 1431 3139 7437
intro 7438
dne 7439
mp 1350 7434 7440
intro 7441
mp 1429 3139 3139
intro 7443
intro 7444
mp 1431 3139 7445
intro 7446
dne 7447
mp 1429 7442 7448
intro 7449
mp 1432 3139 3139
intro 7451
intro 7452
mp 1434 3139 7453
intro 7454
dne 7455
mp 1432 7450 7456
intro 7457
mp 362 3139 3139
intro 7459
intro 7460
mp 1434 3139 7461
intro 7462
dne 7463
mp 362 7458 7464
intro 7465
mp 1435 7466 3139
mp 6602 3139 7467
intro 7468
gen 7469
mp 1437 3139 7470
intro 7471
dne 7472
mp 6575 3139 7473
intro 7474
gen 7475
mp 1440 3139 7476
intro 7477
dne 7478
intro 7479
gen 7480
gen 7481
gen 7482
mp 1472 6548 7483
intro 7484
* 251 454
s 7486
= 7 7487
imp 7488 89
all 7489
imp 7490 89
* 1 7487
+ 7492 5
= 506 7493
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 7491 7498
imp 7499 89
imp 7500 89
all 7501
imp 1401 89
all 7503
imp 7504 89
= 967 290
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 288 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
all 7515
spec 447 367 3139
spec 7516 230 7517
spec 7505 5 7518
= 174 7487
imp 7520 89
all 7521
imp 7522 89
+ 7492 17
= 506 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7523 7529
imp 7530 89
* 228 506
s 7532
= 7 7533
imp 7534 89
all 7535
imp 7536 89
* 1 7533
+ 7538 5
= 565 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7537 7544
imp 7545 89
= 174 1147
imp 7547 89
all 7548
imp 7549 89
* 1 1147
+ 7551 17
= 367 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7550 7557
imp 7558 89
= 7 1147
imp 7560 89
all 7561
imp 7562 89
+ 7551 5
= 367 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7563 7569
imp 7570 89
* 228 367
s 7572
= 174 7573
imp 7574 89
all 7575
imp 7576 89
* 1 7573
+ 7578 17
= 454 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 7577 7584
imp 7585 89
= 7 7573
imp 7587 89
all 7588
imp 7589 89
+ 7578 5
= 454 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7590 7596
imp 7597 89
imp 7598 109
imp 7586 7599
* 231 454
s 7601
= 174 7602
imp 7603 89
all 7604
imp 7605 89
* 1 7602
+ 7607 17
= 506 7608
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 7606 7613
imp 7614 89
= 7 7602
imp 7616 89
all 7617
imp 7618 89
+ 7607 5
= 506 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 7619 7625
imp 7626 89
imp 7627 109
imp 7615 7628
all 7629
* 251 506
s 7631
= 174 7632
imp 7633 89
all 7634
imp 7635 89
* 1 7632
+ 7637 17
= 565 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7636 7643
imp 7644 89
= 7 7632
imp 7646 89
all 7647
imp 7648 89
+ 7637 5
= 565 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7649 7655
imp 7656 89
imp 7657 109
imp 7645 7658
all 7659
all 7660
= 967 319
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
imp 317 7666
imp 7667 89
= 967 331
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 330 7673
imp 7674 89
imp 7675 109
imp 7668 7676
all 7677
all 7678
all 7679
spec 344 230 3139
spec 7680 132 7681
spec 7661 17 7682
spec 7630 1 7683
spec 7600 5 7684
= 391 132
imp 7686 89
all 7687
imp 7688 89
= 229 230
imp 7690 89
all 7691
imp 7692 89
imp 7546 7598
imp 7693 7694
imp 1354 7002
all 7696
spec 7697 17 3139
spec 7695 1 7698
mp 7689 7699 3139
mp 7500 7700 3139
mp 7571 7685 7701
mp 7559 7702 3139
subst 7546 1 5 7703 3139
mp 7531 3139 7704
intro 7705
gen 7706
mp 7502 7519 7707
intro 7708
dne 7709
intro 7710
intro 7711
intro 7712
gen 7713
gen 7714
gen 7715
gen 7716
gen 7717
gen 7718
gen 7719
mp 1426 7485 7720
intro 7721
imp 1135 1095
imp 1061 7723
all 7724
+ 230 17
+ 7726 1
= 7727 5
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7725 7732
imp 7733 89
imp 7734 89
imp 1061 7735
imp 7736 89
imp 7737 89
all 7738
+ 367 117
+ 7740 1
= 7741 5
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 1098 7746
imp 7747 89
imp 7748 89
imp 1061 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
spec 1108 118 3139
spec 7754 5 7755
imp 1401 297
imp 505 7757
all 7758
all 7759
imp 7760 89
imp 596 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 1369 1322
imp 1354 7770
all 7771
all 7772
imp 7773 89
all 7774
= 1686 5
imp 7776 89
all 7777
imp 7778 89
imp 3521 89
all 7780
imp 7781 89
imp 7782 1095
imp 1061 7783
all 7784
= 896 5
imp 7786 89
all 7787
imp 7788 89
imp 1401 1322
imp 505 7790
all 7791
all 7792
imp 7793 89
all 7794
imp 7795 89
imp 7789 7796
imp 7785 7797
imp 1061 7798
= 904 5
imp 7800 89
all 7801
imp 7802 89
imp 7001 1322
imp 1259 7804
all 7805
all 7806
imp 7807 89
all 7808
imp 7809 89
imp 7803 7810
imp 1098 7811
imp 1061 7812
all 7813
= 2411 5
imp 7815 89
all 7816
imp 7817 89
= 918 1267
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 1265 7823
imp 7824 89
imp 7825 1322
imp 1259 7826
all 7827
all 7828
imp 7829 89
all 7830
imp 7831 89
imp 7818 7832
imp 1098 7833
imp 1061 7834
all 7835
all 7836
spec 1335 132 3139
spec 7837 117 7838
spec 7814 17 7839
spec 7799 1 7840
mp 1061 7841 3139
mp 7725 7842 3139
= 1686 7726
imp 7844 89
all 7845
imp 7846 89
= 896 7740
imp 7848 89
all 7849
imp 7850 89
imp 7745 7789
imp 7851 7852
= 904 17
imp 7854 89
all 7855
imp 7856 89
imp 113 7803
imp 7857 7858
all 7859
spec 130 132 3139
spec 7860 5798 7861
spec 7853 1 7862
= 5798 5798
spec 7845 5 3139
refl 5798
law 7866
mp 7864 7865 7867
intro 7868
mp 7847 7863 7869
mp 7731 7870 3139
mp 7779 7843 7871
imp 7001 297
imp 3560 7873
all 7874
all 7875
imp 7876 89
imp 3578 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
* 231 117
s 7886
= 229 7887
imp 7888 89
all 7889
imp 7890 89
* 1 7887
+ 7892 132
= 5 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7891 7898
imp 7899 89
= 132 6608
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 6606 7905
imp 7906 89
= 117 6608
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 6606 7912
imp 7913 89
imp 7907 7914
imp 505 7915
all 7916
all 7917
imp 7918 89
imp 7900 7919
imp 7920 89
imp 7921 89
all 7922
imp 7782 1179
imp 1061 7924
all 7925
= 8 367
imp 7927 89
all 7928
imp 7929 89
imp 7930 1245
imp 1061 7931
all 7932
* 449 132
s 7934
= 174 7935
imp 7936 89
all 7937
imp 7938 89
* 1 7935
+ 7940 17
= 5 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
= 230 1267
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 1265 7953
imp 7954 89
imp 7955 1281
imp 3560 7956
all 7957
all 7958
imp 7959 89
imp 7948 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 1091 7965
imp 7933 7966
imp 1241 7967
imp 1091 1139
imp 1061 7969
all 7970
= 5 7552
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7550 7976
imp 7977 89
= 367 1362
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 1360 7983
imp 7984 89
= 117 1362
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 1360 7990
imp 7991 89
imp 7985 7992
imp 1259 7993
all 7994
all 7995
imp 7996 89
imp 7978 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 1135 8002
imp 7971 8003
imp 1131 8004
all 8005
spec 1297 1 3139
spec 1296 5 8007
spec 8006 117 8008
spec 7968 17 8009
mp 1057 8010 3139
mp 7926 8011 3139
= 7741 17
imp 8013 89
all 8014
imp 8015 89
= 118 7740
imp 8017 89
all 8018
imp 8019 89
+ 454 132
= 133 8021
imp 8022 89
all 8023
imp 8024 89
+ 8021 1
= 8026 5
imp 8027 89
all 8028
imp 8029 89
imp 8030 1307
imp 8025 8031
= 1686 17
imp 8033 89
all 8034
imp 8035 89
imp 113 7779
imp 8036 8037
all 8038
spec 130 17 3139
spec 8039 7726 8040
spec 8032 5 8041
+ 17 230
= 8043 7726
spec 8018 230 3139
spec 4999 230 5000
mp 8044 8045 8046
intro 8047
mp 8020 8042 8048
mp 8016 8049 3139
mp 122 8012 8050
imp 7024 297
imp 917 8052
all 8053
all 8054
imp 8055 89
imp 5043 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
spec 8062 1 3139
imp 1401 7914
imp 505 8066
all 8067
all 8068
imp 8069 89
imp 7900 8070
imp 8071 89
spec 7880 17 3139
mp 7900 3139 3139
= 391 506
imp 8075 89
all 8076
imp 8077 89
= 230 6925
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 6923 8083
imp 8084 89
= 132 6925
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 6923 8090
imp 8091 89
imp 8085 8092
imp 8078 8093
= 230 1362
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 1360 8099
imp 8100 89
imp 7985 8101
imp 917 8102
all 8103
spec 8104 5 3139
spec 8094 1 8105
mp 505 8106 3139
* 251 565
s 8108
= 7 8109
imp 8110 89
all 8111
imp 8112 89
* 1 8109
+ 8114 5
= 967 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8113 8120
imp 8121 89
imp 8122 8085
imp 8078 8123
imp 7024 7985
imp 917 8125
all 8126
spec 8127 5 3139
spec 8124 1 8128
mp 505 8129 3139
mp 1401 8130 3139
mp 7907 8107 8131
intro 8132
intro 8133
gen 8134
gen 8135
mp 8069 8074 8136
intro 8137
mp 8072 8073 8138
intro 8139
mp 7882 8065 8140
intro 8141
intro 8142
mp 7918 3139 3139
intro 8144
intro 8145
mp 7920 3139 8146
intro 8147
dne 8148
mp 7918 8143 8149
intro 8150
intro 8074
intro 8152
mp 7920 3139 8153
intro 8154
dne 8155
mp 7900 8151 8156
intro 8157
mp 7921 8158 3139
mp 8064 3139 8159
intro 8160
gen 8161
mp 7923 8051 8162
intro 8163
dne 8164
mp 7885 3139 8165
intro 8166
gen 8167
mp 7775 7872 8168
intro 8169
dne 8170
intro 8171
mp 7731 3139 3139
intro 8173
intro 8174
mp 7733 3139 8175
intro 8176
dne 8177
mp 7731 8172 8178
intro 8179
mp 7725 3139 3139
intro 8181
intro 8182
mp 7733 3139 8183
intro 8184
dne 8185
mp 7725 8180 8186
intro 8187
mp 7734 3139 3139
intro 8189
intro 8190
mp 7736 3139 8191
intro 8192
dne 8193
mp 7734 8188 8194
intro 8195
mp 1061 3139 3139
intro 8197
intro 8198
mp 7736 3139 8199
intro 8200
dne 8201
mp 1061 8196 8202
intro 8203
mp 7737 8204 3139
mp 7769 3139 8205
intro 8206
gen 8207
mp 7739 7756 8208
intro 8209
dne 8210
gen 8211
gen 8212
gen 8213
gen 8214
mp 1386 7722 8215
intro 8216
= 174 132
imp 8218 89
all 8219
imp 8220 89
imp 1369 7914
imp 8221 8222
all 8223
all 8224
imp 8225 89
all 8226
imp 8227 89
imp 1091 8228
all 8229
= 25 17
imp 8231 89
all 8232
imp 8233 89
spec 8229 5 3139
spec 97 5 3139
mp 8234 8235 8236
intro 8237
= 174 228
imp 8239 89
all 8240
imp 8241 89
imp 8242 8222
all 8243
all 8244
imp 8245 89
all 8246
imp 8247 89
imp 1186 8248
imp 8229 8249
all 8250
= 2 17
imp 8252 89
all 8253
imp 8254 89
imp 366 1323
all 8256
all 8257
imp 8258 89
all 8259
imp 8260 89
imp 8255 8261
ind 8229
= 0 290
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 288 8268
imp 8269 89
imp 6615 8270
imp 366 8271
all 8272
all 8273
spec 8259 0 3139
= 174 17
imp 8276 89
all 8277
imp 8278 89
spec 186 5 3139
= 391 0
imp 8281 89
all 8282
imp 8283 89
imp 102 6904
imp 8284 8285
= 229 17
imp 8287 89
all 8288
imp 8289 89
= 229 5
imp 8291 89
all 8292
imp 8293 89
imp 113 8294
imp 8290 8295
all 8296
spec 130 6 3139
spec 8297 0 8298
spec 8286 5 8299
mp 366 8300 3139
spec 102 5 3139
mp 8255 8301 8302
mp 8279 8280 8303
intro 8304
dne 8305
intro 8306
intro 8307
gen 8308
gen 8309
mp 8274 8275 8310
intro 8311
intro 8312
mp 8262 8263 8313
mp 1091 3139 3139
imp 1401 1281
imp 3175 8316
all 8317
all 8318
imp 8319 89
all 8320
imp 8321 89
imp 6932 89
all 8323
imp 1369 89
all 8325
imp 8326 89
= 565 290
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
imp 288 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
all 8337
spec 447 230 3139
spec 8338 132 8339
spec 8327 5 8340
imp 7001 7992
imp 453 8342
all 8343
all 8344
imp 8345 89
all 8346
imp 8347 89
* 228 230
s 8349
= 174 8350
imp 8351 89
all 8352
imp 8353 89
* 1 8350
+ 8355 17
= 5 8356
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 8354 8361
imp 8362 89
imp 8101 7992
imp 1354 8364
all 8365
all 8366
imp 8367 89
imp 8363 8368
imp 8369 89
imp 8370 89
all 8371
= 59 367
imp 8373 89
all 8374
imp 8375 89
imp 7782 8376
imp 1061 8377
all 8378
* 231 367
s 8380
= 174 8381
imp 8382 89
all 8383
imp 8384 89
* 1 8381
+ 8386 17
= 5 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8385 8392
imp 8393 89
= 367 1394
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 1392 8399
imp 8400 89
= 117 1394
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 1392 8406
imp 8407 89
imp 8401 8408
imp 505 8409
all 8410
all 8411
imp 8412 89
imp 8394 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 7782 8418
imp 8379 8419
imp 2038 8420
= 59 454
imp 8422 89
all 8423
imp 8424 89
imp 1091 8425
imp 1061 8426
all 8427
= 5 7524
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 7523 8433
imp 8434 89
= 454 6994
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 6992 8440
imp 8441 89
= 117 6994
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
imp 6992 8447
imp 8448 89
imp 8442 8449
imp 1259 8450
all 8451
all 8452
imp 8453 89
imp 8435 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 7930 8459
imp 8428 8460
imp 2146 8461
all 8462
= 506 1267
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 1265 8468
imp 8469 89
imp 8470 1281
imp 1259 8471
all 8472
all 8473
imp 8474 89
imp 1255 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 1091 8480
imp 1248 8481
imp 1241 8482
all 8483
all 8484
spec 1297 5 3139
spec 8485 117 8486
spec 8463 17 8487
spec 8421 1 8488
mp 1131 8489 3139
= 8 454
imp 8491 89
all 8492
imp 8493 89
imp 8494 8376
imp 1061 8495
spec 8496 1 3139
mp 1061 8497 3139
= 133 367
imp 8499 89
all 8500
imp 8501 89
= 25 230
imp 8503 89
all 8504
imp 8505 89
imp 7779 113
imp 8506 8507
spec 130 1 3139
spec 129 117 8509
spec 8508 230 8510
mp 1135 8511 3139
mp 8502 8512 3139
mp 7930 8498 8513
intro 8514
intro 8515
gen 8516
mp 1142 8490 8517
= 904 132
imp 8519 89
all 8520
imp 8521 89
imp 7818 113
imp 7141 8523
spec 129 367 8509
spec 8524 117 8525
* 228 454
s 8527
= 7 8528
imp 8529 89
all 8530
imp 8531 89
* 1 8528
+ 8533 5
= 506 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8532 8539
imp 8540 89
= 8 506
imp 8542 89
all 8543
imp 8544 89
imp 8541 8545
= 8 565
imp 8547 89
all 8548
imp 8549 89
imp 1401 8550
all 8551
= 8 967
imp 8553 89
all 8554
imp 8555 89
imp 7512 8556
all 8557
all 8558
spec 1302 367 3139
spec 8559 230 8560
spec 8552 17 8561
spec 8546 1 8562
mp 6932 8563 3139
mp 8494 8526 8564
mp 8522 8565 3139
mp 1135 8518 8566
imp 7024 8408
imp 4732 8568
all 8569
all 8570
imp 8571 89
all 8572
imp 8573 89
spec 8572 1 3139
= 5 230
imp 8576 89
= 391 454
imp 8578 89
all 8579
imp 8580 89
= 367 7650
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 7649 8586
imp 8587 89
= 132 7650
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 7649 8593
imp 8594 89
imp 8588 8595
imp 8581 8596
= 230 6994
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 6992 8602
imp 8603 89
imp 8442 8604
imp 3560 8605
all 8606
spec 8607 5 3139
spec 8597 1 8608
mp 1354 8609 3139
* 251 967
s 8611
= 7 8612
imp 8613 89
all 8614
imp 8615 89
* 1 8612
+ 8617 5
= 918 8618
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 8616 8623
imp 8624 89
imp 8625 8588
imp 8581 8626
imp 7048 8442
imp 3560 8628
all 8629
spec 8630 5 3139
spec 8627 1 8631
mp 1354 8632 3139
mp 7001 8633 3139
mp 8101 8610 8634
intro 8635
spec 7144 230 7145
spec 7151 230 7152
mp 453 8638 3139
mp 3520 8637 8639
mp 8577 8640 3139
mp 1354 8636 8641
mp 7992 3139 8642
intro 8643
* 6 506
s 8645
= 174 8646
imp 8647 89
all 8648
imp 8649 89
* 1 8646
+ 8651 17
= 132 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8650 8657
imp 8658 89
subst 4915 5 230 3139 4917
* 449 565
s 8661
= 7 8662
imp 8663 89
all 8664
imp 8665 89
* 1 8662
+ 8667 5
= 967 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8666 8673
imp 8674 89
* 939 506
s 8676
= 7 8677
imp 8678 89
all 8679
imp 8680 89
* 1 8677
+ 8682 5
= 132 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 8681 8688
imp 8689 89
= 229 8662
imp 8691 89
all 8692
imp 8693 89
+ 8667 132
= 967 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
imp 8694 8700
imp 8701 89
* 939 967
s 8703
= 938 8704
imp 8705 89
all 8706
imp 8707 89
* 1 8704
+ 8709 230
= 918 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8708 8715
imp 8716 89
= 7 8704
imp 8718 89
all 8719
imp 8720 89
+ 8709 5
= 918 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8721 8727
imp 8728 89
imp 8729 6309
imp 8717 8730
* 1628 918
s 8732
= 174 8733
imp 8734 89
all 8735
imp 8736 89
* 1 8733
+ 8738 17
= 1608 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8737 8744
imp 8745 89
= 7 8733
imp 8747 89
all 8748
imp 8749 89
+ 8738 5
= 1608 8751
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 8750 8756
imp 8757 89
imp 8758 109
imp 8746 8759
all 8760
* 251 1608
s 8762
= 174 8763
imp 8764 89
all 8765
imp 8766 89
* 1 8763
+ 8768 17
= 1702 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8767 8774
imp 8775 89
= 7 8763
imp 8777 89
all 8778
imp 8779 89
+ 8768 5
= 1702 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 8780 8786
imp 8787 89
imp 8788 109
imp 8776 8789
all 8790
all 8791
= 1603 319
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 317 8797
imp 8798 89
= 1603 331
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 330 8804
imp 8805 89
imp 8806 109
imp 8799 8807
all 8808
all 8809
all 8810
spec 344 565 3139
spec 8811 506 8812
spec 8792 230 8813
spec 8761 117 8814
spec 8731 1 8815
mp 8702 8816 3139
mp 8675 8817 3139
subst 8690 117 1 8818 3139
intro 8819
* 6 967
s 8821
= 174 8822
imp 8823 89
all 8824
imp 8825 89
* 1 8822
+ 8827 17
= 918 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 8826 8833
imp 8834 89
= 1 367
refl 230
law 8837
subst 8836 230 5 8660 8838
subst 8835 5 230 8839 3139
mp 8675 8820 8840
subst 8659 230 5 8660 8841
mp 7992 3139 8842
intro 8843
mp 8577 8644 8844
intro 8845
dne 8846
intro 8847
intro 8848
gen 8849
gen 8850
mp 8345 8575 8851
intro 8852
intro 8853
mp 8367 3139 3139
intro 8855
intro 8856
mp 8369 3139 8857
intro 8858
dne 8859
mp 8367 8854 8860
intro 8861
mp 8363 3139 3139
intro 8863
intro 8864
mp 8369 3139 8865
intro 8866
dne 8867
mp 8363 8862 8868
intro 8869
mp 8370 8870 3139
mp 8574 3139 8871
intro 8872
gen 8873
mp 8372 8567 8874
intro 8875
dne 8876
mp 8348 3139 8877
intro 8878
gen 8879
mp 8324 8341 8880
intro 8881
dne 8882
mp 8322 3139 8883
intro 8884
gen 8885
mp 8227 8315 8886
intro 8887
dne 8888
intro 8889
= 25 173
imp 8891 89
all 8892
imp 8893 89
imp 191 113
imp 8894 8895
spec 129 198 8509
spec 8896 17 8897
spec 107 1 3139
mp 107 8898 8899
mp 1186 8900 3139
mp 1091 8890 8901
intro 8902
intro 8903
gen 8904
mp 8251 8314 8905
mp 8230 8238 8906
intro 8907
intro 8908
intro 8909
gen 8910
gen 8911
gen 8912
gen 8913
mp 1336 8217 8914
intro 8915
mp 294 3139 3139
intro 8917
intro 8918
mp 296 3139 8919
intro 8920
dne 8921
+ 5 289
= 8923 132
spec 8504 289 3139
* 5 313
+ 17 8926
= 8927 1
= 1 230
refl 132
law 8930
subst 8929 132 290 3139 8931
= 25 42
spec 15 5 3139
spec 8933 289 8934
subst 8928 290 132 8932 8935
mp 8924 8925 8936
intro 8937
mp 8506 3139 8938
intro 8939
gen 8940
mp 293 8922 8941
intro 8942
dne 8943
intro 8944
gen 8945
gen 8946
gen 8947
gen 8948
mp 1303 8916 8949
intro 8950
= 7 132
imp 8952 89
all 8953
imp 8954 89
* 6 230
s 8956
* 8957 1
* 8350 17
s 8959
= 8958 8960
imp 8961 89
all 8962
imp 8963 89
imp 8955 8964
all 8965
imp 8966 89
all 8967
imp 209 1139
imp 1061 8969
all 8970
* 6 367
s 8972
* 8973 1
* 6919 17
s 8975
= 8974 8976
imp 8977 89
all 8978
imp 8979 89
imp 1186 8980
all 8981
imp 8982 89
all 8983
imp 8984 89
imp 8971 8985
imp 1131 8986
spec 1203 17 3139
spec 8987 5 8988
mp 1241 8989 3139
mp 1248 8990 3139
= 391 8350
imp 8992 89
all 8993
imp 8994 89
+ 8355 117
= 5 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 8995 9001
imp 9002 89
imp 1369 7992
imp 1354 9004
all 9005
all 9006
imp 9007 89
imp 9003 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
* 313 5
s 9014
* 312 230
+ 9016 17
* 9015 9017
+ 230 9018
= 9019 319
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 317 9024
imp 9025 89
* 8381 117
s 9027
* 8380 454
+ 9029 132
* 9028 9030
+ 454 9031
= 9032 1267
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 1265 9037
imp 9038 89
imp 1274 9039
imp 1259 9040
all 9041
all 9042
imp 9043 89
imp 9026 9044
imp 9045 89
s 298
* 283 132
+ 9048 5
* 9047 9049
+ 132 9050
spec 9011 9051 3139
= 25 312
imp 9053 89
all 9054
imp 9055 89
imp 126 7150
spec 180 5 3139
spec 9057 283 9058
= 133 312
imp 9060 89
all 9061
imp 9062 89
= 118 230
imp 9064 89
all 9065
imp 9066 89
imp 7779 126
imp 9067 9068
imp 113 1307
imp 2218 9070
all 9071
spec 130 5 3139
spec 9072 117 9073
spec 9069 283 9074
mp 2213 9075 3139
+ 6798 1
= 9077 312
imp 9078 89
all 9079
imp 9080 89
= 133 6798
imp 9082 89
all 9083
imp 9084 89
* 51 230
= 1686 9086
imp 9087 89
all 9088
imp 9089 89
+ 9086 1
= 9091 5
imp 9092 89
all 9093
imp 9094 89
imp 9095 7779
imp 9090 9096
imp 113 7789
imp 3526 9098
all 9099
spec 130 117 3139
spec 9100 6775 9101
spec 9097 283 9102
= 117 6775
imp 6309 7779
spec 115 117 3139
spec 9105 6775 9106
= 1 6798
spec 56 117 3139
refl 6775
law 9110
subst 9108 6775 117 9109 9111
mp 9104 9107 9112
mp 9085 9103 9113
= 133 132
imp 9115 89
all 9116
imp 9117 89
= 420 251
imp 9119 89
all 9120
imp 9121 89
= 420 228
imp 9123 89
all 9124
imp 9125 89
= 9091 236
imp 9127 89
all 9128
imp 9129 89
imp 7779 9130
imp 9126 9131
= 420 231
imp 9133 89
all 9134
imp 9135 89
+ 6813 1
= 9137 526
imp 9138 89
all 9139
imp 9140 89
imp 113 9141
imp 9136 9142
all 9143
= 9137 153
imp 9145 89
all 9146
imp 9147 89
imp 113 9148
imp 1241 9149
all 9150
all 9151
spec 162 51 3139
spec 9152 173 9153
spec 9144 117 9154
spec 9132 117 9155
spec 424 17 3139
mp 9122 9156 9157
spec 97 117 3139
mp 9118 9158 9159
mp 9081 9114 9160
mp 9063 9076 9161
mp 9056 9059 9162
mp 317 3139 9163
* 1 9049
+ 9165 132
* 9166 284
+ 9167 5
= 9051 9168
spec 9021 9166 3139
s 1218
* 9171 9017
+ 230 9172
* 1 9017
+ 9174 230
* 9175 313
+ 9176 17
= 9173 9177
* 8350 1
s 9179
* 8349 367
+ 9181 5
* 9180 9182
+ 367 9183
* 1 9182
+ 9185 367
* 9186 8350
+ 9187 5
= 9184 9188
all 9189
* 8381 1
s 9191
* 8380 17
+ 9193 5
* 9192 9194
+ 17 9195
* 1 9194
+ 9197 17
* 9198 8381
+ 9199 5
= 9196 9200
all 9201
all 9202
spec 1216 283 3139
spec 9203 132 9204
spec 9190 5 9205
spec 9178 1 9206
mp 9169 9170 9207
intro 9208
mp 9023 9164 9209
intro 9210
mp 9026 3139 9211
* 1261 1
= 9213 9031
imp 9214 89
all 9215
imp 9216 89
* 7487 1
= 9218 5
imp 9219 89
all 9220
imp 9221 89
+ 506 5
= 9223 7524
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 7523 9228
imp 9229 89
imp 9222 9230
imp 7531 9231
+ 9181 117
* 8960 9233
= 174 7533
imp 9235 89
all 9236
imp 9237 89
+ 7538 17
= 565 9239
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 9238 9244
imp 9245 89
* 7533 1
= 9247 5
imp 9248 89
all 9249
imp 9250 89
+ 565 5
= 9252 9239
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9238 9257
imp 9258 89
imp 9251 9259
imp 9246 9260
all 9261
= 174 8109
imp 9263 89
all 9264
imp 9265 89
+ 8114 17
= 967 9267
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
imp 9266 9272
imp 9273 89
* 8109 1
= 9275 5
imp 9276 89
all 9277
imp 9278 89
+ 967 5
= 9280 9267
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
imp 9266 9285
imp 9286 89
imp 9279 9287
imp 9274 9288
all 9289
all 9290
= 918 319
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 317 9296
imp 9297 89
+ 918 5
= 9299 319
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 317 9304
imp 9305 89
imp 1222 9306
imp 9298 9307
all 9308
all 9309
all 9310
spec 1236 367 3139
spec 9311 230 9312
spec 9291 5 9313
spec 9262 1 9314
spec 9232 9234 9315
mp 1274 9316 3139
= 9213 9028
imp 9318 89
all 9319
imp 9320 89
* 449 454
s 9322
* 9323 132
s 9324
= 9218 9325
imp 9326 89
all 9327
imp 9328 89
* 9325 5
= 9218 9330
imp 9331 89
all 9332
imp 9333 89
imp 9329 9334
= 9247 17
imp 9336 89
all 9337
imp 9338 89
= 9247 69
imp 9340 89
all 9341
imp 9342 89
imp 9339 9343
all 9344
spec 1076 8957 3139
spec 9345 8960 9346
spec 9335 9233 9347
= 7 367
imp 9349 89
all 9350
imp 9351 89
* 6 454
s 9353
* 9354 1
= 9355 9325
imp 9356 89
all 9357
imp 9358 89
imp 9352 9359
spec 9360 5 3139
mp 1259 9361 3139
mp 9321 9348 9362
mp 9217 9317 9363
intro 9364
intro 9365
gen 9366
gen 9367
mp 9043 9212 9368
intro 9369
mp 9046 9052 9370
intro 9371
mp 9013 3139 9372
intro 9373
gen 9374
mp 8968 8991 9375
intro 9376
dne 9377
intro 9378
intro 9379
intro 9380
gen 9381
gen 9382
gen 9383
gen 9384
mp 1298 8951 9385
intro 9386
mp 317 3139 3139
intro 9388
intro 9389
mp 325 3139 9390
intro 9391
dne 9392
mp 317 3139 9393
mp 323 3139 3139
intro 9395
intro 9396
mp 325 3139 9397
intro 9398
dne 9399
+ 367 17
= 9401 8996
imp 9402 89
all 9403
imp 9404 89
= 9179 17
imp 9406 89
all 9407
+ 454 117
+ 8386 132
= 9409 9410
imp 9411 89
all 9412
imp 9413 89
* 8 8350
+ 9415 117
= 9401 9416
spec 9412 8 3139
* 18 8381
+ 9419 132
= 4998 9420
* 5 8350
+ 9422 117
= 1 454
refl 367
law 9425
subst 9424 367 9423 3139 9426
* 17 8381
+ 9428 132
+ 9429 1
= 9430 9420
* 8381 5
= 1 9432
refl 9179
law 9434
subst 9433 9179 17 3139 9435
subst 6312 17 9179 9436 6320
+ 9429 9432
= 9438 1
* 132 230
* 1 9440
* 5 9440
+ 1022 117
+ 9442 9443
+ 5 9444
+ 4828 9445
+ 9441 9446
+ 1 9447
= 1 9420
= 9420 1
+ 9442 1022
+ 5 9451
+ 4828 9452
+ 9441 9453
+ 1 9454
+ 9455 117
* 230 367
* 5 9457
* 17 9457
+ 9459 6310
+ 17 9460
+ 368 9461
+ 9458 9462
+ 5 9463
+ 9464 132
= 9465 1
+ 9454 117
+ 1 9467
+ 9463 132
+ 5 9469
= 9470 8
= 9469 1
+ 9453 117
+ 9441 9473
+ 9462 132
+ 9458 9475
+ 9458 1
= 9476 9477
= 9475 1
+ 9452 117
+ 4828 9480
+ 9461 132
+ 368 9482
+ 368 1
= 9483 9484
= 9482 1
+ 9451 117
+ 5 9487
+ 9460 132
+ 17 9489
= 9490 25
+ 9460 1
+ 6310 1
+ 9459 9493
= 9492 9494
* 367 454
* 117 9496
+ 9497 5
+ 9498 1
+ 9497 8
= 9499 9500
all 9501
spec 23 9442 3139
spec 9502 1022 9503
spec 9495 117 9504
refl 9488
law 9506
subst 9491 9487 9444 9505 9507
+ 9461 1
+ 17 9492
= 9509 9510
+ 117 8
= 164 9512
all 9513
spec 23 5 3139
spec 9514 9451 9515
spec 9511 117 9516
subst 9486 9488 9445 9508 9517
refl 9481
law 9519
subst 9485 9480 9445 9518 9520
+ 9462 1
+ 368 9509
= 9522 9523
* 17 454
+ 9525 5
+ 9526 1
+ 9525 8
= 9527 9528
all 9529
spec 23 4828 3139
spec 9530 9452 9531
spec 9524 117 9532
subst 9479 9481 9446 9521 9533
refl 9474
law 9535
subst 9478 9473 9446 9534 9536
+ 9463 1
+ 9458 9522
= 9538 9539
* 17 9496
+ 9541 5
+ 9542 1
+ 9541 8
= 9543 9544
all 9545
spec 23 9441 3139
spec 9546 9453 9547
spec 9540 117 9548
subst 9472 9474 9447 9537 9549
refl 9468
law 9551
subst 9471 9467 9447 9550 9552
+ 9464 1
+ 5 9538
= 9554 9555
spec 23 1 3139
spec 22 9454 9557
spec 9556 117 9558
subst 9466 9468 9448 9553 9559
+ 1 132
= 9420 9561
= 9419 1
+ 9440 230
+ 51 9564
* 13 9565
+ 5 17
+ 9457 367
+ 51 9568
* 9567 9569
= 9570 1
+ 9441 4828
+ 1 9572
+ 9573 9452
+ 9458 368
+ 5 9575
+ 9576 9461
= 9577 1
+ 9572 9452
+ 1 9579
+ 9575 9461
+ 5 9581
= 9582 8
+ 9575 1
+ 9458 9484
= 9584 9585
spec 9546 4828 9547
spec 9586 9452 9587
refl 9580
law 9589
subst 9583 9579 9454 9588 9590
+ 9576 1
+ 5 9584
= 9592 9593
spec 22 9572 9557
spec 9594 9452 9595
subst 9578 9580 9455 9591 9596
* 1 9565
* 5 9565
+ 9598 9599
* 5 9569
* 17 9569
+ 9601 9602
= 9603 1
+ 9573 9599
+ 9576 9602
= 9606 9592
= 9602 1
* 5 9564
+ 1781 9609
* 17 51
* 17 9568
+ 9611 9612
= 9613 1
+ 5 9609
+ 17 9612
= 9616 25
+ 9457 1
* 17 9618
+ 9459 70
= 9619 9620
* 117 8
+ 153 623
= 9622 9623
all 9624
spec 74 5 3139
spec 9625 9440 9626
spec 9621 230 9627
refl 9615
law 9629
subst 9617 9609 9451 9628 9630
+ 1 9612
= 9613 9632
refl 9610
law 9634
subst 9633 1781 5 5498 9635
subst 9614 9615 9452 9631 9636
* 17 420
+ 9611 70
= 9638 9639
spec 9625 51 9626
spec 9640 9564 9641
subst 9608 9610 9452 9637 9642
refl 9605
law 9644
subst 9607 9599 9452 9643 9645
+ 1 9602
= 9603 9647
= 9601 1
* 1 9564
+ 52 9650
* 5 9568
+ 1781 9652
= 9653 1
+ 1 9650
+ 5 9652
= 9656 8
* 5 9618
+ 9458 59
= 9658 9659
spec 74 1 3139
spec 73 9440 9661
spec 9660 230 9662
refl 9655
law 9664
subst 9657 9650 9572 9663 9665
+ 1 9652
= 9653 9667
spec 53 1 3139
refl 9651
law 9670
subst 9668 52 1 9669 9671
subst 9654 9655 9573 9666 9672
* 5 420
+ 1781 59
= 9674 9675
spec 73 51 9661
spec 9676 9564 9677
subst 9649 9651 9573 9673 9678
refl 9600
law 9680
subst 9648 9598 9573 9679 9681
subst 9604 9605 9574 9646 9682
* 9567 1
+ 59 70
= 9684 9685
spec 80 1 3139
spec 79 5 9687
spec 9686 9565 9688
subst 9571 9600 9574 9683 9689
subst 9571 9574 9455 9597 9690
* 13 8350
* 9567 8381
= 9693 9684
= 8381 1
+ 9564 51
+ 9568 51
= 9697 1
+ 9440 2290
+ 9457 420
+ 51 9618
= 9700 9701
+ 9496 8
+ 9496 1
+ 5 9704
= 9703 9705
all 9706
spec 34 9440 3139
spec 9707 51 9708
spec 9702 230 9709
+ 9440 5788
+ 367 51
+ 9457 9712
= 9713 9618
+ 1 367
= 896 9715
spec 15 230 3139
spec 9716 51 9717
refl 9711
law 9719
subst 9714 5788 2290 9718 9720
+ 9568 1
+ 9457 896
= 9722 9723
+ 9496 5
+ 9725 1
= 9726 9703
all 9727
spec 23 9440 3139
spec 9728 230 9729
spec 9724 51 9730
subst 9698 9711 9699 9721 9731
subst 9698 9699 9565 9710 9732
s 9564
= 1 9697
+ 9564 0
s 9736
+ 9568 0
s 9738
= 9739 198
add0 9564
law 9741
refl 9737
law 9743
subst 9740 9736 9564 9742 9744
addS 9564 0
law 9746
subst 9698 9737 9734 9745 9747
refl 9696
law 9749
subst 9735 9696 9734 9748 9750
= 8381 198
= 8380 1
* 2147 230
* 2290 367
= 9755 1
+ 230 9440
spec 9716 9440 9717
+ 9086 9440
* 51 367
+ 9760 9457
+ 1 9457
= 9761 9762
spec 56 230 3139
refl 9759
law 9765
subst 9763 9086 230 9764 9766
* 2290 1
+ 55 666
= 9768 9769
+ 51 5
* 9771 1
+ 55 59
= 9772 9773
all 9774
spec 80 51 3139
spec 9775 132 9776
spec 9770 230 9777
subst 9756 9759 9757 9767 9778
subst 9756 9757 9564 9758 9779
= 8380 5551
= 231 1
= 1 5788
= 5788 1
+ 132 0
s 9785
= 5409 198
add0 132
law 9788
refl 9786
law 9790
subst 9787 9785 132 9789 9791
addS 132 0
law 9793
subst 9784 9786 228 9792 9794
refl 5786
law 9796
subst 9783 5786 228 9795 9797
subst 9782 5786 2147 5791 9798
refl 8349
law 9800
subst 9781 228 2147 9799 9801
subst 9753 9754 9564 9780 9802
refl 8350
law 9804
subst 9752 8349 9564 9803 9805
subst 9695 9734 9696 9751 9806
subst 9695 9696 9565 9733 9807
refl 9692
law 9809
subst 9694 8350 9565 9808 9810
= 9419 8386
spec 8933 1 8934
refl 9415
law 9814
subst 9812 8 13 9813 9815
subst 9563 9692 9566 9811 9816
subst 9563 9566 9455 9691 9817
refl 9416
law 9819
subst 9562 9415 9455 9818 9820
subst 9450 9456 9448 9560 9821
subst 9449 9416 9448 9822 9820
+ 9445 9573
+ 6310 132
+ 9459 9825
+ 17 9826
+ 9827 9576
= 9828 1
+ 4828 9444
+ 9441 9830
+ 1 9831
+ 5 9832
+ 368 9826
+ 9458 9834
+ 5 9835
+ 17 9836
= 9837 1
+ 5 9831
+ 1 9839
+ 17 9835
+ 5 9841
= 9842 8
= 9841 1
+ 5 9830
+ 9441 9845
+ 17 9834
+ 9458 9847
= 9848 9477
+ 17 9484
+ 368 25
= 9850 9851
+ 5 118
= 9512 9853
all 9854
spec 34 5 3139
spec 9855 4828 9856
spec 9852 9444 9857
refl 9846
law 9859
subst 9849 9845 9446 9858 9860
+ 17 9477
+ 9458 25
= 9862 9863
spec 9855 9441 9856
spec 9864 9830 9865
subst 9844 9846 9447 9861 9866
refl 9840
law 9868
subst 9843 9839 9447 9867 9869
spec 9855 1 9856
spec 32 9831 9871
subst 9838 9840 9448 9870 9872
+ 9444 9573
+ 5 9874
+ 9826 9576
+ 17 9876
= 9877 25
= 9876 1
+ 4828 9443
+ 9441 9880
+ 1 9881
+ 9442 9882
+ 368 9825
+ 9458 9884
+ 5 9885
+ 9459 9886
= 9887 1
+ 9442 9881
+ 1 9889
+ 9459 9885
+ 5 9891
= 9892 8
= 9891 1
+ 9442 9880
+ 9441 9895
+ 9459 9884
+ 9458 9897
= 9898 9477
+ 9459 9484
+ 9459 1
+ 368 9901
= 9900 9902
+ 9497 1
+ 5 9904
= 9500 9905
all 9906
spec 34 9442 3139
spec 9907 4828 9908
spec 9903 9443 9909
refl 9896
law 9911
subst 9899 9895 9830 9910 9912
+ 9459 9477
+ 9458 9901
= 9914 9915
spec 9907 9441 9908
spec 9916 9880 9917
subst 9894 9896 9831 9913 9918
refl 9890
law 9920
subst 9893 9889 9831 9919 9921
+ 9459 8
+ 5 9901
= 9923 9924
spec 9907 1 9908
spec 9925 9881 9926
subst 9888 9890 9832 9922 9927
+ 9443 9573
+ 9442 9929
+ 9825 9576
+ 9459 9931
= 9932 9901
= 9931 1
+ 4828 117
+ 9441 9935
+ 1 9936
+ 1022 9937
+ 368 132
+ 9458 9939
+ 5 9940
+ 6310 9941
= 9942 1
+ 1022 9936
+ 1 9944
+ 6310 9940
+ 5 9946
= 9947 8
= 9946 1
+ 1022 9935
+ 9441 9950
+ 6310 9939
+ 9458 9952
= 9953 9477
+ 6310 9484
+ 368 9493
= 9955 9956
+ 6502 8
+ 6502 1
+ 5 9959
= 9958 9960
all 9961
spec 34 1022 3139
spec 9962 4828 9963
spec 9957 117 9964
refl 9951
law 9966
subst 9954 9950 9880 9965 9967
+ 6310 9477
+ 9458 9493
= 9969 9970
spec 9962 9441 9963
spec 9971 9935 9972
subst 9949 9951 9881 9968 9973
refl 9945
law 9975
subst 9948 9944 9881 9974 9976
+ 6310 8
+ 5 9493
= 9978 9979
spec 9962 1 9963
spec 9980 9936 9981
subst 9943 9945 9882 9977 9982
+ 117 9573
+ 1022 9984
+ 132 9576
+ 6310 9986
= 9987 9493
= 9986 1
+ 117 9572
+ 1 9990
+ 132 9575
+ 5 9992
= 9993 8
= 9992 1
+ 117 4828
+ 9441 9996
+ 132 368
+ 9458 9998
= 9999 9477
= 133 9561
spec 15 117 3139
spec 10001 4828 10002
refl 9997
law 10004
subst 10000 9996 9935 10003 10005
+ 132 9477
+ 9458 133
= 10007 10008
+ 230 8
+ 5 1686
= 10010 10011
all 10012
spec 34 117 3139
spec 10013 9441 10014
spec 10009 4828 10015
subst 9995 9997 9936 10006 10016
refl 9991
law 10018
subst 9994 9990 9936 10017 10019
spec 10013 1 10014
spec 5781 9572 10021
subst 9989 9991 9937 10020 10022
refl 9985
law 10024
subst 9988 9984 9937 10023 10025
+ 9825 1
+ 6310 133
= 10027 10028
+ 6502 5
+ 10030 1
= 10031 9958
all 10032
spec 23 1022 3139
spec 10033 117 10034
spec 10029 9573 10035
subst 9934 9985 9938 10026 10036
subst 9934 9938 9882 9983 10037
refl 9930
law 10039
subst 9933 9929 9882 10038 10040
+ 9826 1
+ 9459 10027
= 10042 10043
spec 9502 9443 9503
spec 10044 9573 10045
subst 9879 9930 9883 10041 10046
subst 9879 9883 9832 9928 10047
refl 9875
law 10049
subst 9878 9874 9832 10048 10050
+ 9827 1
+ 17 10042
= 10052 10053
spec 9514 9444 9515
spec 10054 9573 10055
subst 9829 9875 9833 10051 10056
subst 9829 9833 9448 9873 10057
+ 9445 9179
+ 9827 9432
= 10060 10052
= 9432 1
* 9565 1
* 9569 5
= 10064 1
* 9564 1
+ 55 10066
* 9568 5
+ 348 10068
= 10069 1
+ 1 10066
+ 5 10068
= 10072 8
= 10068 1
* 9440 1
+ 10075 666
* 9457 5
+ 10077 820
= 10078 1
+ 9441 666
+ 9458 820
= 10081 9477
= 822 5551
spec 66 230 3139
spec 10083 1 10084
refl 10080
law 10086
subst 10082 666 4828 10085 10087
+ 1 820
= 10078 10089
= 10077 1
* 132 4828
* 230 368
= 10093 1
* 4791 230
* 1022 1
* 5 666
= 10096 10097
spec 85 132 5680
spec 10098 230 10099
* 691 230
* 663 367
= 10102 5551
spec 4970 1 4971
refl 10101
law 10105
subst 10103 691 4791 10104 10106
= 1 10102
* 820 1
* 367 59
= 10109 10110
all 10111
spec 86 132 3139
spec 10112 1 10113
spec 5696 230 10114
subst 10108 10101 10092 10115 10106
subst 10094 10101 10095 10107 10116
subst 10094 10095 9441 10100 10117
* 132 666
* 230 820
= 10120 666
refl 10119
law 10122
subst 10121 666 4828 10085 10123
* 9457 1
* 230 822
= 10125 10126
spec 10112 230 10113
spec 10127 1 10128
subst 10091 10119 10092 10124 10129
subst 10091 10092 9441 10118 10130
refl 10076
law 10132
subst 10090 10075 9441 10131 10133
subst 10079 10080 9572 10088 10134
* 9568 1
+ 10125 822
= 10136 10137
* 9725 1
* 9496 1
+ 10140 59
= 10139 10141
all 10142
spec 80 9440 3139
spec 10143 230 10144
spec 10138 1 10145
subst 10074 10076 9572 10135 10146
refl 10071
law 10148
subst 10073 10066 9572 10147 10149
+ 1 10068
= 10069 10151
spec 56 1 3139
refl 10067
law 10154
subst 10152 55 1 10153 10155
subst 10070 10071 9573 10150 10156
* 9569 1
+ 55 10136
= 10158 10159
spec 9775 9564 9776
spec 10160 1 10161
subst 10065 10067 9573 10157 10162
= 9432 64
subst 10164 8350 9565 9808 9435
subst 10062 10063 9573 10163 10165
refl 10059
law 10167
subst 10061 9179 9573 10166 10168
+ 1 9432
= 9438 10170
= 9429 1
= 9429 9561
= 9428 1
= 9428 70
refl 9422
law 10176
subst 10175 8350 9565 9808 10177
subst 10174 9599 9452 9643 10178
refl 9423
law 10180
subst 10173 9422 9452 10179 10181
subst 10172 9480 9445 9518 10182
+ 9423 9179
refl 10184
law 10185
subst 10171 9423 9445 10183 10186
subst 9439 10059 9824 10169 10187
subst 9439 9824 9448 10058 10188
subst 9439 9448 9416 9823 10189
subst 9431 9179 17 9437 10190
subst 9421 9423 367 9427 10191
mp 9417 9418 10192
intro 10193
mp 9414 3139 10194
intro 10195
gen 10196
mp 9408 3139 10197
intro 10198
dne 10199
mp 9405 3139 10200
intro 10201
gen 10202
mp 322 9400 10203
intro 10204
dne 10205
mp 1227 9394 10206
intro 10207
intro 10208
intro 10209
gen 10210
gen 10211
gen 10212
gen 10213
gen 10214
mp 1237 9387 10215
intro 10216
+ 5092 17
* 1337 10218
+ 117 10219
= 10220 1
* 5 117
* 1 10222
* 1 806
* 117 117
* 17 10225
* 1 10226
+ 17 806
+ 5 10228
+ 10227 10229
+ 10224 10230
+ 10223 10231
+ 64 10232
* 5 10218
+ 10234 117
* 10235 228
+ 10236 17
= 1 10237
= 10237 1
+ 10227 10228
+ 10224 10240
+ 10223 10241
+ 64 10242
+ 10243 5
* 5 17
* 5 804
* 117 132
* 5 10247
* 132 132
* 117 10249
* 5 10250
+ 117 10247
+ 10251 10252
+ 10248 10253
+ 10246 10254
+ 10245 10255
+ 10256 17
= 10257 1
+ 10242 5
+ 64 10259
+ 10255 17
+ 10245 10261
+ 10245 1
= 10262 10263
= 10261 1
+ 10241 5
+ 10223 10266
+ 10254 17
+ 10246 10268
+ 10246 1
= 10269 10270
= 10268 1
+ 10240 5
+ 10224 10273
+ 10253 17
+ 10248 10275
+ 10248 1
= 10276 10277
= 10275 1
+ 10228 5
+ 10227 10280
+ 10252 17
+ 10251 10282
+ 10251 1
= 10283 10284
= 10282 1
+ 5 806
+ 17 10287
+ 117 25
+ 17 118
= 10289 10290
spec 5782 5 5783
spec 10291 806 10292
+ 806 5
+ 17 10294
+ 10247 17
+ 117 10296
= 10297 118
+ 10247 1
+ 1 10247
= 10299 10300
spec 15 806 3139
spec 10301 5 10302
refl 10295
law 10304
subst 10298 10294 10287 10303 10305
+ 10252 1
+ 117 10299
= 10307 10308
spec 5801 806 5802
spec 10309 5 10310
subst 10286 10295 10288 10306 10311
subst 10286 10288 10229 10293 10312
refl 10281
law 10314
subst 10285 10280 10229 10313 10315
+ 10253 1
+ 10251 10307
= 10317 10318
* 230 230
* 132 10320
* 17 10321
+ 10322 5
+ 10323 1
+ 10322 8
= 10324 10325
all 10326
spec 23 10227 3139
spec 10327 10228 10328
spec 10319 5 10329
subst 10279 10281 10230 10316 10330
refl 10274
law 10332
subst 10278 10273 10230 10331 10333
+ 10254 1
+ 10248 10317
= 10335 10336
* 17 9440
+ 10338 5
+ 10339 1
+ 10338 8
= 10340 10341
all 10342
spec 23 10224 3139
spec 10343 10240 10344
spec 10337 5 10345
subst 10272 10274 10231 10334 10346
refl 10267
law 10348
subst 10271 10266 10231 10347 10349
+ 10255 1
+ 10246 10335
= 10351 10352
* 17 1442
+ 10354 5
+ 10355 1
+ 10354 8
= 10356 10357
all 10358
spec 23 10223 3139
spec 10359 10241 10360
spec 10353 5 10361
subst 10265 10267 10232 10350 10362
refl 10260
law 10364
subst 10264 10259 10232 10363 10365
+ 10256 1
+ 10245 10351
= 10367 10368
+ 10294 1
+ 806 8
= 10370 10371
all 10372
spec 23 64 3139
spec 10373 10242 10374
spec 10369 5 10375
subst 10258 10260 10233 10366 10376
= 10237 42
= 10236 1
+ 10224 17
+ 64 10380
* 10381 2039
+ 10248 117
+ 10245 10383
* 10384 2147
= 10385 1
+ 64 10223
+ 10387 10241
+ 10245 10246
+ 10389 1
+ 10245 10270
= 10390 10391
spec 10373 10223 10374
spec 10392 10241 10393
* 64 2039
* 10380 2039
+ 10395 10396
* 10245 2147
* 10383 2147
+ 10398 10399
= 10400 1
+ 10387 10396
+ 10389 10399
= 10403 10390
= 10399 1
+ 10224 10227
+ 10406 10228
+ 10248 10251
+ 10408 1
+ 10248 10284
= 10409 10410
spec 10343 10227 10344
spec 10411 10228 10412
* 10224 2039
* 17 2039
+ 10414 10415
* 10248 2147
* 117 2147
+ 10417 10418
= 10419 1
+ 10406 10415
+ 10408 10418
= 10422 10409
= 10418 1
+ 9611 806
+ 3256 10247
= 10426 10300
spec 53 17 3139
refl 10425
law 10429
subst 10427 9611 17 10428 10430
* 117 420
+ 3256 623
= 10432 10433
* 132 8
+ 689 691
= 10435 10436
all 10437
spec 74 17 3139
spec 10438 51 10439
spec 10434 117 10440
subst 10424 10425 10228 10431 10441
refl 10421
law 10443
subst 10423 10415 10228 10442 10444
+ 1 10418
= 10419 10446
= 10417 1
* 10224 51
* 10224 117
+ 10449 10450
* 10248 51
* 10248 132
+ 10452 10453
= 10454 1
+ 10224 10450
+ 10248 10453
= 10457 10277
= 10453 1
* 806 117
* 1 10460
* 10247 132
* 5 10462
= 10463 59
* 10247 1
* 117 691
= 10465 10466
all 5693
spec 86 17 3139
spec 10468 117 10469
spec 10467 117 10470
refl 10461
law 10472
subst 10464 10460 10226 10471 10473
* 10248 1
* 5 10465
= 10475 10476
spec 85 806 5680
spec 10477 117 10478
subst 10459 10461 10227 10474 10479
refl 10456
law 10481
subst 10458 10450 10227 10480 10482
+ 1 10453
= 10454 10484
spec 53 10224 3139
refl 10451
law 10487
subst 10485 10449 10224 10486 10488
subst 10455 10456 10406 10483 10489
* 10248 420
+ 10452 10475
= 10491 10492
* 10338 8
* 10338 5
* 10338 1
+ 10495 10496
= 10494 10497
all 10498
spec 74 10224 3139
spec 10499 51 10500
spec 10493 117 10501
subst 10448 10451 10406 10490 10502
refl 10416
law 10504
subst 10447 10414 10406 10503 10505
subst 10420 10421 10407 10445 10506
* 10383 1
+ 10475 623
= 10508 10509
* 10339 1
+ 10496 59
= 10511 10512
all 10513
spec 80 10224 3139
spec 10514 17 10515
spec 10510 2039 10516
subst 10405 10416 10407 10507 10517
subst 10405 10407 10241 10413 10518
refl 10402
law 10520
subst 10404 10396 10241 10519 10521
+ 1 10399
= 10400 10523
= 10398 1
* 64 51
* 64 117
+ 10526 10527
* 10245 51
* 10245 132
+ 10529 10530
= 10531 1
+ 64 10527
+ 10245 10530
= 10534 10263
* 10245 1
* 5 70
= 10536 10537
spec 85 5 5680
spec 10538 117 10539
refl 10533
law 10541
subst 10535 10527 10223 10540 10542
+ 1 10530
= 10531 10544
spec 53 64 3139
refl 10528
law 10547
subst 10545 10526 64 10546 10548
subst 10532 10533 10387 10543 10549
* 10245 420
+ 10529 10536
= 10551 10552
* 806 8
* 806 5
* 806 1
+ 10555 10556
= 10554 10557
all 10558
spec 74 64 3139
spec 10559 51 10560
spec 10553 117 10561
subst 10525 10528 10387 10550 10562
refl 10397
law 10564
subst 10524 10395 10387 10563 10565
subst 10401 10402 10388 10522 10566
* 10384 1
+ 10536 10508
= 10568 10569
* 10294 1
+ 10556 59
= 10571 10572
all 10573
spec 80 64 3139
spec 10574 10380 10575
spec 10570 2039 10576
subst 10386 10397 10388 10567 10577
subst 10386 10388 10243 10394 10578
* 10381 251
* 10384 228
= 10581 10568
= 228 1
spec 10001 51 10002
= 1 5786
= 5786 1
= 9786 198
add0 117
law 10588
refl 5008
law 10590
subst 10587 5007 117 10589 10591
addS 117 0
law 10593
subst 10586 5008 251 10592 10594
refl 5002
law 10596
subst 10585 5002 251 10595 10597
subst 10583 5002 2039 10584 10598
refl 10580
law 10600
subst 10582 251 2039 10599 10601
* 1 228
= 10236 10603
= 10235 1
+ 64 10224
+ 10606 17
+ 10245 10248
+ 10608 1
+ 10245 10277
= 10609 10610
spec 10373 10224 10374
spec 10611 17 10612
= 10235 4998
= 10234 1
* 1 10287
* 5 25
+ 10245 59
= 10617 10618
spec 73 5 9661
spec 10619 806 10620
= 10234 59
= 10218 1
= 10218 42
spec 5684 17 5685
refl 1206
law 10626
subst 10624 790 806 10625 10627
subst 10623 10294 10287 10303 10628
refl 1209
law 10630
subst 10622 1206 10287 10629 10631
subst 10615 10616 10606 10621 10632
refl 1210
law 10634
subst 10614 1209 10606 10633 10635
subst 10605 10607 10381 10613 10636
refl 1211
law 10638
subst 10604 1210 10381 10637 10639
subst 10379 10580 10382 10602 10640
subst 10379 10382 10243 10579 10641
refl 1212
law 10643
subst 10378 1211 10243 10642 10644
subst 10239 10244 10233 10377 10645
subst 10238 1212 10233 10646 10644
+ 10227 10287
+ 10224 10648
+ 10223 10649
+ 64 10650
+ 17 10651
+ 17 10247
+ 10251 10653
+ 10248 10654
+ 10246 10655
+ 10245 10656
+ 117 10657
= 10658 1
+ 17 10650
+ 64 10660
+ 117 10656
+ 10245 10662
= 10663 10263
= 10662 1
+ 17 10649
+ 10223 10666
+ 117 10655
+ 10246 10668
= 10669 10270
= 10668 1
+ 17 10648
+ 10224 10672
+ 117 10654
+ 10248 10674
= 10675 10277
= 10674 1
+ 10227 10288
+ 117 10653
+ 10251 10679
= 10680 10284
refl 10678
law 10682
subst 10681 10288 10229 10293 10683
+ 117 10284
+ 10251 118
= 10685 10686
spec 5782 10227 5783
spec 10687 10287 10688
subst 10677 10678 10230 10684 10689
refl 10673
law 10691
subst 10676 10672 10230 10690 10692
+ 117 10277
+ 10248 118
= 10694 10695
spec 5782 10224 5783
spec 10696 10648 10697
subst 10671 10673 10231 10693 10698
refl 10667
law 10700
subst 10670 10666 10231 10699 10701
+ 117 10270
+ 10246 118
= 10703 10704
spec 5782 10223 5783
spec 10705 10649 10706
subst 10665 10667 10232 10702 10707
refl 10661
law 10709
subst 10664 10660 10232 10708 10710
+ 117 10263
+ 10245 118
= 10712 10713
spec 5782 64 5783
spec 10714 10650 10715
subst 10659 10661 10233 10711 10716
= 10220 118
= 10219 1
+ 1 553
+ 51 10720
* 10721 10287
+ 5 5676
+ 51 10723
* 10724 10653
= 10725 1
+ 10223 10406
+ 64 10727
+ 10287 10728
+ 10246 10408
+ 10245 10730
+ 10653 10731
= 10732 1
+ 10227 806
+ 10224 10734
+ 10223 10735
+ 64 10736
+ 5 10737
+ 10251 10247
+ 10248 10739
+ 10246 10740
+ 10245 10741
+ 17 10742
= 10743 1
+ 5 10736
+ 64 10745
+ 17 10741
+ 10245 10747
= 10748 10263
= 10747 1
+ 5 10735
+ 10223 10751
+ 17 10740
+ 10246 10753
= 10754 10270
= 10753 1
+ 5 10734
+ 10224 10757
+ 17 10739
+ 10248 10759
= 10760 10277
+ 17 10284
+ 10251 25
= 10762 10763
spec 9855 10227 9856
spec 10764 806 10765
refl 10758
law 10767
subst 10761 10757 10648 10766 10768
+ 17 10277
+ 10248 25
= 10770 10771
spec 9855 10224 9856
spec 10772 10734 10773
subst 10756 10758 10649 10769 10774
refl 10752
law 10776
subst 10755 10751 10649 10775 10777
+ 17 10270
+ 10246 25
= 10779 10780
spec 9855 10223 9856
spec 10781 10735 10782
subst 10750 10752 10650 10778 10783
refl 10746
law 10785
subst 10749 10745 10650 10784 10786
+ 17 10263
+ 10245 25
= 10788 10789
spec 9855 64 9856
spec 10790 10736 10791
subst 10744 10746 10651 10787 10792
+ 806 10728
+ 5 10794
+ 10247 10731
+ 17 10796
= 10797 25
= 10796 1
+ 806 10727
+ 64 10800
+ 10247 10730
+ 10245 10802
= 10803 10263
= 10802 1
+ 806 10406
+ 10223 10806
+ 10247 10408
+ 10246 10808
= 10809 10270
= 10808 1
+ 806 10227
+ 10224 10812
+ 10247 10251
+ 10248 10814
= 10815 10277
spec 10301 10227 10302
refl 10813
law 10818
subst 10816 10812 10734 10817 10819
+ 10247 10277
+ 10248 10299
= 10821 10822
+ 9440 8
+ 9440 1
+ 5 10825
= 10824 10826
all 10827
spec 34 806 3139
spec 10828 10224 10829
spec 10823 10227 10830
subst 10811 10813 10735 10820 10831
refl 10807
law 10833
subst 10810 10806 10735 10832 10834
+ 10247 10270
+ 10246 10299
= 10836 10837
spec 10828 10223 10829
spec 10838 10406 10839
subst 10805 10807 10736 10835 10840
refl 10801
law 10842
subst 10804 10800 10736 10841 10843
+ 10247 10263
+ 10245 10299
= 10845 10846
spec 10828 64 10829
spec 10847 10727 10848
subst 10799 10801 10737 10844 10849
refl 10795
law 10851
subst 10798 10794 10737 10850 10852
+ 10653 1
+ 17 10299
= 10854 10855
spec 9514 806 9515
spec 10856 10728 10857
subst 10733 10795 10738 10853 10858
subst 10733 10738 10651 10793 10859
* 51 10287
* 10720 10287
+ 10861 10862
* 51 10653
* 10723 10653
+ 10864 10865
= 10866 1
+ 10287 10862
+ 10653 10865
= 10869 10854
= 10865 1
+ 10223 10227
+ 10606 10872
+ 10246 10251
+ 10608 10874
= 10875 1
+ 10224 10872
+ 64 10877
+ 10248 10874
+ 10245 10879
= 10880 10263
+ 10248 10270
+ 10246 10277
= 10882 10883
+ 10338 1
+ 5 10885
= 10341 10886
all 10887
spec 34 10224 3139
spec 10888 10223 10889
spec 10884 10227 10890
refl 10878
law 10892
subst 10881 10877 10727 10891 10893
spec 10611 10872 10612
subst 10876 10878 10728 10894 10895
* 553 10287
+ 10616 10897
* 5 10653
* 5676 10653
+ 10899 10900
= 10901 1
+ 10606 10897
+ 10608 10900
= 10904 10609
= 10900 1
* 553 5
* 553 806
+ 10907 10908
* 5676 17
* 5676 10247
+ 10910 10911
= 10912 1
+ 10223 10908
+ 10246 10911
= 10915 10270
= 10911 1
* 117 806
* 1 10918
* 132 10247
* 5 10920
= 10921 59
= 10920 1
* 790 117
* 5092 132
= 10925 4791
refl 10924
law 10927
subst 10926 790 806 10625 10928
= 1 10925
* 5092 1
* 132 623
= 10931 10932
spec 5697 17 5698
spec 10933 117 10934
subst 10930 10924 10918 10935 10928
subst 10923 10924 10460 10929 10936
subst 10923 10460 10226 10471 10937
refl 10919
law 10939
subst 10922 10918 10226 10938 10940
spec 5679 806 5681
subst 10917 10919 10227 10941 10942
refl 10914
law 10944
subst 10916 10908 10227 10943 10945
+ 1 10911
= 10912 10947
= 10910 1
* 1 153
* 5 151
= 10951 59
spec 5684 5 5685
refl 10950
law 10954
subst 10952 153 10222 10953 10955
spec 5679 5 5681
subst 10949 10950 10223 10956 10957
refl 10909
law 10959
subst 10948 10907 10223 10958 10960
subst 10913 10914 10872 10946 10961
* 5676 25
+ 10910 5677
= 10963 10964
* 17 230
* 10966 8
* 10966 5
* 10966 1
+ 10968 10969
= 10967 10970
all 10971
spec 74 553 3139
spec 10972 5 10973
spec 10965 806 10974
subst 10906 10909 10872 10962 10975
refl 10903
law 10977
subst 10905 10897 10872 10976 10978
+ 1 10900
= 10901 10980
refl 10898
law 10982
subst 10981 10616 10606 10621 10983
subst 10902 10903 10873 10979 10984
* 10723 1
+ 59 5677
= 10986 10987
spec 79 553 9687
spec 10988 10287 10989
subst 10871 10898 10873 10985 10990
subst 10871 10873 10728 10896 10991
refl 10868
law 10993
subst 10870 10862 10728 10992 10994
+ 1 10865
= 10866 10996
= 10864 1
* 51 806
+ 348 10999
* 51 10247
+ 6813 11001
= 11002 1
+ 5 10999
+ 17 11001
= 11005 25
spec 56 806 3139
refl 11004
law 11008
subst 11006 10999 806 11007 11009
+ 1 11001
= 11002 11011
spec 56 5 3139
refl 11000
law 11014
subst 11012 348 5 11013 11015
subst 11003 11004 10287 11010 11016
* 51 25
+ 6813 55
= 11018 11019
* 51 8
+ 348 55
= 11021 11022
all 11023
spec 74 51 3139
spec 11024 5 11025
spec 11020 806 11026
subst 10998 11000 10287 11017 11027
refl 10863
law 11029
subst 10997 10861 10287 11028 11030
subst 10867 10868 10729 10995 11031
* 10724 1
+ 55 10986
= 11033 11034
spec 9775 10720 9776
spec 11035 10287 11036
subst 10726 10863 10729 11032 11037
subst 10726 10729 10651 10860 11038
* 10721 1206
* 10724 10218
= 11041 11033
refl 11040
law 11043
subst 11042 1206 10287 10629 11044
* 1 10218
= 10219 11046
= 1337 1
+ 10720 51
+ 10723 51
= 11050 1
+ 51 553
+ 1 11052
+ 5 420
+ 51 8
= 11054 11055
spec 34 1 3139
spec 33 51 11057
spec 11056 553 11058
+ 553 51
+ 1 11060
+ 5676 51
+ 5 11062
= 11063 8
+ 5676 1
+ 1 5676
= 11065 11066
spec 15 553 3139
spec 11067 51 11068
refl 11061
law 11070
subst 11064 11060 11052 11069 11071
+ 10723 1
+ 5 11065
= 11073 11074
spec 22 553 9557
spec 11075 51 11076
subst 11051 11061 11053 11072 11077
subst 11051 11053 10721 11059 11078
s 10720
= 1 11050
+ 10720 0
s 11082
+ 10723 0
s 11084
= 11085 198
add0 10720
law 11087
refl 11083
law 11089
subst 11086 11082 10720 11088 11090
addS 10720 0
law 11092
subst 11051 11083 11080 11091 11093
refl 11049
law 11095
subst 11081 11049 11080 11094 11096
= 1337 198
= 236 1
* 2039 1
* 2147 5
= 11101 1
+ 55 623
+ 348 689
= 11104 1
+ 1 623
+ 5 689
= 11107 8
refl 11106
law 11109
subst 11108 623 553 5686 11110
+ 1 689
= 11104 11112
refl 11103
law 11114
subst 11113 55 1 10153 11115
subst 11105 11106 10720 11111 11116
* 2147 1
+ 55 691
= 11118 11119
spec 9775 117 9776
spec 11120 1 11121
subst 11102 11103 10720 11117 11122
= 236 64
refl 256
law 11125
subst 11124 251 2039 10599 11126
subst 11099 11100 10720 11123 11127
refl 1205
law 11129
subst 11098 256 10720 11128 11130
subst 11048 11080 11049 11097 11131
subst 11048 11049 10721 11079 11132
refl 1207
law 11134
subst 11047 1205 10721 11133 11135
subst 10719 11040 10722 11045 11136
subst 10719 10722 10651 11039 11137
refl 1208
law 11139
subst 10718 1207 10651 11138 11140
subst 10221 10652 10233 10717 11141
subst 10221 10233 1212 10647 11142
gen 11143
gen 11144
gen 11145
gen 11146
mp 1217 10217 11147
intro 11148
imp 1186 8964
all 11150
imp 11151 89
all 11152
imp 11153 89
imp 209 11154
all 11155
spec 11155 1 3139
spec 97 1 3139
mp 97 11157 11158
intro 11159
imp 268 8964
all 11161
imp 11162 89
all 11163
imp 11164 89
imp 224 11165
imp 11155 11166
all 11167
= 7 0
imp 11169 89
all 11170
imp 11171 89
imp 11172 1195
all 11173
imp 11174 89
all 11175
imp 11176 89
imp 102 11177
ind 11155
* 6 117
s 11180
* 11181 1
* 284 0
s 11183
= 11182 11184
imp 11185 89
all 11186
imp 11187 89
imp 11172 11188
all 11189
spec 11175 0 3139
spec 186 1 3139
imp 102 191
imp 366 11193
= 391 17
imp 11195 89
all 11196
imp 11197 89
imp 113 6904
imp 11198 11199
all 11200
spec 130 198 3139
spec 11201 0 11202
spec 11194 1 11203
mp 11172 11204 3139
spec 102 1 3139
mp 102 11205 11206
mp 185 11192 11207
intro 11208
dne 11209
intro 11210
gen 11211
mp 11190 11191 11212
intro 11213
intro 11214
mp 11178 11179 11215
spec 8896 5 8897
mp 107 11217 8899
mp 224 11218 3139
mp 209 3139 11219
= 7 228
imp 11221 89
all 11222
imp 11223 89
* 8381 17
s 11225
= 8974 11226
imp 11227 89
all 11228
imp 11229 89
imp 11224 11230
all 11231
imp 11232 89
all 11233
imp 11234 89
* 1147 5
= 11236 9180
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
= 118 117
imp 11243 89
all 11244
imp 11245 89
* 1261 5
= 11247 9192
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 8955 11254
imp 9118 11255
imp 8379 11256
imp 2038 11257
imp 7930 8425
imp 1061 11259
all 11260
* 1356 5
s 9218
= 11262 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 224 11270
imp 8506 11271
imp 11261 11272
imp 2146 11273
all 11274
= 59 506
imp 11276 89
all 11277
imp 11278 89
imp 1135 11279
imp 1061 11280
all 11281
* 1388 5
* 7632 1
s 11284
= 11283 11285
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 224 11292
imp 742 11293
imp 11282 11294
imp 2289 11295
all 11296
all 11297
spec 1163 117 3139
spec 11298 17 11299
spec 11275 17 11300
spec 11258 5 11301
mp 1131 11302 3139
mp 1142 11303 3139
spec 97 17 3139
mp 11246 11304 11305
mp 1409 11306 3139
= 7 231
imp 11308 89
all 11309
imp 11310 89
* 9323 17
s 11312
= 9355 11313
imp 11314 89
all 11315
imp 11316 89
imp 11311 11317
all 11318
imp 11319 89
all 11320
imp 11321 89
= 7 449
imp 11323 89
all 11324
imp 11325 89
* 8646 1
* 8677 17
s 11328
= 11327 11329
imp 11330 89
all 11331
imp 11332 89
imp 11326 11333
all 11334
imp 11335 89
all 11336
imp 11337 89
* 132 11313
+ 11339 17
* 9323 11340
s 11341
= 9355 11342
imp 11343 89
all 11344
imp 11345 89
imp 11311 11346
all 11347
* 17 9180
+ 11349 1
spec 11336 11350 3139
* 1388 1
= 11352 5
imp 11353 89
all 11354
imp 11355 89
s 9432
* 9028 11357
* 117 11357
+ 11359 5
* 8381 11360
s 11361
= 1 11342
* 9323 1
s 11364
* 132 11365
+ 11366 1
* 9323 11367
s 11368
* 9325 11365
= 11369 11370
* 8677 1
s 11372
* 5 11373
+ 11374 1
* 8677 11375
s 11376
* 8677 5
s 11378
* 11379 11373
= 11377 11380
all 11381
spec 1174 8381 3139
spec 11382 117 11383
spec 11371 5 11384
refl 11362
law 11386
subst 11363 11362 11358 11385 11387
= 1 132
imp 11389 89
* 9325 11313
= 9355 11391
imp 11392 89
all 11393
imp 11394 89
* 8677 230
s 11396
= 11352 11397
imp 11398 89
all 11399
imp 11400 89
* 11397 5
= 11352 11402
imp 11403 89
all 11404
imp 11405 89
imp 11401 11406
= 9275 17
imp 11408 89
all 11409
imp 11410 89
= 9275 69
imp 11412 89
all 11413
imp 11414 89
imp 11411 11415
all 11416
* 198 367
s 11418
spec 1076 11419 3139
spec 11417 9028 11420
spec 11407 11357 11421
= 7 230
imp 11423 89
all 11424
imp 11425 89
= 11327 11397
imp 11427 89
all 11428
imp 11429 89
imp 9352 11430
spec 11431 1 3139
spec 215 1 3139
spec 214 132 11433
spec 1079 1 3139
spec 1078 132 11435
mp 11311 11436 3139
mp 7782 11434 11437
mp 11390 11438 3139
mp 11426 11432 11439
mp 9359 11422 11440
mp 11395 3139 11441
intro 11442
* 8677 117
s 11444
* 11397 11445
= 11327 11446
imp 11447 89
all 11448
imp 11449 89
subst 4679 1 132 3139 4699
* 449 506
s 11452
* 11453 1
= 11454 5
imp 11455 89
all 11456
imp 11457 89
* 11357 9028
= 1 11391
* 9325 1
* 1 9325
= 11461 11462
spec 66 9028 3139
spec 11463 11357 11464
refl 11358
law 11466
subst 11460 11358 11459 11465 11467
* 7602 1
= 11469 11313
imp 11470 89
all 11471
imp 11472 89
= 11454 11445
imp 11474 89
all 11475
imp 11476 89
* 11445 5
= 11454 11478
imp 11479 89
all 11480
imp 11481 89
imp 11477 11482
* 939 565
s 11484
* 11485 1
= 11486 17
imp 11487 89
all 11488
imp 11489 89
= 11486 69
imp 11491 89
all 11492
imp 11493 89
imp 11490 11494
all 11495
spec 1076 7573 3139
spec 11496 11357 11497
spec 11483 9028 11498
* 7573 17
= 11500 11357
spec 11471 17 3139
mp 11501 11502 3139
intro 11503
mp 11473 11499 11504
subst 11458 11459 11358 11468 11505
subst 11450 132 1 11451 11506
mp 11395 3139 11507
intro 11508
mp 11390 11443 11509
intro 11510
dne 11511
subst 11356 11358 11362 11388 11512
intro 11513
gen 11514
mp 11348 11351 11515
intro 11516
mp 11338 3139 11517
intro 11518
gen 11519
mp 11239 3139 11520
intro 11521
dne 11522
mp 11322 3139 11523
intro 11524
gen 11525
mp 11242 11307 11526
intro 11527
dne 11528
mp 11235 3139 11529
intro 11530
gen 11531
mp 11153 11220 11532
intro 11533
dne 11534
intro 11535
intro 11536
gen 11537
mp 11168 11216 11538
mp 11156 11160 11539
intro 11540
intro 11541
gen 11542
gen 11543
mp 1204 11149 11544
intro 11545
s 153
* 17 11547
+ 11548 5
* 117 11549
s 11550
= 11551 1
* 17 17
* 5 11553
* 1 11554
+ 6472 10245
+ 11555 11556
+ 51 11557
s 790
* 11559 11547
= 1 11560
= 11560 1
+ 51 10245
+ 51 6472
* 11563 11564
+ 51 806
+ 51 10222
* 11566 11567
= 11568 1
+ 11555 10245
+ 11564 11570
* 5 10226
+ 11572 806
+ 11567 11573
= 11574 1
+ 6472 11570
+ 51 11576
+ 10222 11573
+ 51 11578
= 11579 420
+ 11572 1
+ 10222 11581
+ 10222 1
+ 11572 11583
= 11582 11584
+ 804 8
+ 804 1
+ 5 11587
= 11586 11588
all 11589
spec 34 6472 3139
spec 11590 11555 11591
spec 11585 10245 11592
refl 11577
law 11594
subst 11580 11576 11557 11593 11595
+ 11567 1
+ 51 11583
= 11597 11598
+ 9771 1
= 11600 11055
all 11601
spec 23 51 3139
spec 11602 6472 11603
spec 11599 11570 11604
subst 11575 11577 11558 11596 11605
* 51 11564
* 10245 11564
+ 11607 11608
* 51 11567
* 806 11567
+ 11610 11611
= 11612 1
+ 11564 11608
+ 11567 11611
= 11615 11597
= 11611 1
+ 10245 11555
+ 806 1
+ 1 806
= 11619 11620
spec 15 10245 3139
spec 11621 11555 11622
* 10245 6472
+ 10529 11624
* 806 51
* 806 10222
+ 11626 11627
= 11628 1
+ 10245 11624
+ 806 11627
= 11631 11619
= 11627 1
* 1 11553
* 5 11634
* 5 10225
* 17 11636
= 11637 1
* 64 11553
spec 10538 11553 10539
* 59 11553
* 69 10225
* 1 10225
= 11642 11643
= 70 6472
spec 66 5 3139
spec 11645 1 11646
refl 11641
law 11648
subst 11644 59 64 11647 11649
= 1 11642
* 153 1
* 117 59
= 11652 11653
all 11654
spec 86 5 3139
spec 11655 1 11656
spec 84 11553 11657
subst 11651 11641 11635 11658 11649
subst 11638 11641 11639 11650 11659
subst 11638 11639 11555 11640 11660
* 17 6472
* 5 11662
* 117 10222
* 17 11664
= 11665 70
= 11664 1
* 6472 17
* 10222 1
* 5 623
= 11669 11670
spec 85 17 5680
spec 11671 17 11672
* 70 17
* 153 117
= 11675 553
= 623 553
spec 66 17 3139
spec 11677 1 11678
refl 11674
law 11680
subst 11676 70 6472 11679 11681
= 1 11675
spec 10468 1 10469
spec 11654 17 11684
subst 11683 11674 11662 11685 11681
subst 11667 11674 11668 11682 11686
subst 11667 11668 11634 11673 11687
refl 11663
law 11689
subst 11666 11662 11634 11688 11690
* 17 623
= 10556 11692
spec 11655 17 11656
spec 11693 6472 11694
subst 11633 11663 11635 11691 11695
subst 11633 11635 11555 11661 11696
refl 11630
law 11698
subst 11632 11624 11555 11697 11699
+ 1 11627
= 11628 11701
spec 53 10245 3139
refl 11625
law 11704
subst 11702 10529 10245 11703 11705
subst 11629 11630 11618 11700 11706
* 806 420
+ 11626 10556
= 11708 11709
* 10247 8
* 10247 5
+ 11712 10465
= 11711 11713
all 11714
spec 74 10245 3139
spec 11715 51 11716
spec 11710 6472 11717
subst 11617 11625 11618 11707 11718
subst 11617 11618 11570 11623 11719
refl 11614
law 11721
subst 11616 11608 11570 11720 11722
+ 1 11611
= 11612 11724
= 11610 1
* 51 6472
+ 3240 11727
* 51 10222
+ 3240 11729
= 11730 1
+ 51 11727
+ 51 11729
= 11733 420
spec 56 6472 3139
refl 11732
law 11736
subst 11734 11727 6472 11735 11737
+ 1 11729
= 11730 11739
refl 11728
law 11741
subst 11740 3240 51 3241 11742
subst 11731 11732 11564 11738 11743
* 51 420
+ 3240 55
= 11745 11746
spec 11024 51 11025
spec 11747 6472 11748
subst 11726 11728 11564 11744 11749
refl 11609
law 11751
subst 11725 11607 11564 11750 11752
subst 11613 11614 11571 11723 11753
* 11566 1
+ 55 10556
= 11755 11756
spec 9775 10245 9776
spec 11757 11564 11758
subst 11569 11609 11571 11754 11759
subst 11569 11571 11558 11606 11760
* 11563 1165
* 11566 11547
= 11763 11755
= 11547 1
+ 6472 51
+ 1 10222
= 11583 11767
spec 15 6472 3139
spec 11768 51 11769
s 6472
+ 10222 51
= 1 11772
= 11772 1
+ 6472 0
s 11775
+ 10222 0
s 11777
= 11778 198
add0 6472
law 11780
refl 11776
law 11782
subst 11779 11775 6472 11781 11783
addS 6472 0
law 11785
subst 11774 11776 11771 11784 11786
refl 11766
law 11788
subst 11773 11766 11771 11787 11789
= 11547 198
refl 1165
law 11792
subst 11791 70 6472 11679 11793
subst 11765 11771 11766 11790 11794
subst 11765 11766 11564 11770 11795
refl 11762
law 11797
subst 11764 1165 11564 11796 11798
* 1 11547
= 11560 11800
= 11559 1
+ 10245 51
spec 11621 51 11622
s 10245
+ 806 51
= 1 11806
= 11806 1
+ 10245 0
s 11809
+ 806 0
s 11811
= 11812 198
add0 10245
law 11814
refl 11810
law 11816
subst 11813 11809 10245 11815 11817
addS 10245 0
law 11819
subst 11808 11810 11805 11818 11820
refl 11803
law 11822
subst 11807 11803 11805 11821 11823
= 11559 198
spec 11677 5 11678
refl 1170
law 11827
subst 11825 69 10245 11826 11828
subst 11802 11805 11803 11824 11829
subst 11802 11803 11563 11804 11830
refl 1171
law 11832
subst 11801 1170 11563 11831 11833
subst 11562 11762 11565 11799 11834
subst 11562 11565 11558 11761 11835
subst 11561 1171 11558 11836 11833
+ 11557 51
+ 10222 806
+ 11572 11839
+ 11840 51
= 11841 1
+ 51 11556
+ 11555 11843
+ 11572 420
+ 51 11581
= 11845 11846
* 17 10250
+ 11848 8
+ 11848 1
+ 5 11850
= 11849 11851
all 11852
spec 34 11555 3139
spec 11853 51 11854
spec 11847 11556 11855
+ 11556 51
+ 11555 11857
+ 11839 51
+ 11572 11859
= 11860 11581
= 11859 1
+ 6472 11563
+ 10222 420
= 11864 11598
spec 11590 51 11591
spec 11865 10245 11866
+ 6472 11803
+ 10222 11806
= 11869 11583
refl 11868
law 11871
subst 11870 11803 11563 11804 11872
+ 11839 1
+ 10222 11619
= 11874 11875
+ 804 5
+ 11877 1
= 11878 11586
all 11879
spec 23 6472 3139
spec 11880 10245 11881
spec 11876 51 11882
subst 11862 11868 11863 11873 11883
subst 11862 11863 11843 11867 11884
refl 11858
law 11886
subst 11861 11857 11843 11885 11887
+ 11840 1
+ 11572 11874
= 11889 11890
+ 11848 5
+ 11892 1
= 11893 11849
all 11894
spec 23 11555 3139
spec 11895 11556 11896
spec 11891 51 11897
subst 11842 11858 11844 11888 11898
subst 11842 11844 11558 11856 11899
s 11557
= 1 11841
+ 11557 0
s 11903
+ 11840 0
s 11905
= 11906 198
add0 11557
law 11908
refl 11904
law 11910
subst 11907 11903 11557 11909 11911
addS 11557 0
law 11913
subst 11842 11904 11901 11912 11914
refl 11838
law 11916
subst 11902 11838 11901 11915 11917
= 11551 198
= 11550 1
* 1 10245
+ 11921 5
+ 1 11922
* 17 11923
* 5 806
+ 11925 17
+ 5 11926
* 117 11927
= 11928 1
* 17 11922
+ 70 11930
* 117 11926
+ 153 11932
= 11933 1
+ 6472 11930
+ 10222 11932
= 11936 11583
= 11932 1
* 17 11921
+ 11939 69
* 117 11925
+ 11941 790
= 11942 1
+ 11555 69
+ 11572 790
= 11945 11581
refl 11944
law 11947
subst 11946 69 10245 11826 11948
+ 1 790
= 11942 11950
= 11941 1
* 17 10245
* 1 11953
* 5 10918
= 11955 59
= 10918 1
* 10245 17
spec 11693 17 11694
* 69 17
= 10924 553
refl 11960
law 11962
subst 11961 69 10245 11826 11963
= 1 10924
* 790 1
* 117 70
= 11966 11967
spec 10468 5 10469
spec 11968 17 11969
subst 11965 11960 11953 11970 11963
subst 11957 11960 11958 11964 11971
subst 11957 11958 11554 11959 11972
refl 11954
law 11974
subst 11956 11953 11554 11973 11975
* 6472 10245
spec 11671 10245 11672
* 70 10245
* 153 806
= 11980 10224
refl 11979
law 11982
subst 11981 70 6472 11679 11983
= 1 11980
spec 11654 10245 11684
subst 11985 11979 11939 11986 11983
subst 11952 11979 11977 11984 11987
subst 11952 11977 11954 11978 11988
subst 11952 11954 11555 11976 11989
refl 11940
law 11991
subst 11951 11939 11555 11990 11992
subst 11943 11944 11570 11949 11993
+ 11925 1
* 117 11995
+ 11941 623
= 11996 11997
spec 10438 11921 10439
spec 11998 5 11999
subst 11938 11940 11570 11994 12000
refl 11935
law 12002
subst 11937 11930 11570 12001 12003
+ 1 11932
= 11933 12005
refl 11931
law 12007
subst 12006 70 6472 11679 12008
subst 11934 11935 11576 12004 12009
spec 10438 1 10439
spec 9624 11922 12011
subst 11929 11931 11576 12010 12012
subst 11929 11576 11557 11593 12013
= 11550 623
= 11549 1
+ 11922 1
+ 11926 5
= 12018 1
+ 11921 13
+ 11925 8
+ 5 11995
= 12021 12022
* 17 10247
+ 12024 8
+ 12024 1
+ 5 12026
= 12025 12027
all 12028
spec 34 11921 3139
spec 12029 1 12030
spec 12023 5 12031
+ 11921 8
+ 11925 18
= 12034 11995
refl 12033
law 12036
subst 12035 8 13 9813 12037
+ 11926 1
+ 11925 25
= 12039 12040
+ 12024 5
+ 12042 1
= 12043 12025
all 12044
spec 23 11921 3139
spec 12045 5 12046
spec 12041 1 12047
subst 12019 12033 12020 12038 12048
subst 12019 12020 11923 12032 12049
= 11549 13
= 11548 1
* 5 11564
* 17 11567
= 12054 1
+ 5 11921
spec 8933 11921 8934
* 5 6472
+ 1781 12058
* 17 10222
+ 9611 12060
= 12061 1
+ 5 12058
+ 17 12060
= 12064 25
= 12060 1
* 64 17
spec 10538 17 10539
* 59 17
* 69 117
= 12070 553
refl 12069
law 12072
subst 12071 59 64 11647 12073
= 1 12070
spec 84 17 11657
subst 12075 12069 12058 12076 12073
subst 12066 12069 12067 12074 12077
subst 12066 12067 11921 12068 12078
refl 12063
law 12080
subst 12065 12058 11921 12079 12081
+ 1 12060
= 12061 12083
refl 12059
law 12085
subst 12084 1781 5 5498 12086
subst 12062 12063 12056 12082 12087
spec 9640 6472 9641
subst 12055 12059 12056 12088 12089
subst 12055 12056 11922 12057 12090
= 11548 70
refl 1166
law 12093
subst 12092 1165 11564 11796 12094
subst 12052 12053 11922 12091 12095
refl 1167
law 12097
subst 12051 1166 11922 12096 12098
subst 12016 12017 11923 12050 12099
refl 1168
law 12101
subst 12015 1167 11923 12100 12102
subst 11920 11924 11557 12014 12103
refl 1169
law 12105
subst 11919 1168 11557 12104 12106
subst 11552 11901 11838 11918 12107
subst 11552 11838 11558 11900 12108
subst 11552 11558 1171 11837 12109
gen 12110
gen 12111
gen 12112
mp 1175 11546 12113
intro 12114
* 6919 5
* 7573 1
s 12117
= 12116 12118
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
= 58 230
imp 12126 89
all 12127
spec 8378 198 3139
spec 424 1 3139
mp 424 12129 12130
imp 1307 191
imp 8221 12132
spec 11201 17 11202
spec 12133 117 12134
+ 198 5
= 12136 17
spec 1184 5 3139
+ 6 17
= 12139 1
+ 51 13
+ 173 5
= 1 12142
= 12142 1
+ 1898 5
= 12145 1
+ 51 18
= 12147 420
refl 11055
law 12149
subst 12148 8 13 9813 12150
+ 1898 1
+ 51 25
= 12152 12153
spec 11602 5 11603
spec 12154 1 12155
subst 12146 11055 12141 12151 12156
= 12142 13
= 173 1
+ 5 51
spec 8933 51 8934
= 1 4997
= 4997 1
+ 5 0
s 12164
= 5006 198
add0 5
law 12167
refl 12165
law 12169
subst 12166 12164 5 12168 12170
addS 5 0
law 12172
subst 12163 12165 6 12171 12173
refl 12160
law 12175
subst 12162 12160 6 12174 12176
subst 12159 12160 9771 12161 12177
refl 7
law 12179
subst 12158 6 9771 12178 12180
subst 12144 11600 12141 12157 12181
subst 12143 7 12141 12182 12180
+ 420 5
spec 11602 1 11603
spec 11601 5 12185
= 12139 42
= 6 1
+ 1 51
spec 15 1 3139
spec 14 51 12190
= 1 12160
= 12160 1
+ 1 0
s 12194
= 12165 198
add0 1
law 12197
refl 12195
law 12199
subst 12196 12194 1 12198 12200
addS 1 0
law 12202
subst 12193 12195 198 12201 12203
refl 12189
law 12205
subst 12192 12189 198 12204 12206
subst 12188 12189 420 12191 12207
refl 12136
law 12209
subst 12187 198 420 12208 12210
subst 12140 12184 12141 12186 12211
subst 12140 12141 7 12183 12212
subst 12140 7 17 3139 12213
mp 12137 12138 12214
intro 12215
mp 1186 12135 12216
mp 3305 12217 3139
mp 8955 12131 12218
* 8528 5
s 11469
= 12220 12221
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
* 6919 1
* 6918 6918
* 6918 12230
s 12231
= 12229 12232
imp 12233 89
all 12234
= 420 6918
imp 12236 89
all 12237
imp 12238 89
spec 1119 1143 3139
= 420 236
imp 12241 89
all 12242
imp 12243 89
imp 1061 12244
imp 9126 12245
spec 1068 173 3139
spec 12246 230 12247
mp 9122 12248 9157
mp 2146 12249 3139
mp 12239 12240 12250
* 231 506
s 12252
* 12253 5
s 11454
= 12254 12255
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
* 228 17
* 228 8527
* 12263 12264
+ 12265 5
* 8528 12266
= 12267 12221
imp 12268 89
all 12269
imp 12270 89
* 251 6918
* 1800 12272
+ 12273 1
spec 12260 12274 3139
* 6919 12274
* 7573 12273
s 12277
= 12276 12278
spec 12269 12273 3139
= 12267 1
* 6919 12273
+ 12282 12229
* 8528 12265
+ 12284 12220
= 12285 1
+ 12282 12232
* 8527 8527
* 8527 12288
s 12289
+ 12284 12290
= 12291 1
* 1260 12273
s 12293
+ 12282 12294
* 7486 12265
s 12296
+ 12284 12297
= 12298 1
+ 6919 1260
* 12300 12273
s 12301
+ 8528 7486
* 12303 12265
s 12304
* 1 12265
s 12306
= 12305 12307
= 1 7602
= 7602 1
+ 251 173
* 12311 367
s 12312
+ 228 251
* 12314 454
s 12315
= 12316 1
+ 6918 1260
s 12318
= 1 12303
+ 8528 1
+ 8527 1
s 12322
= 12321 12323
spec 11 6918 3139
spec 12324 1260 12325
refl 12300
law 12327
subst 12320 12300 12319 12326 12328
= 12316 198
* 12314 1
+ 239 256
= 12331 12332
+ 231 5
* 12334 1
* 231 1
+ 12336 59
= 12335 12337
all 12338
spec 80 251 3139
spec 12339 173 12340
spec 12333 367 12341
refl 12313
law 12343
subst 12330 12312 12318 12342 12344
subst 12317 12319 12300 12329 12345
s 5574
= 7602 12347
+ 251 17
s 12349
= 1 12314
addS 251 17
law 12352
refl 12311
law 12354
subst 12351 12311 12350 12353 12355
= 231 198
+ 228 117
= 1 12358
refl 12349
law 12360
subst 12359 12349 132 3139 12361
refl 228
law 12363
subst 12357 132 12349 12362 12364
subst 9782 12350 12311 12356 12365
refl 7573
law 12367
subst 12348 228 12311 12366 12368
subst 12310 12313 12300 12346 12369
subst 12309 7573 12300 12370 12368
refl 12302
law 12372
subst 12308 12300 7573 12371 12373
+ 12282 12293
s 12375
+ 12284 12296
s 12377
= 12378 198
= 1 12304
* 12303 1
* 8528 1
* 7486 1
+ 12382 12383
= 12381 12384
+ 12253 5
* 12386 1
* 12253 1
+ 12388 59
= 12387 12389
all 12390
spec 80 6919 3139
spec 12391 1260 12392
spec 12385 12273 12393
refl 12301
law 12395
subst 12380 12301 12375 12394 12396
refl 12376
law 12398
subst 12379 12375 12301 12397 12399
addS 12282 12293
law 12401
subst 12299 12376 12302 12400 12402
subst 12299 12302 12278 12374 12403
+ 12284 198
= 12291 12405
= 1 12296
= 12296 1
* 173 1800
* 367 12272
* 12409 12410
* 454 12264
* 1 12412
= 12413 12289
* 251 12263
= 1 12415
= 12415 1
* 173 5
* 251 12418
* 251 17
* 228 12420
= 12421 239
refl 12419
law 12423
subst 12422 12418 367 3139 12424
+ 11925 10222
+ 10245 12426
+ 5 12427
= 1 12421
= 12421 1
+ 5 10245
* 2039 12431
* 2147 10228
= 12433 1
+ 12431 12426
+ 10228 1
+ 17 11619
= 12436 12437
spec 9514 10245 9515
spec 12438 12426 12439
* 51 12431
* 117 12431
+ 12441 12442
* 51 10228
* 132 10228
+ 12444 12445
= 12446 1
+ 12431 12442
+ 10228 12445
= 12449 12436
= 12445 1
+ 10222 11925
+ 1 804
= 11587 12453
spec 15 10222 3139
spec 12454 11925 12455
* 117 10245
+ 153 12457
* 132 806
+ 151 12459
= 12460 1
+ 10222 12457
+ 804 12459
= 12463 11587
= 12459 1
* 5 790
* 17 5092
= 12467 70
refl 12466
law 12469
subst 12468 790 806 10625 12470
* 10222 17
* 804 1
* 17 691
= 12473 12474
spec 11655 117 11656
spec 12475 17 12476
* 153 17
* 151 117
= 12479 553
refl 12478
law 12481
subst 12480 153 10222 10953 12482
= 1 12479
* 151 1
* 132 70
= 12485 12486
spec 5697 5 5698
spec 12487 17 12488
subst 12484 12478 12457 12489 12482
subst 12465 12478 12472 12483 12490
subst 12465 12472 12466 12477 12491
subst 12465 12466 11925 12471 12492
refl 12462
law 12494
subst 12464 12457 11925 12493 12495
+ 1 12459
= 12460 12497
refl 12458
law 12499
subst 12498 153 10222 10953 12500
subst 12461 12462 12452 12496 12501
* 132 25
+ 151 691
= 12503 12504
* 230 8
+ 663 666
= 12506 12507
all 12508
spec 74 117 3139
spec 12509 5 12510
spec 12505 10245 12511
subst 12451 12458 12452 12502 12512
subst 12451 12452 12426 12456 12513
refl 12448
law 12515
subst 12450 12442 12426 12514 12516
+ 1 12445
= 12446 12518
= 12444 1
* 51 10245
+ 348 12521
+ 6813 10999
= 12523 1
+ 5 12521
+ 17 10999
= 12526 25
spec 56 10245 3139
refl 12525
law 12529
subst 12527 12521 10245 12528 12530
+ 1 10999
= 12523 12532
refl 12522
law 12534
subst 12533 348 5 11013 12535
subst 12524 12525 12431 12531 12536
spec 11020 10245 11026
subst 12520 12522 12431 12537 12538
refl 12443
law 12540
subst 12519 12441 12431 12539 12541
subst 12447 12448 12435 12517 12542
spec 11120 12431 11121
subst 12434 12443 12435 12543 12544
subst 12434 12435 12428 12440 12545
* 2039 12418
* 2147 12420
= 12548 11118
= 12420 1
* 1898 5
* 2039 17
= 12552 1
+ 348 69
+ 6813 790
= 12555 1
+ 5 69
+ 17 790
= 12558 25
refl 12557
law 12560
subst 12559 69 10245 11826 12561
= 12555 11950
refl 12554
law 12564
subst 12563 348 5 11013 12565
subst 12556 12557 12431 12562 12566
= 11100 11103
spec 9775 17 9776
spec 12568 5 12569
subst 12553 12554 12431 12567 12570
= 12420 6472
refl 12418
law 12573
subst 12572 173 1898 5021 12574
subst 12550 12551 12431 12571 12575
refl 12547
law 12577
subst 12549 12418 12431 12576 12578
* 1 12420
= 12421 12580
subst 12581 251 2039 10599 12424
subst 12430 12547 12432 12579 12582
subst 12430 12432 12428 12546 12583
subst 12429 12419 12428 12584 12424
+ 5 10222
* 1898 12586
+ 17 804
* 2039 12588
= 12589 1
+ 10245 11925
+ 12586 12591
+ 806 12024
+ 12588 12593
= 12594 1
+ 10222 12591
+ 5 12596
+ 804 12593
+ 17 12598
= 12599 25
= 12598 1
+ 10245 12452
+ 804 12024
+ 806 12603
= 12604 11619
refl 12602
law 12606
subst 12605 12452 12426 12456 12607
+ 804 11619
+ 806 11587
= 12609 12610
+ 1442 8
+ 1442 1
+ 5 12613
= 12612 12614
all 12615
spec 34 10222 3139
spec 12616 10245 12617
spec 12611 11925 12618
subst 12601 12602 12427 12608 12619
refl 12597
law 12621
subst 12600 12596 12427 12620 12622
+ 12588 1
+ 17 11587
= 12624 12625
spec 9514 10222 9515
spec 12626 12591 12627
subst 12595 12597 12428 12623 12628
* 51 12586
* 17 12586
+ 12630 12631
* 51 12588
* 117 12588
+ 12633 12634
= 12635 1
+ 12586 12631
+ 12588 12634
= 12638 12624
= 12634 1
+ 69 12060
* 117 804
+ 790 12642
= 12643 1
+ 10245 12060
+ 806 12642
= 12646 11619
= 12642 1
* 10245 117
spec 11693 117 11694
* 790 132
= 12651 4791
refl 12070
law 12653
subst 12652 69 10245 11826 12654
= 1 12651
spec 11968 117 11969
subst 12656 12070 12060 12657 12654
subst 12648 12070 12649 12655 12658
subst 12648 12649 11925 12650 12659
refl 12645
law 12661
subst 12647 12060 11925 12660 12662
+ 1 12642
= 12643 12664
refl 12641
law 12666
subst 12665 69 10245 11826 12667
subst 12644 12645 12591 12663 12668
* 117 25
+ 790 623
= 12670 12671
spec 10438 5 10439
spec 12672 10222 12673
subst 12640 12641 12591 12669 12674
refl 12637
law 12676
subst 12639 12631 12591 12675 12677
+ 1 12634
= 12635 12679
= 12633 1
+ 348 11729
* 51 804
+ 6813 12683
= 12684 1
+ 5 11729
+ 17 12683
= 12687 25
spec 56 10222 3139
refl 12686
law 12690
subst 12688 11729 10222 12689 12691
+ 1 12683
= 12684 12693
refl 12682
law 12695
subst 12694 348 5 11013 12696
subst 12685 12686 12586 12692 12697
spec 11020 10222 11026
subst 12681 12682 12586 12698 12699
refl 12632
law 12701
subst 12680 12630 12586 12700 12702
subst 12636 12637 12592 12678 12703
spec 12568 12586 12569
subst 12590 12632 12592 12704 12705
subst 12590 12592 12428 12629 12706
* 1898 1800
* 2039 12263
= 12709 11100
= 12263 1
* 2039 5
* 2147 17
= 12713 1
+ 348 153
+ 6813 151
= 12716 1
+ 5 153
+ 17 151
= 12719 25
refl 12718
law 12721
subst 12720 153 10222 10953 12722
+ 1 151
= 12716 12724
refl 12715
law 12726
subst 12725 348 5 11013 12727
subst 12717 12718 12586 12723 12728
spec 11120 5 11121
subst 12714 12715 12586 12729 12730
= 12263 6472
refl 1800
law 12733
subst 12732 251 2039 10599 12734
subst 12711 12712 12586 12731 12735
refl 12708
law 12737
subst 12710 1800 12586 12736 12738
* 1 12263
= 12415 12740
refl 12409
law 12742
subst 12741 173 1898 5021 12743
subst 12417 12708 12587 12739 12744
subst 12417 12587 12428 12707 12745
subst 12417 12428 12419 12585 12746
subst 12417 12419 6918 12425 12747
subst 12416 12409 6918 12748 12743
* 8527 1
= 12750 12289
= 1 12412
= 12412 1
* 367 251
* 12754 6918
* 454 228
* 12756 8527
* 1 8527
= 12757 12758
= 859 5574
spec 66 367 3139
spec 12760 251 12761
refl 12755
law 12763
subst 12759 12754 6918 12762 12764
= 1 12757
* 12756 1
* 454 239
= 12767 12768
* 506 5
* 12770 1
* 506 59
= 12771 12772
all 12773
spec 86 367 3139
spec 12774 251 12775
spec 12769 6918 12776
subst 12766 12755 12410 12777 12764
subst 12753 12755 12230 12765 12778
refl 12410
law 12780
subst 12752 12410 12230 12779 12781
refl 12231
law 12783
subst 12751 12230 12410 12782 12784
subst 12414 6918 12409 12749 12785
* 12263 1
* 7486 12787
* 12415 859
= 12788 12789
* 7532 59
* 236 2778
= 12791 12792
all 12793
* 231 17
* 12795 59
* 526 70
= 12796 12797
all 12798
all 12799
spec 1126 173 3139
spec 12800 367 12801
spec 12794 1800 12802
spec 12790 12272 12803
subst 12408 12411 12231 12786 12804
refl 12293
law 12806
subst 12407 12293 12231 12805 12807
refl 12287
law 12809
subst 12406 12231 12293 12808 12810
subst 12292 12295 12278 12404 12811
+ 12284 1
= 12285 12813
refl 12283
law 12815
subst 12814 12229 12232 3139 12816
subst 12286 12287 12278 12812 12817
+ 12265 1
* 8528 12819
+ 12284 12382
= 12820 12821
* 12253 8
+ 12254 12388
= 12823 12824
all 12825
spec 74 6919 3139
spec 12826 12273 12827
spec 12822 1 12828
subst 12281 12283 12278 12818 12829
mp 12279 12280 12830
intro 12831
mp 12271 12275 12832
intro 12833
mp 12262 3139 12834
intro 12835
gen 12836
mp 12235 12251 12837
intro 12838
dne 12839
mp 12228 3139 12840
intro 12841
gen 12842
mp 12128 12219 12843
intro 12844
dne 12845
mp 12125 3139 12846
intro 12847
gen 12848
mp 223 3139 12849
intro 12850
dne 12851
intro 12852
intro 12853
intro 12854
intro 12855
gen 12856
gen 12857
gen 12858
gen 12859
mp 1164 12115 12860
intro 12861
* 5092 69
= 12863 1
* 117 83
* 117 69
* 132 12866
= 12867 1
* 117 10537
* 151 153
= 1 12870
spec 12487 70 12488
refl 1122
law 12873
subst 12871 1122 12869 12872 12874
= 12867 691
= 12866 1
* 17 153
= 1 12878
= 12878 1
= 12878 70
refl 10537
law 12882
subst 12881 70 6472 11679 12883
subst 12880 12058 11921 12079 12884
subst 12879 10537 11921 12885 12883
* 17 64
= 12457 1
* 1 69
= 12466 59
refl 12889
law 12891
subst 12890 69 10245 11826 12892
* 6472 5
spec 11671 5 11672
* 70 5
= 12478 6472
refl 12896
law 12898
subst 12897 70 6472 11679 12899
= 1 12478
spec 11654 5 11684
subst 12901 12896 12887 12902 12899
subst 12888 12896 12894 12900 12903
subst 12888 12894 12889 12895 12904
subst 12888 12889 11921 12893 12905
= 12866 623
refl 83
law 12908
subst 12907 59 64 11647 12909
subst 12877 12887 11921 12906 12910
subst 12877 11921 10537 12886 12911
refl 12865
law 12913
subst 12876 83 10537 12912 12914
subst 12868 12869 1122 12875 12915
spec 10933 59 10934
subst 12864 12865 1122 12916 12917
gen 12918
gen 12919
gen 12920
gen 12921
mp 1127 12862 12922
intro 12923
spec 1110 1 3139
mp 1061 12925 3139
* 173 1
* 17 11553
s 12928
= 12927 12929
imp 12930 89
all 12931
imp 12932 89
s 59
* 6 12934
= 12935 1114
spec 12931 12934 3139
s 64
* 198 12938
* 1 1
* 1 12940
s 12941
= 12939 12942
subst 4915 5 198 3139 4917
* 6 5
s 12945
* 7163 12946
= 12947 1
+ 12940 12941
+ 12940 12949
+ 12940 12950
+ 1 12951
+ 1 12952
+ 1 12953
+ 51 12954
+ 51 12955
* 198 198
* 198 12957
s 12958
* 6 6
* 6 12960
s 12961
= 1 12962
= 12962 1
+ 12955 51
+ 1112 1113
+ 1112 12966
+ 1112 12967
+ 5 12968
+ 5 12969
+ 5 12970
+ 51 12971
+ 12972 51
= 12973 1
+ 12954 51
+ 51 12975
+ 12971 51
+ 51 12977
= 12978 420
= 12977 1
+ 51 12953
+ 1 12981
spec 11056 12953 11058
+ 12953 51
+ 1 12984
+ 12970 51
+ 5 12986
= 12987 8
= 12986 1
+ 51 12952
+ 1 12990
spec 11056 12952 11058
+ 12952 51
+ 1 12993
+ 12969 51
+ 5 12995
= 12996 8
= 12995 1
+ 51 12951
+ 1 12999
spec 11056 12951 11058
+ 12951 51
+ 1 13002
+ 12968 51
+ 5 13004
= 13005 8
= 13004 1
+ 51 12950
+ 12940 13008
+ 1112 420
+ 1112 1
+ 51 13011
= 13010 13012
+ 11553 8
+ 11553 1
+ 5 13015
= 13014 13016
all 13017
spec 34 12940 3139
spec 13018 51 13019
spec 13013 12950 13020
+ 12950 51
+ 12940 13022
+ 12967 51
+ 1112 13024
= 13025 13011
= 13024 1
+ 51 12949
+ 12940 13028
spec 13013 12949 13020
+ 12949 51
+ 12940 13031
+ 12966 51
+ 1112 13033
= 13034 13011
= 13033 1
+ 51 12941
+ 12940 13037
spec 13013 12941 13020
+ 12941 51
+ 12940 13040
+ 1113 51
+ 1112 13042
= 13043 13011
+ 1113 1
+ 1 1113
= 13045 13046
spec 15 12941 3139
spec 13047 51 13048
refl 13041
law 13050
subst 13044 13040 13037 13049 13051
+ 12966 1
+ 1112 13045
= 13053 13054
+ 11553 5
+ 13056 1
= 13057 13014
all 13058
spec 23 12940 3139
spec 13059 12941 13060
spec 13055 51 13061
subst 13036 13041 13038 13052 13062
subst 13036 13038 13028 13039 13063
refl 13032
law 13065
subst 13035 13031 13028 13064 13066
+ 12967 1
+ 1112 13053
= 13068 13069
spec 13059 12949 13060
spec 13070 51 13071
subst 13027 13032 13029 13067 13072
subst 13027 13029 13008 13030 13073
refl 13023
law 13075
subst 13026 13022 13008 13074 13076
+ 12968 1
+ 1112 13068
= 13078 13079
spec 13059 12950 13060
spec 13080 51 13081
subst 13007 13023 13009 13077 13082
subst 13007 13009 12999 13021 13083
refl 13003
law 13085
subst 13006 13002 12999 13084 13086
+ 12969 1
+ 5 13078
= 13088 13089
spec 22 12951 9557
spec 13090 51 13091
subst 12998 13003 13000 13087 13092
subst 12998 13000 12990 13001 13093
refl 12994
law 13095
subst 12997 12993 12990 13094 13096
+ 12970 1
+ 5 13088
= 13098 13099
spec 22 12952 9557
spec 13100 51 13101
subst 12989 12994 12991 13097 13102
subst 12989 12991 12981 12992 13103
refl 12985
law 13105
subst 12988 12984 12981 13104 13106
+ 12971 1
+ 5 13098
= 13108 13109
spec 22 12953 9557
spec 13110 51 13111
subst 12980 12985 12982 13107 13112
subst 12980 12982 12955 12983 13113
refl 12976
law 13115
subst 12979 12975 12955 13114 13116
+ 12972 1
+ 51 13108
= 13118 13119
spec 11602 12954 11603
spec 13120 51 13121
subst 12974 12976 12956 13117 13122
s 12955
= 1 12973
+ 12955 0
s 13126
+ 12972 0
s 13128
= 13129 198
add0 12955
law 13131
refl 13127
law 13133
subst 13130 13126 12955 13132 13134
addS 12955 0
law 13136
subst 12974 13127 13124 13135 13137
refl 12965
law 13139
subst 13125 12965 13124 13138 13140
= 12962 198
= 12961 1
+ 1 12940
+ 1 13144
+ 51 13145
* 420 13146
+ 5 1112
+ 5 13148
+ 51 13149
* 9771 13150
= 13151 1
+ 1 12950
+ 13146 13153
+ 5 12967
+ 13150 13155
= 13156 1
+ 13145 13153
+ 51 13158
+ 13149 13155
+ 51 13160
= 13161 420
= 13160 1
+ 13144 13153
+ 1 13164
+ 13148 13155
+ 5 13166
= 13167 8
= 13166 1
+ 12940 13153
+ 1 13170
+ 1112 13155
+ 5 13172
= 13173 8
+ 1112 8
+ 5 13011
= 13175 13176
spec 13018 1 13019
spec 13177 12950 13178
refl 13171
law 13180
subst 13174 13170 12952 13179 13181
+ 13148 1
= 13183 13176
spec 22 12940 9557
spec 13184 13153 13185
subst 13169 13171 12953 13182 13186
refl 13165
law 13188
subst 13168 13164 12953 13187 13189
+ 13149 1
+ 5 13183
= 13191 13192
spec 22 13144 9557
spec 13193 13153 13194
subst 13163 13165 12954 13190 13195
refl 13159
law 13197
subst 13162 13158 12954 13196 13198
+ 13150 1
+ 51 13191
= 13200 13201
spec 11602 13145 11603
spec 13202 13153 13203
subst 13157 13159 12955 13199 13204
* 51 13146
* 1 13146
+ 13206 13207
* 51 13150
* 5 13150
+ 13209 13210
= 13211 1
+ 13146 13207
+ 13150 13210
= 13214 13200
= 13210 1
* 1 13145
+ 52 13217
* 5 13149
+ 1781 13219
= 13220 1
+ 1 13217
+ 5 13219
= 13223 8
= 13219 1
* 1 13144
+ 12940 13226
* 5 13148
+ 1112 13228
= 13229 13011
* 5 8
+ 1112 59
= 13231 13232
spec 73 1 9661
spec 13233 12940 13234
refl 13227
law 13236
subst 13230 13226 12949 13235 13237
spec 13233 13144 13234
subst 13225 13227 12950 13238 13239
refl 13222
law 13241
subst 13224 13217 12950 13240 13242
+ 1 13219
= 13220 13244
refl 13218
law 13246
subst 13245 52 1 9669 13247
subst 13221 13222 13153 13243 13248
spec 9676 13145 9677
subst 13216 13218 13153 13249 13250
refl 13213
law 13252
subst 13215 13207 13153 13251 13253
+ 1 13210
= 13211 13255
= 13209 1
* 51 13145
+ 3240 13258
* 51 13149
+ 3240 13260
= 13261 1
+ 51 13258
+ 51 13260
= 13264 420
= 13260 1
* 51 13144
+ 55 13267
* 51 13148
+ 348 13269
= 13270 1
+ 1 13267
+ 5 13269
= 13273 8
= 13269 1
* 51 12940
+ 55 13276
* 51 1112
+ 348 13278
= 13279 1
+ 1 13276
+ 5 13278
= 13282 8
spec 56 12940 3139
refl 13281
law 13285
subst 13283 13276 12940 13284 13286
+ 1 13278
= 13279 13288
refl 13277
law 13290
subst 13289 55 1 10153 13291
subst 13280 13281 13144 13287 13292
spec 11024 1 11025
spec 11023 12940 13294
subst 13275 13277 13144 13293 13295
refl 13272
law 13297
subst 13274 13267 13144 13296 13298
+ 1 13269
= 13270 13300
refl 13268
law 13302
subst 13301 55 1 10153 13303
subst 13271 13272 13145 13299 13304
spec 11023 13144 13294
subst 13266 13268 13145 13305 13306
refl 13263
law 13308
subst 13265 13258 13145 13307 13309
+ 1 13260
= 13261 13311
refl 13259
law 13313
subst 13312 3240 51 3241 13314
subst 13262 13263 13146 13310 13315
spec 11747 13145 11748
subst 13257 13259 13146 13316 13317
refl 13208
law 13319
subst 13256 13206 13146 13318 13320
subst 13212 13213 13154 13254 13321
spec 9775 1 9776
spec 9774 13146 13323
subst 13152 13208 13154 13322 13324
subst 13152 13154 12955 13205 13325
* 420 12957
* 9771 12960
= 13328 9772
= 12960 1
* 420 420
* 9771 9771
= 13332 1
+ 420 13144
spec 11601 13144 12185
* 1 420
+ 11745 13336
* 51 9771
* 5 9771
+ 13338 13339
= 13340 1
+ 420 13336
+ 9771 13339
= 13343 11600
= 13339 1
+ 52 12940
+ 1781 1112
+ 1 1112
= 13347 13348
refl 13346
law 13350
subst 13349 52 1 9669 13351
spec 9676 1 9677
subst 13345 13346 13144 13352 13353
refl 13342
law 13355
subst 13344 13336 13144 13354 13356
+ 1 13339
= 13340 13358
= 13338 1
+ 3240 348
= 13361 1
+ 51 55
+ 51 348
= 13364 420
refl 13363
law 13366
subst 13365 55 1 10153 13367
+ 1 348
= 13361 13369
refl 11746
law 13371
subst 13370 3240 51 3241 13372
subst 13362 13363 420 13368 13373
spec 11747 1 11748
subst 13360 11746 420 13374 13375
refl 13337
law 13377
subst 13359 11745 420 13376 13378
subst 13341 13342 13334 13357 13379
spec 9774 420 13323
subst 13333 13337 13334 13380 13381
subst 13333 13334 13146 13335 13382
* 420 198
* 9771 6
= 13385 9772
refl 13384
law 13387
subst 13386 198 420 12208 13388
* 1 6
= 12960 13390
refl 12957
law 13392
subst 13391 198 420 12208 13393
subst 13330 13384 13331 13389 13394
subst 13330 13331 13146 13383 13395
refl 13327
law 13397
subst 13329 12957 13146 13396 13398
* 1 12960
= 12961 13400
refl 12958
law 13402
subst 13401 198 420 12208 13403
subst 13143 13327 13147 13399 13404
subst 13143 13147 12955 13326 13405
refl 12959
law 13407
subst 13142 12958 12955 13406 13408
subst 12964 13124 12965 13141 13409
subst 12964 12965 12956 13123 13410
subst 12963 12959 12956 13411 13408
+ 51 420
+ 51 13144
* 13413 13414
+ 51 9771
+ 51 13148
* 13416 13417
= 13418 1
+ 1 13153
+ 51 13420
+ 13414 13421
+ 5 13155
+ 51 13423
+ 13417 13424
= 13425 1
+ 13144 13421
+ 51 13427
+ 13148 13424
+ 51 13429
= 13430 420
= 13429 1
+ 12940 13421
+ 1 13433
+ 1112 13424
+ 5 13435
= 13436 8
= 13435 1
+ 12940 13420
+ 51 13439
+ 1112 13423
+ 51 13441
= 13442 420
= 13441 1
spec 13177 13153 13178
subst 13444 13171 12953 13182 13445
refl 13440
law 13447
subst 13443 13439 12953 13446 13448
spec 13013 13420 13020
subst 13438 13440 12981 13449 13450
refl 13434
law 13452
subst 13437 13433 12981 13451 13453
spec 13184 13421 13185
subst 13432 13434 12982 13454 13455
subst 13432 12982 12955 12983 13456
refl 13428
law 13458
subst 13431 13427 12955 13457 13459
+ 13417 1
+ 51 13183
= 13461 13462
spec 11602 13144 11603
spec 13463 13421 13464
subst 13426 13428 12956 13460 13465
* 51 13414
* 420 13414
+ 13467 13468
* 51 13417
* 9771 13417
+ 13470 13471
= 13472 1
+ 13414 13468
+ 13417 13471
= 13475 13461
= 13471 1
+ 1 12949
+ 13414 13478
+ 5 12966
+ 13417 13480
= 13481 1
+ 13144 13478
+ 51 13483
+ 13148 13480
+ 51 13485
= 13486 420
= 13485 1
+ 12940 13478
+ 1 13489
+ 1112 13480
+ 5 13491
= 13492 8
spec 13177 12949 13178
refl 13490
law 13495
subst 13493 13489 13153 13494 13496
spec 13184 13478 13185
subst 13488 13490 13420 13497 13498
refl 13484
law 13500
subst 13487 13483 13420 13499 13501
spec 13463 13478 13464
subst 13482 13484 13421 13502 13503
* 1 13414
+ 13467 13505
* 5 13417
+ 13470 13507
= 13508 1
+ 13414 13505
+ 13417 13507
= 13511 13461
= 13507 1
+ 52 13226
+ 1781 13228
= 13515 1
+ 1 13226
+ 5 13228
= 13518 8
refl 13517
law 13520
subst 13519 13226 12949 13235 13521
+ 1 13228
= 13515 13523
refl 13514
law 13525
subst 13524 52 1 9669 13526
subst 13516 13517 13478 13522 13527
spec 9676 13144 9677
subst 13513 13514 13478 13528 13529
refl 13510
law 13531
subst 13512 13505 13478 13530 13532
+ 1 13507
= 13508 13534
= 13470 1
+ 3240 13267
+ 3240 13269
= 13538 1
+ 51 13267
+ 51 13269
= 13541 420
refl 13540
law 13543
subst 13542 13267 13144 13296 13544
= 13538 13300
refl 13537
law 13547
subst 13546 3240 51 3241 13548
subst 13539 13540 13414 13545 13549
spec 11747 13144 11748
subst 13536 13537 13414 13550 13551
refl 13506
law 13553
subst 13535 13467 13414 13552 13554
subst 13509 13510 13479 13533 13555
spec 9774 13414 13323
subst 13477 13506 13479 13556 13557
subst 13477 13479 13421 13504 13558
refl 13474
law 13560
subst 13476 13468 13421 13559 13561
+ 1 13471
= 13472 13563
refl 13469
law 13565
subst 13564 13467 13414 13552 13566
subst 13473 13474 13422 13562 13567
* 13416 1
+ 55 9772
= 13569 13570
spec 9775 420 9776
spec 13571 13414 13572
subst 13419 13469 13422 13568 13573
subst 13419 13422 12956 13466 13574
* 198 1
s 13576
* 13413 13577
* 13416 12946
= 13579 13569
= 12946 1
+ 13144 51
+ 13148 51
= 13583 1
+ 51 12940
+ 1 13585
spec 11056 12940 11058
+ 12940 51
+ 1 13588
+ 1112 51
+ 5 13590
= 13591 8
= 13011 13348
spec 15 12940 3139
spec 13593 51 13594
refl 13589
law 13596
subst 13592 13588 13585 13595 13597
spec 13184 51 13185
subst 13584 13589 13586 13598 13599
subst 13584 13586 13414 13587 13600
s 13144
= 1 13583
+ 13144 0
s 13604
+ 13148 0
s 13606
= 13607 198
add0 13144
law 13609
refl 13605
law 13611
subst 13608 13604 13144 13610 13612
addS 13144 0
law 13614
subst 13584 13605 13602 13613 13615
refl 13582
law 13617
subst 13603 13582 13602 13616 13618
= 12946 198
= 12945 1
* 420 1
* 9771 5
= 13623 1
+ 55 12940
+ 348 1112
= 13626 13348
refl 13625
law 13628
subst 13627 55 1 10153 13629
spec 9774 1 13323
subst 13624 13625 13144 13630 13631
= 12945 64
refl 13576
law 13634
subst 13633 198 420 12208 13635
subst 13621 13622 13144 13632 13636
refl 13577
law 13638
subst 13620 13576 13144 13637 13639
subst 13581 13602 13582 13619 13640
subst 13581 13582 13414 13601 13641
refl 13578
law 13643
subst 13580 13577 13414 13642 13644
* 1 12946
= 12947 13646
s 198
= 7163 1
+ 420 51
+ 9771 51
= 13651 1
+ 51 12189
+ 51 12160
= 13654 420
refl 13653
law 13656
subst 13655 12189 420 12191 13657
spec 11601 51 12185
subst 13652 13653 13413 13658 13659
s 420
= 1 13651
+ 420 0
s 13663
+ 9771 0
s 13665
= 13666 198
add0 420
law 13668
refl 13664
law 13670
subst 13667 13663 420 13669 13671
addS 420 0
law 13673
subst 13652 13664 13661 13672 13674
refl 13650
law 13676
subst 13662 13650 13661 13675 13677
= 7163 198
refl 13648
law 13680
subst 13679 198 420 12208 13681
subst 13649 13661 13650 13678 13682
subst 13649 13650 13413 13660 13683
* 13648 13577
refl 13685
law 13686
subst 13647 13648 13413 13684 13687
subst 12948 13578 13415 13645 13688
subst 12948 13415 12956 13575 13689
subst 12948 12956 12959 13412 13690
subst 12943 198 5 12944 13691
mp 12936 12937 13692
intro 13693
mp 12933 3139 13694
intro 13695
gen 13696
mp 201 12926 13697
intro 13698
dne 13699
intro 13700
gen 13701
mp 1120 12924 13702
intro 13703
spec 203 1 3139
= 0 1
imp 13706 89
imp 1061 13707
spec 194 0 3139
spec 13708 1 13709
mp 1061 13710 3139
subst 4679 1 0 3139 4699
mp 13706 13711 13712
intro 13713
mp 197 13705 13714
intro 13715
gen 13716
mp 1111 13704 13717
intro 13718
= 8 251
imp 13720 89
all 13721
imp 13722 89
imp 13723 1095
imp 1061 13724
all 13725
imp 13726 1099
imp 13727 89
imp 13728 89
imp 1061 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 1107 13734
all 13735
imp 620 1095
imp 1061 13737
all 13738
imp 13739 205
imp 13740 89
imp 13741 89
imp 1061 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
ind 1107
= 59 173
imp 13749 89
all 13750
imp 13751 89
imp 620 13752
imp 1061 13753
all 13754
imp 107 89
imp 13755 13756
imp 13757 89
imp 13758 89
imp 424 13759
imp 13760 89
spec 13745 198 3139
mp 424 3139 12130
= 420 0
imp 13764 89
all 13765
imp 13766 89
spec 186 0 3139
imp 113 1061
imp 1057 13769
all 13770
spec 130 51 3139
spec 13771 1 13772
spec 13770 0 13773
mp 1061 13774 3139
mp 620 13775 3139
mp 13767 13768 13776
intro 13777
dne 13778
intro 13779
intro 13780
gen 13781
mp 13755 3139 13782
mp 107 13783 8899
intro 13784
mp 13758 13763 13785
intro 13786
mp 13761 13762 13787
intro 13788
mp 13747 13748 13789
= 8 228
imp 13791 89
all 13792
imp 13793 89
imp 13794 1095
imp 1061 13795
all 13796
imp 1307 89
imp 13797 13798
imp 13799 89
imp 13800 89
imp 1061 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
* 5 173
= 420 13807
imp 13808 89
all 13809
imp 13810 89
* 17 251
= 59 13812
imp 13813 89
all 13814
imp 13815 89
imp 13723 13816
imp 1061 13817
all 13818
= 118 13807
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
imp 13819 13824
imp 13825 89
imp 13826 89
imp 13811 13827
imp 13828 89
spec 13804 13390 3139
= 420 173
imp 13831 89
all 13832
imp 13833 89
spec 1068 1 3139
spec 1067 6 13835
mp 1061 13836 3139
spec 424 5 3139
mp 13834 13837 13838
mp 13811 3139 13839
= 1 173
imp 13841 89
= 70 117
imp 13843 89
all 13844
imp 13845 89
= 70 153
imp 13847 89
all 13848
imp 13849 89
imp 13846 13850
spec 1076 1 3139
spec 1075 5 13852
spec 13851 173 13853
imp 1135 1179
imp 1061 13855
spec 13856 1 3139
mp 1061 13857 3139
spec 1078 17 11435
spec 214 173 11433
mp 13723 13860 3139
mp 13842 13861 3139
mp 268 13859 13862
mp 1091 13858 13863
mp 1095 13854 13864
mp 13816 3139 13865
intro 13866
= 64 13807
spec 13814 5 3139
= 6472 13812
subst 4679 1 173 3139 4699
* 1 251
= 256 13872
spec 66 173 3139
spec 13873 5 13874
subst 13870 173 1 13871 13875
mp 13868 13869 13876
intro 13877
mp 13816 3139 13878
intro 13879
mp 13842 13867 13880
intro 13881
dne 13882
intro 13883
intro 13884
gen 13885
mp 13819 3139 13886
= 8 13807
imp 13888 89
all 13889
imp 13890 89
spec 8039 1 8040
spec 9071 13390 13892
mp 126 13893 3139
spec 1086 1 3139
spec 1085 6 13895
mp 13834 13896 13838
mp 13891 13894 13897
mp 13823 13887 13898
intro 13899
mp 13826 13840 13900
intro 13901
mp 13829 13830 13902
intro 13903
intro 13904
mp 126 3139 3139
intro 13906
intro 13907
mp 1100 3139 13908
intro 13909
dne 13910
mp 126 13905 13911
intro 13912
mp 1098 3139 3139
intro 13914
intro 13915
mp 1100 3139 13916
intro 13917
dne 13918
mp 1098 13913 13919
intro 13920
mp 1101 3139 3139
intro 13922
intro 13923
mp 1103 3139 13924
intro 13925
dne 13926
mp 1101 13921 13927
intro 13928
mp 1103 3139 8199
intro 13930
dne 13931
mp 1061 13929 13932
intro 13933
mp 1104 13934 3139
mp 13806 3139 13935
intro 13936
gen 13937
mp 1106 3139 13938
intro 13939
dne 13940
intro 13941
gen 13942
mp 13736 13790 13943
gen 13944
mp 1109 13719 13945
intro 13946
+ 9611 1
= 13948 69
imp 13949 89
all 13950
imp 13951 89
= 25 9611
imp 13953 89
all 13954
imp 13955 89
= 118 3256
imp 13957 89
all 13958
imp 13959 89
+ 3256 1
= 13961 5
imp 13962 89
all 13963
imp 13964 89
imp 13965 126
imp 13960 13966
spec 9072 1781 9073
spec 13967 59 13968
= 5 1781
imp 6110 126
spec 115 5 3139
spec 13971 1781 13972
= 1 9611
refl 1781
law 13975
subst 13974 1781 5 5498 13976
mp 13970 13973 13977
mp 13956 13969 13978
= 13961 153
imp 13980 89
all 13981
imp 13982 89
imp 1061 13983
imp 11246 13984
= 152 689
imp 13986 89
all 13987
imp 13988 89
imp 113 13989
imp 9118 13990
all 13991
= 1686 117
imp 13993 89
all 13994
imp 13995 89
* 230 17
+ 13997 1
= 13998 153
imp 13999 89
all 14000
imp 14001 89
imp 113 14002
imp 13996 14003
all 14004
all 14005
spec 162 5 3139
spec 14006 5 14007
spec 13992 51 14008
spec 13985 1 14009
mp 8234 14010 8236
mp 1061 14011 3139
mp 13952 13979 14012
intro 14013
gen 14014
gen 14015
mp 1087 13947 14016
intro 14017
+ 4997 1
= 14019 12160
imp 14020 89
all 14021
imp 14022 89
= 5799 18
imp 14024 89
all 14025
imp 14026 89
imp 14027 2218
all 14028
spec 171 5 3139
spec 14029 1 14030
spec 169 51 14031
= 174 12160
imp 14033 89
all 14034
imp 14035 89
= 14019 173
imp 14037 89
all 14038
imp 14039 89
+ 5002 1
= 14041 251
imp 14042 89
all 14043
imp 14044 89
= 14041 5
imp 14046 89
all 14047
imp 14048 89
imp 6904 14049
imp 14045 14050
+ 5786 1
= 14052 17
imp 14053 89
all 14054
imp 14055 89
= 14052 5
imp 14057 89
all 14058
imp 14059 89
imp 113 14060
imp 14056 14061
all 14062
spec 130 12160 3139
spec 14063 6 14064
spec 14051 12189 14065
= 12160 6
imp 12163 14049
spec 115 12160 3139
spec 14068 6 14069
refl 6
law 14071
subst 13841 6 9771 12178 14072
subst 12163 9771 6 14073 12161
mp 14067 14070 14074
mp 14040 14066 14075
= 7 12160
imp 14077 89
all 14078
imp 14079 89
= 391 173
imp 14081 89
all 14082
imp 14083 89
imp 191 6904
imp 14084 14085
spec 8297 198 8298
spec 14086 12189 14087
mp 178 14088 3139
= 198 12189
imp 12188 191
spec 115 198 3139
spec 14091 12189 14092
subst 12192 12189 420 12191 12206
subst 12188 420 12189 14094 12208
mp 14090 14093 14095
mp 14080 14089 14096
mp 14036 14076 14097
mp 14023 14032 14098
intro 14099
gen 14100
gen 14101
mp 1080 14018 14102
intro 14103
= 691 790
imp 14105 89
all 14106
imp 14107 89
* 117 64
= 14109 69
spec 14106 64 3139
* 132 10245
= 14112 1
* 623 5
* 689 17
= 14115 6472
refl 14114
law 14117
subst 14116 623 17 3139 14118
= 1 14115
spec 5693 5 5699
subst 14120 14114 14109 14121 14118
subst 14113 14114 69 14119 14122
mp 14110 14111 14123
intro 14124
mp 14108 3139 14125
intro 14126
gen 14127
mp 626 3139 14128
intro 14129
dne 14130
intro 14131
gen 14132
gen 14133
gen 14134
mp 1077 14104 14135
intro 14136
+ 3240 1
= 14138 69
imp 14139 89
all 14140
imp 14141 89
= 420 3240
imp 14143 89
all 14144
imp 14145 89
= 14138 5
imp 14147 89
all 14148
imp 14149 89
imp 14150 1061
imp 14146 14151
spec 13771 3240 13772
spec 14152 59 14153
= 51 3240
= 51 1
imp 14156 1061
spec 115 51 3139
spec 14157 3240 14158
= 1 3240
refl 3240
law 14161
subst 14160 3240 51 3241 14162
mp 14155 14159 14163
mp 14146 14154 14164
= 14138 153
imp 14166 89
all 14167
imp 14168 89
imp 1061 14169
imp 1241 14170
= 9137 689
imp 14172 89
all 14173
imp 14174 89
imp 113 14175
imp 1131 14176
all 14177
spec 9152 5 9153
spec 14178 51 14179
spec 14171 1 14180
mp 1057 14181 3139
mp 1061 14182 3139
mp 14142 14165 14183
intro 14184
intro 14185
gen 14186
gen 14187
mp 1069 14137 14188
intro 14189
= 51 355
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 353 14195
imp 14196 89
= 51 290
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 288 14202
imp 14203 89
s 5676
+ 14205 1
= 14206 373
imp 14207 89
all 14208
imp 14209 89
+ 378 5676
= 51 14211
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
imp 14210 14216
imp 14217 89
imp 14204 14218
imp 366 14219
all 14220
all 14221
imp 14197 89
imp 14222 14223
imp 14224 89
imp 14225 89
imp 14197 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
spec 1050 51 3139
s 3240
= 347 14233
imp 14234 89
all 14235
imp 14236 89
* 1 14233
+ 14238 51
= 51 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 14237 14244
imp 14245 89
* 173 51
s 14247
= 7 14248
imp 14249 89
all 14250
imp 14251 89
* 1 14248
+ 14253 5
= 51 14254
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
imp 14252 14259
imp 14260 89
s 10222
+ 14262 1
* 371 51
s 14264
= 14263 14265
imp 14266 89
all 14267
imp 14268 89
* 1 14265
+ 14270 10222
= 51 14271
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
imp 14269 14276
imp 14277 89
imp 14261 14278
imp 366 14279
all 14280
all 14281
imp 14246 89
imp 14282 14283
imp 14284 89
imp 14285 89
imp 14246 14286
imp 14287 89
spec 14229 51 3139
+ 346 0
= 14290 14233
spec 14235 0 3139
= 14290 1
+ 51 51
= 1 14233
= 14233 1
= 1 14294
= 14294 1
+ 51 0
s 14299
= 14300 198
add0 51
law 14302
refl 14300
law 14304
subst 14301 14299 51 14303 14305
addS 51 0
law 14307
subst 14298 14300 346 14306 14308
refl 14294
law 14310
subst 14297 14294 346 14309 14311
= 14233 198
refl 14233
law 14314
subst 14313 3240 51 3241 14315
subst 14296 346 14294 14312 14316
subst 14295 14233 14294 14317 14315
+ 14294 0
add0 14294
law 14320
= 14290 12194
refl 14290
law 14323
subst 14322 346 14294 14312 14324
subst 14293 14319 14294 14321 14325
subst 14293 14294 14233 14318 14326
mp 14291 14292 14327
intro 14328
mp 14237 3139 14329
* 0 14233
+ 14331 51
= 51 14332
spec 14241 0 3139
= 1 14332
= 14332 1
+ 0 51
spec 3 51 3139
= 14332 12189
= 14331 1
* 0 14294
spec 49 14294 3139
= 14331 48
refl 14331
law 14344
subst 14343 14233 14294 14317 14345
subst 14340 14341 0 14342 14346
refl 14332
law 14348
subst 14339 14331 0 14347 14349
subst 14336 14337 51 14338 14350
subst 14335 14332 51 14351 14349
mp 14333 14334 14352
intro 14353
mp 14243 14330 14354
intro 14355
mp 14246 3139 14356
mp 14282 3139 8310
mp 14246 14358 14356
intro 14359
mp 14285 14357 14360
intro 14361
mp 14288 14289 14362
intro 14363
mp 14231 14232 14364
intro 14365
gen 14366
mp 1053 14190 14367
intro 14368
imp 900 89
mp 878 3139 3139
intro 14371
intro 14372
mp 880 3139 14373
intro 14374
dne 14375
imp 1840 1624
all 14377
all 14378
= 1948 1845
imp 14380 89
all 14381
imp 14382 89
+ 1850 367
= 17 14384
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 14383 14389
imp 14390 89
imp 14391 89
imp 14379 14392
imp 14393 89
imp 14394 89
imp 362 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 5082 1307
imp 14403 14404
imp 1913 2345
all 14406
all 14407
imp 14408 6364
imp 14409 89
imp 14410 89
imp 362 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 6399 113
imp 14419 14420
all 14421
imp 505 2499
all 14423
all 14424
imp 14425 597
imp 14426 89
imp 14427 89
imp 362 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 3828 113
imp 14436 14437
all 14438
all 14439
imp 505 2654
all 14441
all 14442
imp 14443 597
imp 14444 89
imp 14445 89
imp 362 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 609
all 14455
all 14456
all 14457
imp 7818 14458
spec 615 367 3139
spec 14459 230 14460
= 1661 367
imp 14462 89
all 14463
imp 14464 89
= 904 939
imp 14466 89
all 14467
imp 14468 89
= 2411 1628
imp 14470 89
all 14471
imp 14472 89
= 1629 5
imp 14474 89
all 14475
imp 14476 89
imp 14477 7818
imp 14473 14478
= 2565 17
imp 14480 89
all 14481
imp 14482 89
= 2565 5
imp 14484 89
all 14485
imp 14486 89
imp 113 14487
imp 14483 14488
all 14489
spec 130 367 3139
spec 14490 449 14491
spec 14479 230 14492
spec 107 367 3139
mp 14469 14493 14494
imp 7803 89
= 7 454
imp 14497 89
all 14498
imp 14499 89
imp 14496 14500
spec 226 230 3139
spec 14501 367 14502
mp 14370 14503 3139
mp 14465 14495 14504
mp 908 14461 14505
spec 14440 132 14506
spec 14422 17 14507
spec 14405 5 14508
mp 966 14509 3139
mp 1010 14510 3139
mp 122 14376 14511
subst 4679 1 0 14512 4699
spec 92 117 3139
subst 2226 0 1 14513 14514
mp 750 3139 14515
intro 14516
imp 3305 739
imp 137 196
imp 14519 89
imp 14518 14520
imp 14521 89
imp 14522 2226
+ 132 666
= 767 14524
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
+ 132 820
= 14532 832
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 2218 123
imp 2213 196
imp 14541 89
imp 14540 14542
imp 14543 89
imp 14544 2316
all 14545
imp 14539 14546
imp 746 3534
all 14548
imp 867 14549
all 14550
spec 755 117 3139
spec 14551 5 14552
spec 14547 17 14553
= 821 832
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
+ 17 820
+ 230 822
= 14562 14563
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 14561 14570
+ 17 857
+ 117 859
= 14572 14573
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
imp 867 14580
all 14581
spec 711 117 3139
spec 14582 17 14583
spec 14571 5 14584
imp 5082 14561
imp 14403 14586
imp 6399 867
imp 14419 14588
all 14589
+ 117 12770
+ 17 2778
= 14591 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 3828 14599
imp 14436 14600
all 14601
all 14602
+ 506 663
+ 454 666
= 14604 14605
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
+ 565 820
= 14613 832
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
* 565 5
+ 117 14621
+ 17 2928
= 14622 14623
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 552 14630
imp 14454 14631
all 14632
all 14633
all 14634
imp 14620 14635
* 967 5
+ 117 14637
+ 17 3060
= 14638 14639
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 552 14646
imp 608 14647
all 14648
all 14649
all 14650
imp 867 14651
all 14652
spec 875 117 3139
spec 14653 367 14654
spec 14636 230 14655
imp 3377 897
imp 3384 196
imp 14658 89
imp 14657 14659
imp 14660 89
+ 565 69
+ 506 70
= 14662 14663
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14661 14670
= 25 565
imp 14672 89
all 14673
imp 14674 89
imp 14675 8542
imp 14483 196
imp 14677 89
imp 14676 14678
imp 14679 89
+ 967 69
= 14681 883
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14680 14688
all 14689
imp 8545 14690
spec 894 367 3139
spec 14691 230 14692
mp 900 14693 3139
spec 14671 117 14694
mp 913 14695 3139
mp 14612 14656 14696
spec 14603 132 14697
spec 14590 17 14698
spec 14587 5 14699
mp 966 14700 3139
mp 1010 14701 3139
mp 683 14585 14702
mp 14531 14554 14703
spec 14523 1 14704
mp 881 14705 3139
mp 750 3139 14706
intro 14707
mp 14370 14517 14708
intro 14709
dne 14710
intro 14711
intro 14712
intro 14713
intro 14714
gen 14715
gen 14716
gen 14717
gen 14718
gen 14719
gen 14720
gen 14721
mp 1021 14369 14722
intro 14723
* 5 0
+ 117 14725
+ 17 59
= 14726 14727
imp 14728 89
all 14729
imp 14730 89
spec 888 0 3139
* 1 0
+ 17 14733
+ 5 52
= 14734 14735
spec 14729 51 3139
= 14726 1
= 117 1
= 18 1
+ 17 1781
= 1 14741
= 14741 1
= 14741 25
refl 14735
law 14745
subst 14744 52 1 9669 14746
subst 14743 8 13 9813 14747
subst 14742 14735 13 14748 14746
subst 14740 13 14735 14749 9813
= 1 18
mp 877 3139 3139
intro 14752
intro 14753
mp 880 3139 14754
intro 14755
dne 14756
mp 742 14757 3139
refl 8
law 14759
subst 14751 8 17 14758 14760
subst 14739 8 14735 14750 14761
= 14726 118
mul0 1
law 14764
refl 14734
law 14766
subst 14763 14733 0 14765 14767
subst 14738 5005 17 5011 14768
subst 14738 17 14735 14762 14769
mp 14736 14737 14770
intro 14771
mp 14731 14732 14772
intro 14773
intro 14774
gen 14775
intro 14776
gen 14777
gen 14778
mp 895 14724 14779
intro 14780
imp 4732 581
all 14782
all 14783
imp 14784 6063
imp 14785 89
imp 14786 89
imp 362 14787
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
imp 4763 867
imp 14795 14796
all 14797
all 14798
imp 871 14799
all 14800
imp 5388 6093
imp 14802 89
imp 14803 89
imp 362 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
imp 4693 839
imp 14812 14813
all 14814
all 14815
ind 871
spec 5493 5 5494
mp 14812 14818 3139
subst 4915 5 51 14819 4917
+ 51 857
= 14821 860
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
= 14572 860
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
spec 765 132 3139
spec 14835 51 14836
subst 14828 51 1 6115 14837
subst 14580 51 5 14820 14838
intro 14839
intro 14840
gen 14841
gen 14842
mp 14816 14817 14843
imp 3560 983
all 14845
all 14846
imp 14847 4779
imp 14848 89
imp 14849 89
imp 362 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14858 6235
imp 14859 89
imp 14860 89
all 14861
imp 6133 983
all 14863
all 14864
imp 14865 6153
imp 14866 89
imp 14867 89
imp 362 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 937 6177
imp 14877 89
imp 14878 89
imp 362 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 5553
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
imp 14876 14892
spec 5583 17 5584
spec 14893 5 14894
mp 14795 14895 3139
+ 132 12770
+ 117 2778
= 14897 14898
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
+ 230 14621
+ 132 2928
= 14906 14907
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
+ 17 14637
+ 230 3060
= 14915 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
refl 117
law 14924
subst 11389 117 368 3139 14925
* 132 565
+ 14927 14637
= 14928 14639
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
subst 6312 17 4828 3139 6320
+ 506 14621
+ 454 2928
= 14937 14938
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
+ 132 14637
+ 117 3060
= 14946 14947
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
+ 565 14637
= 14955 14639
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
+ 790 3060
= 14928 14963
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
imp 14962 14970
imp 14954 14971
+ 230 4012
* 918 1
+ 132 14974
= 14973 14975
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
+ 117 4012
+ 17 14974
= 14983 14984
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
+ 840 4012
+ 151 14974
= 14992 14993
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 14991 15000
imp 14982 15001
all 15002
* 1608 5
+ 367 15004
* 1608 1
+ 132 15006
= 15005 15007
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
+ 117 15004
+ 17 15006
= 15015 15016
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
+ 5840 15004
+ 151 15006
= 15024 15025
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15023 15032
imp 15014 15033
all 15034
all 15035
* 1702 5
+ 230 15037
* 1702 1
+ 132 15039
= 15038 15040
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
+ 117 15037
+ 17 15039
= 15048 15049
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
+ 840 15037
+ 151 15039
= 15057 15058
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 15056 15065
imp 15047 15066
all 15067
all 15068
all 15069
spec 855 454 3139
spec 15070 5 15071
spec 15036 1 15072
spec 15003 367 15073
spec 14972 230 15074
imp 937 999
imp 15076 89
imp 15077 89
imp 362 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
imp 14379 6335
imp 15087 89
imp 15088 89
imp 362 15089
imp 15090 89
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
= 14946 14639
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 5082 15104
imp 15097 15105
imp 6399 14991
imp 14419 15107
all 15108
spec 15109 5 3139
spec 15106 1 15110
mp 15086 15111 3139
mp 6188 15112 3139
mp 14630 15075 15113
mp 14945 15114 3139
subst 14935 4828 17 14936 15115
subst 14923 368 117 14926 15116
intro 15117
mp 6234 15118 6318
intro 15119
mp 6188 15120 6420
intro 15121
mp 6237 15122 3139
mp 14914 3139 15123
intro 15124
gen 15125
mp 6239 6307 15126
intro 15127
dne 15128
intro 15129
mp 14859 3139 6315
intro 15131
dne 15132
mp 6234 15130 15133
intro 15134
mp 14858 3139 3139
intro 15136
intro 15137
mp 14859 3139 15138
intro 15139
dne 15140
mp 14858 15135 15141
intro 15142
mp 14860 15143 3139
mp 14905 3139 15144
intro 15145
gen 15146
mp 14862 14896 15147
intro 15148
dne 15149
intro 15150
intro 15151
gen 15152
gen 15153
intro 15154
gen 15155
mp 14801 14844 15156
intro 15157
gen 15158
gen 15159
gen 15160
mp 876 14781 15161
intro 15162
+ 5092 820
= 15164 842
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
+ 5092 822
= 841 15172
imp 15173 89
all 15174
imp 15175 89
imp 15176 89
all 15177
imp 15178 89
+ 1563 857
* 230 132
+ 15181 859
= 15180 15182
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
+ 15181 857
= 15190 860
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
= 15180 860
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
imp 15197 15204
imp 15189 15205
+ 5173 12770
= 15207 14898
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
= 15207 14592
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 14599 15221
imp 15214 15222
all 15223
+ 132 14621
+ 117 2928
= 15225 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
= 15225 14623
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
all 15238
imp 15239 89
imp 14630 15240
imp 15233 15241
all 15242
all 15243
spec 787 132 3139
spec 15244 153 15245
spec 15224 69 15246
spec 15206 70 15247
+ 367 857
+ 230 859
= 15249 15250
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
* 367 17
+ 15258 857
+ 13997 859
= 15259 15260
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15257 15267
+ 454 12770
= 15269 14898
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
* 454 17
+ 15277 12770
+ 790 2778
= 15278 15279
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 15276 15286
all 15287
+ 151 14621
+ 790 2928
= 15289 15290
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 15233 15297
all 15298
all 15299
spec 802 132 3139
spec 15300 117 15301
spec 15288 17 15302
spec 15268 5 15303
mp 830 15304 3139
mp 15179 15248 15305
+ 132 857
= 15307 14573
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
+ 804 857
+ 806 859
= 15315 15316
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15314 15323
+ 230 12770
= 15325 14898
imp 15326 89
all 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
+ 10966 12770
+ 806 2778
= 15333 15334
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
imp 15332 15341
all 15342
+ 804 14621
+ 806 2928
= 15344 15345
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
imp 15233 15352
all 15353
all 15354
spec 818 132 3139
spec 15355 5 15356
spec 15343 1 15357
spec 15324 17 15358
mp 839 15359 3139
mp 15171 15306 15360
intro 15361
intro 15362
gen 15363
gen 15364
gen 15365
gen 15366
gen 15367
mp 856 15163 15368
intro 15369
+ 1442 820
+ 10247 822
= 15371 15372
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
+ 6549 857
+ 9440 859
= 15380 15381
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
* 367 790
+ 1442 15389
= 15390 15372
imp 15391 89
all 15392
imp 15393 89
spec 15386 69 3139
* 230 69
+ 804 15396
* 230 70
+ 806 15398
= 15397 15399
spec 15392 70 3139
= 15390 1
* 17 675
+ 230 15258
* 117 15404
= 15405 1
* 17 676
* 117 14532
= 15408 1
* 1 10966
+ 15410 806
* 367 153
+ 10247 15412
= 1 15413
= 15413 1
+ 806 15410
spec 10301 15410 10302
= 15413 10299
= 15412 1
* 230 6472
* 367 10222
= 15421 1
* 1 13997
* 5 5840
= 15424 59
spec 10083 17 10084
refl 15423
law 15427
subst 15425 13997 10966 15426 15428
* 4828 17
* 368 1
* 5 822
= 15431 15432
spec 85 230 5680
spec 15433 17 15434
* 666 17
* 820 117
= 15437 553
refl 15436
law 15439
subst 15438 666 4828 10085 15440
= 1 15437
* 857 1
* 454 59
= 15443 15444
all 15445
spec 86 230 3139
spec 15446 1 15447
spec 10111 17 15448
subst 15442 15436 15420 15449 15440
subst 15422 15436 15430 15441 15450
subst 15422 15430 15423 15435 15451
subst 15422 15423 15410 15429 15452
= 15412 822
refl 15398
law 15455
subst 15454 70 6472 11679 15456
subst 15419 15420 15410 15453 15457
refl 15399
law 15459
subst 15418 15398 15410 15458 15460
subst 15415 15416 15411 15417 15461
subst 15414 15399 15411 15462 15460
* 17 9935
* 117 9939
= 15465 1
* 17 4828
+ 15467 806
* 117 368
+ 15469 10247
= 15470 10300
= 15469 1
* 6472 230
spec 11671 230 11672
* 70 230
* 153 367
= 15476 5551
refl 15475
law 15478
subst 15477 70 6472 11679 15479
= 1 15476
spec 11654 230 11684
subst 15481 15475 15467 15482 15479
subst 15472 15475 15473 15480 15483
subst 15472 15473 15410 15474 15484
refl 15468
law 15486
subst 15471 15467 15410 15485 15487
* 117 9484
+ 15469 623
= 15489 15490
spec 10438 4828 10439
spec 15491 117 15492
subst 15466 15468 15411 15488 15493
= 15408 623
= 14532 1
= 14532 133
refl 676
law 15498
subst 15497 666 4828 10085 15499
subst 15496 9996 9935 10003 15500
refl 15407
law 15502
subst 15495 676 9935 15501 15503
subst 15409 15464 15411 15494 15504
subst 15409 15411 15399 15463 15505
= 15405 623
refl 15403
law 15508
subst 15507 675 676 3139 15509
subst 15406 15407 15399 15506 15510
* 5 10966
+ 15512 804
= 1 15405
+ 1022 132
* 17 15515
+ 6310 230
* 117 15517
= 15518 1
* 17 1022
+ 15520 804
* 117 6310
+ 15522 1442
+ 1 1442
= 15523 15524
= 15522 1
* 10245 230
spec 11693 230 11694
* 69 230
* 790 367
= 15530 5551
refl 15529
law 15532
subst 15531 69 10245 11826 15533
= 1 15530
spec 11968 230 11969
subst 15535 15529 15520 15536 15533
subst 15526 15529 15527 15534 15537
subst 15526 15527 15512 15528 15538
refl 15521
law 15540
subst 15525 15520 15512 15539 15541
* 117 9493
+ 15522 623
= 15543 15544
spec 10438 1022 10439
spec 15545 132 15546
subst 15519 15521 15513 15542 15547
= 15404 1
+ 132 1022
spec 4959 1022 4960
= 15404 1686
spec 10083 5 10084
refl 675
law 15554
subst 15552 663 1022 15553 15555
subst 15549 15550 15515 15551 15556
subst 15507 675 15515 15557 15509
subst 15406 15516 15513 15548 15558
subst 15514 15403 15513 15559 15509
+ 804 15512
= 12613 15524
spec 15 804 3139
spec 15562 15512 15563
= 15390 12613
= 15389 1
* 230 10245
* 367 806
= 15568 1
* 5 13997
* 17 5840
= 15571 70
refl 15570
law 15573
subst 15572 13997 10966 15426 15574
* 1022 17
* 6310 1
* 17 822
= 15577 15578
spec 11655 230 11656
spec 15579 17 15580
* 663 17
* 15258 117
= 15583 553
refl 15582
law 15585
subst 15584 663 1022 15553 15586
= 1 15583
* 15258 1
* 367 70
= 15589 15590
spec 15446 5 15447
spec 15591 17 15592
subst 15588 15582 15567 15593 15586
subst 15569 15582 15576 15587 15594
subst 15569 15576 15570 15581 15595
subst 15569 15570 15512 15575 15596
= 15389 822
refl 15396
law 15599
subst 15598 69 10245 11826 15600
subst 15566 15567 15512 15597 15601
refl 15397
law 15603
subst 15565 15396 15512 15602 15604
subst 15402 15561 15513 15564 15605
subst 15402 15513 15403 15560 15606
subst 15402 15403 15399 15511 15607
mp 15400 15401 15608
intro 15609
mp 15394 15395 15610
intro 15611
mp 15388 3139 15612
intro 15613
gen 15614
mp 679 3139 15615
intro 15616
dne 15617
mp 15379 3139 15618
intro 15619
gen 15620
mp 682 3139 15621
intro 15622
dne 15623
intro 15624
gen 15625
gen 15626
gen 15627
gen 15628
mp 819 15370 15629
intro 15630
+ 840 15389
= 15632 15172
imp 15633 89
all 15634
imp 15635 89
spec 15187 69 3139
+ 151 15396
+ 790 15398
= 15638 15639
spec 15634 70 3139
= 15632 1
* 675 17
* 15404 117
= 15644 1
* 676 17
* 14532 117
= 15647 1
+ 5092 15412
= 1 15649
= 15649 1
+ 1 15412
= 15649 15652
refl 15639
law 15654
subst 15653 790 806 10625 15655
subst 15651 15399 15416 15461 15656
subst 15651 15416 15411 15417 15657
subst 15650 15639 15411 15658 15655
* 9935 17
* 9939 117
= 15661 1
+ 15430 790
* 368 117
+ 15664 5092
= 15665 1
+ 15410 790
* 5 6474
+ 15668 5092
+ 15668 1
= 15669 15670
refl 15667
law 15672
subst 15671 790 806 10625 15673
+ 1 5092
= 15665 15675
= 15664 1
subst 15677 15423 15410 15429 15435
refl 15663
law 15679
subst 15676 15430 15410 15678 15680
subst 15666 15667 15411 15674 15681
* 9939 1
+ 15431 691
= 15683 15684
* 9526 1
* 9525 1
+ 15687 59
= 15686 15688
all 15689
spec 80 4828 3139
spec 15690 117 15691
spec 15685 17 15692
subst 15662 15663 15411 15682 15693
= 15647 553
refl 15646
law 15696
subst 15695 676 9935 15501 15697
subst 15648 15660 15411 15694 15698
subst 15648 15411 15639 15659 15699
= 15644 553
refl 15643
law 15702
subst 15701 675 676 3139 15703
subst 15645 15646 15639 15700 15704
= 1 15644
* 15515 17
* 15517 117
= 15708 1
+ 15576 151
* 6310 117
+ 15711 840
= 15712 1
+ 15512 151
* 17 6474
+ 15715 840
+ 15715 1
= 15716 15717
refl 15714
law 15719
subst 15718 151 804 4972 15720
= 15712 4976
= 15711 1
subst 15723 15570 15512 15575 15581
refl 15710
law 15725
subst 15722 15576 15512 15724 15726
subst 15713 15714 15513 15721 15727
* 15517 1
+ 15577 666
= 15729 15730
* 10030 1
* 6502 1
+ 15733 59
= 15732 15734
all 15735
spec 80 1022 3139
spec 15736 132 15737
spec 15731 17 15738
subst 15709 15710 15513 15728 15739
subst 15701 675 15515 15557 15703
subst 15645 15707 15513 15740 15741
subst 15706 15643 15513 15742 15703
+ 1 15389
= 15632 15744
refl 15638
law 15746
subst 15745 151 804 4972 15747
subst 15642 15397 15561 15605 15748
subst 15642 15561 15513 15564 15749
subst 15642 15513 15643 15743 15750
subst 15642 15643 15639 15705 15751
mp 15640 15641 15752
intro 15753
mp 15636 15637 15754
intro 15755
mp 15189 3139 15756
intro 15757
gen 15758
mp 679 3139 15759
intro 15760
dne 15761
mp 15179 3139 15762
intro 15763
gen 15764
mp 682 3139 15765
intro 15766
dne 15767
intro 15768
gen 15769
gen 15770
gen 15771
gen 15772
mp 803 15631 15773
intro 15774
+ 117 822
= 821 15776
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
all 15781
imp 15782 89
+ 132 859
= 15249 15784
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
+ 230 857
= 15792 15784
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
all 15797
+ 230 2778
= 15269 15799
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
+ 367 2928
= 14937 15807
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
* 506 138
+ 454 15815
= 15816 15799
imp 15817 89
all 15818
imp 15819 89
spec 15812 140 3139
* 454 140
+ 367 15822
* 454 25
+ 132 15824
= 15823 15825
spec 15818 25 3139
= 15816 1
+ 367 5983
+ 15829 857
* 506 132
+ 454 15831
* 506 17
+ 15832 15833
= 15834 1
+ 230 15277
+ 15836 857
* 506 117
+ 367 15838
+ 15839 15833
= 15840 1
+ 15792 15277
+ 367 15833
+ 15843 15838
= 15844 1
+ 15784 15277
+ 15325 15838
= 15847 1
+ 9525 132
+ 5574 15849
* 506 140
+ 230 15851
= 1 15852
= 15852 1
+ 5574 9525
+ 132 15855
* 117 506
+ 507 15857
+ 230 15858
= 15859 1
+ 132 9525
+ 5574 15861
+ 230 15857
+ 507 15863
+ 507 1
= 15864 15865
spec 4959 9525 4960
refl 15862
law 15868
subst 15866 15861 15849 15867 15869
+ 230 15865
+ 507 1686
= 15871 15872
spec 5760 5574 5761
spec 15873 9525 15874
subst 15860 15862 15850 15870 15875
= 15852 1686
= 15851 1
* 454 42
+ 5 117
* 506 15880
= 15881 1
+ 859 15277
+ 12770 15838
= 15884 1
+ 5574 15277
+ 507 15838
= 15887 15865
= 2778 6895
spec 66 454 3139
spec 15889 17 15890
refl 15886
law 15892
subst 15888 15277 9525 15891 15893
+ 1 15838
= 15884 15895
spec 15889 1 15890
refl 15883
law 15898
subst 15896 859 5574 15897 15899
subst 15885 15886 15855 15894 15900
* 506 8
+ 12770 2778
= 15902 15903
* 565 8
+ 14621 2928
= 15905 15906
all 15907
spec 74 454 3139
spec 15908 1 15909
spec 15904 17 15910
subst 15882 15883 15855 15901 15911
= 15851 2778
spec 4999 1 5000
refl 15824
law 15915
subst 15913 25 42 15914 15916
subst 15878 15879 15855 15912 15917
refl 15825
law 15919
subst 15877 15824 15855 15918 15920
subst 15854 15856 15850 15876 15921
subst 15853 15825 15850 15922 15920
+ 5574 132
+ 15924 9525
+ 507 230
+ 15926 15857
= 15927 1
+ 15926 1
= 15929 15872
* 17 565
+ 15931 5
+ 15932 1
+ 15931 8
= 15933 15934
all 15935
spec 23 5574 3139
spec 15936 132 15937
spec 15930 9525 15938
subst 15928 15862 15850 15870 15939
+ 15924 15277
+ 15926 15838
= 15942 15929
refl 15941
law 15944
subst 15943 15277 9525 15891 15945
= 15847 15895
= 15325 1
+ 132 5574
spec 4959 5574 4960
= 15325 1686
refl 15784
law 15952
subst 15951 859 5574 15897 15953
subst 15948 15949 15924 15950 15954
refl 15846
law 15956
subst 15947 15784 15924 15955 15957
subst 15848 15941 15925 15946 15958
subst 15848 15925 15850 15940 15959
subst 15848 15850 15825 15923 15960
= 15844 15895
refl 15842
law 15963
subst 15962 15792 15784 3139 15964
subst 15845 15846 15825 15961 15965
+ 9525 230
+ 455 15967
= 1 15844
+ 455 230
+ 15970 9525
* 17 506
+ 15972 367
+ 15973 15857
= 15974 1
+ 230 9525
+ 455 15976
+ 367 15857
+ 15972 15978
+ 15972 1
= 15979 15980
spec 9716 9525 9717
refl 15977
law 15983
subst 15981 15976 15967 15982 15984
+ 15973 1
+ 15972 896
= 15986 15987
+ 5916 5
+ 15989 1
+ 5916 8
= 15990 15991
all 15992
spec 23 455 3139
spec 15993 230 15994
spec 15988 9525 15995
subst 15975 15977 15968 15985 15996
+ 15970 15277
+ 15973 15838
= 15999 15986
refl 15998
law 16001
subst 16000 15277 9525 15891 16002
= 15843 1
+ 230 455
spec 9716 455 9717
= 15843 896
spec 15889 5 15890
refl 15792
law 16009
subst 16007 857 455 16008 16010
subst 16004 16005 15970 16006 16011
subst 15962 15792 15970 16012 15964
subst 15845 15998 15971 16003 16013
subst 15845 15971 15968 15997 16014
subst 15969 15842 15968 16015 15964
+ 15967 455
+ 15857 367
+ 16018 15972
= 16019 1
+ 9525 15970
+ 15857 15980
+ 15857 1
+ 15972 16023
= 16022 16024
+ 14927 8
+ 14927 1
+ 5 16027
= 16026 16028
all 16029
spec 34 9525 3139
spec 16030 455 16031
spec 16025 230 16032
+ 9525 16005
+ 367 15972
+ 15857 16035
= 16036 16023
refl 16034
law 16038
subst 16037 16005 15970 16006 16039
+ 16018 1
+ 15857 896
= 16041 16042
+ 14927 5
+ 16044 1
= 16045 16026
all 16046
spec 23 9525 3139
spec 16047 230 16048
spec 16043 455 16049
subst 16020 16034 16021 16040 16050
subst 16020 16021 15968 16033 16051
+ 15967 857
+ 16018 15833
= 16054 16041
refl 16053
law 16056
subst 16055 857 455 16008 16057
+ 1 15833
= 15840 16059
= 15839 1
= 15839 896
refl 15836
law 16063
subst 16062 15277 9525 15891 16064
subst 16061 15976 15967 15982 16065
refl 15837
law 16067
subst 16060 15836 15967 16066 16068
subst 15841 16053 16017 16058 16069
subst 15841 16017 15968 16052 16070
subst 15841 15968 15842 16016 16071
subst 15841 15842 15825 15966 16072
= 15834 16059
refl 15830
law 16075
subst 16074 15829 15836 3139 16076
subst 15835 15837 15825 16073 16077
+ 6502 367
+ 455 16079
= 1 15834
+ 16079 455
* 132 506
+ 16083 454
+ 16084 15972
= 16085 1
+ 455 367
+ 6502 16087
+ 16083 15980
+ 16083 1
+ 15972 16090
= 16089 16091
* 230 565
+ 16093 8
+ 16093 1
+ 5 16095
= 16094 16096
all 16097
spec 34 6502 3139
spec 16098 455 16099
spec 16092 367 16100
+ 367 455
+ 6502 16102
+ 454 15972
+ 16083 16104
= 16105 16090
+ 1 454
= 904 16107
spec 15 367 3139
spec 16108 455 16109
refl 16103
law 16111
subst 16106 16102 16087 16110 16112
+ 16084 1
+ 16083 904
= 16114 16115
+ 16093 5
+ 16117 1
= 16118 16094
all 16119
spec 23 6502 3139
spec 16120 367 16121
spec 16116 455 16122
subst 16086 16103 16088 16113 16123
subst 16086 16088 16080 16101 16124
+ 16079 857
+ 16084 15833
= 16127 16114
refl 16126
law 16129
subst 16128 857 455 16008 16130
= 15832 1
+ 367 6502
spec 16108 6502 16109
= 15832 904
spec 15889 117 15890
refl 15829
law 16137
subst 16135 5983 6502 16136 16138
subst 16132 16133 16079 16134 16139
subst 16074 15829 16079 16140 16076
subst 15835 16126 16082 16131 16141
subst 15835 16082 16080 16125 16142
subst 16081 15830 16080 16143 16076
+ 455 6502
+ 367 16145
+ 15972 16083
+ 454 16147
= 16148 1
+ 455 16133
+ 454 16083
+ 15972 16151
= 16152 15980
refl 16150
law 16154
subst 16153 16133 16079 16134 16155
+ 454 15980
+ 15972 904
= 16157 16158
+ 506 8
+ 5 2411
= 16160 16161
all 16162
spec 34 367 3139
spec 16163 455 16164
spec 16159 6502 16165
subst 16149 16150 16080 16156 16166
= 15816 904
= 15815 1
* 454 15880
* 506 662
= 16171 1
+ 857 5983
+ 15833 15831
= 16174 1
+ 455 5983
+ 15972 15831
= 16177 15980
refl 16176
law 16179
subst 16178 5983 6502 16136 16180
+ 1 15831
= 16174 16182
refl 16173
law 16184
subst 16183 857 455 16008 16185
subst 16175 16176 16145 16181 16186
* 506 25
+ 15833 2778
= 16188 16189
spec 15908 5 15909
spec 16190 117 16191
subst 16172 16173 16145 16187 16192
= 15815 2778
spec 10001 5 10002
refl 15822
law 16196
subst 16194 140 15880 16195 16197
subst 16169 16170 16145 16193 16198
refl 15823
law 16200
subst 16168 15822 16145 16199 16201
subst 15828 16146 16080 16167 16202
subst 15828 16080 15830 16144 16203
subst 15828 15830 15825 16078 16204
mp 15826 15827 16205
intro 16206
mp 15820 15821 16207
intro 16208
mp 15814 3139 16209
intro 16210
gen 16211
mp 15795 3139 16212
intro 16213
dne 16214
mp 15806 3139 16215
intro 16216
gen 16217
mp 15798 3139 16218
intro 16219
dne 16220
mp 15791 3139 16221
intro 16222
gen 16223
mp 679 3139 16224
intro 16225
dne 16226
mp 15783 3139 16227
intro 16228
gen 16229
mp 682 3139 16230
intro 16231
dne 16232
intro 16233
intro 16234
gen 16235
gen 16236
gen 16237
gen 16238
mp 788 15775 16239
intro 16240
+ 5 4715
+ 5 70
= 16242 16243
imp 16244 89
all 16245
imp 16246 89
spec 762 0 3139
+ 1 14725
= 16249 16249
spec 16245 0 3139
refl 16249
law 16252
mp 16250 16251 16253
intro 16254
mp 16247 16248 16255
intro 16256
gen 16257
gen 16258
mp 766 16241 16259
intro 16260
imp 122 89
mp 743 3139 3139
intro 16263
intro 16264
mp 745 3139 16265
intro 16266
dne 16267
imp 13798 1135
spec 211 17 3139
spec 16269 5 16270
mp 16262 16271 3139
mp 742 16268 16272
subst 4679 1 0 16273 4699
subst 2226 0 1 16274 14514
mp 750 3139 16275
intro 16276
+ 138 666
= 675 16278
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
imp 16285 750
imp 750 16285
imp 16287 89
imp 16286 16288
+ 7726 822
= 821 16290
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 16297 2226
imp 2226 16297
imp 16299 89
imp 16298 16300
imp 16301 89
+ 721 859
= 858 16303
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 16310 2316
imp 2316 16310
imp 16312 89
imp 16311 16313
imp 16314 89
all 16315
spec 736 117 3139
spec 16316 17 16317
spec 16302 1 16318
mp 16286 3139 3139
intro 16320
intro 16321
mp 16289 16319 16322
intro 16323
dne 16324
= 1 140
mp 738 3139 3139
intro 16327
intro 16328
mp 745 3139 16329
intro 16330
dne 16331
mp 122 16332 3139
refl 25
law 16334
subst 16326 25 5 16333 16335
subst 14561 5 25 16336 3139
mp 16285 16325 16337
mp 750 3139 16338
intro 16339
mp 16262 16277 16340
intro 16341
dne 16342
intro 16343
gen 16344
intro 16345
gen 16346
gen 16347
gen 16348
mp 756 16261 16349
intro 16350
+ 0 691
= 700 16352
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
all 16357
imp 16358 89
+ 17 663
+ 0 666
= 16360 16361
imp 16362 89
all 16363
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
imp 16368 750
spec 660 17 3139
spec 16369 1 16370
+ 721 689
+ 5007 691
= 16372 16373
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
+ 665 663
+ 5005 666
= 16381 16382
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
all 16387
imp 16388 89
= 767 16361
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
imp 16389 16396
+ 662 820
+ 665 822
= 16398 16399
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
= 14532 15776
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
imp 16406 16413
all 16414
+ 662 857
+ 665 859
= 16416 16417
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
all 16422
imp 16423 89
imp 16424 15314
all 16425
all 16426
spec 687 17 3139
spec 16427 1 16428
spec 16415 0 16429
spec 16397 5 16430
+ 1691 663
= 16432 768
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
all 16437
imp 16438 89
= 1 5005
refl 12164
law 16441
subst 16440 12164 5 12168 16442
= 16360 14524
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 782 16450
= 14562 15776
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
all 16456
imp 16457 89
imp 839 16458
all 16459
spec 711 17 3139
spec 16460 5 16461
spec 16451 8 16462
mp 729 16463 3139
subst 16450 8 8 14760 16464
subst 16439 5 12164 16443 16465
mp 16380 16431 16466
mp 16359 16371 16467
intro 16468
mp 730 3139 16469
= 16372 701
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
+ 1691 666
= 16360 16478
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
imp 16439 16485
spec 16460 8 16461
spec 16486 5 16487
+ 9785 666
= 16360 16489
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
imp 16396 16389
imp 16413 16406
all 16498
imp 15314 16424
all 16500
all 16501
spec 716 17 3139
spec 16502 1 16503
spec 16499 0 16504
spec 16497 5 16505
imp 750 16368
spec 719 17 3139
spec 16507 1 16508
mp 635 16509 3139
mp 16359 16506 16510
subst 16496 8 8 14760 16511
subst 16439 12164 5 12168 16512
mp 16477 16488 16513
intro 16514
mp 731 16470 16515
intro 16516
gen 16517
gen 16518
gen 16519
mp 737 16351 16520
intro 16521
= 690 16352
imp 16523 89
all 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
+ 17 4716
= 16530 647
imp 16531 89
all 16532
imp 16533 89
spec 16527 0 3139
+ 0 70
= 16242 16536
spec 16532 1 3139
= 16530 1
= 153 1
+ 0 153
= 1 16541
= 16541 1
+ 0 6472
spec 3 6472 3139
= 16541 2
refl 16536
law 16547
subst 16546 70 6472 11679 16548
subst 16543 16544 6472 16545 16549
subst 16542 16536 6472 16550 16548
subst 16540 6472 16536 16551 11679
= 1 153
refl 70
law 16554
subst 16553 70 5 3139 16555
subst 6110 70 16536 16552 16556
= 16530 25
refl 16242
law 16559
subst 16558 4715 0 4719 16560
subst 16539 12164 5 12168 16561
subst 16539 5 16536 16557 16562
mp 16537 16538 16563
intro 16564
mp 16534 16535 16565
intro 16566
mp 16529 3139 16567
intro 16568
gen 16569
mp 657 3139 16570
intro 16571
dne 16572
intro 16573
gen 16574
gen 16575
mp 720 16522 16576
intro 16577
+ 5772 820
+ 117 132
+ 16580 822
= 16579 16581
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
+ 132 367
+ 16589 857
+ 132 230
+ 16591 859
= 16590 16592
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
all 16597
imp 16598 89
+ 5772 15258
= 16600 16581
imp 16601 89
all 16602
imp 16603 89
spec 16597 5 3139
spec 16602 1 3139
= 16600 1
+ 17 675
+ 117 15404
= 16609 1
+ 17 676
+ 117 14532
= 16612 1
+ 4828 665
+ 16580 820
= 1 16615
= 16615 1
+ 665 4828
+ 16580 368
= 16619 1
+ 17 9935
+ 117 9484
+ 368 118
= 16622 16623
spec 5782 4828 5783
spec 16624 117 16625
+ 17 9996
+ 117 9998
= 16628 118
refl 16627
law 16630
subst 16629 9996 9935 10003 16631
+ 16580 1
+ 117 133
= 16633 16634
spec 5801 117 5802
spec 16635 4828 16636
subst 16620 16627 16621 16632 16637
subst 16620 16621 16614 16626 16638
= 16615 16633
refl 667
law 16641
subst 16640 666 4828 10085 16642
subst 16617 16618 16614 16639 16643
subst 16616 667 16614 16644 16642
= 16612 118
refl 16611
law 16647
subst 16646 676 9935 15501 16648
subst 16613 16621 16614 16626 16649
subst 16613 16614 667 16645 16650
= 16609 118
refl 16608
law 16653
subst 16652 675 676 3139 16654
subst 16610 16611 667 16651 16655
+ 1022 662
= 1 16609
+ 17 15515
+ 117 9493
+ 6310 118
= 16660 16661
spec 5782 1022 5783
spec 16662 132 16663
subst 16652 675 15515 15557 16654
subst 16610 16659 16657 16664 16665
subst 16658 16608 16657 16666 16654
+ 662 1022
+ 5772 6310
= 16669 1
+ 17 15550
+ 230 6310
+ 117 16672
= 16673 118
refl 16671
law 16675
subst 16674 15550 15515 15551 16676
spec 5797 1022 5803
subst 16670 16671 16659 16677 16678
subst 16670 16659 16657 16664 16679
= 16600 5795
refl 664
law 16682
subst 16681 663 1022 15553 16683
subst 16607 16668 16657 16680 16684
subst 16607 16657 16608 16667 16685
subst 16607 16608 667 16656 16686
mp 668 16606 16687
intro 16688
mp 16604 16605 16689
intro 16690
mp 16599 3139 16691
intro 16692
gen 16693
mp 679 3139 16694
intro 16695
dne 16696
mp 16588 3139 16697
intro 16698
gen 16699
mp 682 3139 16700
intro 16701
dne 16702
intro 16703
gen 16704
gen 16705
gen 16706
gen 16707
mp 717 16578 16708
intro 16709
= 14532 14563
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
all 16715
imp 16716 89
spec 16715 1 3139
= 692 690
spec 14526 5 3139
+ 132 13997
= 1 16721
refl 690
law 16723
subst 16722 690 692 3139 16724
mp 16719 16720 16725
intro 16726
mp 14528 16718 16727
intro 16728
mp 16717 3139 16729
intro 16730
gen 16731
mp 695 3139 16732
intro 16733
dne 16734
mp 14531 3139 16735
intro 16736
gen 16737
mp 698 3139 16738
intro 16739
dne 16740
intro 16741
gen 16742
gen 16743
gen 16744
mp 712 16710 16745
intro 16746
= 15404 823
imp 16748 89
all 16749
imp 16750 89
spec 15255 5 3139
spec 16749 1 3139
= 16608 16611
+ 1 15404
+ 1 14532
= 16755 16756
= 15404 14532
imp 16757 16758
+ 1 15829
= 16760 13
= 15829 5
imp 16761 16762
all 16763
spec 46 675 3139
spec 16764 676 16765
spec 16759 17 16766
= 1 16612
subst 16768 16611 16614 16650 16648
subst 16617 16614 16611 16769 16644
subst 16607 667 16611 16770 3139
= 1 16600
subst 16772 664 16657 16685 16683
subst 16610 16657 664 16773 16666
subst 16610 664 16611 16771 16774
mp 16754 16767 16775
mp 677 16753 16776
intro 16777
mp 16751 16752 16778
intro 16779
mp 15257 3139 16780
intro 16781
gen 16782
mp 670 3139 16783
intro 16784
dne 16785
mp 830 3139 16786
intro 16787
gen 16788
mp 673 3139 16789
intro 16790
dne 16791
intro 16792
gen 16793
gen 16794
gen 16795
gen 16796
mp 688 16747 16797
intro 16798
+ 117 151
= 691 16800
imp 16801 89
all 16802
imp 16803 89
= 691 151
imp 16805 89
all 16806
imp 16807 89
= 666 5798
imp 16809 89
all 16810
imp 16811 89
= 666 132
imp 16813 89
all 16814
imp 16815 89
imp 16812 16816
imp 2226 16817
= 822 18
imp 16819 89
all 16820
imp 16821 89
= 822 17
imp 16823 89
all 16824
imp 16825 89
imp 16822 16826
imp 2316 16827
all 16828
spec 644 117 3139
spec 16829 17 16830
spec 16818 153 16831
= 153 153
spec 16806 5 3139
refl 153
law 16835
mp 16833 16834 16836
intro 16837
mp 16808 16832 16838
= 623 646
spec 16802 1 3139
= 689 1
= 1 16800
refl 646
law 16844
subst 16843 646 647 3139 16845
+ 0 689
= 1 16847
= 16847 1
+ 0 553
spec 3 553 3139
= 16847 2
refl 647
law 16853
subst 16852 623 553 5686 16854
subst 16849 16850 553 16851 16855
subst 16848 647 553 16856 16854
subst 16842 553 647 16857 5686
subst 16842 647 646 16846 16858
mp 16840 16841 16859
intro 16860
mp 16804 16839 16861
mp 1602 3139 16862
intro 16863
gen 16864
mp 650 3139 16865
intro 16866
dne 16867
mp 627 3139 16868
intro 16869
gen 16870
mp 653 3139 16871
intro 16872
dne 16873
intro 16874
gen 16875
gen 16876
mp 661 16799 16877
intro 16878
= 623 9567
imp 16880 89
all 16881
imp 16882 89
= 691 17
imp 16884 89
all 16885
imp 16886 89
= 691 18
imp 16888 89
all 16889
imp 16890 89
imp 16891 750
imp 16887 16892
= 666 18
imp 16894 89
all 16895
imp 16896 89
imp 16897 2226
imp 3301 16898
all 16899
spec 639 17 3139
spec 16900 1 16901
spec 16893 5 16902
mp 635 16903 3139
subst 750 8 13 9813 3139
mp 16883 16904 16905
intro 16906
intro 16907
gen 16908
gen 16909
gen 16910
mp 645 16879 16911
intro 16912
= 691 721
imp 16914 89
all 16915
= 666 117
imp 16917 89
all 16918
imp 16919 89
+ 1691 1
= 16921 132
imp 16922 89
all 16923
imp 16924 89
subst 6312 17 0 3139 6320
spec 92 132 3139
subst 2316 0 17 16926 16927
intro 16928
= 118 0
imp 16930 89
all 16931
imp 16932 89
spec 621 17 3139
+ 0 132
= 16633 16935
imp 16936 89
all 16937
imp 16938 89
+ 0 5
= 5799 16940
imp 16941 89
all 16942
imp 16943 89
= 133 0
imp 16945 89
all 16946
imp 16947 89
imp 16944 16948
+ 1223 1
= 16950 18
imp 16951 89
all 16952
imp 16953 89
imp 16954 8036
all 16955
spec 171 17 3139
spec 16956 0 16957
spec 16949 117 16958
= 16921 16935
imp 16960 89
all 16961
imp 16962 89
= 16633 1691
imp 16964 89
all 16965
imp 16966 89
+ 16591 1
= 16968 3367
imp 16969 89
all 16970
imp 16971 89
+ 3367 1
= 16973 5
imp 16974 89
all 16975
imp 16976 89
= 16968 5
imp 16978 89
all 16979
imp 16980 89
imp 16977 16981
imp 16972 16982
+ 0 117
+ 230 367
+ 16985 1
= 16986 17
imp 16987 89
all 16988
imp 16989 89
= 16986 5
imp 16991 89
all 16992
imp 16993 89
imp 113 16994
imp 16990 16995
all 16996
spec 130 665 3139
spec 16997 721 16998
spec 16983 16984 16999
= 665 721
= 16580 1
imp 17002 16981
spec 115 665 3139
spec 17003 721 17004
= 1 1691
spec 10001 17 10002
refl 721
law 17008
subst 17006 721 665 17007 17009
mp 17001 17005 17010
mp 16967 17000 17011
= 133 16935
imp 17013 89
all 17014
imp 17015 89
= 16973 230
imp 17017 89
all 17018
imp 17019 89
imp 7779 16977
imp 17020 17021
+ 3378 1
= 17023 17
imp 17024 89
all 17025
imp 17026 89
= 17023 5
imp 17028 89
all 17029
imp 17030 89
imp 113 17031
imp 17027 17032
all 17033
spec 130 721 3139
spec 17034 117 17035
spec 17022 16984 17036
mp 16925 17037 3139
= 117 16984
spec 9105 16984 9106
= 1 16935
spec 3 117 3139
refl 16984
law 17043
subst 17041 16984 117 17042 17044
mp 17039 17040 17045
mp 17016 17038 17046
mp 16963 17012 17047
mp 16939 16959 17048
mp 16933 16934 17049
mp 1905 16929 17050
intro 17051
+ 663 1
= 17053 132
imp 17054 89
all 17055
imp 17056 89
= 16921 663
imp 17058 89
all 17059
imp 17060 89
= 16973 15258
imp 17062 89
all 17063
imp 17064 89
+ 15258 1
= 17066 5
imp 17067 89
all 17068
imp 17069 89
imp 17070 16977
imp 17065 17071
spec 17034 691 17035
spec 17072 117 17073
= 721 691
= 1691 1
imp 17076 16977
spec 115 721 3139
spec 17077 691 17078
= 1 663
refl 691
law 17081
subst 17080 691 721 3139 17082
mp 17075 17079 17083
mp 17061 17074 17084
= 13998 132
imp 17086 89
all 17087
imp 17088 89
= 17053 13997
imp 17090 89
all 17091
imp 17092 89
= 17066 5840
imp 17094 89
all 17095
imp 17096 89
+ 5840 1
= 17098 5
imp 17099 89
all 17100
imp 17101 89
imp 17102 17070
imp 17097 17103
+ 5983 1
= 17105 17
imp 17106 89
all 17107
imp 17108 89
= 17105 5
imp 17110 89
all 17111
imp 17112 89
imp 113 17113
imp 17109 17114
all 17115
spec 130 691 3139
spec 17116 689 17117
spec 17104 117 17118
= 1686 230
imp 17120 89
all 17121
imp 17122 89
= 896 367
imp 17124 89
all 17125
imp 17126 89
= 17066 820
imp 17128 89
all 17129
imp 17130 89
imp 113 17131
imp 17127 17132
= 904 454
imp 17134 89
all 17135
imp 17136 89
+ 15277 1
= 17138 857
imp 17139 89
all 17140
imp 17141 89
imp 113 17142
imp 17137 17143
all 17144
= 2411 117
imp 17146 89
all 17147
imp 17148 89
+ 15833 1
= 17150 153
imp 17151 89
all 17152
imp 17153 89
imp 113 17154
imp 17149 17155
all 17156
all 17157
spec 162 132 3139
spec 17158 132 17159
spec 17145 1 17160
spec 17133 5 17161
spec 97 132 3139
mp 17123 17162 17163
imp 1099 1091
spec 211 5 3139
spec 17165 1 17166
mp 205 17167 3139
mp 209 17164 17168
mp 17093 17119 17169
= 689 117
= 13997 1
imp 17172 17102
spec 115 689 3139
spec 17173 117 17174
mp 17171 17175 3139
mp 17089 17170 17176
mp 17057 17085 17177
mp 16925 17052 17178
mp 16920 3139 17179
intro 17180
= 822 132
imp 17182 89
all 17183
imp 17184 89
spec 17183 1 3139
= 14524 1691
= 10089 9561
= 820 132
imp 17188 17189
+ 1 15277
= 17191 13
= 15277 5
imp 17192 17193
all 17194
spec 46 666 3139
spec 17195 117 17196
spec 17190 132 17197
= 821 1
+ 13997 666
+ 5840 820
= 17201 1
* 230 25
* 367 140
= 17204 1
= 17204 822
refl 17203
law 17207
subst 17206 25 5 3139 17208
subst 17205 663 1691 3139 17209
= 1 17204
* 367 118
+ 5840 822
= 17212 17213
* 454 8
+ 857 859
= 17215 17216
all 17217
spec 74 230 3139
spec 17218 17 17219
spec 17214 1 17220
subst 17211 17203 17200 17221 17208
subst 17202 17203 1691 17210 17222
= 821 10089
= 1 5840
refl 13997
law 17226
subst 17225 13997 132 3139 17227
refl 14524
law 17229
subst 17224 132 13997 17228 17230
subst 17199 17200 1691 17223 17231
mp 17187 17198 17232
mp 16917 17186 17233
intro 17234
mp 17185 3139 17235
intro 17236
gen 17237
mp 112 3139 17238
intro 17239
dne 17240
mp 16920 3139 17241
intro 17242
mp 205 17181 17243
intro 17244
dne 17245
mp 16920 3139 17246
intro 17247
gen 17248
mp 16916 3139 17249
intro 17250
dne 17251
mp 16887 3139 17252
intro 17253
gen 17254
mp 626 3139 17255
intro 17256
dne 17257
intro 17258
intro 17259
gen 17260
gen 17261
gen 17262
mp 640 16913 17263
intro 17264
spec 219 1 3139
spec 218 0 17266
mp 620 17267 3139
mp 102 17268 11206
intro 17269
gen 17270
mp 622 17265 17271
intro 17272
imp 4763 113
imp 14795 17274
all 17275
all 17276
imp 612 17277
all 17278
imp 4693 113
imp 14812 17280
all 17281
all 17282
ind 612
spec 13971 1 13972
refl 51
law 17286
subst 14156 51 1 6115 17287
subst 4679 51 5 14820 17288
mp 109 17285 17289
intro 17290
intro 17291
gen 17292
gen 17293
mp 17283 17284 17294
+ 9525 1
= 17296 117
imp 17297 89
all 17298
imp 17299 89
= 133 9525
imp 17301 89
all 17302
imp 17303 89
= 1686 15857
imp 17305 89
all 17306
imp 17307 89
= 16023 5
imp 17309 89
all 17310
imp 17311 89
imp 17312 7779
imp 17308 17313
spec 9100 368 9101
spec 17314 17 17315
= 117 368
spec 9105 368 9106
mp 17317 17318 3139
mp 17304 17316 17319
= 9484 117
imp 17321 89
all 17322
imp 17323 89
= 17296 368
imp 17325 89
all 17326
imp 17327 89
= 16023 9525
imp 17329 89
all 17330
imp 17331 89
= 17296 5
imp 17333 89
all 17334
imp 17335 89
imp 17336 17312
imp 17332 17337
= 16027 17
imp 17339 89
all 17340
imp 17341 89
= 16027 5
imp 17343 89
all 17344
imp 17345 89
imp 113 17346
imp 17342 17347
all 17348
spec 130 368 3139
spec 17349 4828 17350
spec 17338 17 17351
= 16023 69
imp 17353 89
all 17354
imp 17355 89
imp 7818 17356
imp 122 17357
spec 14006 1 14007
spec 160 367 17359
spec 17358 230 17360
imp 5082 126
imp 15097 17362
spec 14422 5 3139
spec 17363 1 17364
mp 15086 17365 3139
mp 6188 17366 3139
mp 113 17361 17367
mp 908 17368 3139
mp 17328 17352 17369
= 4828 17
= 368 1
imp 17372 17336
spec 115 4828 3139
spec 17373 17 17374
mp 17371 17375 14936
mp 17324 17370 17376
mp 17300 17320 17377
intro 17378
mp 6234 17379 6318
intro 17380
mp 6188 17381 6420
intro 17382
mp 6237 17383 3139
mp 137 3139 17384
intro 17385
gen 17386
mp 6239 6307 17387
intro 17388
dne 17389
intro 17390
mp 6234 17391 15133
intro 17392
mp 14858 17393 15141
intro 17394
mp 14860 17395 3139
mp 122 3139 17396
intro 17397
gen 17398
mp 14862 14896 17399
intro 17400
dne 17401
intro 17402
intro 17403
gen 17404
gen 17405
intro 17406
gen 17407
mp 17279 17295 17408
intro 17409
gen 17410
gen 17411
mp 616 17273 17412
intro 17413
imp 6129 89
= 117 4828
imp 17416 89
imp 6188 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
s 12795
= 7 17423
imp 17424 89
all 17425
imp 17426 89
* 1 17423
+ 17428 5
= 117 17429
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
imp 17427 17434
imp 17435 89
imp 17436 89
all 17437
imp 6745 89
all 17439
imp 17440 89
all 17441
spec 447 5 3139
spec 17442 1 17443
spec 445 117 17444
= 132 5551
imp 17446 89
imp 5082 17447
imp 17448 89
imp 17449 89
all 17450
imp 17451 89
spec 17450 1 3139
= 132 355
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
imp 353 17458
imp 17459 89
= 367 290
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
imp 288 17465
imp 17466 89
= 367 573
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
imp 572 17472
imp 17473 89
imp 17467 17474
imp 3560 17475
all 17476
all 17477
= 174 3565
imp 17479 89
all 17480
imp 17481 89
+ 3570 17
= 132 17483
imp 17484 89
all 17485
imp 17486 89
imp 17487 89
imp 17482 17488
imp 17489 89
imp 17490 89
imp 17478 17491
imp 17492 89
imp 17493 89
imp 17460 17494
imp 17495 89
imp 17496 89
all 17497
imp 17498 89
spec 6186 17 3139
= 347 6814
imp 17501 89
all 17502
imp 17503 89
+ 6819 51
= 117 17505
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
imp 17504 17510
imp 17511 89
* 371 132
s 17513
= 509 17514
imp 17515 89
all 17516
imp 17517 89
* 1 17514
+ 17519 507
= 230 17520
imp 17521 89
all 17522
imp 17523 89
imp 17524 89
imp 17518 17525
imp 17526 89
imp 1416 17527
imp 505 17528
all 17529
all 17530
imp 17531 17437
imp 17532 89
imp 17533 89
imp 17512 17534
imp 17535 89
spec 17497 5 3139
mp 17512 3139 3139
= 391 1628
imp 17539 89
all 17540
imp 17541 89
* 3179 230
s 17543
= 568 17544
imp 17545 89
all 17546
imp 17547 89
* 1 17544
+ 17549 566
= 367 17550
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
imp 17548 17555
imp 17556 89
imp 7571 17557
imp 17542 17558
* 371 367
s 17560
= 970 17561
imp 17562 89
all 17563
imp 17564 89
* 1 17561
+ 17566 968
= 454 17567
imp 17568 89
all 17569
imp 17570 89
imp 17571 89
imp 17565 17572
imp 17573 89
imp 1274 17574
imp 6267 17575
all 17576
spec 17577 5 3139
spec 17559 1 17578
imp 7818 6904
imp 8078 17580
spec 8297 367 8298
spec 17581 449 17582
mp 505 17583 3139
mp 14469 17584 14494
mp 4732 17579 17585
mp 1416 17586 3139
intro 17587
intro 17588
gen 17589
gen 17590
mp 17531 3139 17591
mp 17436 17592 3139
intro 17593
mp 17533 17538 17594
intro 17595
mp 17536 17537 17596
intro 17597
mp 17499 17500 17598
intro 17599
mp 6188 3139 17600
* 4736 17
s 17602
= 370 17603
imp 17604 89
all 17605
imp 17606 89
* 1 17603
+ 17608 368
= 117 17609
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
imp 17607 17614
imp 17615 89
= 229 17603
imp 17617 89
all 17618
imp 17619 89
+ 17608 132
= 117 17621
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
imp 17620 17626
imp 17627 89
* 6137 117
s 17629
= 938 17630
imp 17631 89
all 17632
imp 17633 89
* 1 17630
+ 17635 230
= 132 17636
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
imp 17634 17641
imp 17642 89
= 7 17630
imp 17644 89
all 17645
imp 17646 89
+ 17635 5
= 132 17648
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
imp 17647 17653
imp 17654 89
imp 17655 6309
imp 17643 17656
* 6271 132
s 17658
= 174 17659
imp 17660 89
all 17661
imp 17662 89
* 1 17659
+ 17664 17
= 230 17665
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
imp 17663 17670
imp 17671 89
= 7 17659
imp 17673 89
all 17674
imp 17675 89
+ 17664 5
= 230 17677
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
imp 17676 17682
imp 17683 89
imp 17684 109
imp 17672 17685
all 17686
imp 7571 109
imp 7559 17688
all 17689
all 17690
= 454 319
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
imp 317 17696
imp 17697 89
= 454 331
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
imp 330 17703
imp 17704 89
imp 17705 109
imp 17698 17706
all 17707
all 17708
all 17709
spec 344 17 3139
spec 17710 5 17711
spec 17691 228 17712
spec 17687 117 17713
spec 17657 4828 17714
mp 17628 17715 3139
= 938 231
imp 17717 89
all 17718
imp 17719 89
= 1948 449
imp 17721 89
all 17722
imp 17723 89
* 449 117
s 17725
= 7 17726
imp 17727 89
all 17728
imp 17729 89
* 1 17726
+ 17731 5
= 132 17732
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
imp 17730 17737
imp 17738 89
= 457 17630
imp 17740 89
all 17741
imp 17742 89
+ 17635 455
= 132 17744
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
imp 17743 17749
imp 17750 89
imp 17739 17751
imp 17724 17752
imp 4732 17528
all 17754
spec 17755 132 3139
spec 17753 1 17756
spec 97 228 3139
mp 17720 17757 17758
mp 17436 17759 3139
mp 17616 17716 17760
mp 17416 17601 17761
intro 17762
mp 17419 17453 17763
intro 17764
mp 17452 3139 17765
intro 17766
gen 17767
mp 17438 17445 17768
intro 17769
dne 17770
intro 17771
mp 489 3139 3139
intro 17773
intro 17774
mp 491 3139 17775
intro 17776
dne 17777
mp 489 17772 17778
intro 17779
mp 473 3139 3139
intro 17781
intro 17782
mp 491 3139 17783
intro 17784
dne 17785
mp 473 17780 17786
intro 17787
mp 492 3139 3139
intro 17789
intro 17790
mp 494 3139 17791
intro 17792
dne 17793
mp 492 17788 17794
intro 17795
mp 494 3139 7461
intro 17797
dne 17798
mp 362 17796 17799
intro 17800
mp 495 17801 3139
mp 17422 3139 17802
intro 17803
gen 17804
mp 497 3139 17805
intro 17806
dne 17807
mp 17415 3139 17808
intro 17809
gen 17810
mp 500 3139 17811
intro 17812
dne 17813
intro 17814
gen 17815
gen 17816
gen 17817
mp 564 17414 17818
intro 17819
imp 306 89
all 17821
+ 1218 5
= 17823 17
imp 17824 89
all 17825
imp 17826 89
imp 17827 89
imp 330 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
* 198 5
spec 436 17834 3139
spec 17833 17 17835
imp 338 89
all 17837
imp 17838 89
spec 17837 1 3139
= 17823 230
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
imp 330 17845
imp 17846 89
imp 17847 338
* 1144 1
+ 17849 5
= 17850 367
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
imp 6606 17855
imp 17856 89
imp 17857 6615
all 17858
= 299 454
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
imp 288 17864
imp 17865 89
= 454 290
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
imp 288 17871
imp 17872 89
imp 17866 17873
all 17874
all 17875
spec 441 117 3139
spec 17876 17 17877
spec 17859 5 17878
spec 17848 1 17879
mp 306 17880 3139
mp 297 17840 17881
intro 17882
mp 17839 3139 17883
intro 17884
gen 17885
mp 17822 17836 17886
intro 17887
dne 17888
gen 17889
gen 17890
gen 17891
mp 448 17820 17892
intro 17893
mp 288 3139 3139
intro 17895
intro 17896
mp 305 3139 17897
intro 17898
dne 17899
mp 288 3139 17900
mp 303 3139 3139
intro 17902
intro 17903
mp 305 3139 17904
intro 17905
dne 17906
spec 321 1 3139
= 230 1
+ 9014 17
= 17910 42
= 1218 318
spec 66 284 3139
spec 17912 1 17913
refl 299
law 17915
subst 17911 298 289 17914 17916
= 1 17910
subst 17918 299 132 3139 17916
subst 17909 299 290 17917 17919
mp 291 17908 17920
intro 17921
mp 323 3139 17922
intro 17923
gen 17924
mp 302 17907 17925
intro 17926
dne 17927
mp 294 17901 17928
intro 17929
intro 17930
gen 17931
gen 17932
gen 17933
gen 17934
mp 442 17894 17935
intro 17936
= 269 173
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
imp 268 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
imp 435 17947
all 17948
= 7 173
imp 17950 89
all 17951
imp 17952 89
+ 12927 5
= 17954 0
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
imp 17953 17959
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
ind 435
+ 58 0
= 17966 0
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
imp 424 17971
imp 17972 89
spec 17962 0 3139
* 198 0
+ 17975 0
= 17976 0
spec 17968 0 3139
* 6 0
+ 17979 0
= 17980 1
mul0 198
law 17982
add0 17975
law 17984
subst 17981 17975 0 17983 17985
mp 17977 17978 17986
intro 17987
mp 17970 13763 17988
intro 17989
mp 17973 17974 17990
intro 17991
mp 17964 17965 17992
+ 239 5
= 17994 251
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
imp 11224 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
mp 429 3139 3139
intro 18005
intro 18006
mp 431 3139 18007
intro 18008
dne 18009
+ 12336 5
= 18011 228
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
imp 11311 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
= 6 251
imp 18022 89
= 6853 228
imp 18024 89
all 18025
imp 18026 89
+ 239 173
= 18028 251
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
imp 18027 18033
imp 18034 89
spec 18019 6 3139
imp 12159 89
= 6858 5
imp 18038 89
all 18039
imp 18040 89
imp 18037 18041
imp 6904 18042
spec 215 6 3139
spec 18043 251 18044
mp 8242 18045 3139
mp 18023 18046 3139
mp 18027 3139 18047
+ 256 6
= 18049 173
spec 18030 1 3139
+ 236 173
= 18052 1
s 269
+ 236 17
s 18055
= 18056 198
refl 18054
law 18058
subst 18057 269 17 3139 18059
addS 256 5
law 18061
subst 18053 18054 173 18060 18062
mp 18050 18051 18063
intro 18064
mp 18032 18048 18065
intro 18066
mp 18035 18036 18067
intro 18068
mp 18021 3139 18069
intro 18070
+ 239 0
= 18072 251
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
imp 9126 18077
imp 18078 89
spec 18019 0 3139
spec 424 117 3139
mp 9126 3139 18081
* 251 198
+ 18083 0
= 18084 173
spec 18074 198 3139
* 228 6
+ 18087 0
= 18088 1
+ 256 251
+ 236 228
= 18091 1
+ 64 1
+ 64 173
= 18093 18094
= 1 228
subst 13841 6 251 3139 14072
refl 251
law 18098
subst 18096 251 6 18097 18099
+ 58 6
refl 18101
law 18102
subst 18095 6 251 18100 18103
subst 18092 18049 173 18063 18104
mulS 251 1
law 18106
add0 18083
law 18108
subst 18089 18083 18090 18107 18109
subst 18089 18090 173 18105 18110
mp 18085 18086 18111
intro 18112
mp 18076 18082 18113
intro 18114
mp 18079 18080 18115
intro 18116
mp 18021 3139 18117
intro 18118
mp 18023 18071 18119
intro 18120
dne 18121
mp 18021 3139 18122
intro 18123
gen 18124
mp 428 18010 18125
intro 18126
dne 18127
intro 18128
mp 268 3139 3139
intro 18130
intro 18131
mp 431 3139 18132
intro 18133
dne 18134
mp 268 18129 18135
mp 18004 3139 18136
intro 18137
gen 18138
mp 434 3139 18139
intro 18140
dne 18141
intro 18142
gen 18143
mp 17949 17993 18144
gen 18145
mp 437 17937 18146
intro 18147
imp 102 424
spec 180 0 3139
spec 18149 1 18150
mp 102 18151 11206
gen 18152
mp 425 18148 18153
intro 18154
= 5 51
= 17 51
= 229 6814
imp 18158 89
all 18159
imp 18160 89
+ 6819 132
= 117 18162
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
imp 18161 18167
imp 18168 89
imp 6827 14739
imp 18169 18170
= 174 6776
imp 18172 89
all 18173
imp 18174 89
+ 6781 17
= 132 18176
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
imp 18175 18181
imp 18182 89
= 7 6776
imp 18184 89
all 18185
imp 18186 89
+ 6781 5
= 132 18188
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
imp 18187 18193
imp 18194 89
imp 18195 109
imp 18183 18196
all 18197
= 367 319
imp 18199 89
all 18200
imp 18201 89
imp 18202 89
imp 317 18203
imp 18204 89
= 367 331
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
imp 330 18210
imp 18211 89
imp 18212 109
imp 18205 18213
all 18214
all 18215
all 18216
spec 344 5 3139
spec 18217 1 18218
spec 342 0 18219
spec 18198 17 18220
spec 18171 51 18221
mp 403 18222 3139
mp 362 18223 3139
intro 18224
mp 403 3139 3139
intro 18226
intro 18227
mp 405 3139 18228
intro 18229
dne 18230
mp 403 18225 18231
intro 18232
mp 390 3139 3139
intro 18234
intro 18235
mp 405 3139 18236
intro 18237
dne 18238
mp 390 18233 18239
intro 18240
mp 406 3139 3139
intro 18242
intro 18243
mp 408 3139 18244
intro 18245
dne 18246
mp 406 18241 18247
intro 18248
mp 408 3139 7461
intro 18250
dne 18251
mp 362 18249 18252
intro 18253
mp 409 18254 3139
mp 18157 3139 18255
intro 18256
gen 18257
mp 411 3139 18258
intro 18259
dne 18260
mp 18156 3139 18261
intro 18262
gen 18263
mp 414 3139 18264
intro 18265
dne 18266
intro 18267
gen 18268
gen 18269
mp 419 18155 18270
intro 18271
+ 1218 17
= 18273 230
imp 18274 89
all 18275
imp 18276 89
imp 18277 89
imp 317 18278
imp 18279 89
+ 9179 117
= 18281 367
imp 18282 89
all 18283
imp 18284 89
imp 18285 89
imp 8995 18286
imp 18287 89
= 7 8350
imp 18289 89
all 18290
imp 18291 89
+ 9179 5
= 18293 367
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
imp 18292 18298
imp 18299 89
imp 18300 6110
imp 18288 18301
+ 9191 17
= 18303 454
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
imp 8385 18308
imp 18309 89
= 7 8381
imp 18311 89
all 18312
imp 18313 89
+ 9191 5
= 18315 454
imp 18316 89
all 18317
imp 18318 89
imp 18319 89
imp 18314 18320
imp 18321 89
imp 18322 109
imp 18310 18323
all 18324
= 257 506
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
imp 255 18330
imp 18331 89
= 269 506
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
imp 268 18337
imp 18338 89
imp 18339 109
imp 18332 18340
all 18341
all 18342
spec 281 132 3139
spec 18343 283 18344
spec 18325 5 18345
spec 18302 1 18346
+ 8355 5
= 367 18348
imp 18349 89
all 18350
imp 18351 89
imp 18352 89
imp 18292 18353
imp 18354 89
imp 18355 18300
+ 9213 5
= 18357 454
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
imp 1265 18362
imp 18363 89
imp 1274 18364
all 18365
= 506 290
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
imp 288 18371
imp 18372 89
= 299 506
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
imp 288 18378
imp 18379 89
imp 18373 18380
all 18381
all 18382
spec 310 132 3139
spec 18383 117 18384
spec 18366 17 18385
spec 18356 5 18386
mp 326 18387 3139
mp 18280 18347 18388
spec 18356 1 18386
mp 338 18390 3139
mp 17847 18389 18391
intro 18392
intro 18393
gen 18394
gen 18395
gen 18396
gen 18397
gen 18398
mp 345 18272 18399
intro 18400
mp 296 3139 17897
intro 18402
dne 18403
mp 288 3139 18404
spec 18275 1 3139
= 17910 1
subst 18407 290 132 8932 17917
mp 300 18406 18408
intro 18409
mp 18277 3139 18410
intro 18411
gen 18412
mp 293 8922 18413
intro 18414
dne 18415
mp 303 18405 18416
intro 18417
intro 18418
gen 18419
gen 18420
gen 18421
gen 18422
mp 311 18401 18423
intro 18424
imp 241 89
all 18426
= 237 18055
= 9561 4998
= 132 117
imp 18429 18430
= 4958 13
= 230 5
imp 18432 18433
all 18434
spec 46 117 3139
spec 18435 17 18436
spec 18431 236 18437
+ 12795 132
= 18439 1
= 367 1
+ 12336 117
+ 12795 117
= 18442 18443
imp 1091 6110
imp 126 18445
spec 219 5 3139
spec 18446 1 18447
= 391 231
imp 18449 89
all 18450
imp 18451 89
= 229 449
imp 18453 89
all 18454
imp 18455 89
+ 526 117
= 18457 367
+ 12336 132
= 18459 367
imp 18460 209
imp 18458 18461
imp 18456 18462
= 938 939
imp 18464 89
all 18465
imp 18466 89
+ 3564 132
= 18468 454
* 449 1
+ 18470 230
= 18471 454
imp 18472 209
imp 18469 18473
imp 18467 18474
all 18475
= 1948 1628
imp 18477 89
all 18478
imp 18479 89
+ 940 230
= 18481 506
* 939 1
+ 18483 17
= 18484 506
imp 18485 209
imp 18482 18486
imp 18480 18487
all 18488
all 18489
= 229 1917
imp 18491 89
all 18492
imp 18493 89
+ 1844 117
= 18495 565
* 1628 1
+ 18497 17
= 18498 565
imp 18499 209
imp 18496 18500
imp 18494 18501
all 18502
all 18503
all 18504
= 237 967
= 240 967
imp 18507 209
imp 18506 18508
imp 235 18509
all 18510
all 18511
all 18512
all 18513
spec 249 230 3139
spec 18514 132 18515
spec 18505 17 18516
spec 18490 117 18517
spec 18476 1 18518
spec 18463 5 18519
mp 18452 18520 3139
mp 241 18521 3139
mp 238 18522 3139
mp 113 18448 18523
= 938 449
imp 18525 89
all 18526
imp 18527 89
= 18439 367
= 18442 367
imp 18530 1091
imp 18529 18531
imp 18528 18532
= 1948 939
imp 18534 89
all 18535
imp 18536 89
+ 3564 230
= 18538 454
+ 18470 132
= 18540 454
imp 18541 209
imp 18539 18542
imp 18537 18543
all 18544
= 1661 1628
imp 18546 89
all 18547
imp 18548 89
+ 940 367
= 18550 506
imp 18551 18486
imp 18549 18552
all 18553
all 18554
spec 18505 117 18516
spec 18555 17 18556
spec 18545 5 18557
spec 18533 1 18558
mp 235 18559 3139
mp 238 18560 3139
mp 241 18561 3139
mp 209 18524 18562
subst 4915 5 1 18563 4917
subst 4679 1 5 18564 4699
refl 18055
law 18566
subst 18444 5 1 18565 18567
= 1 18457
refl 240
law 18570
subst 18569 240 230 3139 18571
subst 18441 240 18055 18568 18572
subst 18440 230 18055 18573 3139
mp 18428 18438 18574
mp 6308 3139 18575
intro 18576
gen 18577
mp 18427 3139 18578
intro 18579
dne 18580
mp 37 3139 18581
intro 18582
gen 18583
mp 260 3139 18584
intro 18585
dne 18586
intro 18587
mp 273 3139 3139
intro 18589
intro 18590
mp 275 3139 18591
intro 18592
dne 18593
mp 273 18588 18594
intro 18595
mp 275 3139 18132
intro 18597
dne 18598
mp 268 18596 18599
intro 18600
mp 276 18601 3139
intro 18602
mp 261 3139 3139
intro 18604
intro 18605
mp 263 3139 18606
intro 18607
dne 18608
mp 261 18603 18609
intro 18610
mp 255 3139 3139
intro 18612
intro 18613
mp 263 3139 18614
intro 18615
dne 18616
mp 255 18611 18617
intro 18618
mp 264 18619 3139
intro 18620
intro 18621
gen 18622
gen 18623
gen 18624
gen 18625
mp 282 18425 18626
intro 18627
s 18439
+ 18629 1
= 18630 18439
imp 18631 89
all 18632
imp 18633 89
spec 186 237 3139
+ 18457 1
= 18636 18439
imp 18637 89
all 18638
imp 18639 89
= 18630 18457
imp 18641 89
all 18642
imp 18643 89
+ 17725 230
s 18645
+ 18646 1
* 449 17
+ 18648 132
= 18647 18649
imp 18650 89
all 18651
imp 18652 89
+ 18649 1
= 18654 5
imp 18655 89
all 18656
imp 18657 89
= 18647 5
imp 18659 89
all 18660
imp 18661 89
imp 18658 18662
imp 18653 18663
* 939 132
+ 18665 367
s 18666
+ 18667 1
= 18668 17
imp 18669 89
all 18670
imp 18671 89
= 18668 5
imp 18673 89
all 18674
imp 18675 89
imp 113 18676
imp 18672 18677
all 18678
s 237
spec 130 18680 3139
spec 18679 240 18681
spec 18664 237 18682
+ 12795 231
+ 18684 1
= 18685 18457
imp 18686 89
all 18687
imp 18688 89
= 18630 18684
imp 18690 89
all 18691
imp 18692 89
+ 17725 449
= 18647 18694
imp 18695 89
all 18696
imp 18697 89
+ 18694 1
= 18699 5
imp 18700 89
all 18701
imp 18702 89
imp 18703 18662
imp 18698 18704
spec 18679 18091 18681
spec 18705 240 18706
+ 12795 228
+ 18708 1
= 18709 18684
imp 18710 89
all 18711
imp 18712 89
= 18630 18708
imp 18714 89
all 18715
imp 18716 89
+ 17725 231
= 18647 18718
imp 18719 89
all 18720
imp 18721 89
+ 18718 1
= 18723 5
imp 18724 89
all 18725
imp 18726 89
imp 18727 18662
imp 18722 18728
+ 236 251
spec 18679 18730 18681
spec 18729 18091 18731
= 18680 18730
= 18629 1
imp 18734 18662
spec 115 18680 3139
spec 18735 18730 18736
= 1 18708
addS 236 117
law 18739
refl 18730
law 18741
subst 18738 18730 18680 18740 18742
mp 18733 18737 18743
mp 18717 18732 18744
+ 12795 1
= 18746 12795
imp 18747 89
all 18748
imp 18749 89
+ 17725 1
= 18751 17725
imp 18752 89
all 18753
imp 18754 89
= 938 5
imp 18756 89
all 18757
imp 18758 89
+ 17725 5
= 18723 18760
imp 18761 89
all 18762
imp 18763 89
imp 18759 18764
imp 18755 18765
+ 18665 1
= 18767 18665
imp 18768 89
all 18769
imp 18770 89
+ 18665 17
+ 18772 1
+ 18665 5
= 18773 18774
imp 18775 89
all 18776
imp 18777 89
imp 113 18778
imp 18771 18779
all 18780
+ 7323 1
= 18782 117
imp 18783 89
all 18784
imp 18785 89
+ 7323 17
+ 18787 1
= 18788 140
imp 18789 89
all 18790
imp 18791 89
imp 113 18792
imp 18786 18793
all 18794
all 18795
spec 149 236 3139
spec 18796 236 18797
spec 18781 251 18798
spec 18766 228 18799
spec 97 236 3139
mp 18750 18800 18801
mp 235 18802 3139
mp 18713 18745 18803
mp 18693 18707 18804
+ 526 1
= 18806 18457
imp 18807 89
all 18808
imp 18809 89
= 18685 526
imp 18811 89
all 18812
imp 18813 89
= 18699 18648
imp 18815 89
all 18816
imp 18817 89
+ 18648 1
= 18819 5
imp 18820 89
all 18821
imp 18822 89
imp 18823 18703
imp 18818 18824
+ 18665 939
+ 18826 1
= 18827 17
imp 18828 89
all 18829
imp 18830 89
= 18827 5
imp 18832 89
all 18833
imp 18834 89
imp 113 18835
imp 18831 18836
all 18837
spec 130 18091 3139
spec 18838 239 18839
spec 18825 240 18840
* 231 173
+ 18842 1
= 18843 526
imp 18844 89
all 18845
imp 18846 89
= 18685 18842
imp 18848 89
all 18849
imp 18850 89
* 449 251
= 18699 18852
imp 18853 89
all 18854
imp 18855 89
+ 18852 1
= 18857 5
imp 18858 89
all 18859
imp 18860 89
imp 18861 18703
imp 18856 18862
spec 18838 18087 18839
spec 18863 239 18864
= 18091 18087
= 18684 1
imp 18867 18703
spec 115 18091 3139
spec 18868 18087 18869
= 1 18842
mulS 228 5
law 18872
refl 18087
law 18874
subst 18871 18087 18091 18873 18875
mp 18866 18870 18876
mp 18851 18865 18877
= 18857 3564
imp 18879 89
all 18880
imp 18881 89
imp 6904 18882
imp 17724 18883
= 1661 939
imp 18885 89
all 18886
imp 18887 89
* 939 17
+ 18889 1
= 18890 940
imp 18891 89
all 18892
imp 18893 89
imp 113 18894
imp 18888 18895
all 18896
= 1629 117
imp 18898 89
all 18899
imp 18900 89
* 1628 17
+ 18902 1
= 18903 153
imp 18904 89
all 18905
imp 18906 89
imp 113 18907
imp 18901 18908
all 18909
all 18910
spec 162 228 3139
spec 18911 228 18912
spec 18897 6 18913
spec 18884 1 18914
mp 17720 18915 17758
mp 191 18916 3139
mp 18847 18878 18917
mp 18814 18841 18918
= 240 240
spec 18808 17 3139
mp 18920 18921 18571
intro 18922
mp 18810 18919 18923
mp 18689 18805 18924
mp 18644 18683 18925
= 240 237
= 18457 1
imp 18928 18658
spec 115 240 3139
spec 18929 237 18930
= 1 18439
refl 237
law 18933
subst 18932 237 230 3139 18934
subst 18928 230 237 18935 3139
mp 18927 18931 18936
mp 18640 18926 18937
mp 18634 18635 18938
intro 18939
imp 209 89
spec 226 1 3139
spec 225 5 18942
mp 18941 18943 3139
mp 191 18940 18944
intro 18945
dne 18946
intro 18947
intro 18948
intro 18949
gen 18950
gen 18951
gen 18952
gen 18953
gen 18954
gen 18955
mp 250 18628 18956
intro 18957
imp 4679 89
spec 214 5 11433
mp 209 18960 17168
subst 4679 1 5 3139 4699
mp 109 17285 18962
mp 113 3139 18963
intro 18964
mp 18959 18961 18965
intro 18966
gen 18967
gen 18968
mp 227 18958 18969
intro 18970
spec 8297 1 8298
spec 11200 5 18972
spec 7144 1 7145
mp 113 18974 3139
mp 192 18975 3139
mp 191 18973 18976
mp 209 18977 3139
mp 8279 8280 18978
intro 18979
dne 18980
intro 18981
intro 18982
gen 18983
gen 18984
mp 220 18971 18985
intro 18986
mp 197 13705 3139
= 229 117
imp 18989 89
all 18990
imp 18991 89
spec 18990 1 3139
+ 228 5
= 18994 1
= 1 138
refl 140
law 18997
subst 18996 140 17 3139 18998
subst 6312 17 140 18999 6320
= 18994 133
+ 51 4998
+ 117 198
+ 132 6
= 1 19004
= 19004 1
+ 132 9771
= 19007 1
+ 51 5798
= 19009 420
spec 10001 1 10002
refl 5777
law 19012
subst 19010 118 4998 19011 19013
+ 132 420
+ 51 133
= 19015 19016
spec 10013 51 10014
spec 19017 1 19018
subst 19008 5777 19002 19014 19019
= 19004 133
refl 19003
law 19022
subst 19021 198 420 12208 19023
subst 19006 5776 19002 19020 19024
subst 19005 19003 19002 19025 19023
+ 2039 1
+ 2147 5
= 19028 1
+ 2147 1
= 19030 19016
spec 11602 117 11603
spec 19031 1 19032
subst 19029 5777 19002 19014 19033
= 18994 13
refl 391
law 19036
subst 19035 251 2039 10599 19037
subst 18995 19027 19002 19034 19038
subst 18995 19002 19003 19026 19039
subst 19001 198 5 12944 19040
subst 18995 140 17 19000 19041
mp 11195 18993 19042
intro 19043
mp 18992 3139 19044
intro 19045
gen 19046
mp 201 18988 19047
intro 19048
dne 19049
mp 11198 3139 19050
intro 19051
= 117 118
subst 19053 0 1 13712 5517
subst 14739 25 5 3139 19054
mp 37 3139 19055
intro 19056
dne 19057
mp 11198 3139 19058
intro 19059
mp 197 19052 19060
intro 19061
dne 19062
mp 11198 3139 19063
intro 19064
gen 19065
mp 112 3139 19066
intro 19067
dne 19068
intro 19069
intro 19070
gen 19071
gen 19072
mp 216 18987 19073
intro 19074
imp 191 89
= 8 173
imp 19077 89
all 19078
imp 19079 89
imp 19076 19080
all 19081
imp 211 19082
all 19083
imp 102 89
imp 19085 620
all 19086
ind 211
mp 102 3139 11206
intro 19089
dne 19090
intro 19091
gen 19092
mp 19087 19088 19093
= 25 251
imp 19095 89
all 19096
imp 19097 89
spec 180 1 3139
spec 179 17 19099
spec 16269 1 3139
= 229 6
imp 19102 89
all 19103
imp 19104 89
imp 1307 19105
spec 180 17 3139
spec 19106 1 19107
mp 126 19108 3139
subst 8294 198 5 12944 19109
mp 11198 3139 19110
intro 19111
mp 1099 19101 19112
mp 1091 19100 19113
subst 13794 198 5 12944 19114
mp 19098 3139 19115
intro 19116
gen 19117
mp 201 18988 19118
intro 19119
dne 19120
mp 19080 3139 19121
intro 19122
spec 102 6 3139
subst 13723 0 1 13712 19124
mp 19080 3139 19125
intro 19126
mp 197 19123 19127
intro 19128
dne 19129
intro 19130
gen 19131
intro 19132
gen 19133
mp 19084 19094 19134
mp 212 19075 19135
intro 19136
= 198 0
imp 19138 89
= 6 198
imp 19140 89
all 19141
imp 19142 89
imp 19139 19143
imp 203 19144
all 19145
= 0 0
imp 19147 89
= 0 198
imp 19149 89
all 19150
imp 19151 89
imp 19148 19152
ind 203
refl 0
law 19155
mp 19147 3139 19156
intro 19157
dne 19158
intro 19159
mp 19153 19154 19160
= 198 198
spec 19141 1 3139
refl 198
law 19164
mp 19162 19163 19165
intro 19166
intro 19167
intro 19168
gen 19169
mp 19146 19161 19170
mp 204 19137 19171
intro 19172
mp 191 18973 3139
spec 115 1 3139
spec 114 5 19175
subst 4915 5 1 3139 4917
mp 4679 19176 19177
mp 209 19174 19178
mp 8279 8280 19179
intro 19180
intro 19181
gen 19182
gen 19183
mp 195 19173 19184
intro 19185
nz 1
law 19187
+ 5 198
= 19189 12164
+ 1 6
= 19191 12194
= 6 0
imp 19192 19193
+ 1 173
= 19195 13
= 173 5
imp 19196 19197
all 19198
spec 46 198 3139
spec 19199 0 19200
spec 19194 5 19201
+ 17 6
= 19203 1
subst 12144 5 12164 16443 3139
+ 17 9771
= 19206 1
+ 17 420
= 19208 12153
spec 9855 51 9856
spec 19209 1 19210
subst 19207 11055 12141 12151 19211
= 19203 25
refl 19189
law 19214
subst 19213 198 420 12208 19215
subst 19204 11054 12141 19212 19216
subst 19204 12141 7 12183 19217
subst 19204 7 12164 19205 19218
mp 19190 19202 19219
mp 19138 19188 19220
mp 89 3139 19221
intro 19222
gen 19223
mp 184 3139 19224
intro 19225
dne 19226
intro 19227
gen 19228
mp 187 19186 19229
intro 19230
spec 14082 1 3139
+ 251 5
= 19233 198
subst 16326 25 5 3139 16335
subst 4915 5 25 19235 4917
= 19233 1
+ 51 42
s 25
s 140
= 1 19240
= 19240 1
+ 42 51
+ 15880 51
= 19244 1
+ 1 1898
spec 11056 17 11058
+ 1 4997
+ 5 5002
= 19249 8
refl 19248
law 19251
subst 19250 4997 1898 5001 19252
+ 15880 1
= 19254 9853
spec 22 17 9557
spec 19255 51 19256
subst 19245 19248 19246 19253 19257
subst 19245 19246 19238 19247 19258
s 42
= 1 19244
+ 42 0
s 19262
+ 15880 0
s 19264
= 19265 198
add0 42
law 19267
refl 19263
law 19269
subst 19266 19262 42 19268 19270
addS 42 0
law 19272
subst 19245 19263 19260 19271 19273
refl 19243
law 19275
subst 19261 19243 19260 19274 19276
= 19240 198
refl 19239
law 19279
subst 19278 25 42 15914 19280
subst 19242 19260 19243 19277 19281
subst 19242 19243 19238 19259 19282
subst 19241 19239 19238 19283 19280
+ 2039 5
= 19285 1
+ 51 140
= 19287 420
refl 12153
law 19289
subst 19288 25 42 15914 19290
= 19027 5777
spec 11602 17 11603
spec 19292 1 19293
subst 19286 12153 19238 19291 19294
= 19233 13
refl 174
law 19297
subst 19296 173 1898 5021 19298
subst 19237 12152 19238 19295 19299
subst 19237 19238 19239 19284 19300
subst 19234 25 5 19236 19301
mp 175 19232 19302
intro 19303
mp 14084 3139 19304
intro 19305
gen 19306
mp 112 3139 19307
intro 19308
dne 19309
intro 19310
gen 19311
gen 19312
mp 181 19231 19313
intro 19314
spec 135 1 3139
+ 118 5
= 19317 18
= 5799 118
= 5798 117
imp 19319 19320
= 7727 8
= 7726 5
imp 19322 19323
all 19324
spec 40 118 3139
spec 19325 17 19326
spec 19321 5 19327
+ 5798 17
= 19329 1
+ 1 15880
+ 138 5
= 1 19332
= 19332 1
+ 662 5
= 19335 1
+ 5 4998
spec 32 117 9871
+ 17 5798
= 19339 25
refl 9853
law 19341
subst 19340 118 4998 19011 19342
+ 662 1
+ 17 133
= 19344 19345
spec 9514 117 9515
spec 19346 1 19347
subst 19336 9853 19337 19343 19348
subst 19336 19337 19331 19338 19349
= 19332 13
refl 164
law 19352
subst 19351 140 15880 16195 19353
subst 19334 19254 19331 19350 19354
subst 19333 164 19331 19355 19353
+ 4998 5
+ 5 132
+ 19358 17
= 19359 1
+ 1 140
+ 5 138
= 19362 8
refl 19361
law 19364
subst 19363 140 15880 16195 19365
+ 19358 1
= 19367 5780
spec 22 117 9557
spec 19368 5 19369
subst 19360 19361 19331 19366 19370
= 19329 42
refl 19317
law 19373
subst 19372 118 4998 19011 19374
subst 19330 19357 19331 19371 19375
subst 19330 19331 164 19356 19376
subst 19330 164 18 3139 19377
mp 19318 19328 19378
mp 119 19316 19379
intro 19380
mp 137 3139 19381
intro 19382
gen 19383
mp 167 3139 19384
intro 19385
dne 19386
intro 19387
gen 19388
gen 19389
gen 19390
mp 172 19315 19391
intro 19392
+ 840 1
= 19394 151
imp 19395 89
all 19396
imp 19397 89
+ 1563 1
= 19399 840
imp 19400 89
all 19401
imp 19402 89
+ 10222 691
+ 840 19404
= 19405 151
spec 19401 19404 3139
+ 804 64
+ 1563 19408
= 19409 553
= 1 9401
refl 1223
law 19412
subst 19411 1223 132 3139 19413
subst 8929 132 1223 19414 8931
* 9401 5
+ 804 19416
+ 1563 19417
* 9401 1
= 19418 19419
= 1 5798
refl 118
law 19422
subst 19421 118 17 3139 19423
subst 6312 17 118 19424 6320
= 19418 1
+ 10222 1442
+ 4828 19427
+ 64 19428
* 1223 118
* 9401 5798
= 1 19431
= 19431 1
+ 5 230
* 19434 4998
+ 17 367
* 19436 19358
= 19437 1
+ 64 10222
+ 4828 1442
+ 19439 19440
+ 10245 804
+ 368 6549
+ 19442 19443
= 19444 1
+ 10222 19440
+ 64 19446
+ 804 19443
+ 10245 19448
= 19449 10263
+ 804 9484
+ 368 11587
= 19451 19452
spec 12616 4828 12617
spec 19453 1442 19454
refl 19447
law 19456
subst 19450 19446 19428 19455 19457
+ 19442 1
+ 10245 11587
= 19459 19460
spec 10373 10222 10374
spec 19461 19440 19462
subst 19445 19447 19429 19458 19463
* 5 4998
* 230 4998
+ 19465 19466
* 17 19358
* 367 19358
+ 19468 19469
= 19470 1
+ 19439 19466
+ 19442 19469
= 19473 19459
= 19469 1
+ 666 840
+ 820 1563
= 19477 1
+ 4828 840
+ 368 1563
= 19480 9484
spec 10083 117 10084
refl 19479
law 19483
subst 19481 840 1442 19482 19484
+ 1 1563
= 19477 19486
refl 19476
law 19488
subst 19487 666 4828 10085 19489
subst 19478 19479 19440 19485 19490
spec 17218 1 17219
spec 4988 117 19492
subst 19475 19476 19440 19491 19493
refl 19472
law 19495
subst 19474 19466 19440 19494 19496
+ 1 19469
= 19470 19498
= 19468 1
+ 59 10222
+ 69 804
= 19502 12453
refl 19501
law 19504
subst 19503 59 64 11647 19505
spec 9625 1 9626
spec 72 117 19507
subst 19500 19501 19439 19506 19508
refl 19467
law 19510
subst 19499 19465 19439 19509 19511
subst 19471 19472 19441 19497 19512
* 19436 1
+ 70 822
= 19514 19515
* 140 1
+ 623 59
= 19517 19518
all 19519
spec 80 5 3139
spec 19520 230 19521
spec 19516 4998 19522
subst 19438 19467 19441 19513 19523
subst 19438 19441 19429 19464 19524
* 19434 118
* 19436 5798
= 19527 19514
refl 19526
law 19529
subst 19528 118 4998 19011 19530
* 1 5798
= 19431 19532
spec 9716 5 9717
refl 19430
law 19535
subst 19533 1223 19434 19534 19536
subst 19433 19526 19435 19531 19537
subst 19433 19435 19429 19525 19538
subst 19432 19430 19429 19539 19536
+ 4828 10222
+ 64 19541
+ 1442 19542
+ 368 804
+ 10245 19544
+ 6549 19545
= 19546 1
+ 1442 19541
+ 64 19548
+ 6549 19544
+ 10245 19550
= 19551 10263
= 19550 1
+ 1442 10222
+ 4828 19554
+ 6549 804
+ 368 19556
= 19557 9484
+ 6549 1
+ 1 6549
= 19559 19560
spec 15 1442 3139
spec 19561 10222 19562
refl 19555
law 19564
subst 19558 19554 19427 19563 19565
+ 6549 9484
+ 368 19559
= 19567 19568
+ 6576 8
+ 6576 1
+ 5 19571
= 19570 19572
all 19573
spec 34 1442 3139
spec 19574 4828 19575
spec 19569 10222 19576
subst 19553 19555 19428 19566 19577
refl 19549
law 19579
subst 19552 19548 19428 19578 19580
+ 6549 10263
+ 10245 19559
= 19582 19583
spec 19574 64 19575
spec 19584 19541 19585
subst 19547 19549 19429 19581 19586
* 1223 1
+ 10222 19588
+ 1442 19589
+ 6549 19417
= 19591 19559
= 19417 1
+ 64 4828
+ 10222 19594
+ 10245 368
+ 804 19596
= 19597 1
+ 10222 4828
+ 64 19599
+ 804 368
+ 10245 19601
= 19602 10263
spec 12454 4828 12455
refl 19600
law 19605
subst 19603 19599 19541 19604 19606
+ 804 10263
= 19608 19460
spec 12616 64 12617
spec 19609 4828 19610
subst 19598 19600 19542 19607 19611
= 19417 11587
= 19416 1
* 19434 1
* 19436 5
= 19616 1
+ 59 666
+ 69 820
= 19619 1
+ 64 666
+ 10245 820
= 19622 10263
refl 19621
law 19624
subst 19623 666 4828 10085 19625
= 19619 10089
refl 19618
law 19628
subst 19627 59 64 11647 19629
subst 19620 19621 19594 19626 19630
spec 19516 1 19522
subst 19617 19618 19594 19631 19632
= 19416 64
refl 19588
law 19635
subst 19634 1223 19434 19534 19636
subst 19614 19615 19594 19633 19637
refl 19589
law 19639
subst 19613 19588 19594 19638 19640
subst 19593 19595 19542 19612 19641
refl 19590
law 19643
subst 19592 19589 19542 19642 19644
+ 1 19417
= 19418 19646
+ 840 19589
refl 19648
law 19649
subst 19647 840 1442 19482 19650
subst 19426 19590 19543 19645 19651
subst 19426 19543 19429 19587 19652
subst 19426 19429 19430 19540 19653
subst 19420 118 17 19425 19654
subst 19410 1223 132 19415 19655
mp 19406 19407 19656
intro 19657
mp 19403 3139 19658
intro 19659
gen 19660
mp 121 3139 19661
intro 19662
dne 19663
mp 19398 3139 19664
intro 19665
gen 19666
mp 136 3139 19667
intro 19668
dne 19669
intro 19670
intro 19671
gen 19672
gen 19673
gen 19674
gen 19675
mp 163 19393 19676
intro 19677
+ 901 1
= 19679 138
imp 19680 89
all 19681
imp 19682 89
+ 1519 1
= 19684 901
imp 19685 89
all 19686
imp 19687 89
+ 901 8
= 19689 138
spec 19686 8 3139
+ 1519 18
= 19692 4998
+ 9401 1
= 19692 19694
= 19692 1
+ 5 5772
+ 1 19697
+ 1223 118
+ 9401 5798
= 1 19700
= 19700 1
+ 19434 4998
+ 19436 19358
= 19704 1
+ 1 5772
+ 5 19706
spec 32 5772 9871
+ 230 4998
+ 5 19709
+ 367 19358
+ 17 19711
= 19712 25
= 19711 1
+ 1 901
+ 5 1519
= 19716 8
spec 9716 117 9717
refl 19715
law 19719
subst 19717 901 5772 19718 19720
+ 454 8
+ 5 904
= 19722 19723
all 19724
spec 34 230 3139
spec 19725 1 19726
spec 5759 117 19727
subst 19714 19715 19706 19721 19728
refl 19710
law 19730
subst 19713 19709 19706 19729 19731
+ 19436 1
+ 17 896
= 19733 19734
spec 9514 230 9515
spec 19735 4998 19736
subst 19705 19710 19707 19732 19737
subst 19705 19707 19698 19708 19738
+ 19434 118
+ 19436 5798
= 19741 19733
refl 19740
law 19743
subst 19742 118 4998 19011 19744
+ 1 5798
= 19700 19746
refl 19699
law 19748
subst 19747 1223 19434 19534 19749
subst 19702 19740 19703 19745 19750
subst 19702 19703 19698 19739 19751
subst 19701 19699 19698 19752 19749
+ 5772 13
+ 16589 9567
= 19755 1
+ 1 19434
+ 117 19757
+ 5 19436
+ 132 19759
= 19760 1
+ 117 19434
+ 1 19762
+ 132 19436
+ 5 19764
= 19765 8
+ 132 25
= 19767 19345
spec 10013 5 10014
spec 19768 230 19769
refl 19763
law 19771
subst 19766 19762 19697 19770 19772
spec 5781 19434 10021
subst 19761 19763 19698 19773 19774
+ 230 13
+ 117 19776
+ 367 9567
+ 132 19778
= 19779 133
= 19778 1
+ 1 1223
+ 5 9401
= 19783 8
refl 19782
law 19785
subst 19784 1223 19434 19534 19786
spec 5759 5 19727
subst 19781 19782 19757 19787 19788
refl 19777
law 19790
subst 19780 19776 19757 19789 19791
+ 16589 1
+ 132 896
= 19793 19794
= 16950 10010
all 19796
spec 23 117 3139
spec 19797 230 19798
spec 19795 13 19799
subst 19756 19777 19758 19792 19800
subst 19756 19758 19698 19775 19801
+ 5772 8
+ 16589 18
= 19804 19793
refl 19803
law 19806
subst 19805 8 13 9813 19807
+ 1 18
= 19692 19809
refl 19689
law 19811
subst 19810 901 5772 19718 19812
subst 19696 19803 19754 19808 19813
subst 19696 19754 19698 19802 19814
subst 19696 19698 19699 19753 19815
subst 19695 118 17 19425 19816
subst 19693 1223 132 19415 19817
mp 19690 19691 19818
intro 19819
mp 19688 3139 19820
intro 19821
gen 19822
mp 121 3139 19823
intro 19824
dne 19825
mp 19683 3139 19826
intro 19827
gen 19828
mp 136 3139 19829
intro 19830
dne 19831
intro 19832
intro 19833
gen 19834
gen 19835
gen 19836
gen 19837
mp 150 19678 19838
intro 19839
= 5779 17
spec 13994 8 3139
+ 230 18
= 19843 1
= 19843 13
= 1 7726
subst 19846 5798 117 3139 7867
subst 11389 117 5798 19847 14925
+ 1 19358
+ 7726 5
= 1 19850
= 19850 1
+ 8043 5
= 19853 1
+ 5 9561
spec 32 132 9871
+ 17 1223
= 19857 25
spec 4959 1 4960
refl 5780
law 19860
subst 19858 133 9561 19859 19861
+ 8043 1
+ 17 1686
= 19863 19864
spec 9514 132 9515
spec 19865 1 19866
subst 19854 5780 19855 19862 19867
subst 19854 19855 19849 19856 19868
= 19850 13
spec 4959 5 4960
refl 5799
law 19872
subst 19870 5798 19358 19871 19873
subst 19852 19367 19849 19869 19874
subst 19851 5799 19849 19875 19873
+ 132 13
+ 230 9567
= 19878 1
+ 5 7726
= 19880 8
refl 19746
law 19882
subst 19881 5798 19358 19871 19883
spec 5760 1 5761
spec 10012 5 19885
subst 19879 19746 19849 19884 19886
= 19843 1686
refl 5779
law 19889
subst 19888 8 13 9813 19890
subst 19844 19877 19849 19887 19891
subst 19844 19849 5799 19876 19892
subst 19845 5798 117 19848 19893
subst 19844 118 17 19425 19894
mp 19841 19842 19895
intro 19896
mp 13996 3139 19897
intro 19898
gen 19899
mp 121 3139 19900
intro 19901
dne 19902
mp 2218 3139 19903
intro 19904
gen 19905
mp 121 3139 19906
intro 19907
dne 19908
intro 19909
intro 19910
gen 19911
gen 19912
gen 19913
mp 131 19840 19914
intro 19915
= 12164 1
spec 111 0 3139
= 5005 1
subst 19919 5 1 3139 12168
mp 19917 19918 19920
intro 19921
intro 19922
gen 19923
gen 19924
mp 116 19916 19925
intro 19926
= 12189 198
spec 105 51 3139
= 1 6
subst 19930 198 420 12208 19165
subst 12193 420 198 19931 12191
mp 19928 19929 19932
intro 19933
gen 19934
mp 108 19927 19935
intro 19936
spec 100 1 3139
spec 3 1 3139
mp 3 19938 19939
intro 19940
gen 19941
mp 103 19937 19942
intro 19943
= 12194 1
spec 95 0 3139
mp 19945 19946 12198
intro 19947
gen 19948
mp 98 19944 19949
intro 19950
= 14733 0
spec 90 0 3139
mp 19952 19953 14765
intro 19954
gen 19955
mp 93 19951 19956
intro 19957
* 69 198
* 5 198
* 17 19960
= 19959 19961
imp 84 19962
all 19963
* 59 0
* 5 14733
= 19965 19966
ind 84
* 69 0
= 19969 1
= 4715 70
= 1 14725
refl 14733
law 19973
subst 19972 14733 0 14765 19974
refl 14725
law 19976
subst 19971 0 14733 19975 19977
= 1 4715
mul0 5
law 19980
subst 19979 14725 0 19981 19977
subst 13706 14725 19966 19978 19982
mul0 59
law 19984
subst 19970 0 19966 19983 19985
mp 19967 19968 19986
* 790 6
= 19988 1
+ 82 69
* 790 5
+ 19991 790
= 19992 1
+ 83 69
+ 12866 790
= 19995 1
+ 59 5
* 17 19997
+ 69 17
* 117 19999
= 20000 623
* 17 6
= 1 20002
mulS 5 1
law 20004
refl 19960
law 20006
subst 20003 19960 19997 20005 20007
refl 19998
law 20009
subst 20001 19997 19960 20008 20010
= 1 20000
+ 69 1
* 117 20013
+ 12866 623
= 20014 20015
spec 10438 59 10439
spec 20016 5 20017
subst 20012 19998 19994 20018 20010
subst 19996 19998 19961 20011 20019
= 19992 11950
refl 19990
law 20022
subst 20021 82 83 3139 20023
subst 19993 19994 19961 20020 20024
mulS 69 1
law 20026
subst 19989 19990 19961 20025 20027
intro 20028
gen 20029
mp 19964 19987 20030
gen 20031
gen 20032
mp 87 19958 20033
intro 20034
* 721 5
= 20036 1
* 1 18
* 5 721
= 20039 1
+ 6472 64
+ 10222 10245
= 20042 1
+ 70 64
+ 153 10245
+ 153 1
= 20045 20046
spec 66 1 3139
spec 65 5 20048
refl 20044
law 20050
subst 20047 64 59 20049 20051
+ 1 10245
= 20042 20053
spec 65 17 20048
refl 20041
law 20056
subst 20054 6472 70 20055 20057
subst 20043 20044 77 20052 20058
* 5 118
+ 10222 59
= 20060 20061
spec 73 17 9661
spec 20062 5 20063
subst 20040 20041 77 20059 20064
* 721 1
* 1 721
= 20066 20067
spec 66 18 3139
spec 20068 1 20069
subst 20037 20038 77 20065 20070
gen 20071
gen 20072
gen 20073
mp 81 20035 20074
intro 20075
* 17 19189
* 17 198
+ 69 20078
= 20077 20079
imp 72 20080
all 20081
* 5 12194
+ 59 14725
= 20083 20084
ind 72
* 17 12164
= 20087 1
= 69 1
+ 59 0
+ 69 0
= 20091 20013
refl 20090
law 20093
subst 20092 0 14725 19982 20094
= 1 20091
add0 59
law 20097
subst 20096 20090 59 20098 20094
subst 20089 20090 20084 20095 20099
= 20087 70
refl 20083
law 20102
subst 20101 12194 1 12198 20103
subst 20088 59 20084 20100 20104
mp 20085 20086 20105
* 117 19203
= 20107 1
* 17 9
s 18
* 117 20110
= 20111 1
+ 68 17
* 117 18
+ 20114 117
= 20115 1
+ 71 17
+ 790 153
+ 20118 117
= 20119 1
+ 70 17
+ 69 20121
+ 153 117
+ 790 20123
+ 790 1
= 20124 20125
* 117 6
= 1 20127
mulS 17 1
law 20129
refl 20078
law 20131
subst 20128 20078 20121 20130 20132
refl 20122
law 20134
subst 20126 20121 20078 20133 20135
+ 20118 1
+ 790 20046
= 20137 20138
+ 5092 5
+ 20140 1
+ 5092 8
= 20141 20142
all 20143
spec 23 69 3139
spec 20144 70 20145
spec 20139 17 20146
subst 20120 20122 20079 20136 20147
= 20115 4998
refl 20113
law 20150
subst 20149 68 71 3139 20151
subst 20116 20117 20079 20148 20152
mulS 17 8
law 20154
subst 20112 20113 20079 20153 20155
= 20107 623
addS 5 1
law 20158
refl 20077
law 20160
subst 20157 19189 9 20159 20161
subst 20108 20109 20079 20156 20162
intro 20163
gen 20164
mp 20082 20106 20165
gen 20166
gen 20167
mp 75 20076 20168
intro 20169
= 19960 17834
imp 65 20171
all 20172
= 14733 48
ind 65
= 14725 1
* 0 5
= 1 20177
spec 49 1 3139
refl 48
law 20180
subst 20178 48 0 20179 20181
subst 20176 0 48 20182 14765
mp 20174 20175 20183
= 20002 1
= 19999 1
+ 64 5
* 6 17
= 1 20188
spec 62 1 3139
spec 61 5 20190
refl 17834
law 20192
subst 20189 17834 20187 20191 20193
= 19999 42
refl 19997
law 20196
subst 20195 59 64 3139 20197
subst 20186 20187 17834 20194 20198
subst 20185 19997 17834 20199 20005
intro 20200
gen 20201
mp 20173 20184 20202
gen 20203
mp 67 20170 20204
intro 20205
* 6 198
+ 19960 198
= 20207 20208
imp 61 20209
all 20210
+ 14733 0
= 17975 20212
ind 61
= 17979 1
+ 14725 0
= 1 20216
add0 14733
law 20218
refl 20212
law 20220
subst 20217 20212 14733 20219 20221
subst 13706 14733 20212 20222 19975
subst 20215 0 20212 20223 17983
mp 20213 20214 20224
* 173 6
= 20226 1
+ 12418 173
= 20228 1
+ 60 6
+ 69 5
+ 20231 173
= 20232 1
+ 60 5
s 20234
+ 20231 17
s 20236
= 20237 1
+ 19997 1
s 20239
+ 19999 5
s 20241
= 20242 1
+ 19997 198
+ 19999 6
= 20245 19191
refl 20244
law 20247
subst 20246 19997 19960 20008 20248
= 1 20245
addS 19997 1
law 20251
subst 20250 20244 20240 20252 20248
subst 20243 20244 20208 20249 20253
= 20237 198
+ 20231 1
+ 20013 5
= 20256 20257
+ 1206 1
+ 20125 5
= 20259 20260
all 20261
spec 29 59 3139
spec 20262 1 20263
spec 20258 5 20264
refl 20235
law 20266
subst 20255 20234 20239 20265 20267
subst 20238 20240 20208 20254 20268
addS 60 5
law 20270
subst 20233 20235 20208 20269 20271
= 20228 19195
subst 20273 58 60 3139 18103
subst 20229 20230 20208 20272 20274
mulS 6 1
law 20276
subst 20227 18101 20208 20275 20277
intro 20278
gen 20279
mp 20211 20225 20280
gen 20281
mp 63 20206 20282
intro 20283
* 51 198
= 20285 198
imp 56 20286
all 20287
* 51 0
= 20289 0
ind 56
mul0 51
law 20292
mp 20290 20291 20293
* 51 6
= 20295 1
+ 55 51
+ 348 51
= 20298 1
+ 55 0
s 20300
+ 348 0
s 20302
= 20303 1
s 55
= 349 198
refl 20305
law 20307
subst 20306 55 1 3139 20308
= 20303 198
add0 55
law 20311
refl 20301
law 20313
subst 20310 20300 55 20312 20314
subst 20304 20305 198 20309 20315
addS 55 0
law 20317
subst 20299 20301 198 20316 20318
mulS 51 1
law 20320
subst 20296 20297 198 20319 20321
intro 20322
gen 20323
mp 20288 20294 20324
mp 57 20284 20325
intro 20326
= 1781 1
+ 14733 1
+ 14725 5
= 20330 1
= 20330 13
refl 20329
law 20333
subst 20332 14733 0 14765 20334
subst 20331 2 1 19939 20335
mulS 1 0
law 20337
subst 20328 20329 1 20336 20338
gen 20339
mp 54 20327 20340
intro 20341
* 0 198
= 20343 0
imp 49 20344
all 20345
* 0 0
= 20347 0
ind 49
mul0 0
law 20350
mp 20348 20349 20351
* 0 6
= 20353 1
+ 48 0
+ 20177 0
= 20356 1
add0 48
law 20358
subst 20357 48 0 3139 20359
mulS 0 1
law 20361
subst 20354 20355 0 20360 20362
intro 20363
gen 20364
mp 20346 20352 20365
mp 50 20342 20366
intro 20367
= 118 25
imp 20369 6308
= 133 8
= 132 5
imp 20371 20372
all 20373
spec 40 17 3139
spec 20374 5 20375
spec 20370 1 20376
= 140 1
= 15880 1
spec 14 5 12190
subst 20379 13 8 20380 3139
subst 20378 42 8 20381 15914
mp 36 20377 20382
intro 20383
gen 20384
gen 20385
gen 20386
mp 47 20368 20387
intro 20388
+ 17 198
= 20390 19189
imp 20391 37
imp 38 20392
all 20393
= 12164 12194
imp 20395 109
ind 38
subst 19919 12194 1 12198 3139
subst 6110 12164 1 20398 16443
intro 20399
mp 20396 20397 20400
= 19239 9
inj 25 8
law 20403
+ 117 6
= 20405 1
subst 20406 19189 9 20159 3139
= 1 20405
addS 17 1
law 20409
refl 20390
law 20411
subst 20408 20390 19239 20410 20412
subst 19242 20390 9 20407 20413
mp 20402 20404 20414
mp 36 3139 20415
intro 20416
intro 20417
gen 20418
mp 20394 20401 20419
gen 20420
gen 20421
mp 41 20389 20422
intro 20423
+ 117 18
= 20425 1
+ 721 5
= 20427 1
+ 9567 1
+ 665 1
= 20430 10290
spec 9514 17 9515
spec 20431 1 20432
= 20427 13
spec 4999 5 5000
refl 19
law 20436
subst 20434 18 9567 20435 20437
subst 20428 20429 31 20433 20438
= 1 20427
+ 721 1
= 20441 10289
spec 5801 5 5802
spec 20442 1 20443
subst 20440 19 20 20444 20437
subst 20426 19 31 20439 20445
gen 20446
gen 20447
gen 20448
mp 35 20424 20449
intro 20450
+ 17 13
+ 140 17
= 1 20453
spec 5801 1 5802
spec 9513 5 20455
refl 26
law 20457
subst 20454 26 20452 20456 20458
= 20425 118
refl 20
law 20461
subst 20460 8 13 9813 20462
subst 20426 20452 26 20459 20463
subst 20428 20 26 20464 20444
gen 20465
gen 20466
gen 20467
mp 30 20451 20468
intro 20469
+ 18 198
+ 17 19189
= 20471 20472
imp 21 20473
all 20474
+ 8 0
+ 5 12194
= 20476 20477
ind 21
+ 18 0
= 20480 1
= 18 25
= 1 12164
refl 12194
law 20484
subst 20483 12194 1 12198 20485
subst 20482 1 12194 20486 14760
add0 8
law 20488
subst 20481 8 20477 20487 20489
mp 20478 20479 20490
+ 721 6
= 20492 1
s 19
s 20427
= 20495 1
s 20
s 20425
= 20498 1
+ 17 9
+ 117 20110
= 20501 118
= 1 19203
subst 20503 19189 9 20159 19215
refl 20500
law 20505
subst 20502 9 19189 20504 20506
= 1 20501
addS 17 8
law 20509
subst 20508 20500 20497 20510 20506
subst 20499 20500 20472 20507 20511
= 20495 198
refl 20494
law 20514
subst 20513 19 20 3139 20515
subst 20496 20497 20472 20512 20516
addS 18 1
law 20518
subst 20493 20494 20472 20517 20519
intro 20520
gen 20521
mp 20475 20491 20522
gen 20523
gen 20524
mp 24 20470 20525
intro 20526
= 19189 12136
imp 14 20528
all 20529
= 12194 2
ind 14
= 1 16940
refl 2
law 20534
subst 20533 2 1 19939 20535
subst 19917 1 2 20536 12198
mp 20531 20532 20537
= 20110 1
s 13
= 1 12139
spec 11 1 3139
spec 10 5 20542
subst 20541 12136 20540 20543 12210
= 20110 198
refl 9
law 20546
subst 20545 8 13 3139 20547
subst 20539 20540 12136 20544 20548
subst 19204 9 12136 20549 20159
intro 20550
gen 20551
mp 20530 20538 20552
gen 20553
mp 16 20527 20554
intro 20555
+ 6 198
s 19189
= 20557 20558
imp 10 20559
all 20560
+ 198 0
= 20562 12195
ind 10
+ 6 0
= 20565 1
subst 19140 1 12194 20486 19165
add0 198
law 20568
subst 20566 198 12195 20567 20569
mp 20563 20564 20570
+ 173 6
= 20572 1
s 7
s 12142
= 20575 1
s 9
s 20110
= 20578 198
refl 20577
law 20580
subst 20579 9 19189 20504 20581
= 20575 198
refl 20574
law 20584
subst 20583 7 9 3139 20585
subst 20576 20577 20558 20582 20586
addS 6 1
law 20588
subst 20573 20574 20558 20587 20589
intro 20590
gen 20591
mp 20561 20571 20592
gen 20593
mp 12 20556 20594
intro 20595
+ 0 198
= 20597 198
imp 3 20598
all 20599
+ 0 0
= 20601 0
ind 3
add0 0
law 20604
mp 20602 20603 20605
+ 0 6
= 20607 1
s 2
s 16940
= 20610 198
refl 20609
law 20612
subst 20611 2 1 3139 20613
addS 0 1
law 20615
subst 20608 20609 198 20614 20616
intro 20617
gen 20618
mp 20600 20606 20619
mp 4 20596 20620"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → (((Nat.succ 0) + n4) = n3)) → ((((∀ n7 : Nat, (((n3 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n5) → False)) → False) → (((Nat.succ 0) + n6) = n5)) → ((((∀ n7 : Nat, (((n5 + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((∀ n7 : Nat, (((n4 * n7) = n6) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)))))))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → (((Nat.succ 0) + n4) = n3)) ∧ ((∃ n7 : Nat, ((n3 + n7) = (Nat.succ 0))) → (n4 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n5)) → (((Nat.succ 0) + n6) = n5)) ∧ ((∃ n7 : Nat, ((n5 + n7) = (Nat.succ 0))) → (n6 = 0))) → (∃ n7 : Nat, ((n4 * n7) = n6)))))))))))))) :=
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
