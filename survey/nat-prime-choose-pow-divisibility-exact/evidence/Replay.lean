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
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
s 83
+ 84 2
v n5
= 85 86
imp 87 10
all 88
imp 89 10
* 6 2
= 91 26
imp 92 10
all 93
imp 94 10
= 2 83
imp 96 10
= 2 86
imp 97 98
imp 95 99
all 100
imp 101 10
imp 90 102
imp 103 10
* 83 6
s 105
= 85 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 83
= 14 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
= 25 40
imp 120 10
all 121
imp 122 10
v n9
* 6 124
s 125
+ 126 2
s 24
* 128 0
s 129
= 127 130
imp 131 10
all 132
imp 133 10
* 2 130
+ 135 125
= 4 136
imp 137 10
all 138
imp 139 10
imp 140 10
imp 134 141
imp 142 10
imp 64 143
imp 123 144
all 145
all 146
s 86
+ 148 2
s 26
* 150 6
s 151
= 149 152
imp 153 10
all 154
imp 155 10
* 2 152
+ 157 86
= 14 158
imp 159 10
all 160
imp 161 10
imp 162 10
imp 156 163
imp 164 10
imp 165 10
imp 147 166
imp 167 10
imp 168 10
imp 119 169
imp 170 10
imp 171 10
all 172
imp 173 10
imp 174 10
all 175
imp 176 10
= 3 14
imp 178 10
all 179
imp 180 10
= 2 82
imp 181 182
+ 14 2
= 184 0
imp 185 10
all 186
imp 187 10
+ 86 0
= 189 26
v n11
= 25 191
imp 192 10
all 193
imp 194 10
* 24 6
s 196
+ 197 2
= 198 130
imp 199 10
all 200
imp 201 10
+ 135 196
= 4 203
imp 204 10
all 205
imp 206 10
imp 207 10
imp 202 208
imp 209 10
imp 64 210
imp 195 211
all 212
all 213
s 124
* 215 6
s 216
= 149 217
imp 218 10
all 219
imp 220 10
* 2 217
+ 222 86
= 14 223
imp 224 10
all 225
imp 226 10
imp 227 10
imp 221 228
imp 229 10
imp 230 10
imp 214 231
imp 232 10
imp 233 10
imp 119 234
imp 235 10
imp 236 10
all 237
imp 238 10
imp 239 10
all 240
imp 241 10
v n10
= 25 243
imp 244 10
all 245
imp 246 10
imp 247 211
all 248
all 249
+ 5 2
s 40
* 252 6
s 253
= 251 254
imp 255 10
all 256
imp 257 10
* 2 254
+ 259 4
= 14 260
imp 261 10
all 262
imp 263 10
imp 264 10
imp 258 265
imp 266 10
imp 267 10
imp 250 268
imp 269 10
imp 270 10
imp 119 271
imp 272 10
imp 273 10
all 274
imp 275 10
imp 276 10
all 277
imp 278 10
imp 123 211
all 280
all 281
= 3 152
imp 283 10
all 284
imp 285 10
+ 157 0
= 14 287
imp 288 10
all 289
imp 290 10
imp 291 10
imp 286 292
imp 293 10
imp 294 10
imp 282 295
imp 296 10
imp 297 10
imp 119 298
imp 299 10
imp 300 10
all 301
imp 302 10
imp 303 10
all 304
imp 305 10
* 91 4
= 307 14
imp 308 10
imp 306 309
imp 310 10
imp 311 10
imp 279 312
imp 313 10
imp 314 10
imp 242 315
imp 316 10
imp 317 10
imp 190 318
imp 319 10
imp 320 10
all 321
imp 322 10
imp 323 10
all 324
imp 325 10
imp 326 10
all 327
imp 328 10
imp 329 10
all 330
imp 331 10
imp 188 332
imp 333 10
imp 183 334
imp 335 10
* 86 2
= 337 6
imp 338 10
all 339
imp 340 10
= 6 82
imp 342 10
= 6 14
imp 344 10
imp 345 10
imp 343 346
imp 347 10
imp 341 348
imp 348 341
imp 350 10
imp 349 351
imp 352 10
imp 336 353
imp 177 354
imp 104 355
all 356
all 357
all 358
all 359
all 360
imp 361 10
imp 81 362
imp 363 10"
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
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
= 70 5
imp 747 89
all 748
imp 749 89
imp 207 123
imp 750 751
all 752
all 753
= 48 5
imp 755 89
all 756
imp 757 89
imp 758 206
all 759
imp 298 119
imp 750 761
all 762
all 763
= 59 51
imp 765 89
all 766
imp 767 89
= 1 51
imp 768 769
all 770
s 51
+ 772 1
= 773 5
imp 774 89
all 775
imp 776 89
imp 769 89
= 1 5
imp 778 779
imp 298 780
all 781
imp 782 89
imp 777 783
imp 784 89
imp 768 89
imp 785 786
all 787
imp 201 89
imp 789 219
all 790
all 791
* 51 5
s 793
= 773 794
imp 795 89
all 796
imp 797 89
* 1 794
+ 799 51
= 17 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 798 805
imp 806 89
= 184 0
imp 808 89
all 809
imp 810 89
* 183 5
s 812
+ 813 1
s 183
* 815 127
s 816
= 814 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 812
= 142 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
imp 355 830
imp 811 831
all 832
all 833
imp 807 89
imp 834 835
imp 836 89
imp 837 89
imp 807 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
* 183 720
s 847
= 7 848
imp 849 89
all 850
imp 851 89
v n9
* 1 848
+ 854 5
= 853 855
imp 856 89
all 857
imp 858 89
imp 859 89
imp 852 860
imp 861 89
imp 862 558
imp 541 863
all 864
all 865
= 184 127
imp 867 89
all 868
imp 869 89
= 394 673
imp 871 89
all 872
imp 873 89
imp 874 89
imp 671 875
imp 876 89
imp 877 558
imp 870 878
imp 866 879
all 880
all 881
all 882
all 883
all 884
all 885
all 886
imp 713 831
all 888
all 889
imp 709 89
imp 890 891
imp 892 89
imp 893 89
imp 807 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 899 89
all 900
imp 901 89
s 542
= 184 903
imp 904 89
all 905
imp 906 89
imp 907 831
all 908
all 909
* 591 127
s 911
+ 912 1
s 591
* 914 5
s 915
= 913 916
imp 917 89
all 918
imp 919 89
* 1 916
+ 921 911
= 17 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 920 927
imp 928 89
imp 929 89
imp 910 930
imp 931 89
imp 932 89
imp 807 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 902 941
all 942
all 943
imp 902 89
all 945
imp 946 89
all 947
= 695 794
imp 949 89
all 950
imp 951 89
+ 799 127
= 17 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 952 958
imp 959 89
imp 960 89
imp 834 961
imp 962 89
imp 963 89
imp 807 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 769
all 973
= 695 916
imp 975 89
all 976
imp 977 89
+ 921 127
= 17 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 978 984
imp 985 89
imp 986 89
imp 910 987
imp 988 89
imp 989 89
imp 807 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
= 184 549
imp 999 89
all 1000
imp 1001 89
imp 1002 831
all 1003
all 1004
* 593 5
s 1006
= 695 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 127
= 17 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
imp 1020 89
imp 1005 1021
imp 1022 89
imp 1023 89
imp 807 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
* 183 1
= 5 1033
imp 1034 89
imp 1032 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 998 1040
all 1041
all 1042
imp 902 259
all 1044
all 1045
= 592 1007
imp 1047 89
all 1048
imp 1049 89
+ 1012 142
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1050 1056
imp 1057 89
imp 1058 89
imp 1005 1059
imp 1060 89
imp 1061 89
imp 807 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1032 119
imp 1070 1071
all 1072
all 1073
all 1074
s 549
+ 1076 1
= 1077 542
imp 1078 89
all 1079
imp 1080 89
= 142 0
imp 1081 1082
+ 542 1
= 1084 549
imp 1085 89
all 1086
imp 1087 89
+ 853 127
v n10
= 1089 1090
v n15
= 184 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 831
all 1097
all 1098
+ 593 1
v n13
s 1101
* 1102 5
s 1103
= 1100 1104
imp 1105 89
all 1106
imp 1107 89
* 1 1104
+ 1109 394
= 17 1110
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
imp 1108 1115
imp 1116 89
imp 1117 89
imp 1099 1118
imp 1119 89
imp 1120 89
imp 807 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
v n14
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 831
all 1135
all 1136
v n12
s 1138
* 1139 5
s 1140
= 592 1141
imp 1142 89
all 1143
imp 1144 89
* 1 1141
+ 1146 142
= 17 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 1145 1152
imp 1153 89
imp 1154 89
imp 1137 1155
imp 1156 89
imp 1157 89
imp 807 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
= 184 720
imp 1167 89
all 1168
imp 1169 89
imp 1170 831
all 1171
all 1172
* 903 5
s 1174
= 695 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 127
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 807 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
* 59 720
= 1201 17
imp 1202 89
imp 1200 1203
imp 1204 89
imp 1205 89
imp 1166 1206
imp 1207 89
imp 1208 89
imp 1129 1209
imp 1210 89
imp 1211 89
imp 1091 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1088 1226
imp 1227 89
imp 1083 1228
imp 1229 89
+ 394 127
= 1231 542
v n11
= 184 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 831
all 1238
all 1239
s 853
* 1241 5
s 1242
= 1100 1243
imp 1244 89
all 1245
imp 1246 89
* 1 1243
+ 1248 394
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1247 1254
imp 1255 89
imp 1256 89
imp 1240 1257
imp 1258 89
imp 1259 89
imp 807 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 184 1090
imp 1269 89
all 1270
imp 1271 89
imp 1272 831
all 1273
all 1274
s 720
* 1276 5
s 1277
= 592 1278
imp 1279 89
all 1280
imp 1281 89
* 1 1278
+ 1283 142
= 17 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1282 1289
imp 1290 89
imp 1291 89
imp 1275 1292
imp 1293 89
imp 1294 89
imp 807 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
* 59 142
= 1304 17
imp 1200 1305
imp 1303 1306
imp 1268 1307
imp 1232 1308
imp 1230 1309
all 1310
all 1311
all 1312
all 1313
all 1314
all 1315
all 1316
= 695 17
imp 1318 89
all 1319
imp 1320 89
imp 1321 206
imp 1305 89
imp 1200 1323
imp 1324 89
imp 1325 89
imp 1303 1326
imp 1327 89
imp 1328 89
imp 1268 1329
imp 1330 89
imp 1331 89
imp 1232 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 405 1346
imp 1347 89
imp 1322 1348
imp 1349 89
imp 1350 206
imp 1321 1351
all 1352
all 1353
all 1354
= 592 127
imp 1356 89
all 1357
imp 1358 89
= 5 0
imp 1359 1360
= 128 142
imp 1362 89
all 1363
imp 1364 89
+ 542 127
= 1366 549
= 184 1138
imp 1368 89
all 1369
imp 1370 89
imp 1371 831
all 1372
all 1373
s 1090
* 1375 5
s 1376
= 1100 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 394
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1374 1391
imp 1392 89
imp 1393 89
imp 807 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
= 592 1243
imp 1403 89
all 1404
imp 1405 89
+ 1248 142
= 17 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1406 1412
imp 1413 89
imp 1414 89
imp 1240 1415
imp 1416 89
imp 1417 89
imp 807 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
* 59 394
= 1427 17
imp 1428 89
imp 1200 1429
imp 1430 89
imp 1431 89
imp 1426 1432
imp 1433 89
imp 1434 89
imp 1402 1435
imp 1436 89
imp 1437 89
imp 1367 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1365 1452
imp 1453 89
imp 1361 1454
imp 1455 89
imp 1359 206
imp 1426 1326
imp 1458 89
imp 1459 89
imp 1402 1460
imp 1461 89
imp 1462 89
imp 1367 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1365 1477
imp 1478 89
imp 1457 1479
imp 1480 89
imp 1481 119
imp 1456 1482
all 1483
all 1484
all 1485
all 1486
imp 1305 1230
imp 1200 1488
imp 1303 1489
imp 1268 1490
imp 1232 1491
all 1492
all 1493
all 1494
all 1495
all 1496
all 1497
all 1498
= 7 0
imp 1500 89
all 1501
imp 1502 89
= 51 0
imp 1503 1504
+ 0 127
= 1506 142
= 184 853
imp 1508 89
all 1509
imp 1510 89
imp 1511 831
all 1512
all 1513
* 1076 5
s 1515
= 1100 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 394
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 89
imp 1514 1530
imp 1531 89
imp 1532 89
imp 807 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 592 794
imp 1542 89
all 1543
imp 1544 89
+ 799 142
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 1553 89
imp 834 1554
imp 1555 89
imp 1556 89
imp 807 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
* 59 51
= 1566 17
imp 1567 89
imp 1200 1568
imp 1569 89
imp 1570 89
imp 1565 1571
imp 1572 89
imp 1573 89
imp 1541 1574
imp 1575 89
imp 1576 89
imp 1507 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 112 1591
imp 1592 89
imp 1505 1593
imp 1594 89
all 1595
imp 195 1504
+ 142 127
= 1598 142
= 592 1516
imp 1600 89
all 1601
imp 1602 89
+ 1521 142
= 17 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1603 1609
imp 1610 89
imp 1611 89
imp 1514 1612
imp 1613 89
imp 1614 89
imp 807 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 1571
imp 1624 89
imp 1625 89
imp 1541 1626
imp 1627 89
imp 1628 89
imp 1599 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 107 1643
imp 1644 89
imp 1597 1645
imp 1646 89
all 1647
* 5 394
s 1649
+ 1650 1
= 1651 817
imp 1652 89
all 1653
imp 1654 89
+ 822 1649
= 142 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1655 1661
imp 1662 89
imp 355 1663
imp 811 1664
all 1665
all 1666
imp 1667 835
imp 1668 89
imp 1669 89
imp 807 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
all 1678
s 161
+ 1680 1
= 1681 163
imp 1682 89
all 1683
imp 1684 89
imp 123 1685
imp 255 1686
imp 1359 1687
all 1688
all 1689
all 1690
all 1691
* 5 549
s 1693
+ 1694 1
= 1695 817
imp 1696 89
all 1697
imp 1698 89
+ 822 1693
= 142 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1699 1705
imp 1706 89
imp 355 1707
imp 713 1708
all 1709
all 1710
imp 1711 891
imp 1712 89
imp 1713 89
imp 807 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 907 1708
all 1723
all 1724
* 127 394
s 1726
+ 1727 1
= 1728 916
imp 1729 89
all 1730
imp 1731 89
+ 921 1726
= 17 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1732 1738
imp 1739 89
imp 1740 89
imp 1725 1741
imp 1742 89
imp 1743 89
imp 807 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1722 1752
all 1753
all 1754
all 1755
= 143 51
imp 1757 89
all 1758
imp 1759 89
imp 1760 1360
= 17 0
imp 1762 1360
* 5 853
s 1764
+ 1765 1
= 1766 817
imp 1767 89
all 1768
imp 1769 89
+ 822 1764
= 142 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1770 1776
imp 1777 89
imp 355 1778
imp 1002 1779
all 1780
all 1781
imp 1782 1021
imp 1783 89
imp 1784 89
imp 807 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
= 64 127
imp 1794 89
imp 1793 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 773 142
imp 1801 89
all 1802
imp 1803 89
imp 1762 89
* 142 1
= 1806 5
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1804 1812
imp 1813 89
imp 1800 1814
imp 1815 89
imp 1816 89
imp 1763 1817
imp 1818 89
imp 1819 89
imp 1761 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
all 1828
all 1829
= 773 17
imp 1831 89
all 1832
imp 1833 89
= 1 17
imp 778 1835
imp 446 1836
all 1837
imp 1838 89
imp 1834 1839
imp 1840 89
= 128 51
imp 1842 89
all 1843
imp 1844 89
imp 1845 1360
= 127 0
imp 1847 1360
* 5 720
s 1849
+ 1850 1
= 1851 817
imp 1852 89
all 1853
imp 1854 89
+ 822 1849
= 142 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1855 1861
imp 1862 89
imp 355 1863
imp 1002 1864
all 1865
all 1866
imp 1867 1021
imp 1868 89
imp 1869 89
imp 807 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
= 64 142
imp 1879 89
imp 1878 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
= 773 127
imp 1886 89
all 1887
imp 1888 89
imp 1847 89
= 268 5
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1890 1895
imp 1889 1896
imp 1897 89
imp 1885 1898
imp 1899 89
imp 1900 89
imp 1848 1901
imp 1902 89
imp 1903 89
imp 1846 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1841 1909
imp 1841 89
imp 1911 206
imp 1912 89
imp 1910 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
all 1918
all 1919
imp 1722 89
all 1921
imp 1922 89
all 1923
all 1924
imp 750 1894
imp 272 1926
all 1927
all 1928
all 1929
* 5 542
s 1931
+ 1932 1
= 1933 817
imp 1934 89
all 1935
imp 1936 89
+ 822 1931
= 142 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1937 1943
imp 1944 89
imp 355 1945
imp 811 1946
all 1947
all 1948
imp 1949 961
imp 1950 89
imp 1951 89
imp 807 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 769
all 1961
all 1962
imp 1725 987
imp 1964 89
imp 1965 89
imp 807 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
* 1 127
= 5 1975
imp 1976 89
imp 1878 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1974 1982
all 1983
all 1984
all 1985
imp 1867 1059
imp 1987 89
imp 1988 89
imp 807 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1878 119
imp 1997 1998
all 1999
all 2000
all 2001
all 2002
imp 713 1779
all 2004
all 2005
imp 2006 891
imp 2007 89
imp 2008 89
imp 807 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
+ 720 542
= 184 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 1779
all 2023
all 2024
* 394 127
s 2026
+ 2027 1
+ 542 142
s 2029
* 2030 5
s 2031
= 2028 2032
imp 2033 89
all 2034
imp 2035 89
* 1 2032
+ 2037 2026
= 17 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2036 2043
imp 2044 89
imp 2045 89
imp 2025 2046
imp 2047 89
imp 2048 89
imp 807 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2017 2057
all 2058
all 2059
imp 1722 2060
all 2061
all 2062
all 2063
imp 1170 1779
all 2065
all 2066
= 592 1175
imp 2068 89
all 2069
imp 2070 89
+ 1180 142
= 17 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2071 2077
imp 2078 89
imp 2079 89
imp 2067 2080
imp 2081 89
imp 2082 89
imp 807 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 1793 750
imp 2091 2092
imp 147 2093
all 2094
all 2095
all 2096
all 2097
all 2098
* 378 1
= 2100 163
imp 2101 89
all 2102
imp 2103 89
imp 2104 750
imp 1805 2105
all 2106
all 2107
all 2108
= 773 394
imp 2110 89
all 2111
imp 2112 89
* 5 1090
s 2114
+ 2115 1
= 2116 817
imp 2117 89
all 2118
imp 2119 89
+ 822 2114
= 142 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2120 2126
imp 2127 89
imp 355 2128
imp 1002 2129
all 2130
all 2131
imp 2132 1021
imp 2133 89
imp 2134 89
imp 807 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 1794
all 2144
* 394 1
= 2146 5
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 1511 2129
all 2152
all 2153
= 695 1516
imp 2155 89
all 2156
imp 2157 89
+ 1521 127
= 17 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2158 2164
imp 2165 89
imp 2166 89
imp 2154 2167
imp 2168 89
imp 2169 89
imp 807 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 527
all 2179
= 143 17
imp 2181 89
all 2182
imp 2183 89
imp 2180 2184
imp 2184 2180
imp 2186 89
imp 2185 2187
imp 2188 89
imp 2151 2189
imp 2145 2190
imp 1805 2191
imp 2113 2192
all 2193
all 2194
all 2195
all 2196
all 2197
+ 394 1
= 2199 51
imp 2200 89
all 2201
imp 2202 89
imp 2203 1762
imp 1847 1762
imp 1170 2129
all 2206
all 2207
imp 2208 1189
imp 2209 89
imp 2210 89
imp 807 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
* 1 17
= 2220 142
imp 2221 89
imp 2219 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
= 2146 17
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 1890 2232
imp 2113 2233
imp 2234 89
imp 2227 2235
imp 2236 89
imp 2237 89
imp 2205 2238
imp 2239 89
imp 2240 89
imp 2204 2241
imp 2242 89
imp 1793 1794
imp 2243 2244
all 2245
all 2246
all 2247
all 2248
all 2249
all 2244
imp 1822 2251
all 2252
all 2253
all 2254
all 2255
imp 1822 1813
all 2257
all 2258
all 2259
all 2260
imp 1793 527
all 2262
imp 1822 2263
all 2264
all 2265
all 2266
all 2267
= 0 0
imp 2269 1360
= 64 0
imp 2271 89
imp 1878 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2269 89
imp 2278 1895
imp 1889 2279
imp 2280 89
imp 2277 2281
imp 2282 89
imp 2283 89
imp 2270 2284
imp 2285 89
imp 2286 89
imp 1846 2287
imp 2288 89
imp 2289 1360
all 2290
all 2291
all 2292
imp 1822 1761
all 2294
all 2295
all 2296
all 2297
= 1084 51
imp 2299 89
all 2300
imp 2301 89
imp 2302 1847
imp 1082 1847
* 5 1233
s 2305
+ 2306 1
= 2307 817
imp 2308 89
all 2309
imp 2310 89
+ 822 2305
= 142 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
imp 355 2319
imp 1511 2320
all 2321
all 2322
imp 2323 2167
imp 2324 89
imp 2325 89
imp 807 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
= 1975 394
imp 2335 89
imp 2334 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
= 773 542
imp 2342 89
all 2343
imp 2344 89
imp 1082 89
* 542 1
= 2347 127
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 2346 2352
imp 2345 2353
imp 2354 89
imp 2341 2355
imp 2356 89
imp 2357 89
imp 2304 2358
imp 2359 89
imp 2360 89
imp 2303 2361
imp 2362 89
imp 2302 1360
imp 1082 1360
imp 1002 2320
all 2366
all 2367
imp 2368 1021
imp 2369 89
imp 2370 89
imp 807 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
= 64 394
imp 2380 89
imp 2379 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
= 2347 5
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2346 2391
imp 2345 2392
imp 2393 89
imp 2386 2394
imp 2395 89
imp 2396 89
imp 2365 2397
imp 2398 89
imp 2399 89
imp 2364 2400
imp 2401 89
= 127 5
imp 2402 2403
imp 2363 2404
all 2405
all 2406
all 2407
all 2408
all 2409
all 2410
imp 750 89
imp 1825 206
all 2413
imp 2412 2414
all 2415
all 2416
imp 298 89
imp 1915 206
all 2419
imp 2418 2420
all 2421
all 2422
imp 1915 259
all 2424
imp 2425 298
all 2426
all 2427
imp 1915 207
all 2429
imp 2430 298
all 2431
all 2432
= 1 127
imp 778 2434
imp 527 2435
all 2436
imp 2437 89
imp 1889 2438
imp 2439 89
imp 1760 1762
imp 1082 1762
imp 2067 1189
imp 2443 89
imp 2444 89
imp 807 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 2381
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2346 1811
imp 1804 2459
imp 2460 89
imp 2458 2461
imp 2462 89
imp 2463 89
imp 2442 2464
imp 2465 89
imp 2466 89
imp 2441 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2440 2472
imp 2440 89
imp 2474 1360
imp 2475 89
imp 2473 2476
imp 2477 89
imp 1722 527
imp 2478 2479
all 2480
all 2481
all 2482
all 2483
imp 1722 259
all 2485
all 2486
imp 259 2487
all 2488
imp 201 2269
= 1598 394
= 1100 1278
imp 2492 89
all 2493
imp 2494 89
+ 1283 394
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2495 2501
imp 2502 89
imp 2503 89
imp 1275 2504
imp 2505 89
imp 2506 89
imp 807 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
* 59 0
= 2516 17
imp 2517 89
imp 1200 2518
imp 2519 89
imp 2520 89
imp 1623 2521
imp 2522 89
imp 2523 89
imp 2515 2524
imp 2525 89
imp 2526 89
imp 2491 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 219 2541
imp 2542 89
imp 2490 2543
imp 2544 89
imp 201 2545
all 2546
all 2547
+ 313 17
= 2549 142
= 1100 142
imp 2551 89
all 2552
imp 2553 89
imp 2554 1360
= 143 394
imp 2556 89
all 2557
imp 2558 89
+ 549 127
= 2560 720
= 184 1101
imp 2562 89
all 2563
imp 2564 89
imp 2565 831
all 2566
all 2567
s 1233
* 2569 5
s 2570
= 1100 2571
imp 2572 89
all 2573
imp 2574 89
* 1 2571
+ 2576 394
= 17 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2575 2582
imp 2583 89
imp 2584 89
imp 2568 2585
imp 2586 89
imp 2587 89
imp 807 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
= 592 1377
imp 2597 89
all 2598
imp 2599 89
+ 1382 142
= 17 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2600 2606
imp 2607 89
imp 2608 89
imp 1374 2609
imp 2610 89
imp 2611 89
imp 807 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 1432
imp 2621 89
imp 2622 89
imp 2596 2623
imp 2624 89
imp 2625 89
imp 2561 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2559 2640
imp 2641 89
imp 2555 2642
imp 2643 89
= 1100 591
imp 2645 89
all 2646
imp 2647 89
imp 2648 206
= 592 394
imp 2650 89
all 2651
imp 2652 89
+ 1076 127
= 2654 720
= 184 1139
imp 2656 89
all 2657
imp 2658 89
imp 2659 831
all 2660
all 2661
s 1375
* 2663 5
s 2664
= 592 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 142
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
imp 2678 89
imp 2662 2679
imp 2680 89
imp 2681 89
imp 807 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 1326
imp 2691 89
imp 2692 89
imp 2596 2693
imp 2694 89
imp 2695 89
imp 2655 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2653 2710
imp 2711 89
imp 2649 2712
imp 2713 89
s 593
+ 2715 1
= 2716 591
imp 2717 89
all 2718
imp 2719 89
imp 2720 231
= 2654 1276
= 184 1102
imp 2723 89
all 2724
imp 2725 89
imp 2726 831
all 2727
all 2728
s 2569
* 2730 5
s 2731
= 1100 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 394
= 17 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
imp 2745 89
imp 2729 2746
imp 2747 89
imp 2748 89
imp 807 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
+ 394 142
* 59 2758
= 2759 17
imp 2760 89
imp 1200 2761
imp 2762 89
imp 2763 89
imp 2690 2764
imp 2765 89
imp 2766 89
imp 2757 2767
imp 2768 89
imp 2769 89
imp 2722 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 597 2784
imp 2785 89
imp 2721 2786
imp 2787 89
imp 2714 2788
imp 2644 2789
imp 2550 2790
all 2791
all 2792
all 2793
all 2794
all 2795
= 592 313
imp 2797 89
all 2798
imp 2799 89
imp 2800 206
= 695 142
imp 2802 89
all 2803
imp 2804 89
+ 903 127
= 2806 549
= 184 2569
imp 2808 89
all 2809
imp 2810 89
imp 2811 831
all 2812
all 2813
s 1241
* 2815 5
s 2816
= 592 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 142
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2814 2831
imp 2832 89
imp 2833 89
imp 807 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 1326
imp 2843 89
imp 2844 89
imp 1402 2845
imp 2846 89
imp 2847 89
imp 2807 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2805 2862
imp 2863 89
imp 2801 2864
imp 2865 89
+ 914 1
= 2867 313
imp 2868 89
all 2869
imp 2870 89
imp 2871 231
= 695 591
imp 2873 89
all 2874
imp 2875 89
= 2806 1076
= 1100 2665
imp 2878 89
all 2879
imp 2880 89
+ 2670 394
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2881 2887
imp 2888 89
imp 2889 89
imp 2662 2890
imp 2891 89
imp 2892 89
imp 807 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2842 2764
imp 2902 89
imp 2903 89
imp 2901 2904
imp 2905 89
imp 2906 89
imp 2877 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2876 2921
imp 2922 89
imp 2872 2923
imp 2924 89
imp 2866 2925
imp 1456 2926
all 2927
all 2928
all 2929
all 2930
imp 1350 89
all 2932
imp 2933 89
all 2934
all 2935
imp 2402 89
all 2937
imp 2938 89
imp 2939 1835
all 2940
imp 1822 2941
all 2942
all 2943
all 2944
all 2945
imp 231 89
all 2947
imp 2948 89
imp 2949 206
all 2950
imp 298 298
imp 102 2952
all 2953
imp 2954 89
imp 92 2955
imp 2956 89
imp 2957 89
imp 102 2958
imp 2959 89
all 2960
+ 69 1
= 2962 127
imp 2963 89
imp 453 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 259 2972
all 2973
all 2974
imp 1762 2434
+ 268 5
= 2977 142
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 453 2982
imp 2983 89
imp 523 2984
imp 2985 89
imp 2976 2986
imp 2987 89
imp 2966 2988
all 2989
all 2990
all 2991
all 2992
imp 1360 1835
+ 70 5
= 2995 127
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 409 3000
imp 3001 89
imp 255 3002
imp 3003 89
imp 2994 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
all 3009
all 3010
imp 446 298
imp 527 3012
all 3013
imp 3014 89
imp 298 3015
imp 3016 89
imp 3017 89
imp 446 3018
imp 3019 89
imp 527 298
imp 446 3021
all 3022
imp 3023 89
imp 446 3024
imp 3025 89
imp 3026 89
imp 298 3027
imp 3028 89
imp 3020 3029
all 3030
all 3031
all 3032
= 268 18
imp 3034 89
all 3035
imp 3036 89
imp 3037 1894
imp 272 3038
all 3039
all 3040
all 3041
imp 3037 272
imp 1894 3043
all 3044
all 3045
all 3046
+ 17 163
+ 0 268
= 3048 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 750
all 3057
all 3058
* 394 5
+ 142 3060
+ 127 2146
= 3061 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
+ 127 3060
+ 17 2146
= 3070 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
= 3061 3071
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3078 3085
imp 3069 3086
all 3087
all 3088
all 3089
all 3090
* 142 5
+ 127 3092
+ 17 1806
= 3093 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
+ 17 3092
+ 127 1806
= 3102 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3101 3110
all 3111
all 3112
all 3113
= 1806 127
imp 3115 89
all 3116
imp 3117 89
imp 3101 3078
imp 3118 3119
all 3120
all 3121
all 3122
all 3123
imp 750 3056
all 3125
all 3126
imp 398 298
imp 527 3128
all 3129
imp 3130 89
imp 527 3131
imp 3132 89
imp 3133 89
imp 446 3134
imp 3135 89
imp 446 3128
all 3137
imp 3138 89
imp 527 3139
imp 3140 89
imp 3141 89
imp 298 3142
imp 3143 89
imp 3136 3144
imp 3069 3145
all 3146
all 3147
all 3148
all 3149
= 7 142
imp 3151 89
all 3152
imp 3153 89
+ 378 1
= 3155 142
imp 3156 89
imp 3154 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 523 3162
imp 3163 89
imp 1763 3164
imp 3165 89
imp 2966 3166
all 3167
all 3168
all 3169
all 3170
imp 1360 206
imp 255 2969
imp 3173 89
imp 3172 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
all 3179
all 3180
= 695 394
imp 3182 89
all 3183
imp 3184 89
* 142 127
+ 3186 17
= 3187 394
imp 3188 89
imp 3185 3189
imp 3190 89
= 7 394
imp 3192 89
all 3193
imp 3194 89
+ 3092 1
= 3196 394
imp 3197 89
imp 3195 3198
imp 3199 89
= 17 1
imp 3201 89
imp 2403 3202
imp 3203 89
imp 3200 3204
imp 3191 3205
all 3206
all 3207
all 3208
all 3209
all 3210
all 3211
imp 2988 2966
imp 3166 3213
imp 523 3214
all 3215
all 3216
all 3217
all 3218
imp 2988 2963
imp 3166 3220
all 3221
all 3222
all 3223
all 3224
+ 142 268
= 3048 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3006 3233
all 3234
all 3235
all 3236
= 5 17
imp 1847 3238
= 184 142
imp 3240 89
all 3241
imp 3242 89
+ 1806 17
= 3244 127
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3243 3249
imp 3250 89
imp 389 3251
imp 3252 89
imp 3239 3253
imp 3254 89
imp 398 3021
all 3256
imp 3257 89
imp 446 3258
imp 3259 89
imp 3260 89
imp 527 3261
imp 3262 89
imp 3144 3263
imp 3255 3264
all 3265
all 3266
all 3267
all 3268
imp 3020 89
all 3270
imp 3271 89
imp 405 3272
all 3273
all 3274
all 3275
all 3272
all 3277
imp 750 2104
all 3279
all 3280
all 3281
= 268 394
imp 3283 89
all 3284
imp 3285 89
= 268 142
imp 3287 89
all 3288
imp 3289 89
= 59 542
imp 3291 89
all 3292
imp 3293 89
imp 398 527
imp 3294 3295
all 3296
imp 3297 89
imp 3290 3298
imp 3299 89
imp 3300 89
imp 3286 3301
imp 3302 89
* 17 394
= 59 3304
imp 3305 89
all 3306
imp 3307 89
* 17 142
= 59 3309
imp 3310 89
all 3311
imp 3312 89
* 17 127
= 59 3314
imp 3315 89
all 3316
imp 3317 89
imp 3313 3318
imp 3308 3319
imp 3303 3320
all 3321
all 3322
all 3323
all 3324
all 3325
imp 119 750
all 3327
all 3328
imp 298 769
imp 446 3330
all 3331
= 55 17
imp 3333 89
all 3334
imp 3335 89
imp 298 768
imp 446 3337
all 3338
imp 3339 89
imp 97 3340
imp 3341 89
imp 3342 89
imp 3336 3343
imp 3344 89
imp 3332 3345
all 3346
all 3347
imp 446 769
imp 298 3349
all 3350
= 59 378
imp 3352 89
all 3353
imp 3354 89
imp 3355 446
imp 446 3355
imp 3357 89
imp 3356 3358
imp 3359 89
imp 3351 3360
all 3361
all 3362
all 3363
imp 527 769
imp 298 3365
all 3366
imp 3355 298
imp 298 3355
imp 3369 89
imp 3368 3370
imp 3371 89
imp 3367 3372
all 3373
all 3374
all 3375
imp 272 89
imp 276 89
imp 1895 3378
imp 3377 3379
imp 2440 3380
all 3381
all 3382
all 3383
= 773 549
imp 3385 89
all 3386
imp 3387 89
= 59 720
imp 3389 89
all 3390
imp 3391 89
= 1 549
imp 778 3393
imp 3392 3394
all 3395
imp 3396 89
imp 3388 3397
imp 3398 89
= 394 0
imp 3400 89
+ 549 1
= 3402 51
imp 3403 89
all 3404
imp 3405 89
imp 3406 1847
imp 3400 1847
* 5 1138
s 3409
+ 3410 1
= 3411 817
imp 3412 89
all 3413
imp 3414 89
+ 822 3409
= 142 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3415 3421
imp 3422 89
imp 355 3423
imp 1511 3424
all 3425
all 3426
imp 3427 2167
imp 3428 89
imp 3429 89
imp 807 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
= 2220 542
imp 3439 89
imp 3438 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
* 549 1
= 3446 17
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3401 3451
imp 3388 3452
imp 3453 89
imp 3445 3454
imp 3455 89
imp 3456 89
imp 3408 3457
imp 3458 89
imp 3459 89
imp 3407 3460
imp 3461 89
imp 3406 1762
imp 1170 3424
all 3464
all 3465
imp 3466 1189
imp 3467 89
imp 3468 89
imp 807 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 2381
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
= 3446 5
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 2346 3487
imp 3388 3488
imp 3489 89
imp 3482 3490
imp 3491 89
imp 3492 89
imp 2442 3493
imp 3494 89
imp 3495 89
imp 3463 3496
imp 3497 89
+ 127 17
= 3499 0
imp 3406 3500
* 394 142
= 3502 0
imp 3503 3500
+ 853 720
= 184 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 3424
all 3510
all 3511
+ 549 542
s 3513
* 3514 5
s 3515
= 695 3516
imp 3517 89
all 3518
imp 3519 89
* 1 3516
+ 3521 127
= 17 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 3520 3527
imp 3528 89
imp 3529 89
imp 3512 3530
imp 3531 89
imp 3532 89
imp 807 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
* 1 69
* 542 394
= 3542 3543
imp 3544 89
imp 3541 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3503 89
= 3446 69
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3551 3556
imp 3388 3557
imp 3558 89
imp 3550 3559
imp 3560 89
imp 3561 89
imp 3504 3562
imp 3563 89
imp 3564 89
imp 3501 3565
imp 3566 89
imp 3498 3567
imp 3462 3568
imp 2346 3569
imp 3401 3570
imp 3399 3571
all 3572
all 3573
all 3574
all 3575
all 3576
all 3577
all 3578
imp 1360 89
imp 3503 1847
= 64 3543
imp 3582 89
imp 3438 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3551 3487
imp 3388 3589
imp 3590 89
imp 3588 3591
imp 3592 89
imp 3593 89
imp 3581 3594
imp 3595 89
imp 3596 89
imp 3407 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3400 1762
= 64 542
imp 3604 89
imp 3477 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3401 3487
imp 3388 3611
imp 3612 89
imp 3610 3613
imp 3614 89
imp 3615 89
imp 3603 3616
imp 3617 89
imp 3618 89
imp 3463 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3406 1360
imp 1002 3424
all 3626
all 3627
imp 3628 1021
imp 3629 89
imp 3630 89
imp 807 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 2381
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 3490
imp 3645 89
imp 3646 89
imp 2365 3647
imp 3648 89
imp 3649 89
imp 3625 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
= 17 8
imp 3655 3656
imp 3624 3657
imp 3602 3658
all 3659
all 3660
all 3661
imp 207 3662
imp 3580 3663
imp 2440 3664
all 3665
all 3666
all 3667
= 59 549
imp 3669 89
all 3670
imp 3671 89
= 1 542
imp 778 3673
imp 3672 3674
all 3675
imp 3676 89
imp 2345 3677
imp 3678 89
imp 3679 3602
imp 3679 89
imp 3681 1762
imp 3682 89
imp 3680 3683
imp 3684 89
imp 3679 3624
imp 3681 1360
imp 3687 89
imp 3686 3688
imp 3689 89
imp 3679 3655
imp 3681 206
imp 3692 89
imp 3691 3693
imp 3694 89
imp 3695 3656
imp 3690 3696
imp 3685 3697
all 3698
all 3699
all 3700
imp 207 3701
imp 3580 3702
all 3703
all 3704
all 3705
imp 1350 259
imp 405 3707
all 3708
all 3709
all 3710
imp 2871 206
imp 2901 2845
imp 3713 89
imp 3714 89
imp 2877 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 2876 3729
imp 3730 89
imp 3712 3731
imp 3732 89
* 313 5
* 1 183
= 3734 3735
imp 3733 3736
imp 1456 3737
all 3738
all 3739
all 3740
all 3741
imp 206 1360
= 52 5
imp 3744 89
imp 1878 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
= 268 51
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 207 3755
imp 1889 3756
imp 3757 89
imp 3750 3758
imp 3759 89
imp 3760 89
imp 3743 3761
imp 3762 89
imp 3763 89
imp 1846 3764
imp 3765 89
imp 1722 3766
imp 1889 3767
all 3768
all 3769
all 3770
imp 2203 1360
imp 2143 1795
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 1805 2151
imp 2113 3778
imp 3779 89
imp 3777 3780
imp 3781 89
imp 3782 89
imp 1763 3783
imp 3784 89
imp 3785 89
imp 3772 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 1835
imp 1997 3792
all 3793
all 3794
imp 1834 3795
all 3796
all 3797
imp 1915 1909
imp 1841 3799
all 3800
all 3801
all 3802
= 1 142
imp 778 3804
imp 398 3805
all 3806
imp 3807 89
imp 1804 3808
imp 3809 89
imp 3810 3791
imp 3810 89
imp 3812 206
imp 3813 89
imp 3811 3814
imp 3815 89
imp 3816 1835
imp 1997 3817
all 3818
all 3819
imp 1841 3820
all 3821
all 3822
+ 542 394
s 3824
+ 3825 1
= 3826 394
imp 3827 89
all 3828
imp 3829 89
imp 3830 1847
= 2199 3824
imp 3832 89
all 3833
imp 3834 89
+ 720 127
= 3836 3505
+ 1130 1101
= 184 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 831
all 3843
all 3844
+ 1138 1233
s 3846
* 3847 5
s 3848
= 1100 3849
imp 3850 89
all 3851
imp 3852 89
* 1 3849
+ 3854 394
= 17 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3853 3860
imp 3861 89
imp 3862 89
imp 3845 3863
imp 3864 89
imp 3865 89
imp 807 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
= 592 2571
imp 3875 89
all 3876
imp 3877 89
+ 2576 142
= 17 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3878 3884
imp 3885 89
imp 3886 89
imp 2568 3887
imp 3888 89
imp 3889 89
imp 807 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
* 59 549
= 3899 17
imp 3900 89
imp 1200 3901
imp 3902 89
imp 3903 89
imp 3898 3904
imp 3905 89
imp 3906 89
imp 3874 3907
imp 3908 89
imp 3909 89
imp 3837 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3835 3924
imp 3925 89
imp 3831 3926
imp 3927 89
+ 1090 853
= 184 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 831
all 3934
all 3935
+ 720 549
s 3937
* 3938 5
s 3939
= 695 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 127
= 17 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
imp 3953 89
imp 3936 3954
imp 3955 89
imp 3956 89
imp 807 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
* 378 5
= 3966 1
imp 3965 3967
imp 1623 3968
imp 2515 3969
imp 3928 3970
all 3971
all 3972
all 3973
all 3974
all 3975
all 3976
= 25 51
imp 3978 89
all 3979
imp 3980 89
imp 3981 2414
all 3982
all 3983
imp 1504 1360
= 64 51
imp 3986 89
imp 1878 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 1504 89
imp 3993 1895
imp 1889 3994
imp 3995 89
imp 3992 3996
imp 3997 89
imp 3998 89
imp 3985 3999
imp 4000 89
imp 4001 89
imp 1846 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 206
all 4008
all 4009
imp 1841 4007
imp 4011 1913
imp 4012 89
imp 4013 206
all 4014
all 4015
imp 1360 1762
= 64 17
imp 4018 89
imp 2453 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 3580 1811
imp 1804 4025
imp 4026 89
imp 4024 4027
imp 4028 89
imp 4029 89
imp 4017 4030
imp 4031 89
imp 4032 89
imp 2441 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 2440 4038
imp 4039 2476
imp 4040 89
imp 4041 89
imp 972 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 206
all 4048
all 4049
imp 1200 4042
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
all 4058
all 4059
imp 2219 1880
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 1890 2151
imp 2113 4066
imp 4067 89
imp 4065 4068
imp 4069 89
imp 4070 89
imp 2205 4071
imp 4072 89
imp 4073 89
imp 2204 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 2143 1880
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 4068
imp 4085 89
imp 4086 89
imp 1848 4087
imp 4088 89
imp 4089 89
imp 3772 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 119
imp 4079 4096
all 4097
all 4098
all 4099
all 4100
imp 1793 2381
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 2461
imp 4107 89
imp 4108 89
imp 2365 4109
imp 4110 89
imp 4111 89
imp 1761 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 2440 4117
imp 2474 206
imp 4119 89
imp 4118 4120
imp 4121 89
imp 4122 119
imp 2478 4123
all 4124
all 4125
all 4126
all 4127
imp 1514 2167
imp 4129 89
imp 4130 89
imp 807 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 2203 1847
imp 1360 1847
imp 2178 4019
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 3580 2151
imp 2113 4147
imp 4148 89
imp 4146 4149
imp 4150 89
imp 4151 89
imp 4141 4152
imp 4153 89
imp 4154 89
imp 4140 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 3810 4160
imp 3812 1762
imp 4162 89
imp 4161 4163
imp 4164 89
imp 4165 89
imp 4139 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 2219 4019
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 4149
imp 4177 89
imp 4178 89
imp 4017 4179
imp 4180 89
imp 4181 89
imp 2204 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 3810 4187
imp 3812 1360
imp 4189 89
imp 4188 4190
imp 4191 89
imp 4192 89
imp 4139 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 119
imp 4171 4199
all 4200
all 4201
all 4202
all 4203
= 695 1278
imp 4205 89
all 4206
imp 4207 89
+ 1283 127
= 17 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4208 4214
imp 4215 89
imp 4216 89
imp 1275 4217
imp 4218 89
imp 4219 89
imp 807 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
= 1 394
imp 778 4229
imp 3294 4230
all 4231
imp 4232 89
imp 2113 4233
imp 4234 89
imp 2302 1082
imp 1360 1082
imp 1272 2320
all 4238
all 4239
imp 4240 4217
imp 4241 89
imp 4242 89
imp 807 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 4019
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 3580 2391
imp 2345 4257
imp 4258 89
imp 4256 4259
imp 4260 89
imp 4261 89
imp 4237 4262
imp 4263 89
imp 4264 89
imp 4236 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4235 4270
imp 4235 89
imp 4272 1847
imp 4273 89
imp 4271 4274
imp 4275 89
imp 4276 89
imp 4228 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
= 184 1375
imp 4283 89
all 4284
imp 4285 89
imp 4286 831
all 4287
all 4288
s 1276
* 4290 5
s 4291
= 695 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 127
= 17 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
imp 4305 89
imp 4289 4306
imp 4307 89
imp 4308 89
imp 807 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 2334 4019
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 4259
imp 4323 89
imp 4324 89
imp 4141 4325
imp 4326 89
imp 4327 89
imp 2303 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4235 4333
imp 4272 1762
imp 4335 89
imp 4334 4336
imp 4337 89
imp 4338 89
imp 4317 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
= 593 0
imp 4345 1360
= 64 903
imp 4347 89
imp 2143 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4345 89
imp 4354 2151
imp 2113 4355
imp 4356 89
imp 4353 4357
imp 4358 89
imp 4359 89
imp 4346 4360
imp 4361 89
imp 4362 89
imp 3772 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 3810 4368
imp 4369 3814
imp 4370 89
= 5 25
imp 4371 4372
imp 4344 4373
imp 4282 4374
all 4375
all 4376
all 4377
all 4378
all 4379
= 3187 0
imp 4381 1360
+ 3502 127
= 64 4383
imp 4384 89
imp 2143 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4381 89
imp 4391 2151
imp 2113 4392
imp 4393 89
imp 4390 4394
imp 4395 89
imp 4396 89
imp 4382 4397
imp 4398 89
imp 4399 89
imp 3772 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 3810 4405
imp 4406 3814
imp 4407 89
imp 4408 206
all 4409
imp 453 4410
imp 259 4411
all 4412
all 4413
all 4414
* 1090 853
+ 4416 720
= 184 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 831
all 4422
all 4423
* 720 549
+ 4425 542
s 4426
* 4427 5
s 4428
= 695 4429
imp 4430 89
all 4431
imp 4432 89
* 1 4429
+ 4434 127
= 17 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 4433 4440
imp 4441 89
imp 4442 89
imp 4424 4443
imp 4444 89
imp 4445 89
imp 807 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 3438 4019
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 3580 3487
imp 3388 4460
imp 4461 89
imp 4459 4462
imp 4463 89
imp 4464 89
imp 4141 4465
imp 4466 89
imp 4467 89
imp 3407 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 3679 4473
imp 4474 3683
imp 4475 89
imp 4476 89
imp 4454 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
= 184 4416
imp 4483 89
all 4484
imp 4485 89
imp 4486 831
all 4487
all 4488
s 4425
* 4490 5
s 4491
= 695 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 127
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
imp 4505 89
imp 4489 4506
imp 4507 89
imp 4508 89
imp 807 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 3477 4019
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 4462
imp 4523 89
imp 4524 89
imp 4017 4525
imp 4526 89
imp 4527 89
imp 3463 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 3679 4533
imp 4534 3688
imp 4535 89
imp 4536 89
imp 4517 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 119
imp 4482 4543
all 4544
all 4545
imp 453 4546
all 4547
all 4548
all 4549
imp 713 2129
all 4551
all 4552
imp 4553 891
imp 4554 89
imp 4555 89
imp 807 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
= 150 0
imp 2302 4565
* 1 142
= 4567 0
imp 4568 4565
+ 853 549
= 184 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 2320
all 4575
all 4576
+ 549 394
s 4578
* 4579 5
s 4580
= 695 4581
imp 4582 89
all 4583
imp 4584 89
* 1 4581
+ 4586 127
= 17 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4585 4592
imp 4593 89
imp 4594 89
imp 4577 4595
imp 4596 89
imp 4597 89
imp 807 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
= 1975 1649
imp 4607 89
imp 4606 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4568 89
imp 4614 2352
imp 2345 4615
imp 4616 89
imp 4613 4617
imp 4618 89
imp 4619 89
imp 4569 4620
imp 4621 89
imp 4622 89
imp 4566 4623
imp 4624 89
imp 4564 4625
imp 2363 4626
imp 2346 4627
imp 2345 4628
all 4629
all 4630
all 4631
all 4632
all 4633
all 4634
= 1100 1175
imp 4636 89
all 4637
imp 4638 89
+ 1180 394
= 17 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4639 4645
imp 4646 89
imp 4647 89
imp 2208 4648
imp 4649 89
imp 4650 89
imp 807 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
= 1726 0
imp 4660 1762
* 142 542
= 64 4662
imp 4663 89
imp 3477 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4660 89
imp 4670 3487
imp 3388 4671
imp 4672 89
imp 4669 4673
imp 4674 89
imp 4675 89
imp 4661 4676
imp 4677 89
imp 4678 89
imp 3463 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 3400 1360
imp 3639 3605
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 3613
imp 4691 89
imp 4692 89
imp 4685 4693
imp 4694 89
imp 4695 89
imp 3625 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
+ 1 127
= 5 4702
imp 4701 4703
imp 4684 4704
imp 4659 4705
all 4706
all 4707
all 4708
imp 3580 4709
imp 1889 4710
all 4711
all 4712
all 4713
= 184 51
imp 4715 89
all 4716
imp 4717 89
imp 4718 1664
all 4719
all 4720
* 772 5
s 4722
= 695 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 127
= 17 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
imp 4736 89
imp 4721 4737
imp 4738 89
imp 4739 89
imp 807 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
all 4748
= 3186 0
imp 4750 1762
= 64 3502
imp 4752 89
imp 2219 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4750 89
imp 4759 2151
imp 2113 4760
imp 4761 89
imp 4758 4762
imp 4763 89
imp 4764 89
imp 4751 4765
imp 4766 89
imp 4767 89
imp 2204 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
+ 1 51
= 5 4774
imp 4095 4775
imp 4773 4776
all 4777
all 4778
imp 207 4779
imp 1834 4780
all 4781
all 4782
* 1090 1241
= 184 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 831
all 4789
all 4790
* 720 1076
s 4792
* 4793 5
s 4794
= 695 4795
imp 4796 89
all 4797
imp 4798 89
* 1 4795
+ 4800 127
= 17 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4799 4806
imp 4807 89
imp 4808 89
imp 4791 4809
imp 4810 89
imp 4811 89
imp 807 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 3406 1082
imp 1272 3424
all 4822
all 4823
imp 4824 4217
imp 4825 89
imp 4826 89
imp 807 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 4019
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 4462
imp 4841 89
imp 4842 89
imp 4237 4843
imp 4844 89
imp 4845 89
imp 4821 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 3679 4851
imp 3681 1847
imp 4853 89
imp 4852 4854
imp 4855 89
imp 4856 89
imp 4820 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4517 4477
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
= 591 0
imp 4868 1360
= 64 593
imp 4870 89
imp 2379 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4868 89
imp 4877 2391
imp 2345 4878
imp 4879 89
imp 4876 4880
imp 4881 89
imp 4882 89
imp 4869 4883
imp 4884 89
imp 4885 89
imp 2364 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4235 4891
imp 4272 206
imp 4893 89
imp 4892 4894
imp 4895 89
+ 8 51
= 17 4897
imp 4896 4898
imp 4867 4899
imp 4862 4900
all 4901
all 4902
all 4903
imp 1841 4904
all 4905
all 4906
* 853 720
= 184 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 831
all 4913
all 4914
* 549 542
s 4916
* 4917 5
s 4918
= 695 4919
imp 4920 89
all 4921
imp 4922 89
* 1 4919
+ 4924 127
= 17 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
imp 4932 89
imp 4915 4933
imp 4934 89
imp 4935 89
imp 807 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 4339
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 2302 1762
imp 1170 2320
all 4951
all 4952
imp 4953 1189
imp 4954 89
imp 4955 89
imp 807 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 4019
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 4259
imp 4970 89
imp 4971 89
imp 4017 4972
imp 4973 89
imp 4974 89
imp 4950 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4235 4980
imp 4272 1360
imp 4982 89
imp 4981 4983
imp 4984 89
imp 4985 89
imp 1200 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
= 5 42
imp 4991 4992
imp 4949 4993
all 4994
all 4995
all 4996
imp 785 4997
all 4998
imp 1762 206
+ 163 1
= 5001 17
imp 5002 89
imp 3154 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 523 5008
imp 5009 89
imp 5000 5010
imp 5011 89
imp 4139 4477
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 1200 4537
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 4992
imp 5017 5023
all 5024
all 5025
imp 5012 5026
imp 2440 5027
all 5028
all 5029
all 5030
all 2964
imp 5032 89
imp 3176 5033
all 5034
all 5035
all 5036
s 148
+ 5038 1
= 5039 150
imp 5040 89
all 5041
imp 5042 89
imp 123 5043
imp 1359 5044
all 5045
all 5046
all 5047
all 5048
* 17 6
= 695 5050
imp 5051 89
all 5052
imp 5053 89
imp 3176 5054
imp 255 5055
all 5056
all 5057
all 5058
= 5001 142
imp 5060 89
all 5061
imp 5062 89
imp 219 5063
imp 5063 219
imp 5065 89
imp 5064 5066
imp 5067 89
imp 3166 5068
imp 523 5069
all 5070
all 5071
all 5072
all 5073
= 162 127
imp 5075 89
all 5076
imp 5077 89
* 142 183
= 695 5079
imp 5080 89
all 5081
imp 5082 89
imp 1847 206
= 3196 127
imp 5085 89
imp 3195 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 389 5091
imp 5092 89
imp 5084 5093
imp 5094 89
imp 5095 779
imp 5083 5096
imp 5078 5097
imp 389 5098
all 5099
all 5100
all 5101
all 5102
* 127 6
= 183 5104
imp 5105 5096
imp 389 5106
all 5107
all 5108
all 5109
all 5110
= 184 1076
imp 5112 89
all 5113
imp 5114 89
imp 5115 1864
all 5116
all 5117
* 2715 5
s 5119
= 695 5120
imp 5121 89
all 5122
imp 5123 89
* 1 5120
+ 5125 127
= 17 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5124 5131
imp 5132 89
imp 5133 89
imp 5118 5134
imp 5135 89
imp 5136 89
imp 807 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
* 5 127
= 1 5146
imp 5145 5147
imp 1997 5148
all 5149
all 5150
all 5151
all 5152
s 163
+ 5154 1
= 5155 69
imp 5156 89
all 5157
imp 5158 89
imp 5159 1321
all 5160
all 5161
all 5162
= 246 549
imp 5164 89
all 5165
imp 5166 89
= 542 0
imp 5168 1762
= 7 720
imp 5170 89
all 5171
imp 5172 89
* 549 127
+ 5174 1
= 5175 394
imp 5176 89
imp 5173 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5167 5182
imp 5183 89
imp 5169 5184
imp 5185 89
imp 5168 1360
* 549 17
+ 5188 1
= 5189 142
imp 5190 89
imp 5173 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5167 5196
imp 5197 89
imp 5187 5198
imp 5199 89
imp 5168 206
* 549 5
+ 5202 1
= 5203 542
imp 5204 89
imp 5173 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5167 5210
imp 5211 89
imp 5201 5212
imp 5213 89
* 542 208
= 593 5215
= 1 18
imp 5216 5217
imp 5214 5218
imp 5200 5219
imp 5186 5220
imp 2491 5221
imp 5167 5222
all 5223
all 5224
all 5225
all 5226
all 5227
all 5228
all 5229
* 5 1101
s 5231
+ 5232 1
= 5233 817
imp 5234 89
all 5235
imp 5236 89
+ 822 5231
= 142 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 5237 5243
imp 5244 89
imp 355 5245
imp 1371 5246
all 5247
all 5248
+ 1241 1
= 5250 1377
imp 5251 89
all 5252
imp 5253 89
+ 1382 853
= 17 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5254 5260
imp 5261 89
imp 5262 89
imp 5249 5263
imp 5264 89
imp 5265 89
imp 807 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
= 593 542
= 695 1243
imp 5276 89
all 5277
imp 5278 89
+ 1248 127
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
imp 1240 5288
imp 5289 89
imp 5290 89
imp 807 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
= 773 1090
imp 5300 89
all 5301
imp 5302 89
= 59 1233
imp 5304 89
all 5305
imp 5306 89
= 1 1090
imp 778 5308
imp 5307 5309
all 5310
imp 5311 89
imp 5303 5312
imp 5313 89
+ 1233 1
= 5315 51
imp 5316 89
all 5317
imp 5318 89
imp 5319 1082
v n16
* 5 5321
s 5322
+ 5323 1
= 5324 817
imp 5325 89
all 5326
imp 5327 89
+ 822 5322
= 142 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5328 5334
imp 5335 89
imp 355 5336
imp 1272 5337
all 5338
all 5339
imp 5340 4217
imp 5341 89
imp 5342 89
imp 807 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 4019
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
= 773 1233
imp 5357 89
all 5358
imp 5359 89
* 1233 1
= 5361 5
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 3580 5366
imp 5360 5367
imp 5368 89
imp 5356 5369
imp 5370 89
imp 5371 89
imp 4237 5372
imp 5373 89
imp 5374 89
imp 5320 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5314 5380
imp 5314 89
imp 5382 1847
imp 5383 89
imp 5381 5384
imp 5385 89
imp 5386 89
imp 5299 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5319 1847
imp 1511 5337
all 5394
all 5395
imp 5396 2167
imp 5397 89
imp 5398 89
imp 807 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 4019
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 5369
imp 5413 89
imp 5414 89
imp 4141 5415
imp 5416 89
imp 5417 89
imp 5393 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5314 5423
imp 5382 1762
imp 5425 89
imp 5424 5426
imp 5427 89
imp 5428 89
imp 4228 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5319 1762
imp 1170 5337
all 5436
all 5437
imp 5438 1189
imp 5439 89
imp 5440 89
imp 807 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 4019
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 5369
imp 5455 89
imp 5456 89
imp 4017 5457
imp 5458 89
imp 5459 89
imp 5435 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5314 5465
imp 5382 1360
imp 5467 89
imp 5466 5468
imp 5469 89
imp 5470 89
imp 4139 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 3656
imp 5434 5477
imp 5392 5478
imp 2491 5479
imp 5275 5480
imp 5274 5481
all 5482
all 5483
all 5484
all 5485
all 5486
all 5487
all 5488
all 5489
imp 785 5490
all 5491
imp 2067 4648
imp 5493 89
imp 5494 89
imp 807 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
= 6 17
+ 720 1
= 5505 51
imp 5506 89
all 5507
imp 5508 89
imp 5509 1360
imp 1002 5246
all 5511
all 5512
imp 5513 1021
imp 5514 89
imp 5515 89
imp 807 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 1795
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
= 773 720
imp 5530 89
all 5531
imp 5532 89
* 720 1
= 5534 5
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 1805 5539
imp 5533 5540
imp 5541 89
imp 5529 5542
imp 5543 89
imp 5544 89
imp 1763 5545
imp 5546 89
imp 5547 89
imp 5510 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 3399 5553
imp 3399 89
imp 5555 206
imp 5556 89
imp 5554 5557
imp 5558 89
imp 5559 206
imp 1456 5560
all 5561
all 5562
imp 219 5563
imp 5504 5564
imp 5503 5565
imp 4235 5566
all 5567
all 5568
all 5569
all 5570
all 5571
imp 1878 123
all 5573
+ 903 1
= 5575 1278
imp 5576 89
all 5577
imp 5578 89
+ 1283 542
= 17 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 5579 5585
imp 5586 89
imp 5587 89
imp 4240 5588
imp 5589 89
imp 5590 89
imp 807 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 2653 1762
= 2199 142
imp 5601 89
all 5602
imp 5603 89
= 3836 549
* 59 542
= 5606 17
imp 5607 89
imp 1200 5608
imp 5609 89
imp 5610 89
imp 3898 5611
imp 5612 89
imp 5613 89
imp 1402 5614
imp 5615 89
imp 5616 89
imp 5605 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5604 5631
imp 5632 89
imp 5600 5633
imp 5634 89
imp 5509 1762
imp 1170 5246
all 5637
all 5638
imp 5639 1189
imp 5640 89
imp 5641 89
imp 807 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 1880
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 1890 5539
imp 5533 5656
imp 5657 89
imp 5655 5658
imp 5659 89
imp 5660 89
imp 2205 5661
imp 5662 89
imp 5663 89
imp 5636 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 3399 5669
imp 5555 1360
imp 5671 89
imp 5670 5672
imp 5673 89
imp 5524 3605
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 3401 5539
imp 5533 5680
imp 5681 89
imp 5679 5682
imp 5683 89
imp 5684 89
imp 4685 5685
imp 5686 89
imp 5687 89
imp 5510 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 3399 5693
imp 5694 5557
imp 5695 89
= 8 394
imp 5696 5697
imp 5674 5698
imp 5635 5699
imp 5599 5700
all 5701
all 5702
all 5703
all 5704
imp 207 5705
imp 5574 5706
imp 2440 5707
all 5708
all 5709
all 5710
imp 3238 89
imp 5712 89
imp 3580 5713
imp 5714 89
imp 2150 5715
imp 5715 2150
imp 5717 89
imp 5716 5718
imp 5719 89
imp 1350 5720
imp 5503 5721
imp 4235 5722
all 5723
all 5724
all 5725
all 5726
all 5727
hyp
mp 746 5729 5729
mp 5728 5730 5729
intro 5731
intro 5732
= 2146 51
imp 5734 89
all 5735
imp 5736 89
spec 787 142 5729
mp 4235 5738 5729
= 695 0
imp 5740 89
all 5741
imp 5742 89
imp 5743 1504
= 2 127
imp 5745 89
all 5746
imp 5747 89
= 1506 542
imp 1268 1574
imp 5750 89
imp 5751 89
imp 5749 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5748 5766
imp 5767 89
imp 5744 5768
imp 5769 89
imp 5743 206
imp 1565 1326
imp 5772 89
imp 5773 89
imp 1268 5774
imp 5775 89
imp 5776 89
imp 5749 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5748 5791
imp 5792 89
imp 5771 5793
imp 5794 89
= 592 0
imp 5796 89
all 5797
imp 5798 89
imp 5799 1360
= 2 142
imp 5801 89
all 5802
imp 5803 89
= 1506 549
imp 1565 1432
imp 5806 89
imp 5807 89
imp 1402 5808
imp 5809 89
imp 5810 89
imp 5805 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5804 5825
imp 5826 89
imp 5800 5827
imp 5828 89
imp 5799 206
imp 1402 5774
imp 5831 89
imp 5832 89
imp 5805 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5804 5847
imp 5848 89
imp 5830 5849
imp 5850 89
imp 5851 119
imp 5829 5852
= 1100 0
imp 5854 89
all 5855
imp 5856 89
imp 5857 1360
= 2 394
imp 5859 89
all 5860
imp 5861 89
= 1506 720
imp 2596 5808
imp 5864 89
imp 5865 89
imp 5863 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5862 5880
imp 5881 89
imp 5858 5882
imp 5883 89
imp 5857 206
imp 2596 5774
imp 5886 89
imp 5887 89
imp 5863 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5862 5902
imp 5903 89
imp 5885 5904
imp 5905 89
imp 5906 119
imp 5884 5907
all 5908
= 5575 127
imp 5910 89
all 5911
imp 5912 89
imp 5913 1360
= 128 542
imp 5915 89
all 5916
imp 5917 89
= 1366 853
= 1100 1141
imp 5920 89
all 5921
imp 5922 89
+ 1146 394
= 17 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5923 5929
imp 5930 89
imp 5931 89
imp 1137 5932
imp 5933 89
imp 5934 89
imp 807 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 1435
imp 5944 89
imp 5945 89
imp 5919 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5918 5960
imp 5961 89
imp 5914 5962
imp 5963 89
imp 5913 206
imp 5943 1460
imp 5966 89
imp 5967 89
imp 5919 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5918 5982
imp 5983 89
imp 5965 5984
imp 5985 89
imp 5986 119
imp 5964 5987
all 5988
all 5989
spec 1486 17 5729
spec 5990 0 5991
spec 5909 1 5992
spec 5853 51 5993
= 592 5
imp 5995 89
all 5996
imp 5997 89
imp 5998 1360
= 1598 549
imp 1623 1432
imp 6001 89
imp 6002 89
imp 1402 6003
imp 6004 89
imp 6005 89
imp 6000 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 393 6020
imp 6021 89
imp 5999 6022
imp 6023 89
subst 6024 5 0 5729 5729
mp 5795 5994 6025
spec 1595 17 5729
mp 5770 6026 6027
subst 2390 1 51 6028 5729
mp 5737 5739 6029
intro 6030
mp 3580 5729 6031
= 695 127
imp 6033 89
all 6034
imp 6035 89
imp 6036 1504
= 128 127
imp 6038 89
all 6039
imp 6040 89
= 1366 542
imp 1426 1571
imp 6043 89
imp 6044 89
imp 1268 6045
imp 6046 89
imp 6047 89
imp 6042 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6041 6062
imp 6063 89
imp 6037 6064
imp 6065 89
imp 6036 206
imp 1268 1460
imp 6068 89
imp 6069 89
imp 6042 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6041 6084
imp 6085 89
imp 6067 6086
imp 6087 89
= 592 142
imp 6089 89
all 6090
imp 6091 89
imp 6092 1360
= 143 142
imp 6094 89
all 6095
imp 6096 89
= 2560 549
imp 1402 2623
imp 6099 89
imp 6100 89
imp 6098 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6097 6115
imp 6116 89
imp 6093 6117
imp 6118 89
imp 6092 206
imp 2620 1326
imp 6121 89
imp 6122 89
imp 1402 6123
imp 6124 89
imp 6125 89
imp 6098 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6097 6140
imp 6141 89
imp 6120 6142
imp 6143 89
imp 6144 119
imp 6119 6145
= 1100 394
imp 6147 89
all 6148
imp 6149 89
imp 6150 1360
= 2199 394
imp 6152 89
all 6153
imp 6154 89
= 3836 720
imp 3898 1432
imp 6157 89
imp 6158 89
imp 2596 6159
imp 6160 89
imp 6161 89
imp 6156 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6155 6176
imp 6177 89
imp 6151 6178
imp 6179 89
imp 6150 206
imp 3898 1326
imp 6182 89
imp 6183 89
imp 2596 6184
imp 6185 89
imp 6186 89
imp 6156 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6155 6201
imp 6202 89
imp 6181 6203
imp 6204 89
imp 6205 119
imp 6180 6206
all 6207
spec 5990 17 5991
spec 6208 1 6209
spec 6146 51 6210
subst 6024 5 17 5729 5729
mp 6088 6211 6212
spec 1647 17 5729
mp 6066 6213 6214
subst 2390 1 51 6215 5729
mp 5737 5739 6216
intro 6217
mp 5712 6032 6218
intro 6219
intro 6220
mp 5716 5729 6221
imp 405 89
imp 1481 206
imp 1359 6224
= 1100 17
imp 6226 89
all 6227
imp 6228 89
imp 6229 206
= 25 394
imp 6231 89
all 6232
imp 6233 89
= 1231 720
imp 2596 1329
imp 6236 89
imp 6237 89
imp 6235 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6234 6252
imp 6253 89
imp 6230 6254
imp 6255 89
imp 6256 206
imp 6229 6257
all 6258
spec 1354 17 5729
spec 6259 5 6260
spec 6225 1 6261
imp 302 453
spec 589 5 5729
spec 6263 17 6264
mp 6223 6265 5729
mp 1321 6262 6266
mp 1350 6267 5729
refl 1
law 6269
subst 779 1 0 6268 6270
spec 102 142 5729
subst 2390 0 1 6271 6272
mp 2150 5729 6273
intro 6274
imp 3639 1795
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 1805 3487
imp 3388 6281
imp 6282 89
imp 6280 6283
imp 6284 89
imp 6285 89
imp 1763 6286
imp 6287 89
imp 6288 89
imp 3625 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 3679 6294
imp 6295 3693
imp 6296 89
imp 6297 207
all 6298
spec 2432 1 5729
spec 2431 142 6300
imp 5524 2381
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 2346 5539
imp 5533 6307
imp 6308 89
imp 6306 6309
imp 6310 89
imp 6311 89
imp 2365 6312
imp 6313 89
imp 6314 89
imp 5510 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 3399 6320
imp 6321 5557
imp 6322 89
imp 6323 89
all 6324
imp 1878 3605
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 3401 1895
imp 1889 6331
imp 6332 89
imp 6330 6333
imp 6334 89
imp 6335 89
imp 4685 6336
imp 6337 89
imp 6338 89
imp 1846 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 1841 6344
imp 6345 1913
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
spec 1919 17 5729
spec 6350 394 6351
spec 196 127 5729
= 1100 542
imp 6354 89
all 6355
imp 6356 89
= 1084 5
imp 6358 89
all 6359
imp 6360 89
= 1100 5
imp 6362 89
all 6363
imp 6364 89
imp 6361 6365
imp 6357 6366
= 5575 17
imp 6368 89
all 6369
imp 6370 89
= 5575 5
imp 6372 89
all 6373
imp 6374 89
imp 123 6375
imp 6371 6376
all 6377
spec 140 313 5729
spec 6378 142 6379
spec 6367 127 6380
= 127 142
imp 6382 89
= 2199 5
imp 6384 89
all 6385
imp 6386 89
= 142 1
imp 6388 89
imp 6389 6365
imp 6387 6390
spec 225 127 5729
spec 6391 142 6392
mp 2559 6393 5729
imp 6383 89
imp 1890 6395
mp 6383 5729 5729
intro 6397
intro 6398
mp 6396 5729 6399
intro 6400
dne 6401
mp 6383 6394 6402
mp 2653 6381 6403
= 2146 142
imp 6405 89
all 6406
imp 6407 89
imp 207 6361
imp 2390 6409
spec 753 142 5729
spec 6410 127 6411
imp 541 2320
all 6413
all 6414
s 3734
= 1077 6416
imp 6417 89
all 6418
imp 6419 89
* 1 6416
+ 6421 549
= 17 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6420 6427
imp 6428 89
imp 6429 89
imp 6415 6430
imp 6431 89
imp 6432 89
imp 807 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
= 59 853
imp 6442 89
all 6443
imp 6444 89
= 1 720
imp 778 6446
imp 6445 6447
all 6448
imp 6449 89
imp 5533 6450
imp 6451 89
+ 853 1
= 6453 51
imp 6454 89
all 6455
imp 6456 89
imp 6457 1762
* 5 1130
s 6459
+ 6460 1
= 6461 817
imp 6462 89
all 6463
imp 6464 89
+ 822 6459
= 142 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6465 6471
imp 6472 89
imp 355 6473
imp 1170 6474
all 6475
all 6476
imp 6477 1189
imp 6478 89
imp 6479 89
imp 807 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 3605
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
= 773 853
imp 6494 89
all 6495
imp 6496 89
* 853 1
= 6498 5
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 3401 6503
imp 6497 6504
imp 6505 89
imp 6493 6506
imp 6507 89
imp 6508 89
imp 3603 6509
imp 6510 89
imp 6511 89
imp 6458 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6452 6517
imp 6452 89
imp 6519 1360
imp 6520 89
imp 6518 6521
imp 6522 89
imp 713 3424
all 6524
all 6525
imp 6526 891
imp 6527 89
imp 6528 89
imp 807 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 398
imp 6523 6538
= 59 1090
imp 6540 89
all 6541
imp 6542 89
= 1 853
imp 778 6544
imp 6543 6545
all 6546
imp 6547 89
imp 6497 6548
imp 6549 89
+ 1090 1
= 6551 51
imp 6552 89
all 6553
imp 6554 89
imp 6555 1762
* 5 1092
s 6557
+ 6558 1
= 6559 817
imp 6560 89
all 6561
imp 6562 89
+ 822 6557
= 142 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6563 6569
imp 6570 89
imp 355 6571
imp 1170 6572
all 6573
all 6574
imp 6575 1189
imp 6576 89
imp 6577 89
imp 807 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
= 64 549
imp 6587 89
imp 6586 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 5168 89
* 1090 1
= 6595 5
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6594 6600
imp 5303 6601
imp 6602 89
imp 6593 6603
imp 6604 89
imp 6605 89
imp 5169 6606
imp 6607 89
imp 6608 89
imp 6556 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6550 6614
imp 6550 89
imp 6616 1360
imp 6617 89
imp 6615 6618
imp 6619 89
imp 713 5246
all 6621
all 6622
imp 6623 891
imp 6624 89
imp 6625 89
imp 807 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 3294
imp 6620 6635
all 6636
= 549 0
imp 6638 1762
= 64 720
imp 6640 89
imp 2453 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6638 89
imp 6647 1811
imp 1804 6648
imp 6649 89
imp 6646 6650
imp 6651 89
imp 6652 89
imp 6639 6653
imp 6654 89
imp 6655 89
imp 2441 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 2440 6661
imp 6662 2476
imp 6663 89
imp 1722 3672
imp 6664 6665
all 6666
all 6667
spec 2483 127 5729
spec 6668 542 6669
spec 6637 1 6670
spec 6539 142 6671
mp 6323 6672 5729
imp 541 3424
all 6674
all 6675
+ 1276 1
= 6677 6416
imp 6678 89
all 6679
imp 6680 89
+ 6421 720
= 17 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6681 6687
imp 6688 89
imp 6689 89
imp 6676 6690
imp 6691 89
imp 6692 89
imp 807 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
= 542 1
= 18 1
spec 3 1 5729
= 18 13
refl 8
law 6706
subst 6705 5 0 5729 6707
subst 6703 2 1 6704 6708
imp 2554 1762
imp 2620 5611
imp 6711 89
imp 6712 89
imp 2596 6713
imp 6714 89
imp 6715 89
imp 2561 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 2559 6730
imp 6731 89
imp 6710 6732
imp 6733 89
= 1077 1278
imp 6735 89
all 6736
imp 6737 89
+ 1283 549
= 17 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6738 6744
imp 6745 89
imp 6746 89
imp 4240 6747
imp 6748 89
imp 6749 89
imp 807 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 1237 3424
all 6759
all 6760
= 6677 1243
imp 6762 89
all 6763
imp 6764 89
+ 1248 720
= 17 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6765 6771
imp 6772 89
imp 6773 89
imp 6761 6774
imp 6775 89
imp 6776 89
imp 807 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
= 5575 394
imp 6786 89
all 6787
imp 6788 89
imp 6789 1847
= 2199 542
imp 6791 89
all 6792
imp 6793 89
= 3836 853
imp 5943 3907
imp 6796 89
imp 6797 89
imp 6795 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6794 6812
imp 6813 89
imp 6790 6814
imp 6815 89
imp 6457 1847
imp 1511 6474
all 6818
all 6819
imp 6820 2167
imp 6821 89
imp 6822 89
imp 807 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 2381
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 2346 6503
imp 6497 6837
imp 6838 89
imp 6836 6839
imp 6840 89
imp 6841 89
imp 2304 6842
imp 6843 89
imp 6844 89
imp 6817 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6452 6850
imp 6519 1762
imp 6852 89
imp 6851 6853
imp 6854 89
imp 6457 1360
imp 1002 6474
all 6857
all 6858
imp 6859 1021
imp 6860 89
imp 6861 89
imp 807 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 3605
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 6506
imp 6876 89
imp 6877 89
imp 4685 6878
imp 6879 89
imp 6880 89
imp 6856 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6452 6886
imp 6519 206
imp 6888 89
imp 6887 6889
imp 6890 89
= 25 542
imp 6891 6892
imp 6855 6893
imp 6816 6894
imp 6785 6895
imp 6586 3605
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 3401 6600
imp 5303 6902
imp 6903 89
imp 6901 6904
imp 6905 89
imp 6906 89
imp 3603 6907
imp 6908 89
imp 6909 89
imp 6556 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6550 6915
imp 6916 6618
imp 6917 89
imp 6555 1360
imp 1002 6572
all 6920
all 6921
imp 6922 1021
imp 6923 89
imp 6924 89
imp 807 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 6588
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 6603
imp 6939 89
imp 6940 89
imp 5187 6941
imp 6942 89
imp 6943 89
imp 6919 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6550 6949
imp 6616 206
imp 6951 89
imp 6950 6952
imp 6953 89
= 8 549
imp 6954 6955
imp 6918 6956
imp 1230 6957
imp 5274 6958
all 6959
imp 2565 6474
all 6961
all 6962
+ 1375 1
= 6964 2571
imp 6965 89
all 6966
imp 6967 89
+ 2576 1090
= 17 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6968 6974
imp 6975 89
imp 6976 89
imp 6963 6977
imp 6978 89
imp 6979 89
imp 807 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
= 6677 549
imp 6989 89
all 6990
imp 6991 89
imp 6992 1762
= 3402 720
imp 6994 89
all 6995
imp 6996 89
+ 1090 127
= 6998 1233
= 184 5321
imp 7000 89
all 7001
imp 7002 89
imp 7003 831
all 7004
all 7005
s 1130
* 7007 5
s 7008
= 1100 7009
imp 7010 89
all 7011
imp 7012 89
* 1 7009
+ 7014 394
= 17 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7013 7020
imp 7021 89
imp 7022 89
imp 7006 7023
imp 7024 89
imp 7025 89
imp 807 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
= 592 1104
imp 7035 89
all 7036
imp 7037 89
+ 1109 142
= 17 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 7038 7044
imp 7045 89
imp 7046 89
imp 1099 7047
imp 7048 89
imp 7049 89
imp 807 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 5611
imp 7059 89
imp 7060 89
imp 7034 7061
imp 7062 89
imp 7063 89
imp 6999 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 6997 7078
imp 7079 89
imp 6993 7080
imp 7081 89
imp 5449 1880
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 1890 5366
imp 5360 7088
imp 7089 89
imp 7087 7090
imp 7091 89
imp 7092 89
imp 2205 7093
imp 7094 89
imp 7095 89
imp 5435 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 5314 7101
imp 7102 5468
imp 7103 89
imp 5319 1360
imp 6638 1360
imp 1002 5337
all 7107
all 7108
imp 7109 1021
imp 7110 89
imp 7111 89
imp 807 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 6641
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 6647 5366
imp 5360 7126
imp 7127 89
imp 7125 7128
imp 7129 89
imp 7130 89
imp 7106 7131
imp 7132 89
imp 7133 89
imp 7105 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 5314 7139
imp 5382 206
imp 7141 89
imp 7140 7142
imp 7143 89
= 8 720
imp 7144 7145
imp 7104 7146
imp 7082 7147
imp 6988 7148
all 7149
all 7150
imp 1134 6572
all 7152
all 7153
= 5575 1141
imp 7155 89
all 7156
imp 7157 89
+ 1146 542
= 17 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7158 7164
imp 7165 89
imp 7166 89
imp 7154 7167
imp 7168 89
imp 7169 89
imp 807 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
= 592 720
imp 7179 89
all 7180
imp 7181 89
imp 7182 1762
= 5505 142
imp 7184 89
all 7185
imp 7186 89
+ 1233 127
= 7188 549
= 592 7009
imp 7190 89
all 7191
imp 7192 89
+ 7014 142
= 17 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 7193 7199
imp 7200 89
imp 7201 89
imp 7006 7202
imp 7203 89
imp 7204 89
imp 807 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 5611
imp 7214 89
imp 7215 89
imp 1402 7216
imp 7217 89
imp 7218 89
imp 7189 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7187 7233
imp 7234 89
imp 7183 7235
imp 7236 89
= 59 1138
imp 7238 89
all 7239
imp 7240 89
= 1 1233
imp 778 7242
imp 7241 7243
all 7244
imp 7245 89
imp 5360 7246
imp 7247 89
+ 1138 1
= 7249 51
imp 7250 89
all 7251
imp 7252 89
imp 7253 1762
v n17
* 5 7255
s 7256
+ 7257 1
= 7258 817
imp 7259 89
all 7260
imp 7261 89
+ 822 7256
= 142 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7262 7268
imp 7269 89
imp 355 7270
imp 1170 7271
all 7272
all 7273
imp 7274 1189
imp 7275 89
imp 7276 89
imp 807 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 1880
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
= 773 1138
imp 7291 89
all 7292
imp 7293 89
* 1138 1
= 7295 5
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 1890 7300
imp 7294 7301
imp 7302 89
imp 7290 7303
imp 7304 89
imp 7305 89
imp 2205 7306
imp 7307 89
imp 7308 89
imp 7254 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7248 7314
imp 7248 89
imp 7316 1360
imp 7317 89
imp 7315 7318
imp 7319 89
imp 7253 1360
= 720 0
imp 7322 1360
imp 1002 7271
all 7324
all 7325
imp 7326 1021
imp 7327 89
imp 7328 89
imp 807 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
= 64 853
imp 7338 89
imp 7337 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7322 89
imp 7345 7300
imp 7294 7346
imp 7347 89
imp 7344 7348
imp 7349 89
imp 7350 89
imp 7323 7351
imp 7352 89
imp 7353 89
imp 7321 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7248 7359
imp 7316 206
imp 7361 89
imp 7360 7362
imp 7363 89
= 8 853
imp 7364 7365
imp 7320 7366
imp 7237 7367
imp 7178 7368
all 7369
all 7370
all 7371
imp 6761 5288
imp 7373 89
imp 7374 89
imp 807 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 6387
all 7384
= 695 1377
imp 7386 89
all 7387
imp 7388 89
+ 1382 127
= 17 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7389 7395
imp 7396 89
imp 7397 89
imp 5249 7398
imp 7399 89
imp 7400 89
imp 807 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 123
all 7410
imp 1096 5337
all 7412
all 7413
= 5575 1104
imp 7415 89
all 7416
imp 7417 89
+ 1109 542
= 17 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 7418 7424
imp 7425 89
imp 7426 89
imp 7414 7427
imp 7428 89
imp 7429 89
imp 807 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
= 59 1101
imp 7439 89
all 7440
imp 7441 89
= 1 1138
imp 778 7443
imp 7442 7444
all 7445
imp 7446 89
imp 7294 7447
imp 7448 89
+ 1101 1
= 7450 51
imp 7451 89
all 7452
imp 7453 89
imp 7454 1762
v n18
* 5 7456
s 7457
+ 7458 1
= 7459 817
imp 7460 89
all 7461
imp 7462 89
+ 822 7457
= 142 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
imp 355 7471
imp 1170 7472
all 7473
all 7474
imp 7475 1189
imp 7476 89
imp 7477 89
imp 807 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 1880
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
= 773 1101
imp 7492 89
all 7493
imp 7494 89
* 1101 1
= 7496 5
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 1890 7501
imp 7495 7502
imp 7503 89
imp 7491 7504
imp 7505 89
imp 7506 89
imp 2205 7507
imp 7508 89
imp 7509 89
imp 7455 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7449 7515
imp 7449 89
imp 7517 1360
imp 7518 89
imp 7516 7519
imp 7520 89
imp 7454 1360
imp 1002 7472
all 7523
all 7524
imp 7525 1021
imp 7526 89
imp 7527 89
imp 807 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 3605
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 3401 7501
imp 7495 7542
imp 7543 89
imp 7541 7544
imp 7545 89
imp 7546 89
imp 4685 7547
imp 7548 89
imp 7549 89
imp 7522 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7449 7555
imp 7517 206
imp 7557 89
imp 7556 7558
imp 7559 89
= 8 1090
imp 7560 7561
imp 7521 7562
imp 5635 7563
imp 7438 7564
all 7565
all 7566
all 7567
all 7568
imp 207 7569
imp 7411 7570
imp 6452 7571
imp 6870 123
all 7573
imp 1272 7271
all 7575
all 7576
imp 7577 5588
imp 7578 89
imp 7579 89
imp 807 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
= 59 1130
imp 7589 89
all 7590
imp 7591 89
= 1 1101
imp 778 7593
imp 7592 7594
all 7595
imp 7596 89
imp 7495 7597
imp 7598 89
+ 1130 1
= 7600 51
imp 7601 89
all 7602
imp 7603 89
imp 7604 1762
v n19
* 5 7606
s 7607
+ 7608 1
= 7609 817
imp 7610 89
all 7611
imp 7612 89
+ 822 7607
= 142 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7613 7619
imp 7620 89
imp 355 7621
imp 1170 7622
all 7623
all 7624
imp 7625 1189
imp 7626 89
imp 7627 89
imp 807 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 1880
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
= 773 1130
imp 7642 89
all 7643
imp 7644 89
* 1130 1
= 7646 5
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 1890 7651
imp 7645 7652
imp 7653 89
imp 7641 7654
imp 7655 89
imp 7656 89
imp 2205 7657
imp 7658 89
imp 7659 89
imp 7605 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7599 7665
imp 7599 89
imp 7667 1360
imp 7668 89
imp 7666 7669
imp 7670 89
imp 7604 1360
imp 1002 7622
all 7673
all 7674
imp 7675 1021
imp 7676 89
imp 7677 89
imp 807 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 3605
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 3401 7651
imp 7645 7692
imp 7693 89
imp 7691 7694
imp 7695 89
imp 7696 89
imp 4685 7697
imp 7698 89
imp 7699 89
imp 7672 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7599 7705
imp 7667 206
imp 7707 89
imp 7706 7708
imp 7709 89
imp 7710 5697
imp 7671 7711
imp 5635 7712
imp 7588 7713
all 7714
all 7715
all 7716
all 7717
imp 207 7718
imp 7574 7719
imp 6550 7720
all 7721
spec 5710 542 5729
spec 7722 394 7723
spec 7572 127 7724
mp 3399 7725 5729
imp 7409 6702
imp 5274 7727
imp 6963 3887
imp 7729 89
imp 7730 89
imp 807 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
= 695 2571
imp 7740 89
all 7741
imp 7742 89
+ 2576 127
= 17 7744
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 7743 7749
imp 7750 89
imp 7751 89
imp 6963 7752
imp 7753 89
imp 7754 89
imp 807 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 119
imp 7739 7764
all 7765
imp 6922 1059
imp 7767 89
imp 7768 89
imp 807 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 6933 119
imp 7777 7778
all 7779
all 7780
spec 2002 549 5729
spec 7781 542 7782
spec 7766 394 7783
spec 7728 1 7784
mp 6785 7785 5729
mp 7383 7786 5729
subst 6361 394 1 7787 5729
intro 7788
gen 7789
mp 7385 7726 7790
mp 1890 5729 5729
intro 7792
intro 7793
mp 6396 5729 7794
intro 7795
dne 7796
mp 1890 7791 7797
spec 7372 142 7798
spec 7151 17 7799
spec 6960 5 7800
spec 6896 1 7801
mp 6758 7802 5729
mp 6734 7803 5729
mp 5674 7804 5729
mp 6323 7805 5729
subst 5217 8 394 7806 6707
subst 6702 8 1 6709 7807
subst 6701 394 1 7808 5729
mp 6441 6673 7809
mp 6408 6412 7810
mp 1890 7811 7797
mp 5604 6404 7812
mp 6092 6353 7813
intro 7814
mp 3580 5729 7815
intro 7816
gen 7817
mp 6325 6352 7818
intro 7819
dne 7820
intro 7821
gen 7822
mp 6299 6301 7823
mp 2150 5729 7824
intro 7825
mp 6223 6275 7826
intro 7827
dne 7828
intro 7829
mp 5717 6222 7830
intro 7831
intro 7832
intro 7833
intro 7834
gen 7835
gen 7836
gen 7837
gen 7838
gen 7839
mp 5728 5733 7840
intro 7841
= 142 208
imp 7843 89
all 7844
spec 367 127 5729
imp 7383 259
imp 6634 259
all 7848
spec 2488 542 5729
= 246 772
imp 7851 89
all 7852
imp 7853 89
imp 777 259
imp 7854 7855
imp 123 259
imp 255 7857
all 7858
spec 140 51 5729
spec 7859 772 7860
spec 7856 542 7861
spec 117 51 5729
mp 7854 7862 7863
mp 3388 5729 5729
intro 7865
intro 7866
mp 3398 5729 7867
intro 7868
dne 7869
mp 3388 7864 7870
mp 5167 7850 7871
spec 7849 394 7872
spec 7847 127 7873
mp 5599 7874 5729
mp 389 7846 7875
= 18 542
= 542 208
imp 7878 89
all 7879
spec 213 394 5729
mp 3401 7881 5729
= 3499 549
= 592 17
imp 7884 89
all 7885
imp 7886 89
imp 7887 206
= 25 142
imp 7889 89
all 7890
imp 7891 89
= 1231 549
imp 1402 1329
imp 7894 89
imp 7895 89
imp 7893 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7892 7910
imp 7911 89
imp 7888 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
spec 2935 5 5729
spec 7917 1 7918
= 1598 720
imp 7337 1795
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 1805 7300
imp 7294 7926
imp 7927 89
imp 7925 7928
imp 7929 89
imp 7930 89
imp 1763 7931
imp 7932 89
imp 7933 89
imp 7321 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7248 7939
imp 7940 7362
imp 7941 89
imp 7942 89
all 7943
spec 1919 1 5729
spec 1918 853 7945
= 2758 853
= 853 0
imp 7948 1360
= 64 1090
imp 7950 89
imp 7536 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7948 89
imp 7957 7501
imp 7495 7958
imp 7959 89
imp 7956 7960
imp 7961 89
imp 7962 89
imp 7949 7963
imp 7964 89
imp 7965 89
imp 7522 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7449 7971
imp 7972 7558
imp 7973 89
imp 7974 89
all 7975
= 1090 0
imp 7977 1360
= 64 1233
imp 7979 89
imp 1878 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7977 89
imp 7986 1895
imp 1889 7987
imp 7988 89
imp 7985 7989
imp 7990 89
imp 7991 89
imp 7978 7992
imp 7993 89
imp 7994 89
imp 1846 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 1841 8000
imp 8001 1913
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
spec 1919 549 5729
spec 8006 1090 8007
= 3824 1090
* 1090 142
= 8010 0
imp 8011 1360
* 1233 394
= 64 8013
imp 8014 89
imp 7686 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8011 89
imp 8021 7651
imp 7645 8022
imp 8023 89
imp 8020 8024
imp 8025 89
imp 8026 89
imp 8012 8027
imp 8028 89
imp 8029 89
imp 7672 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 7599 8035
imp 8036 7708
imp 8037 89
imp 8038 89
all 8039
= 8013 0
imp 8041 1360
* 1138 542
= 64 8043
imp 8044 89
imp 1878 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8041 89
imp 8051 1895
imp 1889 8052
imp 8053 89
imp 8050 8054
imp 8055 89
imp 8056 89
imp 8042 8057
imp 8058 89
imp 8059 89
imp 1846 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 1841 8065
imp 8066 1913
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
* 720 17
spec 1919 8072 5729
spec 8071 1233 8073
= 3513 1233
= 3937 1
+ 5 17
= 4702 1138
imp 7977 1762
imp 7636 7980
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 7986 7651
imp 7645 8085
imp 8086 89
imp 8084 8087
imp 8088 89
imp 8089 89
imp 8079 8090
imp 8091 89
imp 8092 89
imp 7605 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 7599 8098
imp 8099 7669
imp 8100 89
imp 7003 7271
all 8102
all 8103
+ 1139 1
= 8105 7009
imp 8106 89
all 8107
imp 8108 89
+ 7014 1138
= 17 8110
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 8109 8115
imp 8116 89
imp 8117 89
imp 8104 8118
imp 8119 89
imp 8120 89
imp 807 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
= 184 7255
imp 8130 89
all 8131
imp 8132 89
imp 8133 7472
all 8134
all 8135
+ 1102 1
s 1092
* 8138 5
s 8139
= 8137 8140
imp 8141 89
all 8142
imp 8143 89
* 1 8140
+ 8145 1101
= 17 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8144 8151
imp 8152 89
imp 8153 89
imp 8136 8154
imp 8155 89
imp 8156 89
imp 807 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
= 59 1092
imp 8166 89
all 8167
imp 8168 89
= 1 1130
imp 778 8170
imp 8169 8171
all 8172
imp 8173 89
imp 7645 8174
imp 8175 89
+ 1092 1
= 8177 51
imp 8178 89
all 8179
imp 8180 89
imp 8181 1360
= 1233 0
imp 8183 1360
v n20
* 5 8185
s 8186
+ 8187 1
= 8188 817
imp 8189 89
all 8190
imp 8191 89
+ 822 8186
= 142 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 8192 8198
imp 8199 89
imp 355 8200
imp 1002 8201
all 8202
all 8203
imp 8204 1021
imp 8205 89
imp 8206 89
imp 807 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
= 64 1138
imp 8216 89
imp 8215 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
= 773 1092
imp 8223 89
all 8224
imp 8225 89
imp 8183 89
* 1092 1
= 8228 5
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8227 8233
imp 8226 8234
imp 8235 89
imp 8222 8236
imp 8237 89
imp 8238 89
imp 8184 8239
imp 8240 89
imp 8241 89
imp 8182 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8176 8247
imp 8176 89
imp 8249 206
imp 8250 89
imp 8248 8251
imp 8252 89
imp 8253 7443
imp 8165 8254
= 184 7456
imp 8256 89
all 8257
imp 8258 89
imp 8259 7622
all 8260
all 8261
s 5321
* 8263 5
s 8264
= 592 8265
imp 8266 89
all 8267
imp 8268 89
* 1 8265
+ 8270 142
= 17 8271
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 8269 8276
imp 8277 89
imp 8278 89
imp 8262 8279
imp 8280 89
imp 8281 89
imp 807 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
= 59 5321
imp 8291 89
all 8292
imp 8293 89
= 1 1092
imp 778 8295
imp 8294 8296
all 8297
imp 8298 89
imp 8226 8299
imp 8300 89
+ 5321 1
= 8302 51
imp 8303 89
all 8304
imp 8305 89
imp 8306 1360
v n21
* 5 8308
s 8309
+ 8310 1
= 8311 817
imp 8312 89
all 8313
imp 8314 89
+ 822 8309
= 142 8316
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 8315 8321
imp 8322 89
imp 355 8323
imp 1002 8324
all 8325
all 8326
imp 8327 1021
imp 8328 89
imp 8329 89
imp 807 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 1795
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
= 773 5321
imp 8344 89
all 8345
imp 8346 89
* 5321 1
= 8348 5
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 1805 8353
imp 8347 8354
imp 8355 89
imp 8343 8356
imp 8357 89
imp 8358 89
imp 1763 8359
imp 8360 89
imp 8361 89
imp 8307 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8301 8367
imp 8301 89
imp 8369 206
imp 8370 89
imp 8368 8371
imp 8372 89
imp 8373 7593
imp 8290 8374
all 8375
imp 8204 1059
imp 8377 89
imp 8378 89
imp 807 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
= 59 7255
imp 8388 89
all 8389
imp 8390 89
= 1 5321
imp 778 8392
imp 8391 8393
all 8394
imp 8395 89
imp 8347 8396
imp 8397 89
+ 7255 1
= 8399 51
imp 8400 89
all 8401
imp 8402 89
imp 8403 1360
v n22
* 5 8405
s 8406
+ 8407 1
= 8408 817
imp 8409 89
all 8410
imp 8411 89
+ 822 8406
= 142 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8412 8418
imp 8419 89
imp 355 8420
imp 1002 8421
all 8422
all 8423
imp 8424 1021
imp 8425 89
imp 8426 89
imp 807 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8435 1795
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
= 773 7255
imp 8441 89
all 8442
imp 8443 89
* 7255 1
= 8445 5
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 1805 8450
imp 8444 8451
imp 8452 89
imp 8440 8453
imp 8454 89
imp 8455 89
imp 1763 8456
imp 8457 89
imp 8458 89
imp 8404 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8398 8464
imp 8398 89
imp 8466 206
imp 8467 89
imp 8465 8468
imp 8469 89
imp 8470 1835
imp 8387 8471
all 8472
all 8473
imp 8176 8474
spec 3822 1138 5729
spec 8475 1233 8476
mp 7599 8477 5729
spec 8376 853 8478
spec 8255 5 8479
mp 8129 8480 5729
mp 8101 8481 5729
refl 5
law 8483
subst 1835 5 1233 8482 8484
= 7249 1138
imp 7604 1847
imp 1511 7622
all 8488
all 8489
imp 8490 2167
imp 8491 89
imp 8492 89
imp 807 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8501 2381
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 2346 7651
imp 7645 8507
imp 8508 89
imp 8506 8509
imp 8510 89
imp 8511 89
imp 2304 8512
imp 8513 89
imp 8514 89
imp 8487 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 7599 8520
imp 7667 1762
imp 8522 89
imp 8521 8523
imp 8524 89
imp 8215 3605
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 3401 8233
imp 8226 8531
imp 8532 89
imp 8530 8533
imp 8534 89
imp 8535 89
imp 4685 8536
imp 8537 89
imp 8538 89
imp 8182 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8176 8544
imp 8545 8251
imp 8546 89
imp 8547 206
imp 1230 8548
imp 6992 1360
imp 7058 1432
imp 8551 89
imp 8552 89
imp 7034 8553
imp 8554 89
imp 8555 89
imp 6999 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 6997 8570
imp 8571 89
imp 8550 8572
imp 8573 89
imp 8373 206
imp 8574 8575
all 8576
= 593 853
= 903 1090
imp 6955 89
all 8580
imp 8581 89
= 5250 127
imp 8583 89
all 8584
imp 8585 89
imp 8586 1360
= 128 853
imp 8588 89
all 8589
imp 8590 89
= 1366 1138
imp 8133 831
all 8593
all 8594
= 1100 8140
imp 8596 89
all 8597
imp 8598 89
+ 8145 394
= 17 8600
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
imp 8599 8605
imp 8606 89
imp 8607 89
imp 8595 8608
imp 8609 89
imp 8610 89
imp 807 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 1435
imp 8620 89
imp 8621 89
imp 8592 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8591 8636
imp 8637 89
imp 8587 8638
imp 8639 89
imp 8470 206
imp 8640 8641
all 8642
all 8643
imp 8582 8644
imp 8579 8645
imp 8165 8646
imp 8176 8647
+ 7007 1
= 8649 8265
imp 8650 89
all 8651
imp 8652 89
+ 8270 1130
= 17 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8653 8659
imp 8660 89
imp 8661 89
imp 8262 8662
imp 8663 89
imp 8664 89
imp 807 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
= 6 1233
= 59 7456
imp 8675 89
all 8676
imp 8677 89
= 1 7255
imp 778 8679
imp 8678 8680
all 8681
imp 8682 89
imp 8444 8683
imp 8684 89
+ 7456 1
= 8686 51
imp 8687 89
all 8688
imp 8689 89
imp 8690 1360
v n23
* 5 8692
s 8693
+ 8694 1
= 8695 817
imp 8696 89
all 8697
imp 8698 89
+ 822 8693
= 142 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8699 8705
imp 8706 89
imp 355 8707
imp 1002 8708
all 8709
all 8710
imp 8711 1021
imp 8712 89
imp 8713 89
imp 807 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 1795
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
= 773 7456
imp 8728 89
all 8729
imp 8730 89
* 7456 1
= 8732 5
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 1805 8737
imp 8731 8738
imp 8739 89
imp 8727 8740
imp 8741 89
imp 8742 89
imp 1763 8743
imp 8744 89
imp 8745 89
imp 8691 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8685 8751
imp 8685 89
imp 8753 206
imp 8754 89
imp 8752 8755
imp 8756 89
imp 8757 206
imp 1456 8758
all 8759
all 8760
imp 219 8761
imp 8674 8762
imp 8673 8763
imp 8301 8764
all 8765
= 184 7606
imp 8767 89
all 8768
imp 8769 89
imp 8770 8201
all 8771
all 8772
s 7255
* 8774 5
s 8775
= 1100 8776
imp 8777 89
all 8778
imp 8779 89
* 1 8776
+ 8781 394
= 17 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8780 8787
imp 8788 89
imp 8789 89
imp 8773 8790
imp 8791 89
imp 8792 89
imp 807 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
= 59 7606
imp 8802 89
all 8803
imp 8804 89
= 1 7456
imp 778 8806
imp 8805 8807
all 8808
imp 8809 89
imp 8731 8810
imp 8811 89
+ 7606 1
= 8813 51
imp 8814 89
all 8815
imp 8816 89
imp 8817 1360
v n24
* 5 8819
s 8820
+ 8821 1
= 8822 817
imp 8823 89
all 8824
imp 8825 89
+ 822 8820
= 142 8827
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 8826 8832
imp 8833 89
imp 355 8834
imp 1002 8835
all 8836
all 8837
imp 8838 1021
imp 8839 89
imp 8840 89
imp 807 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 1795
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
= 773 7606
imp 8855 89
all 8856
imp 8857 89
* 7606 1
= 8859 5
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 1805 8864
imp 8858 8865
imp 8866 89
imp 8854 8867
imp 8868 89
imp 8869 89
imp 1763 8870
imp 8871 89
imp 8872 89
imp 8818 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8812 8878
imp 8812 89
imp 8880 206
imp 8881 89
imp 8879 8882
imp 8883 89
imp 8884 206
imp 1456 8885
all 8886
all 8887
imp 219 8888
imp 5504 8889
imp 8801 8890
imp 8398 8891
all 8892
all 8893
imp 1170 8324
all 8895
all 8896
imp 8897 4648
imp 8898 89
imp 8899 89
imp 807 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
= 59 8185
imp 8909 89
all 8910
imp 8911 89
= 1 7606
imp 778 8913
imp 8912 8914
all 8915
imp 8916 89
imp 8858 8917
imp 8918 89
+ 8185 1
= 8920 51
imp 8921 89
all 8922
imp 8923 89
imp 8924 1360
v n25
* 5 8926
s 8927
+ 8928 1
= 8929 817
imp 8930 89
all 8931
imp 8932 89
+ 822 8927
= 142 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8933 8939
imp 8940 89
imp 355 8941
imp 1002 8942
all 8943
all 8944
imp 8945 1021
imp 8946 89
imp 8947 89
imp 807 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 1795
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
= 773 8185
imp 8962 89
all 8963
imp 8964 89
* 8185 1
= 8966 5
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 1805 8971
imp 8965 8972
imp 8973 89
imp 8961 8974
imp 8975 89
imp 8976 89
imp 1763 8977
imp 8978 89
imp 8979 89
imp 8925 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8919 8985
imp 8919 89
imp 8987 206
imp 8988 89
imp 8986 8989
imp 8990 89
imp 8991 206
imp 1456 8992
all 8993
all 8994
imp 219 8995
imp 5504 8996
imp 8908 8997
imp 8685 8998
all 8999
all 9000
all 9001
spec 5571 1138 5729
spec 9002 1233 9003
spec 8894 853 9004
spec 8766 394 9005
spec 8648 142 9006
mp 7599 9007 5729
mp 8129 9008 5729
refl 853
law 9010
subst 5308 853 593 5729 9011
mp 8578 9009 9012
= 1100 903
imp 9014 89
all 9015
imp 9016 89
= 5575 6
imp 9018 89
all 9019
imp 9020 89
imp 9021 6361
spec 282 142 5729
spec 9022 394 9023
= 8 1233
imp 9025 89
all 9026
imp 9027 89
= 695 8140
imp 9029 89
all 9030
imp 9031 89
+ 8145 127
= 17 9033
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
imp 9032 9038
imp 9039 89
imp 9040 89
imp 8136 9041
imp 9042 89
imp 9043 89
imp 807 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
= 7249 5
imp 9053 89
all 9054
imp 9055 89
imp 9052 9056
spec 9057 853 5729
mp 8129 9058 5729
subst 9028 1090 591 5729 9059
subst 6375 853 593 5729 9060
mp 9017 9024 9061
mp 6794 9013 9062
spec 8577 127 9063
spec 8549 17 9064
mp 6816 9065 5729
mp 8525 9066 5729
refl 17
law 9068
subst 2434 17 0 9067 9069
add0 1233
law 9071
subst 8486 0 17 9070 9072
subst 8078 1233 5 8485 9073
imp 8181 1762
imp 8041 1762
imp 1170 8201
all 9077
all 9078
imp 9079 1189
imp 9080 89
imp 9081 89
imp 807 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 8045
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 8051 8233
imp 8226 9096
imp 9097 89
imp 9095 9098
imp 9099 89
imp 9100 89
imp 9076 9101
imp 9102 89
imp 9103 89
imp 9075 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 8176 9109
imp 8249 1360
imp 9111 89
imp 9110 9112
imp 9113 89
imp 8181 1847
imp 8183 1847
imp 1511 8201
all 9117
all 9118
imp 9119 2167
imp 9120 89
imp 9121 89
imp 807 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 8217
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 9135 8236
imp 9136 89
imp 9137 89
imp 9116 9138
imp 9139 89
imp 9140 89
imp 9115 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 8176 9146
imp 8249 1762
imp 9148 89
imp 9147 9149
imp 9150 89
imp 8547 4372
imp 9151 9152
imp 9114 9153
imp 8306 1847
= 8043 0
imp 9156 1847
imp 1511 8324
all 9158
all 9159
imp 9160 2167
imp 9161 89
imp 9162 89
imp 807 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
* 1101 549
= 64 9172
imp 9173 89
imp 9171 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9156 89
imp 9180 8353
imp 8347 9181
imp 9182 89
imp 9179 9183
imp 9184 89
imp 9185 89
imp 9157 9186
imp 9187 89
imp 9188 89
imp 9155 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 8301 9194
imp 8369 1762
imp 9196 89
imp 9195 9197
imp 9198 89
imp 8306 1762
= 1138 0
imp 9201 1762
imp 8897 1189
imp 9203 89
imp 9204 89
imp 807 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
= 64 1101
imp 9214 89
imp 9213 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9201 89
imp 9221 8353
imp 8347 9222
imp 9223 89
imp 9220 9224
imp 9225 89
imp 9226 89
imp 9202 9227
imp 9228 89
imp 9229 89
imp 9200 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 8301 9235
imp 8369 1360
imp 9237 89
imp 9236 9238
imp 9239 89
imp 8338 6588
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 6594 8353
imp 8347 9246
imp 9247 89
imp 9245 9248
imp 9249 89
imp 9250 89
imp 5187 9251
imp 9252 89
imp 9253 89
imp 8307 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 8301 9259
imp 9260 8371
imp 9261 89
imp 9262 3656
imp 9240 9263
imp 9199 9264
all 9265
imp 8403 1847
= 9172 0
imp 9268 1847
imp 1511 8421
all 9270
all 9271
imp 9272 2167
imp 9273 89
imp 9274 89
imp 807 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
* 1130 720
= 64 9284
imp 9285 89
imp 9283 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9268 89
imp 9292 8450
imp 8444 9293
imp 9294 89
imp 9291 9295
imp 9296 89
imp 9297 89
imp 9269 9298
imp 9299 89
imp 9300 89
imp 9267 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 8398 9306
imp 8466 1762
imp 9308 89
imp 9307 9309
imp 9310 89
imp 8403 1762
= 1101 0
imp 9313 1762
imp 1170 8421
all 9315
all 9316
imp 9317 1189
imp 9318 89
imp 9319 89
imp 807 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
= 64 1130
imp 9329 89
imp 9328 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9313 89
imp 9336 8450
imp 8444 9337
imp 9338 89
imp 9335 9339
imp 9340 89
imp 9341 89
imp 9314 9342
imp 9343 89
imp 9344 89
imp 9312 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 8398 9350
imp 8466 1360
imp 9352 89
imp 9351 9353
imp 9354 89
imp 8435 6641
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 6647 8450
imp 8444 9361
imp 9362 89
imp 9360 9363
imp 9364 89
imp 9365 89
imp 7106 9366
imp 9367 89
imp 9368 89
imp 8404 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 8398 9374
imp 9375 8468
imp 9376 89
imp 9377 3656
imp 9355 9378
imp 9311 9379
all 9380
all 9381
imp 8690 1847
* 1130 142
= 9384 0
imp 9385 1847
imp 1511 8708
all 9387
all 9388
imp 9389 2167
imp 9390 89
imp 9391 89
imp 807 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
* 1092 394
= 64 9401
imp 9402 89
imp 9400 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9385 89
imp 9409 8737
imp 8731 9410
imp 9411 89
imp 9408 9412
imp 9413 89
imp 9414 89
imp 9386 9415
imp 9416 89
imp 9417 89
imp 9383 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 8685 9423
imp 8753 1762
imp 9425 89
imp 9424 9426
imp 9427 89
imp 8690 1762
= 1130 0
imp 9430 1762
imp 1170 8708
all 9432
all 9433
imp 9434 1189
imp 9435 89
imp 9436 89
imp 807 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
= 64 1092
imp 9446 89
imp 9445 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9430 89
imp 9453 8737
imp 8731 9454
imp 9455 89
imp 9452 9456
imp 9457 89
imp 9458 89
imp 9431 9459
imp 9460 89
imp 9461 89
imp 9429 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 8685 9467
imp 8753 1360
imp 9469 89
imp 9468 9470
imp 9471 89
imp 8722 2381
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 2346 8737
imp 8731 9478
imp 9479 89
imp 9477 9480
imp 9481 89
imp 9482 89
imp 2365 9483
imp 9484 89
imp 9485 89
imp 8691 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 8685 9491
imp 9492 8755
imp 9493 89
imp 9494 3656
imp 9472 9495
imp 9428 9496
all 9497
all 9498
all 9499
imp 207 9500
imp 7986 9501
imp 8817 1847
imp 1511 8835
all 9504
all 9505
imp 9506 2167
imp 9507 89
imp 9508 89
imp 807 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 3583
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 3551 8864
imp 8858 9523
imp 9524 89
imp 9522 9525
imp 9526 89
imp 9527 89
imp 3581 9528
imp 9529 89
imp 9530 89
imp 9503 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 8812 9536
imp 8880 1762
imp 9538 89
imp 9537 9539
imp 9540 89
imp 8817 1762
imp 1170 8835
all 9543
all 9544
imp 9545 1189
imp 9546 89
imp 9547 89
imp 807 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 3605
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 3401 8864
imp 8858 9562
imp 9563 89
imp 9561 9564
imp 9565 89
imp 9566 89
imp 3603 9567
imp 9568 89
imp 9569 89
imp 9542 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 8812 9575
imp 8880 1360
imp 9577 89
imp 9576 9578
imp 9579 89
imp 8849 2381
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 2346 8864
imp 8858 9586
imp 9587 89
imp 9585 9588
imp 9589 89
imp 9590 89
imp 2365 9591
imp 9592 89
imp 9593 89
imp 8818 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 8812 9599
imp 9600 8882
imp 9601 89
imp 9602 3656
imp 9580 9603
imp 9541 9604
all 9605
all 9606
all 9607
imp 207 9608
imp 3580 9609
all 9610
spec 3705 1138 5729
spec 9611 853 9612
spec 9502 127 9613
= 0 853
= 246 1090
imp 9616 89
all 9617
imp 9618 89
= 0 1
imp 9620 89
imp 259 9621
spec 204 0 5729
spec 9622 853 9623
imp 9052 259
imp 713 7622
all 9626
all 9627
imp 9628 891
imp 9629 89
imp 9630 89
imp 807 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 259
all 9640
= 246 1101
imp 9642 89
all 9643
imp 9644 89
spec 2488 1138 5729
spec 7856 1138 7861
mp 7854 9647 7863
mp 7495 5729 5729
intro 9649
intro 9650
mp 7598 5729 9651
intro 9652
dne 9653
mp 7495 9648 9654
mp 9645 9646 9655
spec 9641 1233 9656
spec 9625 853 9657
mp 8129 9658 5729
mp 9619 9624 9659
subst 5308 853 0 5729 9011
mp 9615 9660 9661
intro 9662
mp 7957 9614 9663
= 0 127
spec 9622 127 9623
imp 1081 206
imp 1166 1326
imp 9668 89
imp 9669 89
imp 1129 9670
imp 9671 89
imp 9672 89
imp 1091 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 1088 9687
imp 9688 89
imp 9667 9689
imp 9690 89
imp 9691 259
imp 1088 9692
= 25 720
imp 9694 89
all 9695
imp 9696 89
= 6677 17
imp 9698 89
all 9699
imp 9700 89
imp 9701 206
= 1231 1233
imp 7034 1329
imp 9704 89
imp 9705 89
imp 9703 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9697 9720
imp 9721 89
imp 9702 9722
imp 9723 89
imp 9724 259
imp 9697 9725
all 9726
spec 3710 394 5729
spec 9727 142 9728
spec 9693 127 9729
mp 6794 9730 9062
mp 6816 9731 5729
mp 389 9666 9732
refl 127
law 9734
subst 3804 127 0 5729 9735
mp 9665 9733 9736
intro 9737
mp 1890 9664 9738
spec 9382 1 9739
spec 9266 5 9740
spec 9154 17 9741
mp 8038 9742 5729
mp 8101 9743 5729
mp 8525 9744 5729
subst 119 8077 1233 9074 9745
imp 7604 6638
imp 8183 6638
imp 2565 7622
all 9749
all 9750
imp 9751 7752
imp 9752 89
imp 9753 89
imp 807 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 8217
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 8227 7651
imp 7645 9768
imp 9769 89
imp 9767 9770
imp 9771 89
imp 9772 89
imp 9748 9773
imp 9774 89
imp 9775 89
imp 9747 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 7599 9781
imp 7667 5168
imp 9783 89
imp 9782 9784
imp 9785 89
imp 7604 7322
imp 7948 7322
imp 1134 7622
all 9789
all 9790
= 695 1141
imp 9792 89
all 9793
imp 9794 89
+ 1146 127
= 17 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9795 9801
imp 9802 89
imp 9803 89
imp 9791 9804
imp 9805 89
imp 9806 89
imp 807 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 7951
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 7957 7651
imp 7645 9821
imp 9822 89
imp 9820 9823
imp 9824 89
imp 9825 89
imp 9788 9826
imp 9827 89
imp 9828 89
imp 9787 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 7599 9834
imp 7667 6638
imp 9836 89
imp 9835 9837
imp 9838 89
* 853 1233
= 9840 0
imp 9841 1360
* 1090 1138
= 64 9843
imp 9844 89
imp 7686 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9841 89
imp 9851 7651
imp 7645 9852
imp 9853 89
imp 9850 9854
imp 9855 89
imp 9856 89
imp 9842 9857
imp 9858 89
imp 9859 89
imp 7672 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 7599 9865
imp 9866 7708
imp 9867 89
= 9843 0
imp 9869 1762
* 1233 1101
= 64 9871
imp 9872 89
imp 9090 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9869 89
imp 9879 8233
imp 8226 9880
imp 9881 89
imp 9878 9882
imp 9883 89
imp 9884 89
imp 9870 9885
imp 9886 89
imp 9887 89
imp 9075 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 8176 9893
imp 9894 9112
imp 9895 89
imp 8181 7948
imp 7977 7948
imp 1096 8201
all 9899
all 9900
= 695 1104
imp 9902 89
all 9903
imp 9904 89
+ 1109 127
= 17 9906
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
imp 9905 9911
imp 9912 89
imp 9913 89
imp 9901 9914
imp 9915 89
imp 9916 89
imp 807 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 9925 7980
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 7986 8233
imp 8226 9931
imp 9932 89
imp 9930 9933
imp 9934 89
imp 9935 89
imp 9898 9936
imp 9937 89
imp 9938 89
imp 9897 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 8176 9944
imp 8249 7322
imp 9946 89
imp 9945 9947
imp 9948 89
imp 9201 1360
imp 8215 9215
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9221 8233
imp 8226 9956
imp 9957 89
imp 9955 9958
imp 9959 89
imp 9960 89
imp 9950 9961
imp 9962 89
imp 9963 89
imp 8182 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 8176 9969
imp 9970 8251
imp 9971 89
= 5 5505
imp 9972 9973
imp 9949 9974
imp 9896 9975
= 9871 0
imp 9977 1847
* 1138 1130
= 64 9979
imp 9980 89
imp 9171 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9977 89
imp 9987 8353
imp 8347 9988
imp 9989 89
imp 9986 9990
imp 9991 89
imp 9992 89
imp 9978 9993
imp 9994 89
imp 9995 89
imp 9155 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 8301 10001
imp 10002 9197
imp 10003 89
imp 8183 1762
imp 9213 8217
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 8227 8353
imp 8347 10011
imp 10012 89
imp 10010 10013
imp 10014 89
imp 10015 89
imp 10005 10016
imp 10017 89
imp 10018 89
imp 9200 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 8301 10024
imp 10025 9238
imp 10026 89
imp 9313 1360
imp 8338 9330
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 9336 8353
imp 8347 10034
imp 10035 89
imp 10033 10036
imp 10037 89
imp 10038 89
imp 10028 10039
imp 10040 89
imp 10041 89
imp 8307 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 8301 10047
imp 10048 8371
imp 10049 89
imp 10050 3656
imp 10027 10051
imp 10004 10052
all 10053
= 9979 0
imp 10055 1847
* 1101 1092
= 64 10057
imp 10058 89
imp 9283 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10055 89
imp 10065 8450
imp 8444 10066
imp 10067 89
imp 10064 10068
imp 10069 89
imp 10070 89
imp 10056 10071
imp 10072 89
imp 10073 89
imp 9267 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
imp 8398 10079
imp 10080 9309
imp 10081 89
imp 9328 9215
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 9221 8450
imp 8444 10088
imp 10089 89
imp 10087 10090
imp 10091 89
imp 10092 89
imp 9202 10093
imp 10094 89
imp 10095 89
imp 9312 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 8398 10101
imp 10102 9353
imp 10103 89
imp 9430 1360
imp 8435 9447
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 9453 8450
imp 8444 10111
imp 10112 89
imp 10110 10113
imp 10114 89
imp 10115 89
imp 10105 10116
imp 10117 89
imp 10118 89
imp 8404 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 8398 10124
imp 10125 8468
imp 10126 89
imp 10127 3656
imp 10104 10128
imp 10082 10129
all 10130
all 10131
* 1101 142
= 10133 0
imp 10134 1847
* 1130 394
= 64 10136
imp 10137 89
imp 9400 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10134 89
imp 10144 8737
imp 8731 10145
imp 10146 89
imp 10143 10147
imp 10148 89
imp 10149 89
imp 10135 10150
imp 10151 89
imp 10152 89
imp 9383 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 8685 10158
imp 10159 9426
imp 10160 89
imp 9445 9330
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 9336 8737
imp 8731 10167
imp 10168 89
imp 10166 10169
imp 10170 89
imp 10171 89
imp 9314 10172
imp 10173 89
imp 10174 89
imp 9429 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 8685 10180
imp 10181 9470
imp 10182 89
imp 10183 9495
imp 10161 10184
all 10185
all 10186
all 10187
imp 207 10188
imp 7957 10189
spec 9611 720 9612
spec 10190 1090 10191
= 0 720
= 246 853
imp 10194 89
all 10195
imp 10196 89
spec 9622 720 9623
= 6964 1233
imp 10199 89
all 10200
imp 10201 89
imp 10202 7322
= 5315 1090
imp 10204 89
all 10205
imp 10206 89
+ 1130 127
= 10208 1101
imp 8259 831
all 10210
all 10211
= 1100 8265
imp 10213 89
all 10214
imp 10215 89
+ 8270 394
= 17 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10216 10222
imp 10223 89
imp 10224 89
imp 10212 10225
imp 10226 89
imp 10227 89
imp 807 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 8770 831
all 10237
all 10238
= 592 8776
imp 10240 89
all 10241
imp 10242 89
+ 8781 142
= 17 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10243 10249
imp 10250 89
imp 10251 89
imp 10239 10252
imp 10253 89
imp 10254 89
imp 807 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
* 59 1138
= 10264 17
imp 10265 89
imp 1200 10266
imp 10267 89
imp 10268 89
imp 10263 10269
imp 10270 89
imp 10271 89
imp 10236 10272
imp 10273 89
imp 10274 89
imp 10209 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10207 10289
imp 10290 89
imp 10203 10291
imp 10292 89
= 7249 1233
imp 10294 89
all 10295
imp 10296 89
+ 2569 1
= 10298 1138
imp 10299 89
all 10300
imp 10301 89
imp 10302 206
+ 1092 127
= 10304 1130
imp 10239 8790
imp 10306 89
imp 10307 89
imp 807 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
= 184 8185
imp 10317 89
all 10318
imp 10319 89
imp 10320 831
all 10321
all 10322
s 7456
* 10324 5
s 10325
= 592 10326
imp 10327 89
all 10328
imp 10329 89
* 1 10326
+ 10331 142
= 17 10332
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
imp 10330 10337
imp 10338 89
imp 10339 89
imp 10323 10340
imp 10341 89
imp 10342 89
imp 807 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 1326
imp 10352 89
imp 10353 89
imp 10316 10354
imp 10355 89
imp 10356 89
imp 10305 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 10297 10371
imp 10372 89
imp 10303 10373
imp 10374 89
imp 10375 259
imp 10297 10376
= 25 1138
imp 10378 89
all 10379
imp 10380 89
= 8105 17
imp 10382 89
all 10383
imp 10384 89
imp 10385 206
= 1231 1092
= 1100 10326
imp 10388 89
all 10389
imp 10390 89
+ 10331 394
= 17 10392
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
imp 10391 10397
imp 10398 89
imp 10399 89
imp 10323 10400
imp 10401 89
imp 10402 89
imp 807 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 1329
imp 10412 89
imp 10413 89
imp 10387 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 10381 10428
imp 10429 89
imp 10386 10430
imp 10431 89
imp 10432 259
imp 10381 10433
all 10434
spec 3710 853 5729
spec 10435 1090 10436
spec 10377 720 10437
mp 10207 10438 9059
mp 10293 10439 5729
mp 10197 10198 10440
refl 720
law 10442
subst 6544 720 0 5729 10443
mp 10193 10441 10444
intro 10445
mp 7345 10192 10446
mp 7986 10447 5729
spec 10132 1 10448
spec 10054 549 10449
spec 9976 542 10450
imp 9090 4019
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 3580 8233
imp 8226 10457
imp 10458 89
imp 10456 10459
imp 10460 89
imp 10461 89
imp 4017 10462
imp 10463 89
imp 10464 89
imp 9075 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 8176 10470
imp 10471 9112
imp 10472 89
* 853 127
* 720 1090
= 8010 1
* 593 127
* 903 142
= 10478 1
* 720 591
* 853 593
= 10481 6498
refl 1090
law 10483
subst 7242 1090 591 5729 10484
refl 10480
law 10486
subst 10482 591 1090 10485 10487
s 903
+ 10489 1
= 10490 593
imp 10491 89
all 10492
imp 10493 89
imp 10494 7322
+ 1276 127
= 10496 1241
= 184 7007
imp 10498 89
all 10499
imp 10500 89
imp 10501 831
all 10502
all 10503
s 1139
* 10505 5
s 10506
= 1100 10507
imp 10508 89
all 10509
imp 10510 89
* 1 10507
+ 10512 394
= 17 10513
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
imp 10511 10518
imp 10519 89
imp 10520 89
imp 10504 10521
imp 10522 89
imp 10523 89
imp 807 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
= 592 2732
imp 10533 89
all 10534
imp 10535 89
+ 2737 142
= 17 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10536 10542
imp 10543 89
imp 10544 89
imp 2729 10545
imp 10546 89
imp 10547 89
imp 807 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 10269
imp 10557 89
imp 10558 89
imp 10532 10559
imp 10560 89
imp 10561 89
imp 10497 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 9017 10576
imp 10577 89
imp 10495 10578
imp 10579 89
s 1076
+ 10581 1
= 10582 903
imp 10583 89
all 10584
imp 10585 89
imp 10586 206
= 5575 1076
imp 10588 89
all 10589
imp 10590 89
+ 1241 127
= 10592 1375
= 184 8138
imp 10594 89
all 10595
imp 10596 89
imp 10597 831
all 10598
all 10599
s 1102
* 10601 5
s 10602
= 1100 10603
imp 10604 89
all 10605
imp 10606 89
* 1 10603
+ 10608 394
= 17 10609
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 10607 10614
imp 10615 89
imp 10616 89
imp 10600 10617
imp 10618 89
imp 10619 89
imp 807 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
= 592 10507
imp 10629 89
all 10630
imp 10631 89
+ 10512 142
= 17 10633
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 10632 10638
imp 10639 89
imp 10640 89
imp 10504 10641
imp 10642 89
imp 10643 89
imp 807 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 1326
imp 10653 89
imp 10654 89
imp 10628 10655
imp 10656 89
imp 10657 89
imp 10593 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10591 10672
imp 10673 89
imp 10587 10674
imp 10675 89
* 1 593
= 10478 10677
imp 10676 10678
imp 1230 10679
+ 4290 1
= 10681 1076
imp 10682 89
all 10683
imp 10684 89
imp 10685 206
= 1077 1276
imp 10687 89
all 10688
imp 10689 89
+ 1375 127
= 10691 2569
= 184 8263
imp 10693 89
all 10694
imp 10695 89
imp 10696 831
all 10697
all 10698
s 7007
* 10700 5
s 10701
= 1100 10702
imp 10703 89
all 10704
imp 10705 89
* 1 10702
+ 10707 394
= 17 10708
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 10706 10713
imp 10714 89
imp 10715 89
imp 10699 10716
imp 10717 89
imp 10718 89
imp 807 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
= 592 10603
imp 10728 89
all 10729
imp 10730 89
+ 10608 142
= 17 10732
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 10731 10737
imp 10738 89
imp 10739 89
imp 10600 10740
imp 10741 89
imp 10742 89
imp 807 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10751 1326
imp 10752 89
imp 10753 89
imp 10727 10754
imp 10755 89
imp 10756 89
imp 10692 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10690 10771
imp 10772 89
imp 10686 10773
imp 10774 89
* 1 903
= 1515 10776
imp 10775 10777
imp 8574 10778
all 10779
+ 2815 1
= 10781 313
imp 10782 89
all 10783
imp 10784 89
imp 10785 206
= 695 1241
imp 10787 89
all 10788
imp 10789 89
= 2806 1139
= 184 8774
imp 10792 89
all 10793
imp 10794 89
imp 10795 831
all 10796
all 10797
s 8138
* 10799 5
s 10800
= 1100 10801
imp 10802 89
all 10803
imp 10804 89
* 1 10801
+ 10806 394
= 17 10807
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
imp 10805 10812
imp 10813 89
imp 10814 89
imp 10798 10815
imp 10816 89
imp 10817 89
imp 807 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 2845
imp 10827 89
imp 10828 89
imp 10791 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10790 10843
imp 10844 89
imp 10786 10845
imp 10846 89
= 1277 3735
imp 10847 10848
imp 8640 10849
all 10850
all 10851
spec 3741 394 5729
spec 10852 142 10853
spec 10780 127 10854
spec 10680 720 10855
mp 6816 10856 5729
= 7 903
imp 10858 89
all 10859
imp 10860 89
imp 10861 7948
= 10592 142
* 59 1101
= 10864 17
imp 10865 89
imp 1200 10866
imp 10867 89
imp 10868 89
imp 10652 10869
imp 10870 89
imp 10871 89
imp 1541 10872
imp 10873 89
imp 10874 89
imp 10863 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 6375 10889
imp 10890 89
imp 10862 10891
imp 10892 89
= 10298 5
imp 10894 89
all 10895
imp 10896 89
imp 10897 7948
= 1598 1130
imp 1623 10869
imp 10900 89
imp 10901 89
imp 10316 10902
imp 10903 89
imp 10904 89
imp 10899 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 9028 10919
imp 10920 89
imp 10898 10921
imp 10922 89
subst 10923 1090 591 5729 5729
subst 10893 853 593 5729 10924
mp 10580 10857 10925
subst 10479 10480 10475 10488 10926
= 8010 4567
refl 10474
law 10929
subst 10928 853 593 5729 10930
subst 10476 10477 10475 10927 10931
subst 10473 10474 10475 10932 5729
mp 9868 10451 10933
mp 9839 10934 5729
mp 9786 10935 5729
subst 779 1 3513 10936 6270
subst 8076 1 1233 9746 10937
mp 8075 5729 10938
intro 10939
gen 10940
mp 8040 8074 10941
intro 10942
dne 10943
mp 8009 5729 10944
intro 10945
gen 10946
mp 7976 8008 10947
intro 10948
dne 10949
mp 7947 5729 10950
intro 10951
gen 10952
mp 7944 7946 10953
intro 10954
dne 10955
mp 7920 5729 10956
intro 10957
gen 10958
mp 2933 7919 10959
intro 10960
dne 10961
mp 7883 5729 10962
intro 10963
gen 10964
mp 7880 7882 10965
intro 10966
dne 10967
mp 7877 5729 10968
intro 10969
gen 10970
mp 7845 7876 10971
intro 10972
dne 10973
intro 10974
intro 10975
intro 10976
intro 10977
gen 10978
gen 10979
gen 10980
gen 10981
intro 10982
intro 10983
intro 10984
gen 10985
gen 10986
gen 10987
mp 5711 7842 10988
intro 10989
imp 4228 89
all 10991
spec 947 142 5729
imp 1200 89
all 10994
spec 947 17 5729
imp 7536 2381
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 2346 7501
imp 7495 11002
imp 11003 89
imp 11001 11004
imp 11005 89
imp 11006 89
imp 2365 11007
imp 11008 89
imp 11009 89
imp 7522 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 7449 11015
imp 11016 7558
imp 11017 89
imp 11018 89
all 11019
spec 6350 1090 6351
imp 7686 2381
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 8509
imp 11027 89
imp 11028 89
imp 2365 11029
imp 11030 89
imp 11031 89
imp 7672 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 7599 11037
imp 11038 7708
imp 11039 89
imp 11040 89
all 11041
spec 6350 1233 6351
imp 8215 2381
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 2346 8233
imp 8226 11049
imp 11050 89
imp 11048 11051
imp 11052 89
imp 11053 89
imp 2365 11054
imp 11055 89
imp 11056 89
imp 8182 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 8176 11062
imp 11063 8251
imp 11064 89
imp 11065 89
all 11066
spec 6350 1138 6351
* 1090 394
= 11069 0
imp 11070 1360
* 1233 542
= 64 11072
imp 11073 89
imp 8338 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11070 89
imp 11080 8353
imp 8347 11081
imp 11082 89
imp 11079 11083
imp 11084 89
imp 11085 89
imp 11071 11086
imp 11087 89
imp 11088 89
imp 8307 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
imp 8301 11094
imp 11095 8371
imp 11096 89
imp 11097 89
all 11098
= 11072 0
imp 11100 1360
* 1138 549
= 64 11102
imp 11103 89
imp 1878 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11100 89
imp 11110 1895
imp 1889 11111
imp 11112 89
imp 11109 11113
imp 11114 89
imp 11115 89
imp 11101 11116
imp 11117 89
imp 11118 89
imp 1846 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 1841 11124
imp 11125 1913
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
* 720 127
spec 1919 11131 5729
spec 11130 1101 11132
= 6453 0
imp 11134 89
all 11135
imp 11136 89
spec 2950 720 5729
+ 853 3499
+ 11139 1
+ 0 3499
= 11140 11141
imp 11142 89
all 11143
imp 11144 89
+ 1090 5
+ 11146 1
+ 0 5
= 11147 11148
imp 11149 89
all 11150
imp 11151 89
= 6551 0
imp 11153 89
all 11154
imp 11155 89
imp 11152 11156
+ 1233 5
+ 11158 1
= 11159 18
imp 11160 89
all 11161
imp 11162 89
= 5315 17
imp 11164 89
all 11165
imp 11166 89
imp 11163 11167
all 11168
spec 181 720 5729
spec 11169 0 11170
spec 11157 18 11171
= 143 11141
imp 11173 89
all 11174
imp 11175 89
= 11140 142
imp 11177 89
all 11178
imp 11179 89
+ 1090 1598
+ 11181 1
= 11182 394
imp 11183 89
all 11184
imp 11185 89
= 11182 5
imp 11187 89
all 11188
imp 11189 89
imp 6387 11190
imp 11186 11191
+ 0 18
+ 1233 2758
+ 11194 1
= 11195 17
imp 11196 89
all 11197
imp 11198 89
= 11195 5
imp 11200 89
all 11201
imp 11202 89
imp 123 11203
imp 11199 11204
all 11205
+ 720 18
spec 140 11207 5729
spec 11206 127 11208
spec 11192 11193 11209
= 11207 127
= 11139 1
imp 11212 11190
spec 125 11207 5729
spec 11213 127 11214
+ 5 127
= 11216 1
+ 720 5
+ 11218 17
+ 853 17
+ 11220 127
= 11221 1
+ 17 720
+ 5 11223
= 1 11139
+ 720 8077
+ 17 127
+ 853 11227
= 11228 1
+ 720 17
+ 5 11230
+ 17 1089
= 11232 25
+ 1 853
= 6453 11234
spec 15 720 5729
spec 11235 17 11236
refl 11231
law 11238
subst 11233 11230 11223 11237 11239
+ 853 25
+ 17 6453
= 11241 11242
+ 1090 8
+ 5 6551
= 11244 11245
all 11246
spec 34 720 5729
spec 11247 5 11248
spec 11243 17 11249
subst 11229 11231 11224 11240 11250
= 11139 6453
= 128 4702
spec 15 17 5729
spec 11253 5 11254
refl 11207
law 11256
subst 11252 18 8077 11255 11257
subst 11212 11226 11224 11251 11258
subst 11225 11207 11224 11259 11257
+ 5 720
+ 11261 17
+ 17 853
+ 11263 127
= 11264 1
+ 11263 1
= 11266 11242
+ 127 8
= 174 11268
all 11269
spec 23 5 5729
spec 11270 720 11271
spec 11267 17 11272
subst 11265 11231 11224 11240 11273
= 11221 4702
spec 11235 5 11236
refl 11219
law 11277
subst 11275 11218 11261 11276 11278
subst 11222 11262 11224 11274 11279
subst 11222 11224 11207 11260 11280
= 11216 4702
imp 9213 3605
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 3401 8353
imp 8347 11288
imp 11289 89
imp 11287 11290
imp 11291 89
imp 11292 89
imp 3603 11293
imp 11294 89
imp 11295 89
imp 9200 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 8301 11301
imp 11302 9238
imp 11303 89
imp 8306 7948
imp 1096 8324
all 11306
all 11307
imp 11308 9914
imp 11309 89
imp 11310 89
imp 807 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 7980
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 7986 8353
imp 8347 11325
imp 11326 89
imp 11324 11327
imp 11328 89
imp 11329 89
imp 9898 11330
imp 11331 89
imp 11332 89
imp 11305 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 8301 11338
imp 8369 7322
imp 11340 89
imp 11339 11341
imp 11342 89
imp 11100 1762
imp 9328 11104
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11110 8450
imp 8444 11350
imp 11351 89
imp 11349 11352
imp 11353 89
imp 11354 89
imp 11344 11355
imp 11356 89
imp 11357 89
imp 9312 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 8398 11363
imp 11364 9353
imp 11365 89
imp 8403 7977
imp 8183 7977
imp 7003 8421
all 11369
all 11370
= 695 7009
imp 11372 89
all 11373
imp 11374 89
+ 7014 127
= 17 11376
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
imp 11375 11381
imp 11382 89
imp 11383 89
imp 11371 11384
imp 11385 89
imp 11386 89
imp 807 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 8217
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 8227 8450
imp 8444 11401
imp 11402 89
imp 11400 11403
imp 11404 89
imp 11405 89
imp 11368 11406
imp 11407 89
imp 11408 89
imp 11367 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 8398 11414
imp 8466 7948
imp 11416 89
imp 11415 11417
imp 11418 89
imp 8435 6588
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 6594 8450
imp 8444 11425
imp 11426 89
imp 11424 11427
imp 11428 89
imp 11429 89
imp 5187 11430
imp 11431 89
imp 11432 89
imp 8404 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 8398 11438
imp 11439 8468
imp 11440 89
= 5 6453
imp 11441 11442
imp 11419 11443
imp 11366 11444
= 11102 0
imp 11446 1847
* 1101 720
= 64 11448
imp 11449 89
imp 9400 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11446 89
imp 11456 8737
imp 8731 11457
imp 11458 89
imp 11455 11459
imp 11460 89
imp 11461 89
imp 11447 11462
imp 11463 89
imp 11464 89
imp 9383 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 8685 11470
imp 11471 9426
imp 11472 89
imp 9445 9215
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 9221 8737
imp 8731 11479
imp 11480 89
imp 11478 11481
imp 11482 89
imp 11483 89
imp 9202 11484
imp 11485 89
imp 11486 89
imp 9429 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 8685 11492
imp 11493 9470
imp 11494 89
imp 8722 6641
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
imp 6647 8737
imp 8731 11501
imp 11502 89
imp 11500 11503
imp 11504 89
imp 11505 89
imp 7106 11506
imp 11507 89
imp 11508 89
imp 8691 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 8685 11514
imp 11515 8755
imp 11516 89
imp 11517 3656
imp 11495 11518
imp 11473 11519
all 11520
= 11448 0
imp 11522 1847
* 1130 853
= 64 11524
imp 11525 89
imp 9517 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11522 89
imp 11532 8864
imp 8858 11533
imp 11534 89
imp 11531 11535
imp 11536 89
imp 11537 89
imp 11523 11538
imp 11539 89
imp 11540 89
imp 9503 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 8812 11546
imp 11547 9539
imp 11548 89
imp 9556 9330
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 9336 8864
imp 8858 11555
imp 11556 89
imp 11554 11557
imp 11558 89
imp 11559 89
imp 9314 11560
imp 11561 89
imp 11562 89
imp 9542 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 8812 11568
imp 11569 9578
imp 11570 89
imp 8849 7339
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 7345 8864
imp 8858 11577
imp 11578 89
imp 11576 11579
imp 11580 89
imp 11581 89
imp 7323 11582
imp 11583 89
imp 11584 89
imp 8818 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 8812 11590
imp 11591 8882
imp 11592 89
imp 11593 3656
imp 11571 11594
imp 11549 11595
all 11596
all 11597
imp 8924 1847
imp 1511 8942
all 11600
all 11601
imp 11602 2167
imp 11603 89
imp 11604 89
imp 807 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 11613 9403
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 9409 8971
imp 8965 11619
imp 11620 89
imp 11618 11621
imp 11622 89
imp 11623 89
imp 9386 11624
imp 11625 89
imp 11626 89
imp 11599 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 8919 11632
imp 8987 1762
imp 11634 89
imp 11633 11635
imp 11636 89
imp 8924 1762
imp 1170 8942
all 11639
all 11640
imp 11641 1189
imp 11642 89
imp 11643 89
imp 807 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 9447
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 9453 8971
imp 8965 11658
imp 11659 89
imp 11657 11660
imp 11661 89
imp 11662 89
imp 9431 11663
imp 11664 89
imp 11665 89
imp 11638 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 8919 11671
imp 8987 1360
imp 11673 89
imp 11672 11674
imp 11675 89
imp 8956 2381
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 2346 8971
imp 8965 11682
imp 11683 89
imp 11681 11684
imp 11685 89
imp 11686 89
imp 2365 11687
imp 11688 89
imp 11689 89
imp 8925 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 8919 11695
imp 11696 8989
imp 11697 89
imp 11698 3656
imp 11676 11699
imp 11637 11700
all 11701
all 11702
all 11703
imp 207 11704
imp 7986 11705
= 59 8308
imp 11707 89
all 11708
imp 11709 89
= 1 8185
imp 778 11711
imp 11710 11712
all 11713
imp 11714 89
imp 8965 11715
imp 11716 89
+ 8308 1
= 11718 51
imp 11719 89
all 11720
imp 11721 89
imp 11722 1847
v n26
* 5 11724
s 11725
+ 11726 1
= 11727 817
imp 11728 89
all 11729
imp 11730 89
+ 822 11725
= 142 11732
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 11731 11737
imp 11738 89
imp 355 11739
imp 1511 11740
all 11741
all 11742
imp 11743 2167
imp 11744 89
imp 11745 89
imp 807 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11754 3583
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
= 773 8308
imp 11760 89
all 11761
imp 11762 89
* 8308 1
= 11764 5
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 3551 11769
imp 11763 11770
imp 11771 89
imp 11759 11772
imp 11773 89
imp 11774 89
imp 3581 11775
imp 11776 89
imp 11777 89
imp 11723 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 11717 11783
imp 11717 89
imp 11785 1762
imp 11786 89
imp 11784 11787
imp 11788 89
imp 11722 1762
imp 1170 11740
all 11791
all 11792
imp 11793 1189
imp 11794 89
imp 11795 89
imp 807 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 3605
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 3401 11769
imp 11763 11810
imp 11811 89
imp 11809 11812
imp 11813 89
imp 11814 89
imp 3603 11815
imp 11816 89
imp 11817 89
imp 11790 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11717 11823
imp 11785 1360
imp 11825 89
imp 11824 11826
imp 11827 89
imp 11722 1360
imp 1002 11740
all 11830
all 11831
imp 11832 1021
imp 11833 89
imp 11834 89
imp 807 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 2381
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 2346 11769
imp 11763 11849
imp 11850 89
imp 11848 11851
imp 11852 89
imp 11853 89
imp 2365 11854
imp 11855 89
imp 11856 89
imp 11829 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11717 11862
imp 11785 206
imp 11864 89
imp 11863 11865
imp 11866 89
imp 11867 3656
imp 11828 11868
imp 11789 11869
all 11870
all 11871
all 11872
imp 207 11873
imp 3580 11874
all 11875
spec 3705 1130 5729
spec 11876 853 11877
spec 11706 142 11878
= 8105 1233
imp 11880 89
all 11881
imp 11882 89
imp 11883 7948
= 5315 1138
imp 11885 89
all 11886
imp 11887 89
= 10208 1092
imp 10263 10869
imp 11890 89
imp 11891 89
imp 10411 11892
imp 11893 89
imp 11894 89
imp 11889 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11888 11909
imp 11910 89
imp 11884 11911
imp 11912 89
= 7249 1101
imp 11914 89
all 11915
imp 11916 89
= 8137 1138
imp 11918 89
all 11919
imp 11920 89
imp 11921 206
= 10304 5321
= 184 8308
imp 11924 89
all 11925
imp 11926 89
imp 11927 831
all 11928
all 11929
s 7606
* 11931 5
s 11932
= 1100 11933
imp 11934 89
all 11935
imp 11936 89
* 1 11933
+ 11938 394
= 17 11939
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 11937 11944
imp 11945 89
imp 11946 89
imp 11930 11947
imp 11948 89
imp 11949 89
imp 807 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 10354
imp 11959 89
imp 11960 89
imp 11923 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11917 11975
imp 11976 89
imp 11922 11977
imp 11978 89
imp 11979 259
imp 11917 11980
= 25 1130
imp 11982 89
all 11983
imp 11984 89
= 8649 17
imp 11986 89
all 11987
imp 11988 89
imp 11989 206
= 1231 7255
= 184 8405
imp 11992 89
all 11993
imp 11994 89
imp 11995 831
all 11996
all 11997
s 8185
* 11999 5
s 12000
= 1100 12001
imp 12002 89
all 12003
imp 12004 89
* 1 12001
+ 12006 394
= 17 12007
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
imp 12005 12012
imp 12013 89
imp 12014 89
imp 11998 12015
imp 12016 89
imp 12017 89
imp 807 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 1329
imp 12027 89
imp 12028 89
imp 11991 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
imp 11985 12043
imp 12044 89
imp 11990 12045
imp 12046 89
imp 12047 259
imp 11985 12048
all 12049
spec 3710 1233 5729
spec 12050 1090 12051
spec 11981 853 12052
mp 11888 12053 5729
mp 11913 12054 5729
mp 9619 9624 12055
mp 9615 12056 9661
intro 12057
mp 7957 11879 12058
= 0 142
= 246 394
imp 12061 89
all 12062
imp 12063 89
spec 9622 142 9623
= 1077 1377
imp 12066 89
all 12067
imp 12068 89
+ 1382 549
= 17 12070
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
imp 12069 12075
imp 12076 89
imp 12077 89
imp 1374 12078
imp 12079 89
imp 12080 89
imp 807 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 2568 7752
imp 12090 89
imp 12091 89
imp 807 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 12100 259
spec 1045 549 5729
spec 12101 142 12102
mp 12089 12103 5729
mp 12064 12065 12104
refl 142
law 12106
subst 4229 142 0 5729 12107
mp 12060 12105 12108
intro 12109
mp 2346 12059 12110
spec 11598 1 12111
spec 11521 720 12112
spec 11445 5 12113
mp 11097 12114 5729
mp 11343 12115 5729
mp 11304 12116 5729
refl 42
law 12118
subst 11282 1 11218 12117 12119
subst 11217 11219 11207 11281 12120
imp 5168 1847
imp 9171 6588
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12127 9248
imp 12128 89
imp 12129 89
imp 12122 12130
imp 12131 89
imp 12132 89
imp 9155 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 8301 12138
imp 12139 9197
imp 12140 89
imp 8306 1082
* 11069 542
= 12143 0
imp 12144 1082
imp 1272 8324
all 12146
all 12147
imp 12148 4217
imp 12149 89
imp 12150 89
imp 807 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
* 11072 549
= 64 12160
imp 12161 89
imp 12159 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 12144 89
imp 12168 8353
imp 8347 12169
imp 12170 89
imp 12167 12171
imp 12172 89
imp 12173 89
imp 12145 12174
imp 12175 89
imp 12176 89
imp 12142 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 8301 12182
imp 8369 1847
imp 12184 89
imp 12183 12185
imp 12186 89
imp 8403 3400
= 12160 0
imp 12189 3400
imp 1237 8421
all 12191
all 12192
imp 12193 5288
imp 12194 89
imp 12195 89
imp 807 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
* 11102 720
= 64 12205
imp 12206 89
imp 12204 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 12189 89
imp 12213 8450
imp 8444 12214
imp 12215 89
imp 12212 12216
imp 12217 89
imp 12218 89
imp 12190 12219
imp 12220 89
imp 12221 89
imp 12188 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 8398 12227
imp 8466 1082
imp 12229 89
imp 12228 12230
imp 12231 89
= 142 8
imp 9377 12233
imp 11366 12234
imp 12232 12235
imp 8690 5168
= 12205 0
imp 12238 5168
imp 1371 8708
all 12240
all 12241
imp 12242 7398
imp 12243 89
imp 12244 89
imp 807 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
* 11448 853
= 64 12254
imp 12255 89
imp 12253 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12238 89
imp 12262 8737
imp 8731 12263
imp 12264 89
imp 12261 12265
imp 12266 89
imp 12267 89
imp 12239 12268
imp 12269 89
imp 12270 89
imp 12237 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 8685 12276
imp 8753 3400
imp 12278 89
imp 12277 12279
imp 12280 89
imp 11446 1762
imp 9445 11450
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 11459
imp 12288 89
imp 12289 89
imp 12282 12290
imp 12291 89
imp 12292 89
imp 9429 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 8685 12298
imp 12299 9470
imp 12300 89
imp 8722 7339
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 7345 8737
imp 8731 12307
imp 12308 89
imp 12306 12309
imp 12310 89
imp 12311 89
imp 7323 12312
imp 12313 89
imp 12314 89
imp 8691 12315
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
imp 8685 12320
imp 12321 8755
imp 12322 89
= 394 8
imp 12323 12324
imp 12301 12325
imp 12281 12326
all 12327
= 12254 0
imp 12329 1847
* 11524 1090
= 64 12331
imp 12332 89
imp 9517 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
imp 12329 89
imp 12339 8864
imp 8858 12340
imp 12341 89
imp 12338 12342
imp 12343 89
imp 12344 89
imp 12330 12345
imp 12346 89
imp 12347 89
imp 9503 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 8812 12353
imp 12354 9539
imp 12355 89
imp 11522 1762
imp 9556 11526
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 11535
imp 12363 89
imp 12364 89
imp 12357 12365
imp 12366 89
imp 12367 89
imp 9542 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 8812 12373
imp 12374 9578
imp 12375 89
imp 8849 7951
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 7957 8864
imp 8858 12382
imp 12383 89
imp 12381 12384
imp 12385 89
imp 12386 89
imp 7949 12387
imp 12388 89
imp 12389 89
imp 8818 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 8812 12395
imp 12396 8882
imp 12397 89
imp 12398 3656
imp 12376 12399
imp 12356 12400
all 12401
all 12402
* 853 142
= 12404 0
imp 12405 89
* 11524 142
= 12407 0
imp 12408 1847
* 1092 1090
* 12410 394
= 64 12411
imp 12412 89
imp 11613 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12408 89
imp 12419 8971
imp 8965 12420
imp 12421 89
imp 12418 12422
imp 12423 89
imp 12424 89
imp 12409 12425
imp 12426 89
imp 12427 89
imp 11599 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 8919 12433
imp 12434 11635
imp 12435 89
= 11524 0
imp 12437 1762
= 64 12410
imp 12439 89
imp 11652 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12437 89
imp 12446 8971
imp 8965 12447
imp 12448 89
imp 12445 12449
imp 12450 89
imp 12451 89
imp 12438 12452
imp 12453 89
imp 12454 89
imp 11638 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
imp 8919 12460
imp 12461 11674
imp 12462 89
imp 12463 11699
imp 12436 12464
all 12465
all 12466
all 12467
imp 207 12468
imp 11080 12469
spec 11876 12404 11877
spec 12470 394 12471
= 0 12404
= 246 11069
imp 12474 89
all 12475
imp 12476 89
spec 9622 12404 9623
= 246 1233
imp 12479 89
all 12480
imp 12481 89
* 1233 5
= 246 12483
imp 12484 89
all 12485
imp 12486 89
imp 259 12487
imp 12482 12488
spec 266 853 5729
spec 12489 142 12490
mp 9619 12491 12055
mp 12064 12492 12104
mp 12477 12478 12493
= 1 11069
refl 12404
law 12496
subst 12495 12404 0 5729 12497
mp 12473 12494 12498
intro 12499
mp 12406 12472 12500
= 0 394
= 246 542
imp 12503 89
all 12504
imp 12505 89
spec 9622 394 9623
= 6677 1104
imp 12508 89
all 12509
imp 12510 89
+ 1109 720
= 17 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 12511 12517
imp 12518 89
imp 12519 89
imp 1099 12520
imp 12521 89
imp 12522 89
imp 807 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 7006 11384
imp 12532 89
imp 12533 89
imp 807 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 259
spec 1045 1090 5729
spec 12543 394 12544
mp 12531 12545 5729
mp 12506 12507 12546
refl 394
law 12548
subst 3673 394 0 5729 12549
mp 12502 12547 12550
intro 12551
mp 3401 12501 12552
spec 12403 127 12553
spec 12328 1 12554
spec 12236 17 12555
imp 1360 3400
imp 12204 4019
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 3580 8450
imp 8444 12563
imp 12564 89
imp 12562 12565
imp 12566 89
imp 12567 89
imp 12557 12568
imp 12569 89
imp 12570 89
imp 12188 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 8398 12576
imp 12577 12230
imp 12578 89
* 12404 394
= 1 12143
+ 1138 1092
= 184 12582
imp 12583 89
all 12584
imp 12585 89
imp 12586 831
all 12587
all 12588
+ 1090 1101
s 12590
* 12591 5
s 12592
= 5250 12593
imp 12594 89
all 12595
imp 12596 89
* 1 12593
+ 12598 853
= 17 12599
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
imp 12597 12604
imp 12605 89
imp 12606 89
imp 12589 12607
imp 12608 89
imp 12609 89
imp 807 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
+ 720 1233
s 12619
+ 12620 1
= 12621 1233
imp 12622 89
all 12623
imp 12624 89
imp 12625 7948
= 5315 12619
imp 12627 89
all 12628
imp 12629 89
+ 1233 1130
= 10208 12631
+ 5321 7606
= 184 12633
imp 12634 89
all 12635
imp 12636 89
imp 12637 831
all 12638
all 12639
+ 1130 7255
s 12641
* 12642 5
s 12643
= 1100 12644
imp 12645 89
all 12646
imp 12647 89
* 1 12644
+ 12649 394
= 17 12650
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 12648 12655
imp 12656 89
imp 12657 89
imp 12640 12658
imp 12659 89
imp 12660 89
imp 807 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 12669 11892
imp 12670 89
imp 12671 89
imp 12632 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 12630 12686
imp 12687 89
imp 12626 12688
imp 12689 89
+ 853 1138
s 12691
+ 12692 1
= 12693 1138
imp 12694 89
all 12695
imp 12696 89
imp 12697 7977
= 7249 12691
imp 12699 89
all 12700
imp 12701 89
= 10304 12582
+ 7255 8185
= 184 12704
imp 12705 89
all 12706
imp 12707 89
imp 12708 831
all 12709
all 12710
+ 1092 7456
s 12712
* 12713 5
s 12714
= 1100 12715
imp 12716 89
all 12717
imp 12718 89
* 1 12715
+ 12720 394
= 17 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 12719 12726
imp 12727 89
imp 12728 89
imp 12711 12729
imp 12730 89
imp 12731 89
imp 807 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
* 59 1130
= 12741 17
imp 12742 89
imp 1200 12743
imp 12744 89
imp 12745 89
imp 10351 12746
imp 12747 89
imp 12748 89
imp 12740 12749
imp 12750 89
imp 12751 89
imp 12703 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12702 12766
imp 12767 89
imp 12698 12768
imp 12769 89
= 6677 2571
imp 12771 89
all 12772
imp 12773 89
+ 2576 720
= 17 12775
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 12774 12780
imp 12781 89
imp 12782 89
imp 2568 12783
imp 12784 89
imp 12785 89
imp 807 12786
imp 12787 89
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
= 5250 7009
imp 12795 89
all 12796
imp 12797 89
+ 7014 853
= 17 12799
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12798 12804
imp 12805 89
imp 12806 89
imp 7006 12807
imp 12808 89
imp 12809 89
imp 807 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
+ 1101 5321
= 184 12819
imp 12820 89
all 12821
imp 12822 89
imp 12823 831
all 12824
all 12825
s 12631
* 12827 5
s 12828
= 695 12829
imp 12830 89
all 12831
imp 12832 89
* 1 12829
+ 12834 127
= 17 12835
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
imp 12833 12840
imp 12841 89
imp 12842 89
imp 12826 12843
imp 12844 89
imp 12845 89
imp 807 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
= 12143 1
imp 12854 12855
imp 12818 12856
imp 12794 12857
imp 12770 12858
+ 12591 1
= 12860 1101
imp 12861 89
all 12862
imp 12863 89
imp 12864 8183
= 7450 12590
imp 12866 89
all 12867
imp 12868 89
+ 5321 127
= 12870 12819
+ 7456 8308
= 184 12872
imp 12873 89
all 12874
imp 12875 89
imp 12876 831
all 12877
all 12878
s 12633
* 12880 5
s 12881
= 1100 12882
imp 12883 89
all 12884
imp 12885 89
* 1 12882
+ 12887 394
= 17 12888
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 12886 12893
imp 12894 89
imp 12895 89
imp 12879 12896
imp 12897 89
imp 12898 89
imp 807 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
= 592 11933
imp 12908 89
all 12909
imp 12910 89
+ 11938 142
= 17 12912
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
imp 12911 12917
imp 12918 89
imp 12919 89
imp 11930 12920
imp 12921 89
imp 12922 89
imp 807 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
* 59 1092
= 12932 17
imp 12933 89
imp 1200 12934
imp 12935 89
imp 12936 89
imp 12931 12937
imp 12938 89
imp 12939 89
imp 12907 12940
imp 12941 89
imp 12942 89
imp 12871 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12869 12957
imp 12958 89
imp 12865 12959
imp 12960 89
= 5250 1141
imp 12962 89
all 12963
imp 12964 89
+ 1146 853
= 17 12966
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
imp 12965 12971
imp 12972 89
imp 12973 89
imp 1137 12974
imp 12975 89
imp 12976 89
imp 807 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
= 592 8140
imp 12986 89
all 12987
imp 12988 89
+ 8145 142
= 17 12990
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
imp 12989 12995
imp 12996 89
imp 12997 89
imp 8595 12998
imp 12999 89
imp 13000 89
imp 807 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
= 184 12641
imp 13010 89
all 13011
imp 13012 89
imp 13013 831
all 13014
all 13015
s 12582
* 13017 5
s 13018
= 695 13019
imp 13020 89
all 13021
imp 13022 89
* 1 13019
+ 13024 127
= 17 13025
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
imp 13023 13030
imp 13031 89
imp 13032 89
imp 13016 13033
imp 13034 89
imp 13035 89
imp 807 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
* 11072 5
= 13045 1
imp 13044 13046
imp 13009 13047
imp 12985 13048
imp 12961 13049
all 13050
+ 12827 1
= 13052 1130
imp 13053 89
all 13054
imp 13055 89
imp 13056 9201
= 7600 12631
imp 13058 89
all 13059
imp 13060 89
+ 7255 127
= 13062 12641
+ 7606 8405
= 184 13064
imp 13065 89
all 13066
imp 13067 89
imp 13068 831
all 13069
all 13070
s 12704
* 13072 5
s 13073
= 1100 13074
imp 13075 89
all 13076
imp 13077 89
* 1 13074
+ 13079 394
= 17 13080
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 13078 13085
imp 13086 89
imp 13087 89
imp 13071 13088
imp 13089 89
imp 13090 89
imp 807 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
= 592 12001
imp 13100 89
all 13101
imp 13102 89
+ 12006 142
= 17 13104
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
imp 13103 13109
imp 13110 89
imp 13111 89
imp 11998 13112
imp 13113 89
imp 13114 89
imp 807 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
* 59 5321
= 13124 17
imp 13125 89
imp 1200 13126
imp 13127 89
imp 13128 89
imp 13123 13129
imp 13130 89
imp 13131 89
imp 13099 13132
imp 13133 89
imp 13134 89
imp 13063 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13061 13149
imp 13150 89
imp 13057 13151
imp 13152 89
imp 10212 8279
imp 13154 89
imp 13155 89
imp 807 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
= 184 12712
imp 13165 89
all 13166
imp 13167 89
imp 13168 831
all 13169
all 13170
s 12819
* 13172 5
s 13173
= 695 13174
imp 13175 89
all 13176
imp 13177 89
* 1 13174
+ 13179 127
= 17 13180
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
imp 13178 13185
imp 13186 89
imp 13187 89
imp 13171 13188
imp 13189 89
imp 13190 89
imp 807 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
* 1138 17
* 13200 5
= 13201 1
imp 13199 13202
imp 13164 13203
imp 1129 13204
imp 13153 13205
all 13206
all 13207
+ 13017 1
= 13209 1092
imp 13210 89
all 13211
imp 13212 89
imp 13213 1847
= 8177 12582
imp 13215 89
all 13216
imp 13217 89
+ 7456 127
= 13219 12712
+ 8185 8692
= 184 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 831
all 13226
all 13227
s 12872
* 13229 5
s 13230
= 1100 13231
imp 13232 89
all 13233
imp 13234 89
* 1 13231
+ 13236 394
= 17 13237
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
imp 13235 13242
imp 13243 89
imp 13244 89
imp 13228 13245
imp 13246 89
imp 13247 89
imp 807 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
= 184 8692
imp 13257 89
all 13258
imp 13259 89
imp 13260 831
all 13261
all 13262
s 8308
* 13264 5
s 13265
= 592 13266
imp 13267 89
all 13268
imp 13269 89
* 1 13266
+ 13271 142
= 17 13272
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 13270 13277
imp 13278 89
imp 13279 89
imp 13263 13280
imp 13281 89
imp 13282 89
imp 807 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 3904
imp 13292 89
imp 13293 89
imp 13256 13294
imp 13295 89
imp 13296 89
imp 13220 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13218 13311
imp 13312 89
imp 13214 13313
imp 13314 89
= 695 12644
imp 13316 89
all 13317
imp 13318 89
+ 12649 127
= 17 13320
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
imp 13319 13325
imp 13326 89
imp 13327 89
imp 12640 13328
imp 13329 89
imp 13330 89
imp 807 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 13339 3967
imp 10263 13340
imp 7034 13341
imp 13315 13342
all 13343
all 13344
all 13345
+ 1101 394
s 13347
+ 13348 1
= 13349 394
imp 13350 89
all 13351
imp 13352 89
imp 13353 1847
= 2199 13347
imp 13355 89
all 13356
imp 13357 89
+ 5321 720
= 3836 13359
+ 8308 1101
= 184 13361
imp 13362 89
all 13363
imp 13364 89
imp 13365 831
all 13366
all 13367
+ 7606 1233
s 13369
* 13370 5
s 13371
= 1100 13372
imp 13373 89
all 13374
imp 13375 89
* 1 13372
+ 13377 394
= 17 13378
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 13376 13383
imp 13384 89
imp 13385 89
imp 13368 13386
imp 13387 89
imp 13388 89
imp 807 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13397 3907
imp 13398 89
imp 13399 89
imp 13360 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13358 13414
imp 13415 89
imp 13354 13416
imp 13417 89
+ 7255 853
= 184 13419
imp 13420 89
all 13421
imp 13422 89
imp 13423 831
all 13424
all 13425
+ 1092 549
s 13427
* 13428 5
s 13429
= 695 13430
imp 13431 89
all 13432
imp 13433 89
* 1 13430
+ 13435 127
= 17 13436
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 13434 13441
imp 13442 89
imp 13443 89
imp 13426 13444
imp 13445 89
imp 13446 89
imp 807 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13455 3967
imp 1623 13456
imp 8619 13457
imp 13418 13458
all 13459
all 13460
all 13461
all 13462
spec 3976 549 5729
spec 13463 1090 13464
spec 13346 853 13465
spec 13208 142 13466
spec 13051 394 13467
spec 12859 542 13468
= 7 1138
imp 13470 89
all 13471
imp 13472 89
imp 13473 7977
= 10304 142
imp 1541 12749
imp 13476 89
imp 13477 89
imp 13475 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
imp 9056 13492
imp 13493 89
imp 13474 13494
imp 13495 89
+ 549 1090
= 1138 1
+ 1090 549
+ 1 1233
= 5315 13500
spec 15 1090 5729
spec 13501 549 13502
+ 1233 720
= 1 13504
refl 13499
law 13506
subst 13505 13499 1233 5729 13507
subst 13498 13499 13497 13503 13508
subst 13496 1233 13497 13509 5729
mp 12690 13469 13510
mp 12089 13511 5729
mp 12531 13512 5729
imp 541 831
all 13514
all 13515
= 6964 6416
imp 13517 89
all 13518
imp 13519 89
+ 6421 1090
= 17 13521
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13520 13526
imp 13527 89
imp 13528 89
imp 13516 13529
imp 13530 89
imp 13531 89
imp 807 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
subst 13540 1233 13497 13509 5729
mp 12618 13513 13541
refl 12580
law 13543
subst 12581 12580 542 13542 13544
subst 12579 542 12580 13545 5729
mp 12187 12556 13546
mp 11097 13547 5729
mp 12141 13548 5729
subst 6388 42 11207 12121 13549
subst 3804 127 11207 13550 9735
mp 11211 11215 13551
mp 11180 11210 13552
+ 3499 1
= 13554 11141
imp 13555 89
all 13556
imp 13557 89
= 143 3499
imp 13559 89
all 13560
imp 13561 89
= 2199 1598
imp 13563 89
all 13564
imp 13565 89
+ 1598 1
= 13567 5
imp 13568 89
all 13569
imp 13570 89
imp 13571 6387
imp 13566 13572
= 1084 17
imp 13574 89
all 13575
imp 13576 89
imp 123 6361
imp 13577 13578
all 13579
spec 140 127 5729
spec 13580 18 13581
spec 13573 11193 13582
= 127 18
imp 6388 6387
spec 125 127 5729
spec 13585 18 13586
imp 9283 4019
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 13592 12565
imp 13593 89
imp 13594 89
imp 4141 13595
imp 13596 89
imp 13597 89
imp 9267 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
imp 8398 13603
imp 13604 9309
imp 13605 89
imp 13606 89
imp 12100 13607
imp 13608 89
imp 13609 89
all 13610
imp 13611 89
imp 8403 1082
imp 1272 8421
all 13614
all 13615
imp 13616 4217
imp 13617 89
imp 13618 89
imp 807 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 13627 4019
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 13632 12565
imp 13633 89
imp 13634 89
imp 4237 13635
imp 13636 89
imp 13637 89
imp 13613 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 8398 13643
imp 8466 1847
imp 13645 89
imp 13644 13646
imp 13647 89
imp 13648 89
imp 12542 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 8595 9041
imp 13655 89
imp 13656 89
imp 807 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 12579 89
imp 13665 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
= 13499 1233
= 2569 1138
+ 8138 1
= 13674 8265
imp 13675 89
all 13676
imp 13677 89
+ 8270 1092
= 17 13679
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
imp 13678 13684
imp 13685 89
imp 13686 89
imp 8262 13687
imp 13688 89
imp 13689 89
imp 807 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
+ 8263 1
= 13699 8776
imp 13700 89
all 13701
imp 13702 89
+ 8781 5321
= 17 13704
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
imp 13703 13709
imp 13710 89
imp 13711 89
imp 8773 13712
imp 13713 89
imp 13714 89
imp 807 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
= 1139 1101
= 13504 1138
= 695 8265
imp 13726 89
all 13727
imp 13728 89
+ 8270 127
= 17 13730
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
imp 13729 13735
imp 13736 89
imp 13737 89
imp 10212 13738
imp 13739 89
imp 13740 89
imp 807 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 1360 5168
imp 12253 4019
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 3580 8737
imp 8731 13756
imp 13757 89
imp 13755 13758
imp 13759 89
imp 13760 89
imp 13750 13761
imp 13762 89
imp 13763 89
imp 12237 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 8685 13769
imp 13770 12279
imp 13771 89
imp 13772 89
imp 13749 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 8690 3400
imp 1237 8708
all 13780
all 13781
imp 13782 5288
imp 13783 89
imp 13784 89
imp 807 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 13793 4019
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 13758
imp 13799 89
imp 13800 89
imp 12557 13801
imp 13802 89
imp 13803 89
imp 13779 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 8685 13809
imp 8753 1082
imp 13811 89
imp 13810 13812
imp 13813 89
imp 13814 89
imp 13665 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 1137 9804
imp 13821 89
imp 13822 89
imp 807 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 9445 4019
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 13836 13758
imp 13837 89
imp 13838 89
imp 4017 13839
imp 13840 89
imp 13841 89
imp 9429 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 8685 13847
imp 13848 9470
imp 13849 89
imp 13850 89
imp 13831 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
= 142 128
imp 13856 13857
imp 13820 13858
imp 13778 13859
imp 13725 13860
imp 13724 13861
imp 13723 13862
imp 10320 8324
all 13864
all 13865
+ 8774 1
= 13867 10326
imp 13868 89
all 13869
imp 13870 89
+ 10331 7255
= 17 13872
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13871 13877
imp 13878 89
imp 13879 89
imp 13866 13880
imp 13881 89
imp 13882 89
imp 807 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
= 1102 1130
+ 1138 853
= 13893 1101
= 695 8776
imp 13895 89
all 13896
imp 13897 89
+ 8781 127
= 17 13899
imp 13900 89
all 13901
imp 13902 89
imp 13903 89
imp 13898 13904
imp 13905 89
imp 13906 89
imp 10239 13907
imp 13908 89
imp 13909 89
imp 807 13910
imp 13911 89
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 8817 6638
imp 1360 6638
imp 2565 8835
all 13921
all 13922
imp 13923 7752
imp 13924 89
imp 13925 89
imp 807 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
imp 13934 4019
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 3580 8864
imp 8858 13940
imp 13941 89
imp 13939 13942
imp 13943 89
imp 13944 89
imp 13920 13945
imp 13946 89
imp 13947 89
imp 13919 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 8812 13953
imp 8880 5168
imp 13955 89
imp 13954 13956
imp 13957 89
imp 13958 89
imp 13918 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 9517 4019
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
imp 13969 13942
imp 13970 89
imp 13971 89
imp 4141 13972
imp 13973 89
imp 13974 89
imp 9503 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 8812 13980
imp 13981 9539
imp 13982 89
imp 13983 89
imp 13749 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
imp 1099 9914
imp 13990 89
imp 13991 89
imp 807 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
all 13998
imp 13999 89
imp 9556 4019
imp 14001 89
imp 14002 89
all 14003
imp 14004 89
imp 14005 13942
imp 14006 89
imp 14007 89
imp 4017 14008
imp 14009 89
imp 14010 89
imp 9542 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 8812 14016
imp 14017 9578
imp 14018 89
imp 14019 89
imp 14000 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
imp 14025 12324
imp 13989 14026
imp 13964 14027
imp 13894 14028
imp 13892 14029
imp 13891 14030
all 14031
imp 11927 8421
all 14033
all 14034
+ 10324 1
= 14036 11933
imp 14037 89
all 14038
imp 14039 89
+ 11938 7456
= 17 14041
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 14040 14046
imp 14047 89
imp 14048 89
imp 14035 14049
imp 14050 89
imp 14051 89
imp 807 14052
imp 14053 89
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
all 14058
imp 14059 89
= 7007 1092
+ 1101 1090
= 14062 1130
= 695 10326
imp 14064 89
all 14065
imp 14066 89
+ 10331 127
= 17 14068
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 14067 14073
imp 14074 89
imp 14075 89
imp 10323 14076
imp 14077 89
imp 14078 89
imp 807 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 8924 1082
imp 1272 8942
all 14089
all 14090
imp 14091 4217
imp 14092 89
imp 14093 89
imp 807 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 14102 4019
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 3580 8971
imp 8965 14108
imp 14109 89
imp 14107 14110
imp 14111 89
imp 14112 89
imp 4237 14113
imp 14114 89
imp 14115 89
imp 14088 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 8919 14121
imp 8987 1847
imp 14123 89
imp 14122 14124
imp 14125 89
imp 14126 89
imp 14087 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 11613 4019
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14137 14110
imp 14138 89
imp 14139 89
imp 4141 14140
imp 14141 89
imp 14142 89
imp 11599 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 8919 14148
imp 14149 11635
imp 14150 89
imp 14151 89
imp 13918 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
imp 11652 4019
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 14162 14110
imp 14163 89
imp 14164 89
imp 4017 14165
imp 14166 89
imp 14167 89
imp 11638 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
imp 8919 14173
imp 14174 11674
imp 14175 89
imp 14176 89
imp 12542 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 14182 3656
imp 14157 14183
imp 14132 14184
imp 14063 14185
imp 14061 14186
imp 14060 14187
all 14188
all 14189
imp 11995 8708
all 14191
all 14192
+ 11931 1
= 14194 12001
imp 14195 89
all 14196
imp 14197 89
+ 12006 7606
= 17 14199
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 14198 14204
imp 14205 89
imp 14206 89
imp 14193 14207
imp 14208 89
imp 14209 89
imp 807 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
= 8138 5321
= 695 11933
imp 14220 89
all 14221
imp 14222 89
+ 11938 127
= 17 14224
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
imp 14223 14229
imp 14230 89
imp 14231 89
imp 11930 14232
imp 14233 89
imp 14234 89
imp 807 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 11722 1082
imp 1272 11740
all 14245
all 14246
imp 14247 4217
imp 14248 89
imp 14249 89
imp 807 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 14258 4019
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 3580 11769
imp 11763 14264
imp 14265 89
imp 14263 14266
imp 14267 89
imp 14268 89
imp 4237 14269
imp 14270 89
imp 14271 89
imp 14244 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 11717 14277
imp 11785 1847
imp 14279 89
imp 14278 14280
imp 14281 89
imp 14282 89
imp 14243 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 11754 4019
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
imp 14293 14266
imp 14294 89
imp 14295 89
imp 4141 14296
imp 14297 89
imp 14298 89
imp 11723 14299
imp 14300 89
imp 14301 89
all 14302
imp 14303 89
imp 11717 14304
imp 14305 11787
imp 14306 89
imp 14307 89
imp 14087 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 11804 4019
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 14318 14266
imp 14319 89
imp 14320 89
imp 4017 14321
imp 14322 89
imp 14323 89
imp 11790 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
imp 11717 14329
imp 14330 11826
imp 14331 89
imp 14332 89
imp 4139 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 14338 3656
imp 14313 14339
imp 14288 14340
imp 11889 14341
imp 14219 14342
imp 14218 14343
all 14344
all 14345
all 14346
imp 13260 8835
all 14348
all 14349
+ 11999 1
= 14351 13266
imp 14352 89
all 14353
imp 14354 89
+ 13271 8185
= 17 14356
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
imp 14355 14361
imp 14362 89
imp 14363 89
imp 14350 14364
imp 14365 89
imp 14366 89
imp 807 14367
imp 14368 89
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
all 14373
imp 14374 89
= 8263 7255
= 1598 5321
= 695 12001
imp 14378 89
all 14379
imp 14380 89
+ 12006 127
= 17 14382
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 14381 14387
imp 14388 89
imp 14389 89
imp 11998 14390
imp 14391 89
imp 14392 89
imp 807 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
= 59 8405
imp 14402 89
all 14403
imp 14404 89
= 1 8308
imp 778 14406
imp 14405 14407
all 14408
imp 14409 89
imp 11763 14410
imp 14411 89
+ 8405 1
= 14413 51
imp 14414 89
all 14415
imp 14416 89
imp 14417 1082
v n27
* 5 14419
s 14420
+ 14421 1
= 14422 817
imp 14423 89
all 14424
imp 14425 89
+ 822 14420
= 142 14427
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 14426 14432
imp 14433 89
imp 355 14434
imp 1272 14435
all 14436
all 14437
imp 14438 4217
imp 14439 89
imp 14440 89
imp 807 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
imp 14449 4019
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
= 773 8405
imp 14455 89
all 14456
imp 14457 89
* 8405 1
= 14459 5
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 3580 14464
imp 14458 14465
imp 14466 89
imp 14454 14467
imp 14468 89
imp 14469 89
imp 4237 14470
imp 14471 89
imp 14472 89
imp 14418 14473
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
imp 14412 14478
imp 14412 89
imp 14480 1847
imp 14481 89
imp 14479 14482
imp 14483 89
imp 14484 89
imp 14401 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14417 1847
imp 1511 14435
all 14492
all 14493
imp 14494 2167
imp 14495 89
imp 14496 89
imp 807 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
imp 14505 4019
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 14510 14467
imp 14511 89
imp 14512 89
imp 4141 14513
imp 14514 89
imp 14515 89
imp 14491 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14412 14521
imp 14480 1762
imp 14523 89
imp 14522 14524
imp 14525 89
imp 14526 89
imp 4228 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14417 1762
imp 1170 14435
all 14534
all 14535
imp 14536 1189
imp 14537 89
imp 14538 89
imp 807 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
imp 14547 4019
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
imp 14552 14467
imp 14553 89
imp 14554 89
imp 4017 14555
imp 14556 89
imp 14557 89
imp 14533 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 14412 14563
imp 14480 1360
imp 14565 89
imp 14564 14566
imp 14567 89
imp 14568 89
imp 4139 14569
imp 14570 89
imp 14571 89
all 14572
imp 14573 89
imp 14574 3656
imp 14532 14575
imp 14490 14576
imp 14377 14577
imp 14376 14578
imp 14375 14579
all 14580
all 14581
all 14582
all 14583
= 184 8819
imp 14585 89
all 14586
imp 14587 89
imp 14588 8942
all 14589
all 14590
+ 13264 1
s 8405
* 14593 5
s 14594
= 14592 14595
imp 14596 89
all 14597
imp 14598 89
* 1 14595
+ 14600 8308
= 17 14601
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 14599 14606
imp 14607 89
imp 14608 89
imp 14591 14609
imp 14610 89
imp 14611 89
imp 807 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
= 593 7456
= 59 8692
imp 14622 89
all 14623
imp 14624 89
= 1 8405
imp 778 14626
imp 14625 14627
all 14628
imp 14629 89
imp 14458 14630
imp 14631 89
+ 8692 1
= 14633 51
imp 14634 89
all 14635
imp 14636 89
imp 14637 1082
v n28
* 5 14639
s 14640
+ 14641 1
= 14642 817
imp 14643 89
all 14644
imp 14645 89
+ 822 14640
= 142 14647
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
imp 14646 14652
imp 14653 89
imp 355 14654
imp 1272 14655
all 14656
all 14657
imp 14658 4217
imp 14659 89
imp 14660 89
imp 807 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
imp 14669 4019
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
= 773 8692
imp 14675 89
all 14676
imp 14677 89
* 8692 1
= 14679 5
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 3580 14684
imp 14678 14685
imp 14686 89
imp 14674 14687
imp 14688 89
imp 14689 89
imp 4237 14690
imp 14691 89
imp 14692 89
imp 14638 14693
imp 14694 89
imp 14695 89
all 14696
imp 14697 89
imp 14632 14698
imp 14632 89
imp 14700 1847
imp 14701 89
imp 14699 14702
imp 14703 89
imp 14704 89
imp 5299 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 14637 1847
imp 1511 14655
all 14712
all 14713
imp 14714 2167
imp 14715 89
imp 14716 89
imp 807 14717
imp 14718 89
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
imp 14725 4019
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 14687
imp 14731 89
imp 14732 89
imp 4141 14733
imp 14734 89
imp 14735 89
imp 14711 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 14632 14741
imp 14700 1762
imp 14743 89
imp 14742 14744
imp 14745 89
imp 14746 89
imp 4228 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 14637 1762
imp 1170 14655
all 14754
all 14755
imp 14756 1189
imp 14757 89
imp 14758 89
imp 807 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 4019
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
imp 14772 14687
imp 14773 89
imp 14774 89
imp 4017 14775
imp 14776 89
imp 14777 89
imp 14753 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
imp 14632 14783
imp 14700 1360
imp 14785 89
imp 14784 14786
imp 14787 89
imp 14788 89
imp 4139 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14794 3656
imp 14752 14795
imp 14710 14796
imp 2491 14797
imp 14621 14798
imp 14620 14799
all 14800
all 14801
all 14802
all 14803
all 14804
= 184 8926
imp 14806 89
all 14807
imp 14808 89
imp 14809 11740
all 14810
all 14811
s 8692
* 14813 5
s 14814
= 5250 14815
imp 14816 89
all 14817
imp 14818 89
* 1 14815
+ 14820 853
= 17 14821
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
imp 14819 14826
imp 14827 89
imp 14828 89
imp 14812 14829
imp 14830 89
imp 14831 89
imp 807 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
= 59 8819
imp 14841 89
all 14842
imp 14843 89
= 1 8692
imp 778 14845
imp 14844 14846
all 14847
imp 14848 89
imp 14678 14849
imp 14850 89
+ 8819 1
= 14852 51
imp 14853 89
all 14854
imp 14855 89
imp 14856 1082
v n29
* 5 14858
s 14859
+ 14860 1
= 14861 817
imp 14862 89
all 14863
imp 14864 89
+ 822 14859
= 142 14866
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
imp 14865 14871
imp 14872 89
imp 355 14873
imp 1272 14874
all 14875
all 14876
imp 14877 4217
imp 14878 89
imp 14879 89
imp 807 14880
imp 14881 89
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
all 14886
imp 14887 89
imp 14888 4019
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
= 773 8819
imp 14894 89
all 14895
imp 14896 89
* 8819 1
= 14898 5
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 3580 14903
imp 14897 14904
imp 14905 89
imp 14893 14906
imp 14907 89
imp 14908 89
imp 4237 14909
imp 14910 89
imp 14911 89
imp 14857 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14851 14917
imp 14851 89
imp 14919 1847
imp 14920 89
imp 14918 14921
imp 14922 89
imp 14923 89
imp 5299 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
imp 14856 1847
imp 1511 14874
all 14931
all 14932
imp 14933 2167
imp 14934 89
imp 14935 89
imp 807 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 14944 4019
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 14906
imp 14950 89
imp 14951 89
imp 4141 14952
imp 14953 89
imp 14954 89
imp 14930 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14851 14960
imp 14919 1762
imp 14962 89
imp 14961 14963
imp 14964 89
imp 14965 89
imp 4228 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 14856 1762
imp 1170 14874
all 14973
all 14974
imp 14975 1189
imp 14976 89
imp 14977 89
imp 807 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 14986 4019
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 14906
imp 14992 89
imp 14993 89
imp 4017 14994
imp 14995 89
imp 14996 89
imp 14972 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 14851 15002
imp 14919 1360
imp 15004 89
imp 15003 15005
imp 15006 89
imp 15007 89
imp 4139 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 15013 3656
imp 14971 15014
imp 14929 15015
imp 2491 15016
imp 5275 15017
imp 14840 15018
all 15019
all 15020
all 15021
all 15022
all 15023
all 15024
imp 1371 14435
all 15026
all 15027
imp 15028 5263
imp 15029 89
imp 15030 89
imp 807 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
= 59 8926
imp 15040 89
all 15041
imp 15042 89
= 1 8819
imp 778 15044
imp 15043 15045
all 15046
imp 15047 89
imp 14897 15048
imp 15049 89
+ 8926 1
= 15051 51
imp 15052 89
all 15053
imp 15054 89
imp 15055 1082
v n30
* 5 15057
s 15058
+ 15059 1
= 15060 817
imp 15061 89
all 15062
imp 15063 89
+ 822 15058
= 142 15065
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 15064 15070
imp 15071 89
imp 355 15072
imp 1272 15073
all 15074
all 15075
imp 15076 4217
imp 15077 89
imp 15078 89
imp 807 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 4019
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
= 773 8926
imp 15093 89
all 15094
imp 15095 89
* 8926 1
= 15097 5
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
imp 3580 15102
imp 15096 15103
imp 15104 89
imp 15092 15105
imp 15106 89
imp 15107 89
imp 4237 15108
imp 15109 89
imp 15110 89
imp 15056 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
imp 15050 15116
imp 15050 89
imp 15118 1847
imp 15119 89
imp 15117 15120
imp 15121 89
imp 15122 89
imp 5299 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 15055 1847
imp 1511 15073
all 15130
all 15131
imp 15132 2167
imp 15133 89
imp 15134 89
imp 807 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 15143 4019
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 15148 15105
imp 15149 89
imp 15150 89
imp 4141 15151
imp 15152 89
imp 15153 89
imp 15129 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 15050 15159
imp 15118 1762
imp 15161 89
imp 15160 15162
imp 15163 89
imp 15164 89
imp 4228 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 15055 1762
imp 1170 15073
all 15172
all 15173
imp 15174 1189
imp 15175 89
imp 15176 89
imp 807 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
all 15183
imp 15184 89
imp 15185 4019
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
imp 15190 15105
imp 15191 89
imp 15192 89
imp 4017 15193
imp 15194 89
imp 15195 89
imp 15171 15196
imp 15197 89
imp 15198 89
all 15199
imp 15200 89
imp 15050 15201
imp 15118 1360
imp 15203 89
imp 15202 15204
imp 15205 89
imp 15206 89
imp 4139 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 15212 3656
imp 15170 15213
imp 15128 15214
imp 2491 15215
imp 5275 15216
imp 15039 15217
all 15218
all 15219
all 15220
all 15221
all 15222
all 15223
all 15224
spec 5491 1130 5729
mp 8301 15226 5729
spec 15225 1101 15227
spec 15025 1138 15228
spec 14805 1233 15229
spec 14584 1090 15230
spec 14347 549 15231
spec 14190 127 15232
spec 14032 17 15233
spec 13863 5 15234
mp 13698 15235 5729
mp 13673 15236 5729
mp 13672 15237 5729
imp 6638 1082
imp 12159 6641
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 6647 8353
imp 8347 15245
imp 15246 89
imp 15244 15247
imp 15248 89
imp 15249 89
imp 15239 15250
imp 15251 89
imp 15252 89
imp 12142 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 8301 15258
imp 15259 12185
imp 15260 89
imp 15261 89
imp 12818 15262
imp 15263 89
spec 13669 542 5729
mp 12818 5729 5729
mp 15261 15266 5729
intro 15267
mp 15264 15265 15268
intro 15269
mp 13671 15238 15270
imp 12141 89
imp 12531 15272
imp 15273 89
spec 13652 394 5729
mp 12531 5729 5729
mp 12141 15276 5729
intro 15277
mp 15274 15275 15278
intro 15279
mp 13654 15271 15280
imp 11304 89
imp 12089 15282
imp 15283 89
spec 13610 142 5729
mp 12089 5729 5729
mp 11304 15286 5729
intro 15287
mp 15284 15285 15288
intro 15289
mp 13612 15281 15290
mp 13584 13587 15291
mp 13562 13583 15292
= 18 11193
= 3499 1
imp 15295 13571
spec 125 18 5729
spec 15296 11193 15297
= 1 11141
= 11141 1
+ 0 8077
spec 3 8077 5729
= 11141 2
refl 11193
law 15304
subst 15303 18 8077 11255 15305
subst 15300 15301 8077 15302 15306
subst 15299 11193 8077 15307 15305
subst 15295 8077 11193 15308 11255
mp 15294 15298 15309
mp 13558 15293 15310
mp 11176 13553 15311
mp 11145 11172 15312
mp 11137 11138 15313
mp 7322 5729 15314
intro 15315
gen 15316
mp 11099 11133 15317
intro 15318
dne 15319
mp 6638 5729 15320
intro 15321
gen 15322
mp 11067 11068 15323
intro 15324
dne 15325
mp 5168 5729 15326
intro 15327
gen 15328
mp 11042 11043 15329
intro 15330
dne 15331
mp 3400 5729 15332
intro 15333
gen 15334
mp 11020 11021 15335
intro 15336
dne 15337
mp 1082 5729 15338
intro 15339
gen 15340
mp 10995 10996 15341
intro 15342
dne 15343
mp 1847 5729 15344
intro 15345
gen 15346
mp 10992 10993 15347
intro 15348
dne 15349
mp 1762 5729 15350
intro 15351
gen 15352
mp 10992 10993 15353
intro 15354
dne 15355
mp 1360 5729 15356
intro 15357
gen 15358
mp 1364 5729 15359
intro 15360
dne 15361
intro 15362
intro 15363
gen 15364
gen 15365
intro 15366
intro 15367
intro 15368
intro 15369
gen 15370
gen 15371
gen 15372
gen 15373
gen 15374
mp 5572 10990 15375
intro 15376
imp 2659 5246
all 15378
all 15379
= 5250 2665
imp 15381 89
all 15382
imp 15383 89
+ 2670 853
= 17 15385
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
imp 15384 15390
imp 15391 89
imp 15392 89
imp 15380 15393
imp 15394 89
imp 15395 89
imp 807 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 15404 5481
all 15405
all 15406
all 15407
all 15408
all 15409
all 15410
all 15411
imp 5489 15412
all 15413
imp 811 3424
all 15415
all 15416
= 5250 794
imp 15418 89
all 15419
imp 15420 89
+ 799 853
= 17 15422
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 15421 15427
imp 15428 89
imp 15429 89
imp 15417 15430
imp 15431 89
imp 15432 89
imp 807 15433
imp 15434 89
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 6555 1082
imp 1272 6572
all 15443
all 15444
imp 15445 4217
imp 15446 89
imp 15447 89
imp 807 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15456 4019
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 3580 6600
imp 5303 15462
imp 15463 89
imp 15461 15464
imp 15465 89
imp 15466 89
imp 4237 15467
imp 15468 89
imp 15469 89
imp 15442 15470
imp 15471 89
imp 15472 89
all 15473
imp 15474 89
imp 6550 15475
imp 6616 1847
imp 15477 89
imp 15476 15478
imp 15479 89
imp 15480 89
imp 5299 15481
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
imp 6555 1847
imp 1511 6572
all 15488
all 15489
imp 15490 2167
imp 15491 89
imp 15492 89
imp 807 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15501 4019
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 15506 15464
imp 15507 89
imp 15508 89
imp 4141 15509
imp 15510 89
imp 15511 89
imp 15487 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
imp 6550 15517
imp 6616 1762
imp 15519 89
imp 15518 15520
imp 15521 89
imp 15522 89
imp 4228 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 6586 4019
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
imp 15533 15464
imp 15534 89
imp 15535 89
imp 4017 15536
imp 15537 89
imp 15538 89
imp 6556 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 6550 15544
imp 15545 6618
imp 15546 89
imp 15547 89
imp 4139 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15553 3656
imp 15528 15554
imp 15486 15555
imp 2491 15556
imp 5275 15557
imp 15441 15558
all 15559
all 15560
all 15561
all 15562
all 15563
all 15564
all 15565
ind 5489
= 127 1
= 0 13
imp 972 15523
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 972 5471
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15579 206
spec 4049 549 5729
spec 15580 5 15581
imp 902 5387
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
= 2199 0
imp 15588 89
all 15589
imp 15590 89
spec 2950 142 5729
+ 2758 1
= 15593 0
imp 15594 89
all 15595
imp 15596 89
= 2199 2758
imp 15598 89
all 15599
imp 15600 89
= 1084 3824
imp 15602 89
all 15603
imp 15604 89
+ 3824 1
= 15606 5
imp 15607 89
all 15608
imp 15609 89
imp 15610 6361
imp 15605 15611
= 3402 17
imp 15613 89
all 15614
imp 15615 89
= 3402 5
imp 15617 89
all 15618
imp 15619 89
imp 123 15620
imp 15616 15621
all 15622
spec 140 142 5729
spec 15623 1598 15624
spec 15612 0 15625
+ 394 0
+ 15627 1
= 15628 2758
imp 15629 89
all 15630
imp 15631 89
= 2199 15627
imp 15633 89
all 15634
imp 15635 89
+ 542 0
= 1084 15637
imp 15638 89
all 15639
imp 15640 89
+ 15637 1
= 15642 5
imp 15643 89
all 15644
imp 15645 89
imp 15646 6361
imp 15641 15647
+ 142 0
spec 15623 15649 15624
spec 15648 1598 15650
= 142 15649
= 394 1
imp 15653 6361
spec 125 142 5729
spec 15654 15649 15655
= 1 15627
add0 142
law 15658
refl 15649
law 15660
subst 15657 15649 142 15659 15661
mp 15652 15656 15662
mp 15636 15651 15663
= 15593 2758
imp 15665 89
all 15666
imp 15667 89
= 15642 3824
imp 15669 89
all 15670
imp 15671 89
imp 15610 15646
imp 15672 15673
+ 549 0
+ 15675 1
= 15676 17
imp 15677 89
all 15678
imp 15679 89
= 15676 5
imp 15681 89
all 15682
imp 15683 89
imp 123 15684
imp 15680 15685
all 15686
spec 140 15649 5729
spec 15687 1598 15688
spec 15674 1598 15689
= 1084 542
imp 15691 89
all 15692
imp 15693 89
+ 542 5
= 15642 15695
imp 15696 89
all 15697
imp 15698 89
imp 112 15699
imp 15694 15700
= 3402 549
imp 15702 89
all 15703
imp 15704 89
+ 549 17
+ 15706 1
+ 549 5
= 15707 15708
imp 15709 89
all 15710
imp 15711 89
imp 123 15712
imp 15705 15713
all 15714
= 5505 127
imp 15716 89
all 15717
imp 15718 89
+ 11230 1
= 15720 150
imp 15721 89
all 15722
imp 15723 89
imp 123 15724
imp 15719 15725
all 15726
all 15727
spec 159 142 5729
spec 15728 142 15729
spec 15715 0 15730
spec 15701 127 15731
spec 107 142 5729
mp 6155 15732 15733
spec 112 127 5729
mp 5804 15734 15735
mp 15632 15690 15736
= 1598 1598
= 2758 1
imp 15739 15610
spec 125 1598 5729
spec 15740 1598 15741
refl 1598
law 15743
mp 15738 15742 15744
mp 15668 15737 15745
mp 15632 15664 15746
mp 15601 15626 15747
= 1598 0
spec 15740 0 15741
= 1084 0
imp 15751 89
all 15752
imp 15753 89
spec 2950 394 5729
= 5575 51
imp 15756 89
all 15757
imp 15758 89
= 1077 6
imp 15760 89
all 15761
imp 15762 89
imp 15763 15620
spec 282 394 5729
spec 15764 0 15765
= 593 51
= 903 1
= 1077 5
imp 15769 89
all 15770
imp 15771 89
imp 15768 15772
spec 125 593 5729
spec 15773 51 15774
imp 811 5246
all 15776
all 15777
imp 15778 961
imp 15779 89
imp 15780 89
imp 807 15781
imp 15782 89
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
imp 15789 769
spec 1962 549 5729
spec 15790 542 15791
mp 15441 15792 5729
subst 15768 542 51 15793 5729
mp 15767 15775 15794
mp 15759 15766 15795
mp 15754 15755 15796
subst 15739 394 0 15797 5729
subst 15739 1598 0 15798 15744
mp 15749 15750 15799
mp 15597 15748 15800
mp 15591 15592 15801
subst 15587 142 0 15802 5729
mp 15574 15582 15803
subst 1835 5 0 15804 8484
= 0 2
imp 972 15548
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
spec 15580 1 15581
imp 902 5429
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
= 143 0
imp 15818 89
all 15819
imp 15820 89
spec 2950 127 5729
+ 142 394
+ 15823 1
= 15824 0
imp 15825 89
all 15826
imp 15827 89
= 143 15823
imp 15829 89
all 15830
imp 15831 89
+ 394 542
= 2199 15833
imp 15834 89
all 15835
imp 15836 89
+ 15833 1
= 15838 5
imp 15839 89
all 15840
imp 15841 89
imp 15842 6387
imp 15837 15843
+ 127 142
spec 13580 15845 13581
spec 15844 0 15846
+ 15649 1
= 15848 15823
imp 15849 89
all 15850
imp 15851 89
= 143 15649
imp 15853 89
all 15854
imp 15855 89
= 15628 5
imp 15857 89
all 15858
imp 15859 89
imp 15860 6387
imp 15636 15861
+ 127 0
spec 13580 15863 13581
spec 15862 15845 15864
= 127 15863
spec 13585 15863 13586
= 1 15649
add0 127
law 15869
refl 15863
law 15871
subst 15868 15863 127 15870 15872
mp 15866 15867 15873
mp 15856 15865 15874
= 15824 15823
imp 15876 89
all 15877
imp 15878 89
= 15628 15833
imp 15880 89
all 15881
imp 15882 89
imp 15842 15860
imp 15883 15884
= 15642 17
imp 15886 89
all 15887
imp 15888 89
imp 123 15646
imp 15889 15890
all 15891
spec 140 15863 5729
spec 15892 15845 15893
spec 15885 15845 15894
= 15628 505
imp 15896 89
all 15897
imp 15898 89
imp 112 15899
imp 6155 15900
+ 542 17
+ 15902 1
= 15903 15695
imp 15904 89
all 15905
imp 15906 89
imp 123 15907
imp 15694 15908
all 15909
= 3402 127
imp 15911 89
all 15912
imp 15913 89
= 15707 150
imp 15915 89
all 15916
imp 15917 89
imp 123 15918
imp 15914 15919
all 15920
all 15921
spec 159 127 5729
spec 15922 127 15923
spec 15910 0 15924
spec 15901 142 15925
spec 107 127 5729
mp 6097 15926 15927
spec 112 142 5729
mp 5862 15928 15929
mp 15852 15895 15930
= 15845 15845
= 15823 1
imp 15933 15842
spec 125 15845 5729
spec 15934 15845 15935
refl 15845
law 15937
mp 15932 15936 15938
mp 15879 15931 15939
mp 15852 15875 15940
mp 15832 15847 15941
= 15845 0
spec 15934 0 15935
= 1 2758
+ 1 394
= 2199 15946
spec 15 142 5729
spec 15947 127 15948
subst 15945 1598 15845 15949 15744
subst 15933 1598 0 15798 15950
mp 15943 15944 15951
mp 15828 15942 15952
mp 15821 15822 15953
subst 15817 127 0 15954 5729
mp 15811 15812 15955
subst 779 1 0 15956 6270
+ 0 0
= 1 15958
add0 0
law 15960
refl 15958
law 15962
subst 15959 15958 0 15961 15963
subst 15806 0 1 15957 15964
subst 15569 0 5 15805 15965
imp 972 15481
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
spec 15580 17 15581
imp 5319 3400
imp 1237 5337
all 15974
all 15975
imp 15976 5288
imp 15977 89
imp 15978 89
imp 807 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
all 15985
imp 15986 89
imp 15987 4019
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
imp 15992 5369
imp 15993 89
imp 15994 89
imp 12557 15995
imp 15996 89
imp 15997 89
imp 15973 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 5314 16003
imp 5382 1082
imp 16005 89
imp 16004 16006
imp 16007 89
imp 16008 89
imp 902 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
subst 16014 394 0 15797 5729
mp 15971 15972 16015
subst 15568 0 8 15966 16016
intro 16017
intro 16018
intro 16019
intro 16020
intro 16021
intro 16022
gen 16023
gen 16024
gen 16025
gen 16026
gen 16027
gen 16028
gen 16029
mp 15566 15567 16030
imp 7763 89
all 16032
imp 713 6572
all 16034
all 16035
imp 16036 891
imp 16037 89
imp 16038 89
imp 807 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
spec 1924 720 5729
spec 16050 549 16051
spec 367 1 5729
imp 7154 9804
imp 16054 89
imp 16055 89
imp 807 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
imp 16064 259
imp 713 5337
all 16066
all 16067
imp 16068 891
imp 16069 89
imp 16070 89
imp 807 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 16079 259
all 16080
spec 2488 853 5729
spec 7856 853 7861
mp 7854 16083 7863
mp 5303 5729 5729
intro 16085
intro 16086
mp 5313 5729 16087
intro 16088
dne 16089
mp 5303 16084 16090
mp 9619 16082 16091
spec 16081 720 16092
spec 16065 1 16093
mp 7763 16094 5729
mp 259 16053 16095
= 142 3499
imp 8183 206
= 246 1138
imp 16099 89
all 16100
imp 16101 89
= 7 1101
imp 16103 89
all 16104
imp 16105 89
* 1138 5
+ 16107 1
= 16108 853
imp 16109 89
imp 16106 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
imp 16102 16115
imp 16116 89
imp 16098 16117
imp 16118 89
imp 16119 89
all 16120
= 2962 1090
imp 16122 89
imp 453 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 255 16128
imp 16129 89
imp 3172 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
spec 3180 549 5729
spec 16135 1090 16136
= 394 1598
imp 9201 206
= 7 1130
imp 16140 89
all 16141
imp 16142 89
* 1101 5
+ 16144 1
= 16145 853
imp 16146 89
imp 16143 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
imp 9645 16152
imp 16153 89
imp 16139 16154
imp 16155 89
imp 16156 89
all 16157
spec 16135 1233 16136
= 542 2758
imp 9313 206
= 246 1130
imp 16162 89
all 16163
imp 16164 89
= 7 1092
imp 16166 89
all 16167
imp 16168 89
* 1130 5
+ 16170 1
= 16171 853
imp 16172 89
imp 16169 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16165 16178
imp 16179 89
imp 16161 16180
imp 16181 89
imp 16182 89
all 16183
spec 16135 1138 16136
= 549 3824
imp 9328 4019
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 16191 12565
imp 16192 89
imp 16193 89
imp 4017 16194
imp 16195 89
imp 16196 89
imp 9312 16197
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
imp 8398 16202
imp 16203 9353
imp 16204 89
imp 16205 89
imp 4139 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
all 16212
imp 4228 4042
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
spec 4059 17 5729
spec 16221 1101 16222
= 720 3513
imp 4139 13851
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
all 16230
spec 16221 1130 16222
= 853 3937
imp 4139 14020
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
all 16239
spec 16221 1092 16222
= 1090 3505
= 1233 1
+ 17 394
+ 127 542
= 16245 1
+ 8 1598
+ 18 2758
= 16248 1
+ 5 142
+ 16250 4702
+ 16244 16250
= 16252 11234
imp 4228 13984
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 8817 8183
imp 1360 8183
imp 8133 8835
all 16261
all 16262
imp 16263 9041
imp 16264 89
imp 16265 89
imp 807 16266
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
imp 16271 89
all 16272
imp 16273 89
imp 16274 4019
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
imp 16279 13942
imp 16280 89
imp 16281 89
imp 16260 16282
imp 16283 89
imp 16284 89
imp 16259 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 8812 16290
imp 8880 7977
imp 16292 89
imp 16291 16293
imp 16294 89
imp 16295 89
imp 13749 16296
imp 16297 89
imp 16298 89
all 16299
imp 16300 89
imp 8924 9201
imp 1360 9201
imp 8259 8942
all 16304
all 16305
imp 16306 13738
imp 16307 89
imp 16308 89
imp 807 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 16317 4019
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
imp 16322 14110
imp 16323 89
imp 16324 89
imp 16303 16325
imp 16326 89
imp 16327 89
imp 16302 16328
imp 16329 89
imp 16330 89
all 16331
imp 16332 89
imp 8919 16333
imp 8987 8183
imp 16335 89
imp 16334 16336
imp 16337 89
imp 16338 89
imp 13918 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 5299 14177
imp 16345 89
imp 16346 89
all 16347
imp 16348 89
= 1090 15946
imp 16349 16350
imp 16344 16351
imp 1374 7398
imp 16353 89
imp 16354 89
imp 807 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 14333
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
+ 1 542
= 5 16369
imp 16368 16370
imp 14313 16371
all 16372
= 5321 0
imp 16374 1082
= 246 7255
imp 16376 89
all 16377
imp 16378 89
= 7 7456
imp 16380 89
all 16381
imp 16382 89
* 7255 394
+ 16384 1
= 16385 1101
imp 16386 89
imp 16383 16387
imp 16388 89
imp 16389 89
all 16390
imp 16391 89
imp 16379 16392
imp 16393 89
imp 16375 16394
imp 16395 89
= 7255 0
imp 16397 206
= 246 7456
imp 16399 89
all 16400
imp 16401 89
= 7 7606
imp 16403 89
all 16404
imp 16405 89
* 7456 5
+ 16407 1
= 16408 1130
imp 16409 89
imp 16406 16410
imp 16411 89
imp 16412 89
all 16413
imp 16414 89
imp 16402 16415
imp 16416 89
imp 16398 16417
imp 16418 89
imp 14243 14527
imp 16420 89
imp 16421 89
all 16422
imp 16423 89
imp 1200 14569
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 16429 4992
imp 16424 16430
all 16431
all 16432
imp 16419 16433
imp 8812 16434
= 7456 0
imp 16436 206
= 246 7606
imp 16438 89
all 16439
imp 16440 89
= 7 8185
imp 16442 89
all 16443
imp 16444 89
* 7606 5
+ 16446 1
= 16447 17
imp 16448 89
imp 16445 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
imp 16441 16454
imp 16455 89
imp 16437 16456
imp 16457 89
imp 4139 14747
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 1200 14789
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16468 4992
imp 16463 16469
all 16470
all 16471
imp 16458 16472
imp 8919 16473
all 16474
spec 5030 5321 5729
spec 16475 1138 16476
spec 16435 142 16477
mp 8685 16478 5729
mp 16396 16479 5729
spec 16373 853 16480
spec 16352 5 16481
mp 16301 16482 5729
mp 16258 16483 5729
subst 5308 853 16250 16484 9011
+ 16244 1
= 16252 16486
imp 8817 7977
imp 1360 7977
imp 7003 8835
all 16490
all 16491
imp 16492 11384
imp 16493 89
imp 16494 89
imp 807 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
imp 16503 4019
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16508 13942
imp 16509 89
imp 16510 89
imp 16489 16511
imp 16512 89
imp 16513 89
imp 16488 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 8812 16519
imp 8880 7948
imp 16521 89
imp 16520 16522
imp 16523 89
imp 16524 89
imp 13665 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
imp 8924 8183
imp 8133 8942
all 16532
all 16533
imp 16534 9041
imp 16535 89
imp 16536 89
imp 807 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16545 4019
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
imp 16550 14110
imp 16551 89
imp 16552 89
imp 16260 16553
imp 16554 89
imp 16555 89
imp 16531 16556
imp 16557 89
imp 16558 89
all 16559
imp 16560 89
imp 8919 16561
imp 8987 7977
imp 16563 89
imp 16562 16564
imp 16565 89
imp 16566 89
imp 13749 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 4228 14177
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
+ 1 142
= 853 16578
imp 16577 16579
imp 16572 16580
imp 13918 14308
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
imp 5299 14333
imp 16587 89
imp 16588 89
all 16589
imp 16590 89
= 5 15946
imp 16591 16592
imp 16586 16593
all 16594
imp 16374 1847
* 7255 142
+ 16597 1
= 16598 1138
imp 16599 89
imp 16383 16600
imp 16601 89
imp 16602 89
all 16603
imp 16604 89
imp 16379 16605
imp 16606 89
imp 16596 16607
imp 16608 89
= 16408 1101
imp 16610 89
imp 16406 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 16402 16616
imp 16617 89
imp 16398 16618
imp 16619 89
imp 14087 14527
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
imp 16625 16430
all 16626
all 16627
imp 16620 16628
imp 8812 16629
spec 16475 1233 16476
spec 16630 127 16631
mp 8685 16632 5729
mp 16609 16633 5729
spec 16595 720 16634
spec 16581 1 16635
mp 16530 16636 5729
mp 16238 16637 5729
subst 6544 720 4702 16638 10443
refl 16251
law 16640
subst 16487 4702 720 16639 16641
subst 16253 16250 853 16485 16642
+ 5 15845
+ 1 16644
= 1 16252
= 16252 1
+ 1 15845
+ 5 16648
+ 5 128
= 11268 16650
all 16651
spec 34 5 5729
spec 16652 1 16653
spec 32 15845 16654
+ 142 4702
+ 5 16656
+ 394 16250
+ 17 16658
= 16659 25
= 16658 1
+ 1 1598
+ 5 2758
= 16663 8
refl 16662
law 16665
subst 16664 1598 15845 15949 16666
+ 394 8
+ 5 2199
= 16668 16669
+ 542 8
+ 5 1084
= 16671 16672
all 16673
spec 34 142 5729
spec 16674 1 16675
spec 16670 127 16676
subst 16661 16662 16648 16667 16677
refl 16657
law 16679
subst 16660 16656 16648 16678 16680
+ 17 2199
= 16486 16682
spec 11270 142 11271
spec 16683 4702 16684
subst 16647 16657 16649 16681 16685
subst 16647 16649 16645 16655 16686
subst 16646 16251 16645 16687 16641
+ 13 15845
+ 8077 1
= 16690 31
spec 23 1 5729
spec 22 5 16692
spec 16691 15845 16693
+ 13 1598
+ 8077 2758
= 16696 16690
refl 16695
law 16698
subst 16697 1598 15845 15949 16699
+ 1 2758
= 16248 16701
= 25 42
spec 15 5 5729
spec 16703 1 16704
refl 16247
law 16706
subst 16702 8 13 16705 16707
subst 16249 16695 16689 16700 16708
subst 16249 16689 16645 16694 16709
subst 16249 16645 16251 16688 16710
subst 16249 16251 3505 16643 16711
= 16369 16248
imp 8817 1082
imp 1272 8835
all 16715
all 16716
imp 16717 4217
imp 16718 89
imp 16719 89
imp 807 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 16728 4019
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
imp 16733 13942
imp 16734 89
imp 16735 89
imp 4237 16736
imp 16737 89
imp 16738 89
imp 16714 16739
imp 16740 89
imp 16741 89
all 16742
imp 16743 89
imp 8812 16744
imp 8880 1847
imp 16746 89
imp 16745 16747
imp 16748 89
imp 16749 89
imp 5299 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
= 593 549
= 6964 10326
imp 16757 89
all 16758
imp 16759 89
+ 10331 1090
= 17 16761
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
imp 16760 16766
imp 16767 89
imp 16768 89
imp 13866 16769
imp 16770 89
imp 16771 89
imp 807 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
= 10298 11933
imp 16781 89
all 16782
imp 16783 89
+ 11938 1233
= 17 16785
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 16784 16790
imp 16791 89
imp 16792 89
imp 14035 16793
imp 16794 89
imp 16795 89
imp 807 16796
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
= 903 720
= 2758 542
imp 8924 3400
imp 1237 8942
all 16808
all 16809
imp 16810 5288
imp 16811 89
imp 16812 89
imp 807 16813
imp 16814 89
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 16821 4019
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
imp 16826 14110
imp 16827 89
imp 16828 89
imp 12557 16829
imp 16830 89
imp 16831 89
imp 16807 16832
imp 16833 89
imp 16834 89
all 16835
imp 16836 89
imp 8919 16837
imp 8987 1082
imp 16839 89
imp 16838 16840
imp 16841 89
imp 16842 89
imp 16363 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 5299 14127
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
= 127 25
imp 16577 16854
imp 16853 16855
imp 16848 16856
imp 16806 16857
imp 16805 16858
imp 16804 16859
= 8105 12001
imp 16861 89
all 16862
imp 16863 89
+ 12006 1138
= 17 16865
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
imp 16864 16870
imp 16871 89
imp 16872 89
imp 14193 16873
imp 16874 89
imp 16875 89
imp 807 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
= 1076 853
= 3824 549
imp 11722 5168
imp 1371 11740
all 16888
all 16889
imp 16890 7398
imp 16891 89
imp 16892 89
imp 807 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 16901 4019
imp 16902 89
imp 16903 89
all 16904
imp 16905 89
imp 16906 14266
imp 16907 89
imp 16908 89
imp 13750 16909
imp 16910 89
imp 16911 89
imp 16887 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 11717 16917
imp 11785 3400
imp 16919 89
imp 16918 16920
imp 16921 89
imp 16922 89
imp 12100 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
imp 16363 14308
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
imp 16591 12233
imp 16933 16934
imp 16928 16935
imp 16886 16936
imp 16885 16937
imp 16884 16938
all 16939
= 8137 13266
imp 16941 89
all 16942
imp 16943 89
+ 13271 1101
= 17 16945
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
imp 16944 16950
imp 16951 89
imp 16952 89
imp 14350 16953
imp 16954 89
imp 16955 89
imp 807 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
= 1276 1090
= 3513 720
imp 13831 14485
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
imp 12100 14527
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
imp 16363 14569
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 16981 3656
imp 16976 16982
imp 16971 16983
imp 16966 16984
imp 16965 16985
imp 16964 16986
all 16987
all 16988
= 8649 14595
imp 16990 89
all 16991
imp 16992 89
+ 14600 1130
= 17 16994
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
imp 16993 16999
imp 17000 89
imp 17001 89
imp 14591 17002
imp 17003 89
imp 17004 89
imp 807 17005
imp 17006 89
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
all 17011
imp 17012 89
= 1241 1233
imp 14000 14705
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 13831 14747
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 17024 14795
imp 17019 17025
imp 6795 17026
imp 17014 17027
imp 17013 17028
all 17029
all 17030
all 17031
= 13674 14815
imp 17033 89
all 17034
imp 17035 89
+ 14820 1092
= 17 17037
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
imp 17036 17042
imp 17043 89
imp 17044 89
imp 14812 17045
imp 17046 89
imp 17047 89
imp 807 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
all 17054
imp 17055 89
= 1375 1138
= 1598 1090
imp 12542 14924
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
imp 17063 15015
imp 17058 17064
imp 17057 17065
imp 17056 17066
all 17067
all 17068
all 17069
all 17070
= 184 11724
imp 17072 89
all 17073
imp 17074 89
imp 17075 14435
all 17076
all 17077
s 8819
* 17079 5
s 17080
= 13699 17081
imp 17082 89
all 17083
imp 17084 89
* 1 17081
+ 17086 5321
= 17 17087
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
imp 17085 17092
imp 17093 89
imp 17094 89
imp 17078 17095
imp 17096 89
imp 17097 89
imp 807 17098
imp 17099 89
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
all 17104
imp 17105 89
= 593 1101
imp 17107 15216
imp 17106 17108
all 17109
all 17110
all 17111
all 17112
all 17113
= 184 14419
imp 17115 89
all 17116
imp 17117 89
imp 17118 14655
all 17119
all 17120
s 8926
* 17122 5
s 17123
= 5250 17124
imp 17125 89
all 17126
imp 17127 89
* 1 17124
+ 17129 853
= 17 17130
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
imp 17128 17135
imp 17136 89
imp 17137 89
imp 17121 17138
imp 17139 89
imp 17140 89
imp 807 17141
imp 17142 89
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
all 17147
imp 17148 89
= 59 11724
imp 17150 89
all 17151
imp 17152 89
= 1 8926
imp 778 17154
imp 17153 17155
all 17156
imp 17157 89
imp 15096 17158
imp 17159 89
+ 11724 1
= 17161 51
imp 17162 89
all 17163
imp 17164 89
imp 17165 1082
v n31
* 5 17167
s 17168
+ 17169 1
= 17170 817
imp 17171 89
all 17172
imp 17173 89
+ 822 17168
= 142 17175
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
imp 17174 17180
imp 17181 89
imp 355 17182
imp 1272 17183
all 17184
all 17185
imp 17186 4217
imp 17187 89
imp 17188 89
imp 807 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17197 4019
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
= 773 11724
imp 17203 89
all 17204
imp 17205 89
* 11724 1
= 17207 5
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
imp 3580 17212
imp 17206 17213
imp 17214 89
imp 17202 17215
imp 17216 89
imp 17217 89
imp 4237 17218
imp 17219 89
imp 17220 89
imp 17166 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
imp 17160 17226
imp 17160 89
imp 17228 1847
imp 17229 89
imp 17227 17230
imp 17231 89
imp 17232 89
imp 5299 17233
imp 17234 89
imp 17235 89
all 17236
imp 17237 89
imp 17165 1847
imp 1511 17183
all 17240
all 17241
imp 17242 2167
imp 17243 89
imp 17244 89
imp 807 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
imp 17253 4019
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
imp 17258 17215
imp 17259 89
imp 17260 89
imp 4141 17261
imp 17262 89
imp 17263 89
imp 17239 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
imp 17160 17269
imp 17228 1762
imp 17271 89
imp 17270 17272
imp 17273 89
imp 17274 89
imp 4228 17275
imp 17276 89
imp 17277 89
all 17278
imp 17279 89
imp 17165 1762
imp 1170 17183
all 17282
all 17283
imp 17284 1189
imp 17285 89
imp 17286 89
imp 807 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 17295 4019
imp 17296 89
imp 17297 89
all 17298
imp 17299 89
imp 17300 17215
imp 17301 89
imp 17302 89
imp 4017 17303
imp 17304 89
imp 17305 89
imp 17281 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
imp 17160 17311
imp 17228 1360
imp 17313 89
imp 17312 17314
imp 17315 89
imp 17316 89
imp 4139 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 17322 3656
imp 17280 17323
imp 17238 17324
imp 2491 17325
imp 5275 17326
imp 17149 17327
all 17328
all 17329
all 17330
all 17331
all 17332
all 17333
spec 17334 549 5729
spec 17114 394 17335
spec 17071 142 17336
spec 17032 127 17337
spec 16989 17 17338
spec 16940 5 17339
spec 16860 1 17340
mp 16780 17341 5729
refl 549
law 17343
subst 6446 549 903 5729 17344
= 903 208
imp 16374 3400
* 7255 542
+ 17348 1
= 17349 1130
imp 17350 89
imp 16383 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 16379 17356
imp 17357 89
imp 17347 17358
imp 17359 89
* 5321 903
= 1102 17361
* 7255 1076
= 7007 17363
= 16408 1092
imp 17365 89
imp 16406 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
imp 16402 17371
imp 17372 89
imp 16398 17373
imp 17374 89
imp 17375 3393
imp 17364 17376
imp 16402 17377
* 7456 6
= 8138 17379
= 16447 5321
imp 17381 89
imp 16445 17382
imp 17383 89
imp 17384 89
all 17385
imp 17386 89
imp 16441 17387
imp 17388 89
imp 16437 17389
imp 17390 89
imp 17391 779
imp 17380 17392
imp 16441 17393
all 17394
= 246 8185
imp 17396 89
all 17397
imp 17398 89
* 7606 6
= 183 17400
= 7606 0
imp 17402 206
= 7 8308
imp 17404 89
all 17405
imp 17406 89
* 8185 5
+ 17408 1
= 17409 127
imp 17410 89
imp 17407 17411
imp 17412 89
imp 17413 89
all 17414
imp 17415 89
imp 17399 17416
imp 17417 89
imp 17403 17418
imp 17419 89
imp 17420 779
imp 17401 17421
imp 17399 17422
all 17423
all 17424
spec 5110 5321 5729
spec 17425 1101 17426
spec 17395 542 17427
spec 17378 394 17428
spec 7856 5321 7861
= 2 51
imp 17431 89
all 17432
imp 17433 89
imp 112 250
spec 190 0 5729
spec 17435 51 17436
spec 112 51 5729
mp 17434 17437 17438
mp 7854 17430 17439
mp 8444 5729 5729
intro 17441
intro 17442
mp 8684 5729 17443
intro 17444
dne 17445
mp 8444 17440 17446
mp 16379 17429 17447
= 7007 1
* 5321 549
* 7255 720
= 17451 8445
refl 17450
law 17453
subst 17452 549 903 5729 17454
= 1092 1
* 549 5321
= 1 17451
* 1 7255
= 8445 17459
spec 66 5321 5729
spec 17460 549 17461
subst 17458 17450 17457 17462 17454
= 184 11999
imp 17464 89
all 17465
imp 17466 89
imp 17467 8324
all 17468
all 17469
s 10324
* 17471 5
s 17472
= 13867 17473
imp 17474 89
all 17475
imp 17476 89
* 1 17473
+ 17478 7255
= 17 17479
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
imp 17477 17484
imp 17485 89
imp 17486 89
imp 17470 17487
imp 17488 89
imp 17489 89
imp 807 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
= 184 13264
imp 17499 89
all 17500
imp 17501 89
imp 17502 8421
all 17503
all 17504
s 11931
* 17506 5
s 17507
= 695 17508
imp 17509 89
all 17510
imp 17511 89
* 1 17508
+ 17513 127
= 17 17514
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
imp 17512 17519
imp 17520 89
imp 17521 89
imp 17505 17522
imp 17523 89
imp 17524 89
imp 807 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
* 720 7255
= 1 17534
imp 17533 17535
imp 16804 17536
imp 14193 13112
imp 17538 89
imp 17539 89
imp 807 17540
imp 17541 89
imp 17542 89
all 17543
imp 17544 89
imp 17545 89
all 17546
imp 17547 89
= 184 14593
imp 17549 89
all 17550
imp 17551 89
imp 17552 8708
all 17553
all 17554
s 11999
* 17556 5
s 17557
= 695 17558
imp 17559 89
all 17560
imp 17561 89
* 1 17558
+ 17563 127
= 17 17564
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
imp 17562 17569
imp 17570 89
imp 17571 89
imp 17555 17572
imp 17573 89
imp 17574 89
imp 807 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
all 17581
imp 17582 89
= 1 7457
imp 17583 17584
imp 17548 17585
all 17586
imp 8838 1059
imp 17588 89
imp 17589 89
imp 807 17590
imp 17591 89
imp 17592 89
all 17593
imp 17594 89
imp 17595 89
all 17596
imp 17597 89
imp 5115 8835
all 17599
all 17600
imp 17601 5134
imp 17602 89
imp 17603 89
imp 807 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
= 1 7607
imp 17612 17613
imp 17598 17614
all 17615
all 17616
spec 5152 5321 5729
spec 17617 1092 17618
spec 17587 549 17619
spec 17537 1130 17620
mp 16780 17621 5729
mp 17498 17622 5729
subst 17456 17457 17450 17463 17623
subst 17449 1130 17450 17624 5729
subst 17449 17450 17361 17455 17625
mp 17362 17448 17626
mp 17360 17627 5729
refl 593
law 17629
subst 17346 394 542 17628 17630
subst 15768 903 549 17345 17631
mp 16756 17342 17632
* 5321 593
= 1102 17634
= 3846 1101
+ 1101 1138
= 17637 1130
imp 16397 3400
* 7456 542
+ 17640 1
= 17641 1130
imp 17642 89
imp 16406 17643
imp 17644 89
imp 17645 89
all 17646
imp 17647 89
imp 16402 17648
imp 17649 89
imp 17639 17650
imp 17651 89
imp 16397 1082
* 7456 394
+ 17654 1
= 17655 1101
imp 17656 89
imp 16406 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
imp 16402 17662
imp 17663 89
imp 17653 17664
imp 17665 89
* 7255 208
= 7007 17667
imp 17668 15945
imp 17375 17669
imp 17666 17670
imp 17652 17671
imp 17638 17672
imp 16402 17673
= 3838 1092
imp 16436 5168
* 7606 549
+ 17677 1
= 17678 1092
imp 17679 89
imp 16445 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
imp 16441 17685
imp 17686 89
imp 17676 17687
imp 17688 89
imp 16436 1360
* 7606 17
+ 17691 1
= 17692 1130
imp 17693 89
imp 16445 17694
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
imp 16441 17699
imp 17700 89
imp 17690 17701
imp 17702 89
* 7456 208
= 8138 17704
= 1 15695
imp 17705 17706
imp 17391 17707
imp 17703 17708
imp 17689 17709
imp 17675 17710
imp 16441 17711
all 17712
+ 1092 1130
= 17714 5321
imp 17402 1762
* 8185 127
+ 17717 1
= 17718 5321
imp 17719 89
imp 17407 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17399 17725
imp 17726 89
imp 17716 17727
imp 17728 89
imp 17402 1360
* 8185 17
+ 17731 1
= 17732 1092
imp 17733 89
imp 17407 17734
imp 17735 89
imp 17736 89
all 17737
imp 17738 89
imp 17399 17739
imp 17740 89
imp 17730 17741
imp 17742 89
= 17409 7255
imp 17744 89
imp 17407 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 17399 17750
imp 17751 89
imp 17403 17752
imp 17753 89
* 7606 208
= 8263 17755
imp 17756 5217
imp 17754 17757
imp 17743 17758
imp 17729 17759
imp 17715 17760
imp 17399 17761
all 17762
all 17763
= 246 8308
imp 17765 89
all 17766
imp 17767 89
= 12870 7255
= 8185 0
imp 17770 1762
= 7 8405
imp 17772 89
all 17773
imp 17774 89
* 8308 127
+ 17776 1
= 17777 7255
imp 17778 89
imp 17775 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17768 17784
imp 17785 89
imp 17771 17786
imp 17787 89
imp 17770 1360
* 8308 17
+ 17790 1
= 17791 142
imp 17792 89
imp 17775 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
imp 17768 17798
imp 17799 89
imp 17789 17800
imp 17801 89
imp 17770 206
* 8308 5
+ 17804 1
= 17805 7456
imp 17806 89
imp 17775 17807
imp 17808 89
imp 17809 89
all 17810
imp 17811 89
imp 17768 17812
imp 17813 89
imp 17803 17814
imp 17815 89
* 8185 208
= 8774 17817
imp 17818 5217
imp 17816 17819
imp 17802 17820
imp 17788 17821
imp 17769 17822
imp 17768 17823
all 17824
all 17825
all 17826
= 246 8405
imp 17828 89
all 17829
imp 17830 89
= 1598 7456
= 8308 0
imp 17833 1762
= 7 8692
imp 17835 89
all 17836
imp 17837 89
* 8405 127
+ 17839 1
= 17840 394
imp 17841 89
imp 17838 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 17831 17847
imp 17848 89
imp 17834 17849
imp 17850 89
imp 17833 1360
* 8405 17
+ 17853 1
= 17854 142
imp 17855 89
imp 17838 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 17831 17861
imp 17862 89
imp 17852 17863
imp 17864 89
imp 17833 206
* 8405 5
+ 17867 1
= 17868 7606
imp 17869 89
imp 17838 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17831 17875
imp 17876 89
imp 17866 17877
imp 17878 89
* 8308 208
= 10324 17880
imp 17881 5217
imp 17879 17882
imp 17865 17883
imp 17851 17884
imp 17832 17885
imp 17831 17886
all 17887
all 17888
all 17889
all 17890
= 246 8692
imp 17892 89
all 17893
imp 17894 89
= 8405 0
imp 17896 1762
= 7 8819
imp 17898 89
all 17899
imp 17900 89
* 8692 127
+ 17902 1
= 17903 394
imp 17904 89
imp 17901 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
imp 17895 17910
imp 17911 89
imp 17897 17912
imp 17913 89
imp 17896 1360
* 8692 17
+ 17916 1
= 17917 142
imp 17918 89
imp 17901 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
imp 17895 17924
imp 17925 89
imp 17915 17926
imp 17927 89
imp 17896 206
* 8692 5
+ 17930 1
= 17931 542
imp 17932 89
imp 17901 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 17895 17938
imp 17939 89
imp 17929 17940
imp 17941 89
* 8405 208
= 593 17943
imp 17944 5217
imp 17942 17945
imp 17928 17946
imp 17914 17947
imp 2491 17948
imp 17895 17949
all 17950
all 17951
all 17952
all 17953
all 17954
spec 5229 5321 5729
spec 17955 1101 17956
spec 17891 1138 17957
spec 17827 1233 17958
spec 17764 142 17959
spec 17713 127 17960
spec 17674 394 17961
mp 16379 17962 17447
mp 17636 17963 5729
mp 16396 17964 5729
mp 16609 17965 5729
mp 17360 17966 5729
subst 3673 394 542 17628 12549
subst 17668 542 394 17968 17626
mp 17635 17967 17969
subst 3673 394 1598 17970 12549
mp 2491 17633 17971
mp 16755 17972 5729
mp 16258 17973 5729
mp 16238 17974 5729
subst 2434 17 8 17975 9069
= 19 16248
subst 17977 1598 394 17971 16707
subst 16713 8 17 17976 17978
subst 16246 16247 3505 16712 17979
imp 8817 9201
imp 8259 8835
all 17982
all 17983
imp 17984 13738
imp 17985 89
imp 17986 89
imp 807 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
imp 17995 4019
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
imp 18000 13942
imp 18001 89
imp 18002 89
imp 16303 18003
imp 18004 89
imp 18005 89
imp 17981 18006
imp 18007 89
imp 18008 89
all 18009
imp 18010 89
imp 8812 18011
imp 8880 8183
imp 18013 89
imp 18012 18014
imp 18015 89
imp 18016 89
imp 13918 18017
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
imp 8924 9313
imp 1360 9313
imp 8770 8942
all 18025
all 18026
imp 18027 13907
imp 18028 89
imp 18029 89
imp 807 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 18038 4019
imp 18039 89
imp 18040 89
all 18041
imp 18042 89
imp 18043 14110
imp 18044 89
imp 18045 89
imp 18024 18046
imp 18047 89
imp 18048 89
imp 18023 18049
imp 18050 89
imp 18051 89
all 18052
imp 18053 89
imp 8919 18054
imp 8987 9201
imp 18056 89
imp 18055 18057
imp 18058 89
imp 18059 89
imp 14087 18060
imp 18061 89
imp 18062 89
all 18063
imp 18064 89
imp 16363 14177
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
= 1233 16369
imp 18070 18071
imp 18065 18072
imp 14243 14308
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 12100 14333
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
+ 1 549
= 5 18084
imp 18083 18085
imp 18078 18086
all 18087
imp 14401 14527
imp 18089 89
imp 18090 89
all 18091
imp 18092 89
imp 18093 16430
all 18094
all 18095
imp 17375 18096
imp 8812 18097
spec 16475 1101 16476
spec 18098 394 18099
mp 8685 18100 5729
mp 17360 18101 5729
spec 18088 1090 18102
spec 18073 17 18103
mp 18022 18104 5729
mp 16755 18105 5729
subst 16243 16244 3505 17980 18106
mp 16242 5729 18107
intro 18108
gen 18109
mp 16240 16241 18110
intro 18111
dne 18112
mp 16233 5729 18113
intro 18114
gen 18115
mp 16231 16232 18116
intro 18117
dne 18118
mp 16224 5729 18119
intro 18120
gen 18121
mp 16213 16223 18122
intro 18123
dne 18124
mp 16186 5729 18125
intro 18126
gen 18127
mp 16184 16185 18128
intro 18129
dne 18130
mp 16160 5729 18131
intro 18132
gen 18133
mp 16158 16159 18134
intro 18135
dne 18136
mp 16138 5729 18137
intro 18138
gen 18139
mp 16121 16137 18140
intro 18141
dne 18142
mp 16097 5729 18143
intro 18144
gen 18145
mp 211 16096 18146
intro 18147
dne 18148
mp 13584 5729 18149
intro 18150
gen 18151
mp 16033 16052 18152
intro 18153
dne 18154
intro 18155
intro 18156
intro 18157
intro 18158
intro 18159
intro 18160
gen 18161
gen 18162
gen 18163
gen 18164
gen 18165
gen 18166
gen 18167
intro 18168
gen 18169
mp 15414 16031 18170
intro 18171
gen 18172
mp 5492 15377 18173
intro 18174
= 13554 5
imp 18176 89
all 18177
imp 18178 89
= 8 3499
imp 18180 89
all 18181
imp 18182 89
spec 229 1 5729
spec 228 18 18184
s 3499
= 7 18186
imp 18187 89
all 18188
imp 18189 89
spec 282 1 5729
spec 281 18 18191
s 6
+ 18193 1
s 18186
= 18194 18195
imp 18196 89
all 18197
imp 18198 89
+ 815 1
= 18200 6
imp 18201 89
all 18202
imp 18203 89
imp 18204 201
s 18
spec 282 208 5729
spec 18205 18206 18207
* 6 549
s 18209
+ 18210 1
* 18195 549
= 18211 18212
imp 18213 89
all 18214
imp 18215 89
s 1598
s 18217
* 18218 5
= 814 18219
imp 18220 89
all 18221
imp 18222 89
= 18200 18218
imp 18224 89
all 18225
imp 18226 89
imp 18223 18227
+ 6416 1
= 18229 69
imp 18230 89
all 18231
imp 18232 89
s 313
+ 18234 1
= 18235 17
imp 18236 89
all 18237
imp 18238 89
imp 18233 18239
all 18240
s 18206
spec 5162 208 5729
spec 18241 18242 18243
spec 18228 542 18244
* 18218 720
= 7 18246
imp 18247 89
all 18248
imp 18249 89
* 208 542
* 549 6
= 18252 1
* 1 542
+ 18254 542
= 1 18209
= 18209 1
* 246 542
+ 51 5
* 18259 549
= 18260 1
+ 542 18254
= 3402 18084
spec 15 542 5729
spec 18263 18254 18264
* 51 542
+ 18266 18254
* 51 549
+ 18268 1693
+ 1 1693
= 18269 18270
spec 56 542 5729
refl 18267
law 18273
subst 18271 18266 542 18272 18274
* 18259 1
+ 55 59
= 18276 18277
all 18278
spec 80 51 5729
spec 18279 1 18280
spec 18278 542 18281
subst 18261 18267 18262 18275 18282
subst 18261 18262 18255 18265 18283
* 1 549
= 18209 18285
= 6 1
spec 15 1 5729
spec 14 51 18288
+ 5 51
= 1 18290
= 18290 1
+ 1 0
s 18293
+ 5 0
s 18295
= 18296 208
add0 1
law 18298
refl 18294
law 18300
subst 18297 18293 1 18299 18301
addS 1 0
law 18303
subst 18292 18294 208 18302 18304
refl 4774
law 18306
subst 18291 4774 208 18305 18307
subst 18287 4774 246 18289 18308
refl 18251
law 18310
subst 18286 208 246 18309 18311
subst 18257 18258 18255 18284 18312
subst 18256 18251 18255 18313 18311
* 542 246
* 549 18259
= 18316 1
* 542 51
+ 18318 2347
* 549 51
+ 18320 5202
= 18321 1
+ 542 2347
+ 549 5202
= 18324 3402
= 3446 18285
spec 66 542 5729
spec 18326 1 18327
refl 18323
law 18329
subst 18325 2347 18254 18328 18330
+ 1 5202
= 18321 18332
spec 53 542 5729
refl 18319
law 18335
subst 18333 18318 542 18334 18336
subst 18322 18323 18262 18331 18337
* 549 246
+ 18320 3446
= 18339 18340
* 720 8
* 720 5
+ 18343 5534
= 18342 18344
all 18345
spec 74 542 5729
spec 18346 51 18347
spec 18341 1 18348
subst 18317 18319 18262 18338 18349
subst 18317 18262 18255 18265 18350
= 18252 3446
refl 5215
law 18353
subst 18352 208 246 18309 18354
subst 18253 18315 18255 18351 18355
subst 18253 18255 18251 18314 18356
subst 15768 5215 18251 18357 5729
= 10582 5
imp 18359 89
all 18360
imp 18361 89
* 542 18242
* 18242 542
* 549 18195
= 18365 1
* 17 542
+ 542 542
+ 18367 18368
+ 1931 18369
= 1 18212
= 18212 1
+ 51 8077
+ 51 18373
* 18374 542
+ 51 11227
+ 51 18376
* 18377 549
= 18378 1
+ 18367 542
+ 1931 18380
+ 542 18381
* 17 549
* 127 549
+ 18384 549
+ 18383 18385
+ 549 18386
= 18387 1
+ 542 18380
+ 1931 18389
+ 549 18385
+ 18383 18391
+ 18383 1
= 18392 18393
+ 18384 1
+ 549 18395
+ 18384 3402
= 18396 18397
+ 720 8
+ 5 5505
= 18399 18400
all 18401
spec 34 542 5729
spec 18402 18367 18403
spec 18398 542 18404
refl 18390
law 18406
subst 18394 18389 18369 18405 18407
+ 549 18393
+ 18383 3402
= 18409 18410
spec 18402 1931 18403
spec 18411 18380 18412
subst 18388 18390 18370 18408 18413
* 18373 542
+ 18266 18415
* 18376 549
+ 18268 18417
= 18418 1
+ 542 18415
+ 549 18417
= 18421 3402
= 18417 1
+ 1931 18367
+ 542 18424
+ 18383 18384
+ 549 18426
= 18427 1
+ 542 18367
+ 1931 18429
+ 549 18384
+ 18383 18431
= 18432 18393
spec 18263 18367 18264
refl 18430
law 18435
subst 18433 18429 18380 18434 18436
spec 18411 18367 18412
subst 18428 18430 18381 18437 18438
* 8077 542
+ 18266 18440
* 11227 549
+ 18268 18442
= 18443 1
+ 542 18440
+ 549 18442
= 18446 3402
* 11227 1
+ 70 268
= 18448 18449
* 150 1
+ 268 59
= 18451 18452
all 18453
spec 80 5 5729
spec 18454 17 18455
spec 18450 542 18456
refl 18445
law 18458
subst 18447 18440 18424 18457 18459
+ 1 18442
= 18443 18461
refl 18441
law 18463
subst 18462 18266 542 18272 18464
subst 18444 18445 18425 18460 18465
* 18376 1
+ 55 18448
= 18467 18468
spec 18279 8077 18280
spec 18469 542 18470
subst 18423 18441 18425 18466 18471
subst 18423 18425 18381 18439 18472
refl 18420
law 18474
subst 18422 18415 18381 18473 18475
+ 1 18417
= 18418 18477
refl 18416
law 18479
subst 18478 18266 542 18272 18480
subst 18419 18420 18382 18476 18481
* 18377 1
+ 55 18467
= 18483 18484
spec 18279 18373 18280
spec 18485 542 18486
subst 18379 18416 18382 18482 18487
subst 18379 18382 18370 18414 18488
= 18212 18285
= 18195 1
+ 18373 51
+ 18376 51
= 18493 1
+ 8077 51
+ 51 18495
+ 11227 51
+ 51 18497
= 18498 246
= 18497 1
+ 51 17
+ 5 18501
+ 17 246
+ 51 25
= 18503 18504
spec 16652 51 16653
spec 18505 17 18506
+ 17 51
+ 5 18508
+ 127 51
+ 17 18510
= 18511 25
spec 11253 51 11254
refl 18509
law 18514
subst 18512 18508 18501 18513 18515
+ 11227 1
+ 17 128
= 18517 18518
spec 11270 17 11271
spec 18519 51 18520
subst 18500 18509 18502 18516 18521
subst 18500 18502 18373 18507 18522
refl 18496
law 18524
subst 18499 18495 18373 18523 18525
+ 18376 1
+ 51 18517
= 18527 18528
+ 18259 1
+ 51 8
= 18530 18531
all 18532
spec 23 51 5729
spec 18533 8077 18534
spec 18529 51 18535
subst 18494 18496 18374 18526 18536
s 18373
= 1 18493
+ 18373 0
s 18540
+ 18376 0
s 18542
= 18543 208
add0 18373
law 18545
refl 18541
law 18547
subst 18544 18540 18373 18546 18548
addS 18373 0
law 18550
subst 18494 18541 18538 18549 18551
refl 18492
law 18553
subst 18539 18492 18538 18552 18554
= 18195 208
= 18186 1
s 8077
= 1 18497
+ 8077 0
s 18560
+ 11227 0
s 18562
= 18563 208
add0 8077
law 18565
refl 18561
law 18567
subst 18564 18560 8077 18566 18568
addS 8077 0
law 18570
subst 18500 18561 18558 18569 18571
refl 18495
law 18573
subst 18559 18495 18558 18572 18574
= 18186 208
refl 18206
law 18577
subst 18576 18 8077 11255 18578
subst 18557 18558 18495 18575 18579
subst 18557 18495 18373 18523 18580
refl 18242
law 18582
subst 18556 18206 18373 18581 18583
subst 18491 18538 18492 18555 18584
subst 18491 18492 18374 18537 18585
refl 18364
law 18587
subst 18490 18242 18374 18586 18588
subst 18372 18375 18370 18489 18589
subst 18371 18364 18370 18590 18588
* 542 18374
* 549 18377
= 18593 1
* 542 18373
+ 18318 18595
* 549 18376
+ 18320 18597
= 18598 1
+ 542 18595
+ 549 18597
= 18601 3402
= 18597 1
* 542 8077
+ 18318 18604
* 549 11227
+ 18320 18606
= 18607 1
+ 542 18604
+ 549 18606
= 18610 3402
= 18606 1
* 542 5
* 542 17
+ 18613 18614
+ 5188 5174
= 18616 1
+ 1931 18614
+ 18383 5174
= 18619 18393
spec 18326 17 18327
refl 18618
law 18622
subst 18620 18614 18367 18621 18623
+ 1 5174
= 18616 18625
spec 18326 5 18327
refl 18615
law 18628
subst 18626 18613 1931 18627 18629
subst 18617 18618 18424 18624 18630
* 549 25
+ 5188 3446
= 18632 18633
spec 18346 5 18347
spec 18634 17 18635
subst 18612 18615 18424 18631 18636
refl 18609
law 18638
subst 18611 18604 18424 18637 18639
+ 1 18606
= 18607 18641
refl 18605
law 18643
subst 18642 18318 542 18334 18644
subst 18608 18609 18425 18640 18645
spec 18341 8077 18348
subst 18603 18605 18425 18646 18647
subst 18603 18425 18381 18439 18648
refl 18600
law 18650
subst 18602 18595 18381 18649 18651
+ 1 18597
= 18598 18653
refl 18596
law 18655
subst 18654 18318 542 18334 18656
subst 18599 18600 18382 18652 18657
spec 18341 18373 18348
subst 18594 18596 18382 18658 18659
subst 18594 18382 18370 18414 18660
= 18365 3446
refl 18363
law 18663
subst 18662 18242 18374 18586 18664
subst 18366 18592 18370 18661 18665
subst 18366 18370 18364 18591 18666
* 720 18218
= 7 18668
imp 18669 89
all 18670
imp 18671 89
s 2758
= 18673 208
refl 18217
law 18675
subst 18674 1598 394 5729 18676
+ 593 591
+ 18678 1
= 18679 18365
imp 18680 89
all 18681
imp 18682 89
s 18673
+ 18684 1
= 18685 18678
imp 18686 89
all 18687
imp 18688 89
s 3825
+ 18690 1
+ 903 593
= 18691 18692
imp 18693 89
all 18694
imp 18695 89
+ 18692 1
= 18697 5
imp 18698 89
all 18699
imp 18700 89
= 18691 5
imp 18702 89
all 18703
imp 18704 89
imp 18701 18705
imp 18696 18706
s 3514
+ 18708 1
= 18709 17
imp 18710 89
all 18711
imp 18712 89
= 18709 5
imp 18714 89
all 18715
imp 18716 89
imp 123 18717
imp 18713 18718
all 18719
+ 591 313
spec 140 18218 5729
spec 18720 18721 18722
spec 18707 18363 18723
= 18218 18721
= 18684 1
imp 18726 18705
spec 125 18218 5729
spec 18727 18721 18728
+ 51 15845
+ 51 18730
= 1 18678
= 18678 1
+ 51 142
+ 51 127
+ 18734 18735
+ 51 394
+ 18737 18734
= 18738 1
+ 142 18735
+ 51 18740
+ 394 18734
+ 51 18742
= 18743 246
= 18742 1
+ 51 1598
+ 51 2758
= 18747 246
refl 18746
law 18749
subst 18748 1598 15845 15949 18750
+ 394 246
+ 51 2199
= 18752 18753
spec 16674 51 16675
spec 18754 127 18755
subst 18745 18746 18730 18751 18756
refl 18741
law 18758
subst 18744 18740 18730 18757 18759
+ 18737 1
= 18761 18753
spec 18533 142 18534
spec 18762 18735 18763
subst 18739 18741 18731 18760 18764
+ 18734 313
+ 18737 591
= 18767 18761
= 591 1
= 143 16578
spec 15 127 5729
spec 18770 51 18771
+ 142 51
= 1 18773
= 18773 1
s 15863
s 15649
= 18777 208
refl 18776
law 18779
subst 18778 15863 127 15870 18780
addS 127 0
law 18782
subst 18775 18776 313 18781 18783
refl 18510
law 18785
subst 18774 18510 313 18784 18786
subst 18769 18510 18735 18772 18787
refl 18766
law 18789
subst 18768 313 18735 18788 18790
+ 1 591
= 18678 18792
= 593 1
spec 15947 51 15948
+ 394 51
= 1 18796
= 18796 1
s 15627
= 18799 208
refl 18777
law 18801
subst 18800 15649 142 15659 18802
addS 142 0
law 18804
subst 18798 18777 591 18803 18805
refl 18773
law 18807
subst 18797 18773 591 18806 18808
subst 18794 18773 18734 18795 18809
refl 18721
law 18811
subst 18793 591 18734 18810 18812
subst 18733 18766 18736 18791 18813
subst 18733 18736 18731 18765 18814
subst 18732 18721 18731 18815 18812
+ 18730 51
+ 51 15823
+ 18818 51
= 18819 1
+ 15845 51
+ 51 18821
+ 15823 51
+ 51 18823
= 18824 246
= 18823 1
+ 127 18734
+ 142 246
+ 51 143
= 18828 18829
all 16670
spec 34 127 5729
spec 18831 51 18832
spec 18830 142 18833
+ 127 18773
+ 142 18796
= 18836 143
refl 18835
law 18838
subst 18837 18773 18734 18795 18839
+ 142 2199
= 15824 18841
+ 505 1
= 18843 16668
all 18844
spec 23 127 5729
spec 18845 142 18846
spec 18842 51 18847
subst 18826 18835 18827 18840 18848
subst 18826 18827 18730 18834 18849
refl 18822
law 18851
subst 18825 18821 18730 18850 18852
+ 18818 1
+ 51 15824
= 18854 18855
spec 18533 15845 18534
spec 18856 51 18857
subst 18820 18822 18731 18853 18858
s 18730
= 1 18819
+ 18730 0
s 18862
+ 18818 0
s 18864
= 18865 208
add0 18730
law 18867
refl 18863
law 18869
subst 18866 18862 18730 18868 18870
addS 18730 0
law 18872
subst 18820 18863 18860 18871 18873
refl 18817
law 18875
subst 18861 18817 18860 18874 18876
= 18684 208
= 18673 1
s 15845
= 1 18823
+ 15845 0
s 18882
+ 15823 0
s 18884
= 18885 208
add0 15845
law 18887
refl 18883
law 18889
subst 18886 18882 15845 18888 18890
addS 15845 0
law 18892
subst 18826 18883 18880 18891 18893
refl 18821
law 18895
subst 18881 18821 18880 18894 18896
subst 18674 1598 15845 15949 18676
subst 18879 18880 18821 18897 18898
subst 18879 18821 18730 18850 18899
refl 18218
law 18901
subst 18878 18217 18730 18900 18902
subst 18726 18860 18817 18877 18903
subst 18726 18817 18731 18859 18904
subst 18726 18731 18721 18816 18905
mp 18725 18729 18906
mp 18689 18724 18907
* 549 313
* 549 183
+ 18909 18910
+ 18911 1
= 18912 18365
imp 18913 89
all 18914
imp 18915 89
= 18679 18911
imp 18917 89
all 18918
imp 18919 89
* 720 313
+ 10480 18921
= 18697 18922
imp 18923 89
all 18924
imp 18925 89
+ 18922 1
= 18927 5
imp 18928 89
all 18929
imp 18930 89
imp 18931 18701
imp 18926 18932
+ 1076 903
+ 18934 1
= 18935 17
imp 18936 89
all 18937
imp 18938 89
= 18935 5
imp 18940 89
all 18941
imp 18942 89
imp 123 18943
imp 18939 18944
all 18945
* 542 183
* 542 6
+ 18947 18948
spec 140 18721 5729
spec 18946 18949 18950
spec 18933 18363 18951
= 592 18910
imp 18953 89
all 18954
imp 18955 89
= 1100 18909
imp 18957 89
all 18958
imp 18959 89
= 5575 10480
imp 18961 89
all 18962
imp 18963 89
+ 10480 5
= 18697 18965
imp 18966 89
all 18967
imp 18968 89
imp 6365 18969
imp 18964 18970
= 1077 10481
imp 18972 89
all 18973
imp 18974 89
+ 1076 17
+ 18976 1
+ 10481 5
= 18977 18978
imp 18979 89
all 18980
imp 18981 89
imp 123 18982
imp 18975 18983
all 18984
= 6677 127
imp 18986 89
all 18987
imp 18988 89
+ 1276 17
+ 18990 1
= 18991 150
imp 18992 89
all 18993
imp 18994 89
imp 123 18995
imp 18989 18996
all 18997
all 18998
spec 159 591 5729
spec 18999 18947 19000
spec 18985 313 19001
spec 18971 18948 19002
= 246 720
imp 19004 89
all 19005
imp 19006 89
imp 6638 206
= 7 853
imp 19009 89
all 19010
imp 19011 89
+ 18343 1
= 19013 542
imp 19014 89
imp 19012 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 19007 19020
imp 19021 89
imp 19008 19022
imp 19023 89
* 720 6
= 5575 19025
imp 19026 89
all 19027
imp 19028 89
imp 19024 19029
imp 19007 19030
= 2962 549
imp 19032 89
imp 453 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 255 19038
imp 19039 89
imp 3172 19040
imp 19041 89
= 1077 5050
imp 19043 89
all 19044
imp 19045 89
imp 19042 19046
imp 255 19047
all 19048
spec 5058 142 5729
spec 19049 542 19050
spec 19031 17 19051
mp 5167 19052 5729
mp 5186 19053 5729
mp 18960 19003 19054
= 19013 394
imp 19056 89
imp 19012 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
imp 19007 19062
imp 19063 89
imp 19008 19064
imp 19065 89
= 1100 19025
imp 19067 89
all 19068
imp 19069 89
imp 19066 19070
imp 19007 19071
= 2962 542
imp 19073 89
imp 453 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 255 19079
imp 19080 89
imp 3172 19081
imp 19082 89
= 5575 5050
imp 19084 89
all 19085
imp 19086 89
imp 19083 19087
imp 255 19088
all 19089
spec 5058 127 5729
spec 19090 542 19091
spec 19072 5 19092
mp 5167 19093 5729
mp 5200 19094 5729
mp 18956 19055 19095
mp 18920 18952 19096
= 18949 18363
= 18911 1
imp 19099 18931
spec 125 18949 5729
spec 19100 18363 19101
= 1 18365
subst 19103 18363 18370 18666 18664
+ 1931 542
+ 18380 19105
+ 18383 549
+ 18385 19107
= 19108 1
+ 1931 18368
+ 18367 19110
+ 18384 18393
+ 18383 18395
= 19112 19113
* 142 720
+ 19115 8
+ 19115 1
+ 5 19117
= 19116 19118
all 19119
spec 34 18367 5729
spec 19120 1931 19121
spec 19114 18368 19122
+ 542 19105
+ 18367 19124
+ 549 19107
+ 18384 19126
= 19127 18395
spec 18411 542 18412
refl 19125
law 19130
subst 19128 19124 19110 19129 19131
+ 18385 1
= 19133 18397
+ 19115 5
+ 19135 1
= 19136 19116
all 19137
spec 23 18367 5729
spec 19138 542 19139
spec 19134 19105 19140
subst 19109 19125 19111 19132 19141
subst 19109 19111 18370 19123 19142
+ 18380 18948
+ 18385 18910
= 19145 19133
= 18910 1
* 542 18259
* 549 18501
= 19149 1
+ 542 1931
spec 18263 1931 18264
+ 18318 18613
+ 18320 5188
= 19154 1
+ 542 18613
+ 549 5188
= 19157 3402
refl 19156
law 19159
subst 19158 18613 1931 18627 19160
+ 1 5188
= 19154 19162
refl 19153
law 19164
subst 19163 18318 542 18334 19165
subst 19155 19156 19151 19161 19166
spec 18341 5 18348
subst 19150 19153 19151 19167 19168
subst 19150 19151 19105 19152 19169
= 18910 3446
= 183 1
spec 16703 51 16704
= 1 18508
= 18508 1
+ 17 0
s 19176
= 19177 208
add0 5
law 19179
refl 18296
law 19181
subst 19178 18295 5 19180 19182
addS 5 0
law 19184
subst 19175 18296 6 19183 19185
refl 18290
law 19187
subst 19174 18290 6 19186 19188
subst 19172 18290 18259 19173 19189
refl 18948
law 19191
subst 19171 6 18259 19190 19192
subst 19147 19148 19105 19170 19193
refl 19144
law 19195
subst 19146 18948 19105 19194 19196
+ 1 18910
= 18911 19198
= 18909 1
* 542 18501
* 549 18735
= 19202 1
+ 18318 18614
+ 18320 5174
= 19205 1
+ 542 18614
+ 549 5174
= 19208 3402
refl 19207
law 19210
subst 19209 18614 18367 18621 19211
= 19205 18625
refl 19204
law 19214
subst 19213 18318 542 18334 19215
subst 19206 19207 18429 19212 19216
spec 18341 17 18348
subst 19203 19204 18429 19217 19218
subst 19203 18429 18380 18434 19219
= 18909 3446
= 313 1
= 1 18510
= 18510 1
= 18776 208
add0 17
law 19226
refl 19177
law 19228
subst 19225 19176 17 19227 19229
addS 17 0
law 19231
subst 19224 19177 183 19230 19232
refl 18508
law 19234
subst 19223 18508 183 19233 19235
subst 19222 18508 18501 18513 19236
refl 18947
law 19238
subst 19221 183 18501 19237 19239
subst 19200 19201 18380 19220 19240
refl 18949
law 19242
subst 19199 18947 18380 19241 19243
subst 19099 19144 19106 19197 19244
subst 19099 19106 18370 19143 19245
subst 19099 18370 18363 19104 19246
mp 19098 19102 19247
mp 18916 19097 19248
mp 18683 18908 19249
subst 18672 18217 593 18677 19250
subst 18362 18363 18364 18667 19251
subst 18250 593 18251 18358 19252
mp 18216 18245 19253
mp 18199 18208 19254
mp 18190 18192 19255
mp 18183 18185 19256
* 549 3499
+ 19258 1
= 19259 542
imp 19260 89
all 19261
imp 19262 89
imp 18179 19263
imp 19263 18179
imp 19265 89
imp 19264 19266
+ 8072 1
= 19268 549
imp 19269 89
imp 19012 19270
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
imp 19007 19275
imp 19276 89
imp 7106 19277
imp 19278 89
= 19013 549
imp 19280 89
all 19281
imp 19282 89
imp 219 19283
imp 19283 219
imp 19285 89
imp 19284 19286
imp 19287 89
imp 19279 19288
imp 19007 19289
= 7 1090
imp 19291 89
all 19292
imp 19293 89
* 853 17
+ 19295 1
= 19296 720
imp 19297 89
imp 19294 19298
imp 19299 89
imp 19300 89
all 19301
imp 19302 89
imp 10197 19303
imp 19304 89
imp 7323 19305
imp 19306 89
* 853 5
+ 19308 1
= 19309 720
imp 19310 89
all 19311
imp 19312 89
imp 219 19313
imp 19313 219
imp 19315 89
imp 19314 19316
imp 19317 89
imp 19307 19318
imp 10197 19319
all 19320
= 3155 853
imp 19322 89
imp 3154 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
imp 523 19328
imp 19329 89
imp 1763 19330
imp 19331 89
= 5001 853
imp 19333 89
all 19334
imp 19335 89
imp 219 19336
imp 19336 219
imp 19338 89
imp 19337 19339
imp 19340 89
imp 19332 19341
imp 523 19342
all 19343
all 19344
spec 5073 394 5729
spec 19345 542 19346
spec 19321 1 19347
spec 19290 18 19348
mp 5167 19349 5729
mp 5214 19350 5729
mp 19265 5729 5729
intro 19352
intro 19353
mp 19267 19351 19354
intro 19355
dne 19356
+ 5174 5188
+ 19358 1
= 19359 542
imp 19360 89
all 19361
imp 19362 89
= 19259 19358
imp 19364 89
all 19365
imp 19366 89
* 720 1598
+ 19368 1
* 720 142
+ 19370 11131
= 19369 19371
imp 19372 89
all 19373
imp 19374 89
+ 19371 1
= 19376 5
imp 19377 89
all 19378
imp 19379 89
= 19369 5
imp 19381 89
all 19382
imp 19383 89
imp 19380 19384
imp 19375 19385
* 853 2758
+ 19387 1
= 19388 17
imp 19389 89
all 19390
imp 19391 89
= 19388 5
imp 19393 89
all 19394
imp 19395 89
imp 123 19396
imp 19392 19397
all 19398
+ 18614 18613
* 542 18
spec 140 19401 5729
spec 19399 19400 19402
spec 19386 394 19403
= 19401 19400
= 19258 1
imp 19406 19384
spec 125 19401 5729
spec 19407 19400 19408
= 1 19358
= 19358 1
+ 18367 1931
+ 1 18384
= 18395 19413
spec 15 18367 5729
spec 19414 1931 19415
+ 18367 18613
+ 18384 5188
= 19418 18395
refl 19417
law 19420
subst 19419 18613 1931 18627 19421
= 19358 19162
refl 19400
law 19424
subst 19423 18614 18367 18621 19425
subst 19411 19417 19412 19422 19426
subst 19411 19412 18424 19416 19427
subst 19410 19400 18424 19428 19425
= 19258 3446
refl 19401
law 19431
subst 19430 18 8077 11255 19432
subst 19406 18604 18424 18637 19433
subst 19406 18424 19400 19429 19434
mp 19405 19409 19435
mp 19367 19404 19436
= 15593 542
imp 19438 89
all 19439
imp 19440 89
= 19359 2758
imp 19442 89
all 19443
imp 19444 89
= 19376 3824
imp 19446 89
all 19447
imp 19448 89
imp 15610 19380
imp 19449 19450
* 853 394
+ 19452 12404
+ 19453 1
= 19454 17
imp 19455 89
all 19456
imp 19457 89
= 19454 5
imp 19459 89
all 19460
imp 19461 89
imp 123 19462
imp 19458 19463
all 19464
spec 140 19400 5729
spec 19465 1598 19466
spec 19451 394 19467
all 5191
imp 19469 89
all 5177
imp 19471 89
+ 19370 1
= 19473 542
imp 19474 89
all 19475
imp 19476 89
+ 11131 1
= 19478 5
imp 19479 89
all 19480
imp 19481 89
= 19376 15695
imp 19483 89
all 19484
imp 19485 89
imp 19482 19486
imp 19477 19487
+ 19452 1
= 19489 549
imp 19490 89
all 19491
imp 19492 89
+ 19452 17
+ 19494 1
= 19495 15708
imp 19496 89
all 19497
imp 19498 89
imp 123 19499
imp 19493 19500
all 19501
* 1090 542
+ 19503 1
= 19504 127
imp 19505 89
all 19506
imp 19507 89
+ 19503 17
+ 19509 1
= 19510 150
imp 19511 89
all 19512
imp 19513 89
imp 123 19514
imp 19508 19515
all 19516
all 19517
spec 159 18614 5729
spec 19518 142 19519
spec 19502 18613 19520
spec 19488 127 19521
all 19015
imp 19523 89
imp 19024 19524
all 19033
imp 19526 89
imp 19042 19527
all 19528
spec 5036 142 5729
spec 19529 542 19530
spec 19525 17 19531
mp 5186 19532 5729
mp 19472 19522 19533
all 19057
imp 19535 89
imp 19066 19536
all 19074
imp 19538 89
imp 19083 19539
all 19540
spec 5036 127 5729
spec 19541 542 19542
spec 19537 5 19543
mp 5200 19544 5729
mp 19470 19534 19545
mp 19445 19468 19546
spec 15740 394 15741
mp 2491 19548 5729
mp 19441 19547 19549
mp 19363 19437 19550
mp 19263 19357 19551
mp 18179 19257 19552
intro 19553
intro 19554
intro 19555
intro 19556
intro 19557
intro 19558
gen 19559
gen 19560
gen 19561
gen 19562
gen 19563
gen 19564
gen 19565
mp 5230 18175 19566
intro 19567
= 5155 163
imp 19569 89
all 19570
imp 19571 89
spec 196 70 5729
= 2962 163
imp 19574 89
all 19575
imp 19576 89
= 1681 378
imp 19578 89
all 19579
imp 19580 89
= 3155 5
imp 19582 89
all 19583
imp 19584 89
= 1681 5
imp 19586 89
all 19587
imp 19588 89
imp 19585 19589
imp 19581 19590
= 2028 17
imp 19592 89
all 19593
imp 19594 89
= 2028 5
imp 19596 89
all 19597
imp 19598 89
imp 123 19599
imp 19595 19600
all 19601
spec 140 432 5729
spec 19602 59 19603
spec 19591 70 19604
mp 5159 19605 5729
= 3155 3092
imp 19607 89
all 19608
imp 19609 89
imp 123 19610
imp 1365 19611
= 162 3060
imp 19613 89
all 19614
imp 19615 89
imp 123 19616
imp 2559 19617
all 19618
= 2199 127
imp 19620 89
all 19621
imp 19622 89
* 394 17
+ 19624 1
= 19625 163
imp 19626 89
all 19627
imp 19628 89
imp 123 19629
imp 19623 19630
all 19631
all 19632
spec 172 5 5729
spec 19633 17 19634
spec 19619 1 19635
spec 19612 1 19636
mp 405 19637 5729
spec 107 1 5729
mp 107 19638 19639
mp 19577 19606 19640
mp 19572 19573 19641
intro 19642
mp 6223 6265 19643
intro 19644
gen 19645
gen 19646
gen 19647
mp 5163 19568 19648
intro 19649
s 4662
+ 19651 1
= 19652 5120
imp 19653 89
all 19654
imp 19655 89
+ 5125 4662
= 17 19657
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
imp 19656 19662
imp 19663 89
imp 19664 89
imp 5118 19665
imp 19666 89
imp 19667 89
imp 807 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
= 184 1276
imp 19677 89
all 19678
imp 19679 89
imp 19680 1779
all 19681
all 19682
* 10489 5
s 19684
= 592 19685
imp 19686 89
all 19687
imp 19688 89
* 1 19685
+ 19690 142
= 17 19691
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
imp 19689 19696
imp 19697 89
imp 19698 89
imp 19683 19699
imp 19700 89
imp 19701 89
imp 807 19702
imp 19703 89
imp 19704 89
all 19705
imp 19706 89
imp 19707 89
all 19708
imp 19709 89
= 695 19685
imp 19711 89
all 19712
imp 19713 89
+ 19690 127
= 17 19715
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
imp 19714 19720
imp 19721 89
imp 19722 89
imp 19683 19723
imp 19724 89
imp 19725 89
imp 807 19726
imp 19727 89
imp 19728 89
all 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
imp 19734 119
imp 19710 19735
= 184 1241
imp 19737 89
all 19738
imp 19739 89
imp 19740 2129
all 19741
all 19742
* 10581 5
s 19744
= 592 19745
imp 19746 89
all 19747
imp 19748 89
* 1 19745
+ 19750 142
= 17 19751
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
imp 19749 19756
imp 19757 89
imp 19758 89
imp 19743 19759
imp 19760 89
imp 19761 89
imp 807 19762
imp 19763 89
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
all 19768
imp 19769 89
= 695 19745
imp 19771 89
all 19772
imp 19773 89
+ 19750 127
= 17 19775
imp 19776 89
all 19777
imp 19778 89
imp 19779 89
imp 19774 19780
imp 19781 89
imp 19782 89
imp 19743 19783
imp 19784 89
imp 19785 89
imp 807 19786
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
imp 19794 119
imp 19770 19795
all 19796
imp 2368 1059
imp 19798 89
imp 19799 89
imp 807 19800
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
all 19806
imp 19807 89
imp 2379 119
imp 19808 19809
all 19810
all 19811
spec 2002 127 5729
spec 19812 183 19813
spec 19797 1 19814
spec 19736 5146 19815
mp 5145 19816 5729
s 18384
+ 19818 1
= 19819 19685
imp 19820 89
all 19821
imp 19822 89
+ 19690 18384
= 17 19824
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
imp 19823 19829
imp 19830 89
imp 19831 89
imp 19683 19832
imp 19833 89
imp 19834 89
imp 807 19835
imp 19836 89
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
all 19841
imp 19842 89
imp 2453 19843
imp 907 2129
all 19845
all 19846
* 127 720
s 19848
+ 19849 1
= 19850 916
imp 19851 89
all 19852
imp 19853 89
+ 921 19848
= 17 19855
imp 19856 89
all 19857
imp 19858 89
imp 19859 89
imp 19854 19860
imp 19861 89
imp 19862 89
imp 19847 19863
imp 19864 89
imp 19865 89
imp 807 19866
imp 19867 89
imp 19868 89
all 19869
imp 19870 89
imp 19871 89
all 19872
imp 19873 89
imp 4564 19874
all 19875
spec 1755 127 5729
spec 19876 17 19877
spec 19844 5 19878
mp 1997 19879 5729
mp 19676 19817 19880
intro 19881
intro 19882
gen 19883
gen 19884
gen 19885
gen 19886
mp 5153 19650 19887
intro 19888
+ 2026 1
= 19890 142
imp 19891 89
all 19892
imp 19893 89
* 394 313
= 592 19895
imp 19896 89
all 19897
imp 19898 89
imp 1082 206
= 7 542
imp 19901 89
all 19902
imp 19903 89
+ 3060 1
= 19905 142
imp 19906 89
imp 19904 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
imp 12064 19912
imp 19913 89
imp 19900 19914
imp 19915 89
imp 19916 1835
imp 19899 19917
imp 19894 19918
imp 12064 19919
+ 18614 1
= 19921 394
imp 19922 89
all 19923
imp 19924 89
= 1100 18947
imp 19926 89
all 19927
imp 19928 89
imp 3400 206
= 7 549
imp 19931 89
all 19932
imp 19933 89
+ 18613 1
= 19935 394
imp 19936 89
imp 19934 19937
imp 19938 89
imp 19939 89
all 19940
imp 19941 89
imp 12506 19942
imp 19943 89
imp 19930 19944
imp 19945 89
imp 19946 779
imp 19929 19947
imp 19925 19948
imp 12506 19949
all 19950
= 5189 127
imp 19952 89
all 19953
imp 19954 89
= 695 18910
imp 19956 89
all 19957
imp 19958 89
= 5203 127
imp 19960 89
imp 5173 19961
imp 19962 89
imp 19963 89
all 19964
imp 19965 89
imp 5167 19966
imp 19967 89
imp 5201 19968
imp 19969 89
imp 19970 779
imp 19959 19971
imp 19955 19972
imp 5167 19973
all 19974
all 19975
spec 5102 127 5729
spec 19976 17 19977
spec 19951 5 19978
spec 19920 1 19979
mp 389 19980 5729
= 1681 313
imp 19982 89
all 19983
imp 19984 89
= 2028 6
imp 19986 89
all 19987
imp 19988 89
= 19890 5
imp 19990 89
all 19991
imp 19992 89
imp 19989 19993
spec 282 163 5729
spec 19994 17 19995
+ 161 51
+ 19997 1
= 19998 313
imp 19999 89
all 20000
imp 20001 89
= 1681 19997
imp 20003 89
all 20004
imp 20005 89
+ 2026 51
= 2028 20007
imp 20008 89
all 20009
imp 20010 89
+ 20007 1
= 20012 5
imp 20013 89
all 20014
imp 20015 89
imp 20016 19599
imp 20011 20017
* 542 142
s 20019
+ 20020 1
= 20021 17
imp 20022 89
all 20023
imp 20024 89
= 20021 5
imp 20026 89
all 20027
imp 20028 89
imp 123 20029
imp 20025 20030
all 20031
+ 163 51
spec 140 5154 5729
spec 20032 20033 20034
spec 20018 183 20035
= 5154 20033
= 1680 1
imp 20038 19599
spec 125 5154 5729
spec 20039 20033 20040
+ 51 5146
= 1 19997
= 19997 1
+ 5146 51
+ 3309 1
+ 1 3309
= 20046 20047
spec 15 5146 5729
spec 20048 51 20049
= 19997 4774
= 1806 4567
spec 66 127 5729
spec 20052 5 20053
refl 20033
law 20055
subst 20051 163 5146 20054 20056
subst 20044 20045 20042 20050 20057
subst 20043 20033 20042 20058 20056
s 5146
+ 3309 51
= 1 20061
= 20061 1
+ 5146 0
s 20064
+ 3309 0
s 20066
= 20067 208
add0 5146
law 20069
refl 20065
law 20071
subst 20068 20064 5146 20070 20072
addS 5146 0
law 20074
subst 20063 20065 20060 20073 20075
refl 20045
law 20077
subst 20062 20045 20060 20076 20078
= 1680 208
refl 5154
law 20081
subst 20080 163 5146 20054 20082
subst 20038 20060 20045 20079 20083
subst 20038 20045 20042 20050 20084
subst 20038 20042 20033 20059 20085
mp 20037 20041 20086
mp 20006 20036 20087
+ 161 142
+ 20089 1
= 20090 313
imp 20091 89
all 20092
imp 20093 89
= 19998 20089
imp 20095 89
all 20096
imp 20097 89
+ 2026 394
= 20012 20099
imp 20100 89
all 20101
imp 20102 89
+ 20099 1
= 20104 5
imp 20105 89
all 20106
imp 20107 89
imp 20108 20016
imp 20103 20109
+ 20019 51
+ 20111 1
= 20112 17
imp 20113 89
all 20114
imp 20115 89
= 20112 5
imp 20117 89
all 20118
imp 20119 89
imp 123 20120
imp 20116 20121
all 20122
+ 163 127
spec 140 20033 5729
spec 20123 20124 20125
spec 20110 183 20126
= 162 161
imp 20128 89
all 20129
imp 20130 89
= 19890 2026
imp 20132 89
all 20133
imp 20134 89
+ 2026 5
= 20012 20136
imp 20137 89
all 20138
imp 20139 89
imp 259 20140
imp 20135 20141
+ 20019 1
= 20143 20019
imp 20144 89
all 20145
imp 20146 89
+ 20019 17
+ 20148 1
+ 20019 5
= 20149 20150
imp 20151 89
all 20152
imp 20153 89
imp 123 20154
imp 20147 20155
all 20156
* 549 394
+ 20158 1
= 20159 127
imp 20160 89
all 20161
imp 20162 89
+ 20158 17
+ 20164 1
= 20165 150
imp 20166 89
all 20167
imp 20168 89
imp 123 20169
imp 20163 20170
all 20171
all 20172
spec 159 163 5729
spec 20173 163 20174
spec 20157 51 20175
spec 20142 127 20176
spec 107 163 5729
mp 20131 20177 20178
mp 389 20179 5729
mp 20098 20127 20180
= 20124 183
= 20089 1
imp 20183 20108
spec 125 20124 5729
spec 20184 183 20185
= 1 313
refl 183
law 20188
subst 20187 183 5104 5729 20189
+ 5146 127
= 1 5079
= 5079 1
* 127 18259
* 142 18501
= 20195 1
+ 127 5146
spec 18770 5146 18771
* 127 51
+ 20199 163
* 142 51
+ 20201 161
= 20202 1
+ 127 163
+ 142 161
= 20205 143
refl 20204
law 20207
subst 20206 163 5146 20054 20208
+ 1 161
= 20202 20210
spec 53 127 5729
refl 20200
law 20213
subst 20211 20199 127 20212 20214
subst 20203 20204 20197 20209 20215
* 142 246
+ 20201 1806
= 20217 20218
* 394 8
+ 3060 2146
= 20220 20221
all 20222
spec 74 127 5729
spec 20223 51 20224
spec 20219 5 20225
subst 20196 20200 20197 20216 20226
subst 20196 20197 20191 20198 20227
= 5079 1806
refl 5104
law 20230
subst 20229 6 18259 19190 20231
subst 20193 20194 20191 20228 20232
subst 20192 5104 20191 20233 20231
= 20089 16578
refl 20124
law 20236
subst 20235 163 5146 20054 20237
subst 20183 20191 5104 20234 20238
subst 20183 5104 183 20190 20239
mp 20182 20186 20240
mp 20094 20181 20241
mp 20002 20088 20242
mp 19985 19996 20243
mp 5078 19981 20244
spec 107 183 5729
subst 5998 183 5104 5729 20246
mp 5083 20245 20247
mp 5095 20248 5729
intro 20249
intro 20250
intro 20251
gen 20252
gen 20253
gen 20254
gen 20255
mp 5111 19889 20256
intro 20257
spec 228 5 18184
= 695 5
imp 20260 89
all 20261
imp 20262 89
imp 20263 89
imp 20264 294
spec 791 5 5729
spec 20265 1 20266
spec 196 17 5729
+ 5079 1
= 20269 127
imp 20270 89
all 20271
imp 20272 89
+ 19895 1
= 20274 5
imp 20275 89
all 20276
imp 20277 89
imp 20278 5998
imp 19899 20279
imp 123 6365
imp 6229 20281
all 20282
spec 140 183 5729
spec 20283 5104 20284
spec 20280 17 20285
mp 5083 20286 5729
imp 201 20273
imp 20273 201
imp 20289 89
imp 20288 20290
= 19625 142
imp 20292 89
imp 19904 20293
imp 20294 89
imp 20295 89
all 20296
imp 20297 89
imp 12064 20298
imp 20299 89
imp 2365 20300
imp 20301 89
all 19907
imp 20303 89
imp 219 20304
imp 20304 219
imp 20306 89
imp 20305 20307
imp 20308 89
imp 20302 20309
imp 12064 20310
imp 19934 19923
imp 20312 89
imp 20313 89
all 20314
imp 20315 89
imp 12506 20316
imp 20317 89
imp 4685 20318
imp 20319 89
all 19937
imp 20321 89
imp 219 20322
imp 20322 219
imp 20324 89
imp 20323 20325
imp 20326 89
imp 20320 20327
imp 12506 20328
all 20329
= 3155 542
imp 20331 89
imp 3154 20332
imp 20333 89
imp 20334 89
all 20335
imp 20336 89
imp 523 20337
imp 20338 89
imp 1763 20339
imp 20340 89
= 5001 542
imp 20342 89
all 20343
imp 20344 89
imp 219 20345
imp 20345 219
imp 20347 89
imp 20346 20348
imp 20349 89
imp 20341 20350
imp 523 20351
all 20352
all 20353
spec 5073 17 5729
spec 20354 127 20355
spec 20330 1 20356
spec 20311 6 20357
mp 389 20358 5729
mp 5095 20359 5729
mp 20288 5729 5729
intro 20361
intro 20362
mp 20291 20360 20363
intro 20364
dne 20365
mp 201 20366 5729
mp 20273 20287 20367
mp 6036 20268 20368
intro 20369
mp 789 20267 20370
mp 219 20259 20371
imp 123 5078
imp 5078 123
imp 20374 89
imp 20373 20375
spec 20311 5 20357
mp 389 20377 5729
mp 5095 20378 5729
mp 20374 5729 5729
intro 20380
intro 20381
mp 20376 20379 20382
intro 20383
dne 20384
mp 5078 20385 5729
mp 123 20372 20386
intro 20387
intro 20388
intro 20389
intro 20390
gen 20391
gen 20392
gen 20393
gen 20394
mp 5103 20258 20395
intro 20396
all 3157
imp 20398 89
= 5001 378
imp 20400 89
all 20401
imp 20402 89
= 162 3186
imp 20404 89
all 20405
imp 20406 89
+ 3186 1
= 20408 5
imp 20409 89
all 20410
imp 20411 89
= 162 5
imp 20413 89
all 20414
imp 20415 89
imp 20412 20416
imp 20407 20417
= 19890 17
imp 20419 89
all 20420
imp 20421 89
imp 123 19993
imp 20422 20423
all 20424
spec 140 70 5729
spec 20425 69 20426
spec 20418 127 20427
= 162 3092
imp 20429 89
all 20430
imp 20431 89
imp 123 20432
imp 6097 20433
= 19625 3060
imp 20435 89
all 20436
imp 20437 89
imp 123 20438
imp 6155 20439
all 20440
= 1084 127
imp 20442 89
all 20443
imp 20444 89
= 19921 163
imp 20446 89
all 20447
imp 20448 89
imp 123 20449
imp 20445 20450
all 20451
all 20452
spec 172 17 5729
spec 20453 17 20454
spec 20441 1 20455
spec 20434 5 20456
spec 107 17 5729
mp 6041 20457 20458
mp 219 20459 5729
mp 20403 20428 20460
imp 3200 89
all 20462
imp 20463 89
imp 389 20464
imp 20465 89
imp 5084 20466
imp 20467 89
all 3198
imp 20469 89
imp 20468 20470
spec 19541 17 19542
spec 20471 5 20472
mp 3166 20473 5729
mp 20399 20461 20474
intro 20475
mp 5064 5729 20476
= 592 163
imp 20478 89
all 20479
imp 20480 89
= 1100 161
imp 20482 89
all 20483
imp 20484 89
imp 20416 6365
imp 20485 20486
spec 6378 70 6379
spec 20487 127 20488
* 127 183
+ 20490 1
= 20491 163
imp 20492 89
all 20493
imp 20494 89
= 592 20490
imp 20496 89
all 20497
imp 20498 89
* 142 313
= 1100 20500
imp 20501 89
all 20502
imp 20503 89
+ 20500 1
= 20505 5
imp 20506 89
all 20507
imp 20508 89
imp 20509 6365
imp 20504 20510
spec 6378 5050 6379
spec 20511 70 20512
* 142 6
= 1100 20514
imp 20515 89
all 20516
imp 20517 89
imp 20468 20518
imp 389 20519
spec 19090 17 19091
spec 20520 5 20521
mp 523 20522 5729
mp 3166 20523 5729
mp 20499 20513 20524
= 20505 3092
imp 20526 89
all 20527
imp 20528 89
imp 20263 20529
imp 6097 20530
spec 20441 6 20455
spec 20531 1 20532
mp 6041 20533 20458
imp 219 89
spec 589 1 5729
spec 588 5 20536
mp 20535 20537 5729
mp 201 20534 20538
mp 20495 20525 20539
mp 20481 20489 20540
mp 5063 20541 5729
mp 6092 6353 20542
intro 20543
dne 20544
intro 20545
mp 5065 20477 20546
intro 20547
intro 20548
intro 20549
gen 20550
gen 20551
gen 20552
gen 20553
mp 5074 20397 20554
intro 20555
mp 3173 5729 5729
intro 20557
intro 20558
mp 3175 5729 20559
intro 20560
dne 20561
mp 255 20562 5729
+ 5 378
s 20564
+ 20565 1
= 20566 20490
imp 20567 89
all 20568
imp 20569 89
= 592 20565
imp 20571 89
all 20572
imp 20573 89
+ 17 3186
s 20575
= 1100 20576
imp 20577 89
all 20578
imp 20579 89
+ 20576 1
= 20581 5
imp 20582 89
all 20583
imp 20584 89
imp 20585 6365
imp 20580 20586
+ 1 69
s 20588
spec 6378 20589 6379
spec 20587 5050 20590
= 313 20589
imp 18769 6365
spec 125 313 5729
spec 20593 20589 20594
= 591 208
= 475 1
* 5 17
+ 1 20598
= 1 20564
= 20564 8
= 268 1975
spec 66 17 5729
spec 20602 5 20603
refl 20588
law 20605
subst 20601 69 20598 20604 20606
subst 20600 20588 20599 20607 20606
+ 20598 1
+ 3314 1
+ 1 3314
= 20610 20611
spec 15 20598 5729
spec 20612 1 20613
= 475 13
refl 2962
law 20616
subst 20615 69 20598 20604 20617
subst 20597 20609 20599 20614 20618
subst 20597 20599 20588 20608 20619
= 1 475
subst 20621 2962 127 5729 20617
subst 6388 2962 20588 20620 20622
refl 313
law 20624
subst 20596 127 20588 20623 20625
mp 20592 20595 20626
mp 20574 20591 20627
+ 127 378
+ 20629 1
= 20630 20490
imp 20631 89
all 20632
imp 20633 89
= 20566 20629
imp 20635 89
all 20636
imp 20637 89
+ 142 3186
= 20581 20639
imp 20640 89
all 20641
imp 20642 89
+ 20639 1
= 20644 5
imp 20645 89
all 20646
imp 20647 89
imp 20648 20585
imp 20643 20649
+ 127 3502
s 20651
+ 20652 1
= 20653 17
imp 20654 89
all 20655
imp 20656 89
= 20653 5
imp 20658 89
all 20659
imp 20660 89
imp 123 20661
imp 20657 20662
all 20663
+ 17 69
spec 140 20589 5729
spec 20664 20665 20666
spec 20650 5050 20667
= 3155 378
imp 20669 89
all 20670
imp 20671 89
+ 142 5
= 20581 20673
imp 20674 89
all 20675
imp 20676 89
imp 20412 20677
imp 3243 20678
+ 18186 1
= 20680 505
imp 20681 89
all 20682
imp 20683 89
imp 123 20684
imp 3185 20685
all 20686
spec 5048 1 5729
spec 5047 17 20688
spec 20687 69 20689
spec 20679 69 20690
mp 453 20691 5729
spec 107 69 5729
mp 20672 20692 20693
mp 20638 20668 20694
= 20665 5050
= 20629 1
imp 20697 20648
spec 125 20665 5729
spec 20698 5050 20699
+ 20598 17
= 1 20490
= 20490 1
* 17 18259
* 127 18501
= 20705 1
+ 17 20598
spec 11253 20598 11254
* 17 51
+ 20709 69
+ 20199 378
= 20711 1
= 20629 128
refl 20665
law 20714
subst 20713 69 20598 20604 20715
+ 1 378
= 20711 20717
spec 53 17 5729
refl 20710
law 20720
subst 20718 20709 17 20719 20721
subst 20712 20665 20707 20716 20722
* 127 246
+ 20199 268
= 20724 20725
* 142 8
+ 3092 1806
= 20727 20728
all 20729
spec 74 17 5729
spec 20730 51 20731
spec 20726 5 20732
subst 20706 20710 20707 20723 20733
subst 20706 20707 20701 20708 20734
= 20490 268
refl 5050
law 20737
subst 20736 6 18259 19190 20738
subst 20703 20704 20701 20735 20739
subst 20702 5050 20701 20740 20738
subst 20697 20707 20701 20708 20716
subst 20697 20701 5050 20741 20742
mp 20696 20700 20743
mp 20634 20695 20744
mp 20570 20628 20745
intro 20746
mp 2963 5729 5729
intro 20748
intro 20749
mp 2965 5729 20750
intro 20751
dne 20752
mp 2963 20747 20753
intro 20754
mp 453 5729 5729
intro 20756
intro 20757
mp 2965 5729 20758
intro 20759
dne 20760
mp 453 20755 20761
intro 20762
mp 2966 20763 5729
mp 20499 5729 20764
intro 20765
gen 20766
mp 2968 20563 20767
intro 20768
dne 20769
intro 20770
intro 20771
gen 20772
gen 20773
gen 20774
mp 5059 20556 20775
intro 20776
+ 591 17
+ 20778 1
= 20779 150
imp 20780 89
all 20781
imp 20782 89
= 5039 20778
imp 20784 89
all 20785
imp 20786 89
s 1231
+ 20788 1
+ 593 127
= 20789 20790
imp 20791 89
all 20792
imp 20793 89
+ 20790 1
= 20795 5
imp 20796 89
all 20797
imp 20798 89
= 20789 5
imp 20800 89
all 20801
imp 20802 89
imp 20799 20803
imp 20794 20804
+ 2030 1
= 20806 17
imp 20807 89
all 20808
imp 20809 89
= 20806 5
imp 20811 89
all 20812
imp 20813 89
imp 123 20814
imp 20810 20815
all 20816
+ 313 5
s 150
spec 140 20819 5729
spec 20817 20818 20820
spec 20805 25 20821
= 20819 20818
= 5038 1
imp 20824 20803
spec 125 20819 5729
spec 20825 20818 20826
= 1 20778
s 143
= 592 20829
spec 11 127 5729
spec 20830 5 20831
refl 20818
law 20833
subst 20828 20818 20819 20832 20834
mp 20823 20827 20835
mp 20787 20822 20836
= 20795 20673
imp 20838 89
all 20839
imp 20840 89
imp 136 20841
imp 2554 20842
+ 903 17
+ 20844 1
= 20845 505
imp 20846 89
all 20847
imp 20848 89
imp 123 20849
imp 6789 20850
all 20851
= 1077 127
imp 20853 89
all 20854
imp 20855 89
= 18977 150
imp 20857 89
all 20858
imp 20859 89
imp 123 20860
imp 20856 20861
all 20862
all 20863
spec 159 313 5729
spec 20864 17 20865
spec 20852 5 20866
spec 20843 1 20867
mp 1359 20868 5729
mp 123 20869 5729
mp 20783 20837 20870
intro 20871
intro 20872
gen 20873
gen 20874
gen 20875
gen 20876
mp 5049 20777 20877
intro 20878
imp 2988 89
all 20880
imp 1360 3804
= 2995 394
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
imp 409 20887
imp 20888 89
imp 255 20889
imp 20890 89
imp 20882 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
spec 3010 17 5729
spec 20896 5 20897
spec 3157 1 5729
= 20408 394
imp 20900 89
imp 3195 20901
imp 20902 89
imp 20903 89
all 20904
imp 20905 89
imp 389 20906
imp 20907 89
imp 2205 20908
imp 20909 89
imp 1847 3804
+ 1806 5
= 20912 394
imp 20913 89
all 20914
imp 20915 89
imp 20916 89
imp 3154 20917
imp 20918 89
imp 389 20919
imp 20920 89
imp 20911 20921
imp 20922 89
imp 20923 3156
imp 20910 20924
= 19625 542
imp 20926 89
imp 19904 20927
imp 20928 89
imp 20929 89
all 20930
imp 20931 89
imp 12064 20932
imp 20933 89
imp 2365 20934
imp 20935 89
imp 1082 4229
+ 2146 5
= 20938 542
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
imp 3195 20943
imp 20944 89
imp 12064 20945
imp 20946 89
imp 20937 20947
imp 20948 89
imp 20949 3197
imp 20936 20950
all 20951
= 3155 549
imp 20953 89
imp 3154 20954
imp 20955 89
imp 20956 89
all 20957
imp 20958 89
imp 523 20959
imp 20960 89
imp 1763 20961
imp 20962 89
imp 1762 3673
= 2977 549
imp 20965 89
all 20966
imp 20967 89
imp 20968 89
imp 453 20969
imp 20970 89
imp 523 20971
imp 20972 89
imp 20964 20973
imp 20974 89
imp 20975 19073
imp 20963 20976
all 20977
all 20978
spec 3224 127 5729
spec 20979 17 20980
spec 20952 5 20981
spec 20925 1 20982
mp 3166 20983 5729
mp 2988 20984 5729
mp 2963 20899 20985
intro 20986
mp 20399 5729 20987
intro 20988
gen 20989
mp 20881 20898 20990
intro 20991
dne 20992
intro 20993
gen 20994
gen 20995
gen 20996
mp 5037 20879 20997
intro 20998
imp 3400 3804
+ 2347 5
= 21001 394
imp 21002 89
all 21003
imp 21004 89
imp 21005 89
imp 19904 21006
imp 21007 89
imp 12506 21008
imp 21009 89
imp 21000 21010
imp 21011 89
imp 21012 89
all 21013
imp 1360 4229
= 2995 542
imp 21016 89
all 21017
imp 21018 89
imp 21019 89
imp 409 21020
imp 21021 89
imp 255 21022
imp 21023 89
imp 21015 21024
imp 21025 89
imp 21026 89
all 21027
imp 21028 89
spec 3010 127 5729
spec 21029 142 21030
= 17 11216
* 1138 1090
= 184 21033
imp 21034 89
all 21035
imp 21036 89
imp 21037 831
all 21038
all 21039
* 1090 720
s 21041
* 21042 5
s 21043
= 695 21044
imp 21045 89
all 21046
imp 21047 89
* 1 21044
+ 21049 127
= 17 21050
imp 21051 89
all 21052
imp 21053 89
imp 21054 89
imp 21048 21055
imp 21056 89
imp 21057 89
imp 21040 21058
imp 21059 89
imp 21060 89
imp 807 21061
imp 21062 89
imp 21063 89
all 21064
imp 21065 89
imp 21066 89
all 21067
imp 21068 89
imp 6488 4019
imp 21070 89
imp 21071 89
all 21072
imp 21073 89
imp 3580 6503
imp 6497 21075
imp 21076 89
imp 21074 21077
imp 21078 89
imp 21079 89
imp 4017 21080
imp 21081 89
imp 21082 89
imp 6458 21083
imp 21084 89
imp 21085 89
all 21086
imp 21087 89
imp 6452 21088
imp 21089 6521
imp 21090 89
imp 21091 89
imp 21069 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
all 21098
* 1101 1233
= 184 21100
imp 21101 89
all 21102
imp 21103 89
imp 21104 831
all 21105
all 21106
* 1233 853
s 21108
* 21109 5
s 21110
= 695 21111
imp 21112 89
all 21113
imp 21114 89
* 1 21111
+ 21116 127
= 17 21117
imp 21118 89
all 21119
imp 21120 89
imp 21121 89
imp 21115 21122
imp 21123 89
imp 21124 89
imp 21107 21125
imp 21126 89
imp 21127 89
imp 807 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 21136 4042
imp 21137 89
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
all 21142
imp 21143 89
spec 4059 2026 5729
spec 21144 394 21145
+ 17 142
= 127 21147
imp 6457 1082
imp 1272 6474
all 21150
all 21151
imp 21152 4217
imp 21153 89
imp 21154 89
imp 807 21155
imp 21156 89
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
all 21161
imp 21162 89
imp 21163 4019
imp 21164 89
imp 21165 89
all 21166
imp 21167 89
imp 21168 21077
imp 21169 89
imp 21170 89
imp 4237 21171
imp 21172 89
imp 21173 89
imp 21149 21174
imp 21175 89
imp 21176 89
all 21177
imp 21178 89
imp 6452 21179
imp 6519 1847
imp 21181 89
imp 21180 21182
imp 21183 89
imp 21184 89
imp 4228 21185
imp 21186 89
imp 21187 89
all 21188
imp 21189 89
imp 21136 15523
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
imp 5299 15548
imp 21196 89
imp 21197 89
all 21198
imp 21199 89
imp 21200 16592
imp 21195 21201
* 1130 1138
= 184 21203
imp 21204 89
all 21205
imp 21206 89
imp 21207 831
all 21208
all 21209
s 21033
* 21211 5
s 21212
= 695 21213
imp 21214 89
all 21215
imp 21216 89
* 1 21213
+ 21218 127
= 17 21219
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
imp 21217 21224
imp 21225 89
imp 21226 89
imp 21210 21227
imp 21228 89
imp 21229 89
imp 807 21230
imp 21231 89
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
all 21236
imp 21237 89
imp 21238 5429
imp 21239 89
imp 21240 89
all 21241
imp 21242 89
imp 16363 5471
imp 21244 89
imp 21245 89
all 21246
imp 21247 89
imp 21248 16370
imp 21243 21249
all 21250
* 1092 720
= 184 21252
imp 21253 89
all 21254
imp 21255 89
imp 21256 831
all 21257
all 21258
* 1101 542
s 21260
* 21261 5
s 21262
= 695 21263
imp 21264 89
all 21265
imp 21266 89
* 1 21263
+ 21268 127
= 17 21269
imp 21270 89
all 21271
imp 21272 89
imp 21273 89
imp 21267 21274
imp 21275 89
imp 21276 89
imp 21259 21277
imp 21278 89
imp 21279 89
imp 807 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
all 21286
imp 21287 89
imp 7253 1847
imp 1511 7271
all 21290
all 21291
imp 21292 2167
imp 21293 89
imp 21294 89
imp 807 21295
imp 21296 89
imp 21297 89
all 21298
imp 21299 89
imp 21300 89
all 21301
imp 21302 89
imp 21303 4019
imp 21304 89
imp 21305 89
all 21306
imp 21307 89
imp 3580 7300
imp 7294 21309
imp 21310 89
imp 21308 21311
imp 21312 89
imp 21313 89
imp 4141 21314
imp 21315 89
imp 21316 89
imp 21289 21317
imp 21318 89
imp 21319 89
all 21320
imp 21321 89
imp 7248 21322
imp 7316 1762
imp 21324 89
imp 21323 21325
imp 21326 89
imp 21327 89
imp 21288 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
imp 7285 4019
imp 21334 89
imp 21335 89
all 21336
imp 21337 89
imp 21338 21311
imp 21339 89
imp 21340 89
imp 4017 21341
imp 21342 89
imp 21343 89
imp 7254 21344
imp 21345 89
imp 21346 89
all 21347
imp 21348 89
imp 7248 21349
imp 21350 7318
imp 21351 89
imp 21352 89
imp 1200 21353
imp 21354 89
imp 21355 89
all 21356
imp 21357 89
imp 21358 4992
imp 21333 21359
all 21360
all 21361
spec 4998 542 5729
mp 3399 21363 5729
spec 21362 142 21364
spec 21251 1 21365
spec 21202 17 21366
mp 21097 21367 5729
mp 21190 21368 5729
+ 21033 549
= 184 21370
imp 21371 89
all 21372
imp 21373 89
imp 21374 831
all 21375
all 21376
+ 21041 394
s 21378
* 21379 5
s 21380
= 695 21381
imp 21382 89
all 21383
imp 21384 89
* 1 21381
+ 21386 127
= 17 21387
imp 21388 89
all 21389
imp 21390 89
imp 21391 89
imp 21385 21392
imp 21393 89
imp 21394 89
imp 21377 21395
imp 21396 89
imp 21397 89
imp 807 21398
imp 21399 89
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
imp 6457 3400
imp 1237 6474
all 21408
all 21409
imp 21410 5288
imp 21411 89
imp 21412 89
imp 807 21413
imp 21414 89
imp 21415 89
all 21416
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
imp 21421 4019
imp 21422 89
imp 21423 89
all 21424
imp 21425 89
imp 21426 21077
imp 21427 89
imp 21428 89
imp 12557 21429
imp 21430 89
imp 21431 89
imp 21407 21432
imp 21433 89
imp 21434 89
all 21435
imp 21436 89
imp 6452 21437
imp 6519 1082
imp 21439 89
imp 21438 21440
imp 21441 89
imp 21442 89
imp 21406 21443
imp 21444 89
imp 21445 89
all 21446
imp 21447 89
+ 21100 720
= 184 21449
imp 21450 89
all 21451
imp 21452 89
imp 21453 831
all 21454
all 21455
+ 21108 542
s 21457
* 21458 5
s 21459
= 695 21460
imp 21461 89
all 21462
imp 21463 89
* 1 21460
+ 21465 127
= 17 21466
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
imp 21464 21471
imp 21472 89
imp 21473 89
imp 21456 21474
imp 21475 89
imp 21476 89
imp 807 21477
imp 21478 89
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
imp 6555 5168
imp 1371 6572
all 21487
all 21488
imp 21489 7398
imp 21490 89
imp 21491 89
imp 807 21492
imp 21493 89
imp 21494 89
all 21495
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
imp 21500 4019
imp 21501 89
imp 21502 89
all 21503
imp 21504 89
imp 21505 15464
imp 21506 89
imp 21507 89
imp 13750 21508
imp 21509 89
imp 21510 89
imp 21486 21511
imp 21512 89
imp 21513 89
all 21514
imp 21515 89
imp 6550 21516
imp 6616 3400
imp 21518 89
imp 21517 21519
imp 21520 89
imp 21521 89
imp 21485 21522
imp 21523 89
imp 21524 89
all 21525
imp 21526 89
imp 21136 15548
imp 21528 89
imp 21529 89
all 21530
imp 21531 89
imp 21532 6388
imp 21527 21533
+ 21203 853
= 184 21535
imp 21536 89
all 21537
imp 21538 89
imp 21539 831
all 21540
all 21541
s 21370
* 21543 5
s 21544
= 695 21545
imp 21546 89
all 21547
imp 21548 89
* 1 21545
+ 21550 127
= 17 21551
imp 21552 89
all 21553
imp 21554 89
imp 21555 89
imp 21549 21556
imp 21557 89
imp 21558 89
imp 21542 21559
imp 21560 89
imp 21561 89
imp 807 21562
imp 21563 89
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
all 21568
imp 21569 89
imp 21570 5429
imp 21571 89
imp 21572 89
all 21573
imp 21574 89
imp 21238 5471
imp 21576 89
imp 21577 89
all 21578
imp 21579 89
imp 21580 119
imp 21575 21581
all 21582
* 1092 1101
+ 21584 720
= 184 21585
imp 21586 89
all 21587
imp 21588 89
imp 21589 831
all 21590
all 21591
+ 21100 542
s 21593
* 21594 5
s 21595
= 695 21596
imp 21597 89
all 21598
imp 21599 89
* 1 21596
+ 21601 127
= 17 21602
imp 21603 89
all 21604
imp 21605 89
imp 21606 89
imp 21600 21607
imp 21608 89
imp 21609 89
imp 21592 21610
imp 21611 89
imp 21612 89
imp 807 21613
imp 21614 89
imp 21615 89
all 21616
imp 21617 89
imp 21618 89
all 21619
imp 21620 89
imp 21621 21328
imp 21622 89
imp 21623 89
all 21624
imp 21625 89
= 184 21584
imp 21627 89
all 21628
imp 21629 89
imp 21630 831
all 21631
all 21632
s 21100
* 21634 5
s 21635
= 695 21636
imp 21637 89
all 21638
imp 21639 89
* 1 21636
+ 21641 127
= 17 21642
imp 21643 89
all 21644
imp 21645 89
imp 21646 89
imp 21640 21647
imp 21648 89
imp 21649 89
imp 21633 21650
imp 21651 89
imp 21652 89
imp 807 21653
imp 21654 89
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
all 21659
imp 21660 89
imp 21661 21353
imp 21662 89
imp 21663 89
all 21664
imp 21665 89
imp 21666 119
imp 21626 21667
all 21668
all 21669
imp 5173 21670
* 5321 853
+ 21672 720
= 184 21673
imp 21674 89
all 21675
imp 21676 89
imp 21677 831
all 21678
all 21679
* 1130 549
+ 21681 542
s 21682
* 21683 5
s 21684
= 695 21685
imp 21686 89
all 21687
imp 21688 89
* 1 21685
+ 21690 127
= 17 21691
imp 21692 89
all 21693
imp 21694 89
imp 21695 89
imp 21689 21696
imp 21697 89
imp 21698 89
imp 21680 21699
imp 21700 89
imp 21701 89
imp 807 21702
imp 21703 89
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
all 21708
imp 21709 89
imp 7454 1847
imp 1511 7472
all 21712
all 21713
imp 21714 2167
imp 21715 89
imp 21716 89
imp 807 21717
imp 21718 89
imp 21719 89
all 21720
imp 21721 89
imp 21722 89
all 21723
imp 21724 89
imp 21725 4019
imp 21726 89
imp 21727 89
all 21728
imp 21729 89
imp 3580 7501
imp 7495 21731
imp 21732 89
imp 21730 21733
imp 21734 89
imp 21735 89
imp 4141 21736
imp 21737 89
imp 21738 89
imp 21711 21739
imp 21740 89
imp 21741 89
all 21742
imp 21743 89
imp 7449 21744
imp 7517 1762
imp 21746 89
imp 21745 21747
imp 21748 89
imp 21749 89
imp 21710 21750
imp 21751 89
imp 21752 89
all 21753
imp 21754 89
= 184 21672
imp 21756 89
all 21757
imp 21758 89
imp 21759 831
all 21760
all 21761
s 21681
* 21763 5
s 21764
= 695 21765
imp 21766 89
all 21767
imp 21768 89
* 1 21765
+ 21770 127
= 17 21771
imp 21772 89
all 21773
imp 21774 89
imp 21775 89
imp 21769 21776
imp 21777 89
imp 21778 89
imp 21762 21779
imp 21780 89
imp 21781 89
imp 807 21782
imp 21783 89
imp 21784 89
all 21785
imp 21786 89
imp 21787 89
all 21788
imp 21789 89
imp 7486 4019
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
imp 21795 21733
imp 21796 89
imp 21797 89
imp 4017 21798
imp 21799 89
imp 21800 89
imp 7455 21801
imp 21802 89
imp 21803 89
all 21804
imp 21805 89
imp 7449 21806
imp 21807 7519
imp 21808 89
imp 21809 89
imp 21790 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
imp 21815 119
imp 21755 21816
all 21817
all 21818
imp 19012 21819
all 21820
spec 4549 542 5729
spec 21821 142 21822
spec 21671 5 21823
+ 3446 17
= 21825 542
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
imp 1002 21830
= 5 394
imp 5168 21832
imp 21831 89
imp 5167 21834
imp 21835 89
imp 21833 21836
mp 21835 5729 5729
intro 21838
intro 21839
mp 21837 5729 21840
intro 21841
dne 21842
mp 5167 21843 7871
mp 1002 5729 5729
intro 21845
intro 21846
mp 21831 21844 21847
intro 21848
dne 21849
mp 1002 21824 21850
spec 21583 127 21851
spec 21534 1 21852
imp 902 21522
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
= 1 20164
imp 21837 89
imp 5168 1082
= 20159 542
imp 21862 89
imp 5173 21863
imp 21864 89
imp 21865 89
all 21866
imp 21867 89
imp 5167 21868
imp 21869 89
imp 21861 21870
imp 21871 89
imp 6638 3400
* 720 542
+ 21874 1
= 21875 549
imp 21876 89
imp 19012 21877
imp 21878 89
imp 21879 89
all 21880
imp 21881 89
imp 19007 21882
imp 21883 89
imp 21873 21884
imp 21885 89
imp 6638 3673
+ 5534 5
= 21888 549
imp 21889 89
all 21890
imp 21891 89
imp 21892 89
imp 5173 21893
imp 21894 89
imp 19007 21895
imp 21896 89
imp 21887 21897
imp 21898 89
imp 21899 21862
imp 21886 21900
imp 7322 3393
+ 6498 5
= 21903 720
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
imp 19012 21908
imp 21909 89
imp 10197 21910
imp 21911 89
imp 21902 21912
imp 21913 89
imp 21914 19280
imp 19307 21915
all 21916
imp 1762 6446
= 2977 853
imp 21919 89
all 21920
imp 21921 89
imp 21922 89
imp 453 21923
imp 21924 89
imp 523 21925
imp 21926 89
imp 21918 21927
imp 21928 89
= 2962 720
imp 21929 21930
imp 19332 21931
all 21932
all 21933
spec 3224 394 5729
spec 21934 542 21935
spec 21917 142 21936
spec 21901 5 21937
mp 21872 21938 5729
mp 21860 21939 5729
refl 20150
law 21941
subst 21859 20150 394 21940 21942
subst 21858 394 20150 21943 5729
mp 21448 21853 21944
mp 21097 21945 5729
subst 6388 1 21147 21369 21946
mp 21148 5729 21947
intro 21948
gen 21949
mp 21099 21146 21950
intro 21951
dne 21952
mp 21032 5729 21953
intro 21954
gen 21955
mp 21014 21031 21956
intro 21957
dne 21958
intro 21959
intro 21960
gen 21961
gen 21962
intro 21963
intro 21964
gen 21965
gen 21966
gen 21967
mp 5031 20999 21968
intro 21969
* 853 1276
= 184 21971
imp 21972 89
all 21973
imp 21974 89
imp 21975 831
all 21976
all 21977
* 549 903
s 21979
* 21980 5
s 21981
= 695 21982
imp 21983 89
all 21984
imp 21985 89
* 1 21982
+ 21987 127
= 17 21988
imp 21989 89
all 21990
imp 21991 89
imp 21992 89
imp 21986 21993
imp 21994 89
imp 21995 89
imp 21978 21996
imp 21997 89
imp 21998 89
imp 807 21999
imp 22000 89
imp 22001 89
all 22002
imp 22003 89
imp 22004 89
all 22005
imp 22006 89
imp 22007 4339
imp 22008 89
imp 22009 89
all 22010
imp 22011 89
imp 19680 831
all 22013
all 22014
imp 22015 19723
imp 22016 89
imp 22017 89
imp 807 22018
imp 22019 89
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
all 22024
imp 22025 89
imp 22026 4986
imp 22027 89
imp 22028 89
all 22029
imp 22030 89
+ 1 183
= 5 22032
imp 22031 22033
imp 22012 22034
all 22035
all 22036
imp 4996 22037
all 22038
* 720 0
= 184 22040
imp 22041 89
all 22042
imp 22043 89
imp 22044 831
all 22045
all 22046
* 542 0
s 22048
* 22049 5
s 22050
= 695 22051
imp 22052 89
all 22053
imp 22054 89
* 1 22051
+ 22056 127
= 17 22057
imp 22058 89
all 22059
imp 22060 89
imp 22061 89
imp 22055 22062
imp 22063 89
imp 22064 89
imp 22047 22065
imp 22066 89
imp 22067 89
imp 807 22068
imp 22069 89
imp 22070 89
all 22071
imp 22072 89
imp 22073 89
all 22074
imp 22075 89
imp 22076 4166
imp 22077 89
imp 22078 89
all 22079
imp 22080 89
imp 972 4193
imp 22082 89
imp 22083 89
all 22084
imp 22085 89
= 5 18293
imp 22086 22087
imp 22081 22088
all 22089
all 22090
ind 4996
= 1 18295
refl 18293
law 22094
subst 22093 18293 1 18299 22095
imp 972 4166
imp 22097 89
imp 22098 89
all 22099
imp 22100 89
imp 972 4277
imp 22102 89
imp 22103 89
all 22104
imp 22105 89
imp 972 4986
imp 22107 89
imp 22108 89
all 22109
imp 22110 89
imp 22111 3201
imp 22106 22112
imp 972 4477
imp 22114 89
imp 22115 89
all 22116
imp 22117 89
imp 972 4537
imp 22119 89
imp 22120 89
all 22121
imp 22122 89
imp 22123 119
imp 22118 22124
all 22125
imp 22086 119
imp 22101 22127
all 22128
all 22129
spec 4203 0 5729
spec 22130 17 22131
spec 22126 5 22132
spec 22113 1 22133
imp 902 4277
imp 22135 89
imp 22136 89
all 22137
imp 22138 89
* 17 0
mul0 17
law 22141
subst 22139 22140 0 22142 5729
mp 22101 22134 22143
mp 22086 22144 5729
subst 3201 1 18293 22096 22145
intro 22146
intro 22147
gen 22148
gen 22149
mp 22091 22092 22150
imp 4542 89
all 22152
* 1233 1090
= 184 22154
imp 22155 89
all 22156
imp 22157 89
imp 22158 831
all 22159
all 22160
s 4908
* 22162 5
s 22163
= 695 22164
imp 22165 89
all 22166
imp 22167 89
* 1 22164
+ 22169 127
= 17 22170
imp 22171 89
all 22172
imp 22173 89
imp 22174 89
imp 22168 22175
imp 22176 89
imp 22177 89
imp 22161 22178
imp 22179 89
imp 22180 89
imp 807 22181
imp 22182 89
imp 22183 89
all 22184
imp 22185 89
imp 22186 89
all 22187
imp 22188 89
imp 22189 4042
imp 22190 89
imp 22191 89
all 22192
imp 22193 89
imp 22194 89
all 22195
imp 22196 89
spec 4059 378 5729
spec 22197 127 22198
+ 5 313
= 17 22200
imp 5650 4019
imp 22202 89
imp 22203 89
all 22204
imp 22205 89
imp 3580 5539
imp 5533 22207
imp 22208 89
imp 22206 22209
imp 22210 89
imp 22211 89
imp 4017 22212
imp 22213 89
imp 22214 89
imp 5636 22215
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 3399 22220
imp 22221 5672
imp 22222 89
imp 22223 89
imp 4228 22224
imp 22225 89
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
all 22230
imp 5299 4042
imp 22232 89
imp 22233 89
all 22234
imp 22235 89
imp 22236 89
all 22237
imp 22238 89
spec 4059 127 5729
spec 22239 142 22240
+ 17 591
= 127 22242
= 903 0
imp 22244 1360
= 64 1076
imp 22246 89
imp 5524 22247
imp 22248 89
imp 22249 89
all 22250
imp 22251 89
imp 22244 89
imp 22253 5539
imp 5533 22254
imp 22255 89
imp 22252 22256
imp 22257 89
imp 22258 89
imp 22245 22259
imp 22260 89
imp 22261 89
imp 5510 22262
imp 22263 89
imp 22264 89
all 22265
imp 22266 89
imp 3399 22267
imp 22268 5557
imp 22269 89
imp 22270 89
all 22271
= 1076 0
imp 22273 1360
= 64 1276
imp 22275 89
imp 1878 22276
imp 22277 89
imp 22278 89
all 22279
imp 22280 89
imp 22273 89
imp 22282 1895
imp 1889 22283
imp 22284 89
imp 22281 22285
imp 22286 89
imp 22287 89
imp 22274 22288
imp 22289 89
imp 22290 89
imp 1846 22291
imp 22292 89
imp 22293 89
all 22294
imp 22295 89
imp 1841 22296
imp 22297 1913
imp 22298 89
imp 22299 89
all 22300
imp 22301 89
spec 1919 591 5729
spec 22302 394 22303
+ 127 593
= 142 22305
+ 25 51
+ 13 51
+ 142 903
= 22308 22309
+ 5 394
imp 6831 4019
imp 22312 89
imp 22313 89
all 22314
imp 22315 89
imp 22316 21077
imp 22317 89
imp 22318 89
imp 4141 22319
imp 22320 89
imp 22321 89
imp 6817 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 6452 22327
imp 22328 6853
imp 22329 89
imp 22330 89
imp 5299 22331
imp 22332 89
imp 22333 89
all 22334
imp 22335 89
* 1138 1233
= 184 22337
imp 22338 89
all 22339
imp 22340 89
imp 22341 831
all 22342
all 22343
s 4416
* 22345 5
s 22346
= 695 22347
imp 22348 89
all 22349
imp 22350 89
* 1 22347
+ 22352 127
= 17 22353
imp 22354 89
all 22355
imp 22356 89
imp 22357 89
imp 22351 22358
imp 22359 89
imp 22360 89
imp 22344 22361
imp 22362 89
imp 22363 89
imp 807 22364
imp 22365 89
imp 22366 89
all 22367
imp 22368 89
imp 22369 89
all 22370
imp 22371 89
imp 22372 21185
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
* 1101 1138
= 184 22378
imp 22379 89
all 22380
imp 22381 89
imp 22382 831
all 22383
all 22384
s 22154
* 22386 5
s 22387
= 695 22388
imp 22389 89
all 22390
imp 22391 89
* 1 22388
+ 22393 127
= 17 22394
imp 22395 89
all 22396
imp 22397 89
imp 22398 89
imp 22392 22399
imp 22400 89
imp 22401 89
imp 22385 22402
imp 22403 89
imp 22404 89
imp 807 22405
imp 22406 89
imp 22407 89
all 22408
imp 22409 89
imp 22410 89
all 22411
imp 22412 89
imp 6555 3400
imp 1237 6572
all 22415
all 22416
imp 22417 5288
imp 22418 89
imp 22419 89
imp 807 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
all 22426
imp 22427 89
imp 22428 4019
imp 22429 89
imp 22430 89
all 22431
imp 22432 89
imp 22433 15464
imp 22434 89
imp 22435 89
imp 12557 22436
imp 22437 89
imp 22438 89
imp 22414 22439
imp 22440 89
imp 22441 89
all 22442
imp 22443 89
imp 6550 22444
imp 6616 1082
imp 22446 89
imp 22445 22447
imp 22448 89
imp 22449 89
imp 22413 22450
imp 22451 89
imp 22452 89
all 22453
imp 22454 89
imp 16363 15548
imp 22456 89
imp 22457 89
all 22458
imp 22459 89
= 127 16369
imp 22460 22461
imp 22455 22462
* 1130 1101
= 184 22464
imp 22465 89
all 22466
imp 22467 89
imp 22468 831
all 22469
all 22470
s 22337
* 22472 5
s 22473
= 695 22474
imp 22475 89
all 22476
imp 22477 89
* 1 22474
+ 22479 127
= 17 22480
imp 22481 89
all 22482
imp 22483 89
imp 22484 89
imp 22478 22485
imp 22486 89
imp 22487 89
imp 22471 22488
imp 22489 89
imp 22490 89
imp 807 22491
imp 22492 89
imp 22493 89
all 22494
imp 22495 89
imp 22496 89
all 22497
imp 22498 89
imp 22499 5429
imp 22500 89
imp 22501 89
all 22502
imp 22503 89
imp 12100 5471
imp 22505 89
imp 22506 89
all 22507
imp 22508 89
imp 22509 18085
imp 22504 22510
all 22511
spec 22512 17 5729
spec 22463 5 22513
mp 22377 22514 5729
mp 22336 22515 5729
subst 2434 17 22311 22516 9069
+ 17 542
+ 22518 5
+ 22519 51
+ 1 903
= 22520 22521
= 695 2817
imp 22523 89
all 22524
imp 22525 89
+ 2822 127
= 17 22527
imp 22528 89
all 22529
imp 22530 89
imp 22531 89
imp 22526 22532
imp 22533 89
imp 22534 89
imp 2814 22535
imp 22536 89
imp 22537 89
imp 807 22538
imp 22539 89
imp 22540 89
all 22541
imp 22542 89
imp 22543 89
all 22544
imp 22545 89
imp 22546 21443
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
imp 16363 15481
imp 22552 89
imp 22553 89
all 22554
imp 22555 89
= 695 2665
imp 22557 89
all 22558
imp 22559 89
+ 2670 127
= 17 22561
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
imp 22560 22566
imp 22567 89
imp 22568 89
imp 2662 22569
imp 22570 89
imp 22571 89
imp 807 22572
imp 22573 89
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
imp 22580 21522
imp 22581 89
imp 22582 89
all 22583
imp 22584 89
imp 6870 22276
imp 22586 89
imp 22587 89
all 22588
imp 22589 89
imp 22282 6503
imp 6497 22591
imp 22592 89
imp 22590 22593
imp 22594 89
imp 22595 89
imp 22274 22596
imp 22597 89
imp 22598 89
imp 6856 22599
imp 22600 89
imp 22601 89
all 22602
imp 22603 89
imp 6452 22604
imp 22605 6889
imp 22606 89
= 142 25
imp 22607 22608
imp 22585 22609
imp 22556 22610
imp 12100 16009
imp 22612 89
imp 22613 89
all 22614
imp 22615 89
= 695 2732
imp 22617 89
all 22618
imp 22619 89
+ 2737 127
= 17 22621
imp 22622 89
all 22623
imp 22624 89
imp 22625 89
imp 22620 22626
imp 22627 89
imp 22628 89
imp 2729 22629
imp 22630 89
imp 22631 89
imp 807 22632
imp 22633 89
imp 22634 89
all 22635
imp 22636 89
imp 22637 89
all 22638
imp 22639 89
imp 22640 5429
imp 22641 89
imp 22642 89
all 22643
imp 22644 89
= 1276 0
imp 22646 1360
= 64 1241
imp 22648 89
imp 6933 22649
imp 22650 89
imp 22651 89
all 22652
imp 22653 89
imp 22646 89
imp 22655 6600
imp 5303 22656
imp 22657 89
imp 22654 22658
imp 22659 89
imp 22660 89
imp 22647 22661
imp 22662 89
imp 22663 89
imp 6919 22664
imp 22665 89
imp 22666 89
all 22667
imp 22668 89
imp 6550 22669
imp 22670 6952
imp 22671 89
= 5 128
imp 22672 22673
imp 22645 22674
imp 22616 22675
all 22676
imp 7253 1082
imp 7577 4217
imp 22679 89
imp 22680 89
imp 807 22681
imp 22682 89
imp 22683 89
all 22684
imp 22685 89
imp 22686 89
all 22687
imp 22688 89
imp 22689 4019
imp 22690 89
imp 22691 89
all 22692
imp 22693 89
imp 22694 21311
imp 22695 89
imp 22696 89
imp 4237 22697
imp 22698 89
imp 22699 89
imp 22678 22700
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
imp 7248 22705
imp 7316 1847
imp 22707 89
imp 22706 22708
imp 22709 89
imp 22710 89
imp 13831 22711
imp 22712 89
imp 22713 89
all 22714
imp 22715 89
= 695 10507
imp 22717 89
all 22718
imp 22719 89
+ 10512 127
= 17 22721
imp 22722 89
all 22723
imp 22724 89
imp 22725 89
imp 22720 22726
imp 22727 89
imp 22728 89
imp 10504 22729
imp 22730 89
imp 22731 89
imp 807 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 22740 21328
imp 22741 89
imp 22742 89
all 22743
imp 22744 89
= 1241 0
imp 22746 1360
= 64 1375
imp 22748 89
imp 7120 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 22746 89
imp 22755 5366
imp 5360 22756
imp 22757 89
imp 22754 22758
imp 22759 89
imp 22760 89
imp 22747 22761
imp 22762 89
imp 22763 89
imp 7105 22764
imp 22765 89
imp 22766 89
all 22767
imp 22768 89
imp 5314 22769
imp 22770 7142
imp 22771 89
imp 22772 4372
imp 22745 22773
imp 22716 22774
all 22775
all 22776
imp 14000 4277
imp 22778 89
imp 22779 89
all 22780
imp 22781 89
= 695 10603
imp 22783 89
all 22784
imp 22785 89
+ 10608 127
= 17 22787
imp 22788 89
all 22789
imp 22790 89
imp 22791 89
imp 22786 22792
imp 22793 89
imp 22794 89
imp 10600 22795
imp 22796 89
imp 22797 89
imp 807 22798
imp 22799 89
imp 22800 89
all 22801
imp 22802 89
imp 22803 89
all 22804
imp 22805 89
imp 22806 4339
imp 22807 89
imp 22808 89
all 22809
imp 22810 89
= 1375 0
imp 22812 1360
= 64 2569
imp 22814 89
imp 2143 22815
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
imp 22812 89
imp 22821 2151
imp 2113 22822
imp 22823 89
imp 22820 22824
imp 22825 89
imp 22826 89
imp 22813 22827
imp 22828 89
imp 22829 89
imp 3772 22830
imp 22831 89
imp 22832 89
all 22833
imp 22834 89
imp 3810 22835
imp 22836 3814
imp 22837 89
imp 22838 4372
imp 22811 22839
imp 22782 22840
all 22841
all 22842
all 22843
spec 4379 394 5729
spec 22844 542 22845
spec 22777 5 22846
spec 22677 127 22847
spec 22611 1 22848
mp 22336 22849 5729
mp 22551 22850 5729
mp 22270 22851 5729
subst 3804 127 8 22852 9735
= 22520 1
+ 1 22311
+ 51 22855
+ 8 593
+ 18 903
= 1 22858
= 22858 1
+ 13 18737
+ 51 542
+ 8077 22862
= 22863 1
+ 51 22311
+ 1 22865
+ 5 246
= 22867 18531
spec 34 1 5729
spec 33 51 22869
spec 22868 22311 22870
+ 5 18737
+ 1 22872
+ 17 22862
+ 5 22874
= 22875 8
spec 18505 394 18506
refl 22873
law 22878
subst 22876 22872 22865 22877 22879
spec 16691 18737 16693
subst 22864 22873 22866 22880 22881
subst 22864 22866 22856 22871 22882
+ 13 593
+ 8077 903
= 22885 16690
= 1084 16369
spec 15 394 5729
spec 22887 51 22888
+ 542 51
= 1 22890
= 22890 1
s 15637
= 22893 208
add0 394
law 22895
refl 18799
law 22897
subst 22894 15627 394 22896 22898
addS 394 0
law 22900
subst 22892 18799 593 22899 22901
refl 18796
law 22903
subst 22891 18796 593 22902 22904
subst 15768 18796 18737 22889 22905
refl 22884
law 22907
subst 22886 593 18737 22906 22908
= 22858 22521
refl 22857
law 22911
subst 22910 8 13 16705 22912
subst 22860 22884 22861 22909 22913
subst 22860 22861 22856 22883 22914
subst 22859 22857 22856 22915 22912
+ 22855 51
+ 5 22518
+ 22918 51
= 22919 1
+ 22311 51
+ 1 22921
+ 22518 51
+ 5 22923
= 22924 8
= 22923 1
+ 5 18796
+ 17 22890
= 22928 25
refl 22927
law 22930
subst 22929 18796 18737 22889 22931
+ 22518 1
+ 17 1084
= 22933 22934
spec 11270 394 11271
spec 22935 51 22936
subst 22926 22927 22872 22932 22937
subst 22926 22872 22865 22877 22938
refl 22922
law 22940
subst 22925 22921 22865 22939 22941
+ 22918 1
+ 5 22933
= 22943 22944
spec 22 22311 16692
spec 22945 51 22946
subst 22920 22922 22866 22942 22947
subst 22920 22866 22856 22871 22948
= 22520 4774
+ 22311 1
= 22519 1
+ 5 15946
spec 32 394 16654
+ 17 15695
= 22955 25
spec 22887 1 22888
refl 16669
law 22958
subst 22956 2199 15946 22957 22959
spec 22935 1 22936
subst 22952 16669 22953 22960 22961
subst 22952 22953 22855 22954 22962
+ 22951 51
refl 22964
law 22965
subst 22950 22951 22855 22963 22966
subst 22854 22917 22856 22949 22967
subst 22854 22856 22857 22916 22968
subst 22522 8 127 22853 22969
subst 22310 22311 17 22517 22970
* 1138 2569
= 184 22972
imp 22973 89
all 22974
imp 22975 89
imp 22976 831
all 22977
all 22978
s 4784
* 22980 5
s 22981
= 695 22982
imp 22983 89
all 22984
imp 22985 89
* 1 22982
+ 22987 127
= 17 22988
imp 22989 89
all 22990
imp 22991 89
imp 22992 89
imp 22986 22993
imp 22994 89
imp 22995 89
imp 22979 22996
imp 22997 89
imp 22998 89
imp 807 22999
imp 23000 89
imp 23001 89
all 23002
imp 23003 89
imp 23004 89
all 23005
imp 23006 89
imp 6457 5168
imp 1371 6474
all 23009
all 23010
imp 23011 7398
imp 23012 89
imp 23013 89
imp 807 23014
imp 23015 89
imp 23016 89
all 23017
imp 23018 89
imp 23019 89
all 23020
imp 23021 89
imp 23022 4019
imp 23023 89
imp 23024 89
all 23025
imp 23026 89
imp 23027 21077
imp 23028 89
imp 23029 89
imp 13750 23030
imp 23031 89
imp 23032 89
imp 23008 23033
imp 23034 89
imp 23035 89
all 23036
imp 23037 89
imp 6452 23038
imp 6519 3400
imp 23040 89
imp 23039 23041
imp 23042 89
imp 23043 89
imp 23007 23044
imp 23045 89
imp 23046 89
all 23047
imp 23048 89
* 1101 1139
= 184 23050
imp 23051 89
all 23052
imp 23053 89
imp 23054 831
all 23055
all 23056
* 1233 1375
s 23058
* 23059 5
s 23060
= 695 23061
imp 23062 89
all 23063
imp 23064 89
* 1 23061
+ 23066 127
= 17 23067
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
imp 23065 23072
imp 23073 89
imp 23074 89
imp 23057 23075
imp 23076 89
imp 23077 89
imp 807 23078
imp 23079 89
imp 23080 89
all 23081
imp 23082 89
imp 23083 89
all 23084
imp 23085 89
imp 6555 6638
imp 2565 6572
all 23088
all 23089
imp 23090 7752
imp 23091 89
imp 23092 89
imp 807 23093
imp 23094 89
imp 23095 89
all 23096
imp 23097 89
imp 23098 89
all 23099
imp 23100 89
imp 23101 4019
imp 23102 89
imp 23103 89
all 23104
imp 23105 89
imp 23106 15464
imp 23107 89
imp 23108 89
imp 13920 23109
imp 23110 89
imp 23111 89
imp 23087 23112
imp 23113 89
imp 23114 89
all 23115
imp 23116 89
imp 6550 23117
imp 6616 5168
imp 23119 89
imp 23118 23120
imp 23121 89
imp 23122 89
imp 23086 23123
imp 23124 89
imp 23125 89
all 23126
imp 23127 89
+ 128 51
= 394 23129
imp 22607 23130
imp 22455 23131
imp 23128 23132
* 1130 1102
= 184 23134
imp 23135 89
all 23136
imp 23137 89
imp 23138 831
all 23139
all 23140
s 22972
* 23142 5
s 23143
= 695 23144
imp 23145 89
all 23146
imp 23147 89
* 1 23144
+ 23149 127
= 17 23150
imp 23151 89
all 23152
imp 23153 89
imp 23154 89
imp 23148 23155
imp 23156 89
imp 23157 89
imp 23141 23158
imp 23159 89
imp 23160 89
imp 807 23161
imp 23162 89
imp 23163 89
all 23164
imp 23165 89
imp 23166 89
all 23167
imp 23168 89
imp 5319 7322
imp 1360 7322
imp 1134 5337
all 23172
all 23173
imp 23174 9804
imp 23175 89
imp 23176 89
imp 807 23177
imp 23178 89
imp 23179 89
all 23180
imp 23181 89
imp 23182 89
all 23183
imp 23184 89
imp 23185 4019
imp 23186 89
imp 23187 89
all 23188
imp 23189 89
imp 23190 5369
imp 23191 89
imp 23192 89
imp 23171 23193
imp 23194 89
imp 23195 89
imp 23170 23196
imp 23197 89
imp 23198 89
all 23199
imp 23200 89
imp 5314 23201
imp 5382 6638
imp 23203 89
imp 23202 23204
imp 23205 89
imp 23206 89
imp 23169 23207
imp 23208 89
imp 23209 89
all 23210
imp 23211 89
= 542 4897
imp 22672 23213
imp 22504 23214
imp 23212 23215
all 23216
* 1092 7007
= 184 23218
imp 23219 89
all 23220
imp 23221 89
imp 23222 831
all 23223
all 23224
s 23050
* 23226 5
s 23227
= 695 23228
imp 23229 89
all 23230
imp 23231 89
* 1 23228
+ 23233 127
= 17 23234
imp 23235 89
all 23236
imp 23237 89
imp 23238 89
imp 23232 23239
imp 23240 89
imp 23241 89
imp 23225 23242
imp 23243 89
imp 23244 89
imp 807 23245
imp 23246 89
imp 23247 89
all 23248
imp 23249 89
imp 23250 89
all 23251
imp 23252 89
imp 23253 22711
imp 23254 89
imp 23255 89
all 23256
imp 23257 89
* 1092 1130
= 184 23259
imp 23260 89
all 23261
imp 23262 89
imp 23263 831
all 23264
all 23265
s 22378
* 23267 5
s 23268
= 695 23269
imp 23270 89
all 23271
imp 23272 89
* 1 23269
+ 23274 127
= 17 23275
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
imp 23273 23280
imp 23281 89
imp 23282 89
imp 23266 23283
imp 23284 89
imp 23285 89
imp 807 23286
imp 23287 89
imp 23288 89
all 23289
imp 23290 89
imp 23291 89
all 23292
imp 23293 89
imp 23294 21328
imp 23295 89
imp 23296 89
all 23297
imp 23298 89
imp 22772 4898
imp 23299 23300
imp 23258 23301
all 23302
all 23303
* 5321 1241
= 184 23305
imp 23306 89
all 23307
imp 23308 89
imp 23309 831
all 23310
all 23311
* 1130 1076
s 23313
* 23314 5
s 23315
= 695 23316
imp 23317 89
all 23318
imp 23319 89
* 1 23316
+ 23321 127
= 17 23322
imp 23323 89
all 23324
imp 23325 89
imp 23326 89
imp 23320 23327
imp 23328 89
imp 23329 89
imp 23312 23330
imp 23331 89
imp 23332 89
imp 807 23333
imp 23334 89
imp 23335 89
all 23336
imp 23337 89
imp 23338 89
all 23339
imp 23340 89
imp 7454 1082
imp 1272 7472
all 23343
all 23344
imp 23345 4217
imp 23346 89
imp 23347 89
imp 807 23348
imp 23349 89
imp 23350 89
all 23351
imp 23352 89
imp 23353 89
all 23354
imp 23355 89
imp 23356 4019
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
imp 23361 21733
imp 23362 89
imp 23363 89
imp 4237 23364
imp 23365 89
imp 23366 89
imp 23342 23367
imp 23368 89
imp 23369 89
all 23370
imp 23371 89
imp 7449 23372
imp 7517 1847
imp 23374 89
imp 23373 23375
imp 23376 89
imp 23377 89
imp 23341 23378
imp 23379 89
imp 23380 89
all 23381
imp 23382 89
imp 21790 21750
imp 23384 89
imp 23385 89
all 23386
imp 23387 89
imp 7337 4871
imp 23389 89
imp 23390 89
all 23391
imp 23392 89
imp 4877 7300
imp 7294 23394
imp 23395 89
imp 23393 23396
imp 23397 89
imp 23398 89
imp 4869 23399
imp 23400 89
imp 23401 89
imp 7321 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
imp 7248 23407
imp 23408 7362
imp 23409 89
imp 23410 4898
imp 23388 23411
imp 23383 23412
all 23413
all 23414
all 23415
imp 6452 23416
spec 4906 542 5729
spec 23417 394 23418
mp 3399 23419 5729
spec 23304 142 23420
spec 23217 17 23421
spec 23133 1 23422
mp 23049 23423 5729
mp 22377 23424 5729
mp 22270 23425 5729
subst 15653 22307 22305 22971 23426
mp 22306 5729 23427
intro 23428
gen 23429
mp 22272 22304 23430
intro 23431
dne 23432
mp 22243 5729 23433
intro 23434
gen 23435
mp 22231 22241 23436
intro 23437
dne 23438
mp 22201 5729 23439
intro 23440
gen 23441
mp 22153 22199 23442
intro 23443
dne 23444
intro 23445
intro 23446
gen 23447
gen 23448
intro 23449
gen 23450
mp 22039 22151 23451
intro 23452
gen 23453
mp 4999 21970 23454
intro 23455
= 394 208
imp 23457 89
all 23458
spec 367 142 5729
spec 7856 142 7861
mp 7854 23461 7863
mp 2113 5729 5729
intro 23463
intro 23464
mp 4234 5729 23465
intro 23466
dne 23467
mp 2113 23462 23468
mp 12064 23460 23469
+ 18 51
= 127 23471
+ 22337 549
= 184 23473
imp 23474 89
all 23475
imp 23476 89
imp 23477 831
all 23478
all 23479
+ 4416 394
s 23481
* 23482 5
s 23483
= 695 23484
imp 23485 89
all 23486
imp 23487 89
* 1 23484
+ 23489 127
= 17 23490
imp 23491 89
all 23492
imp 23493 89
imp 23494 89
imp 23488 23495
imp 23496 89
imp 23497 89
imp 23480 23498
imp 23499 89
imp 23500 89
imp 807 23501
imp 23502 89
imp 23503 89
all 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
imp 23509 21092
imp 23510 89
imp 23511 89
all 23512
imp 23513 89
imp 23514 89
all 23515
+ 22378 720
= 184 23517
imp 23518 89
all 23519
imp 23520 89
imp 23521 831
all 23522
all 23523
+ 22154 542
s 23525
* 23526 5
s 23527
= 695 23528
imp 23529 89
all 23530
imp 23531 89
* 1 23528
+ 23533 127
= 17 23534
imp 23535 89
all 23536
imp 23537 89
imp 23538 89
imp 23532 23539
imp 23540 89
imp 23541 89
imp 23524 23542
imp 23543 89
imp 23544 89
imp 807 23545
imp 23546 89
imp 23547 89
all 23548
imp 23549 89
imp 23550 89
all 23551
imp 23552 89
imp 23553 4042
imp 23554 89
imp 23555 89
all 23556
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
+ 3502 1
spec 4059 23562 5729
spec 23561 394 23563
+ 3499 51
= 142 23565
= 4792 0
imp 23567 1360
= 64 21971
imp 23569 89
imp 6870 23570
imp 23571 89
imp 23572 89
all 23573
imp 23574 89
imp 23567 89
imp 23576 6503
imp 6497 23577
imp 23578 89
imp 23575 23579
imp 23580 89
imp 23581 89
imp 23568 23582
imp 23583 89
imp 23584 89
imp 6856 23585
imp 23586 89
imp 23587 89
all 23588
imp 23589 89
imp 6452 23590
imp 23591 6889
imp 23592 89
imp 23593 89
all 23594
= 21971 0
imp 23596 1360
= 64 4784
imp 23598 89
imp 1878 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
imp 23596 89
imp 23605 1895
imp 1889 23606
imp 23607 89
imp 23604 23608
imp 23609 89
imp 23610 89
imp 23597 23611
imp 23612 89
imp 23613 89
imp 1846 23614
imp 23615 89
imp 23616 89
all 23617
imp 23618 89
imp 1841 23619
imp 23620 1913
imp 23621 89
imp 23622 89
all 23623
imp 23624 89
* 542 593
spec 1919 23626 5729
spec 23625 542 23627
+ 1598 51
= 394 23629
+ 2758 51
= 13 23631
imp 22413 21522
imp 23633 89
imp 23634 89
all 23635
imp 23636 89
imp 23553 15523
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
+ 22464 853
= 184 23643
imp 23644 89
all 23645
imp 23646 89
imp 23647 831
all 23648
all 23649
s 23473
* 23651 5
s 23652
= 695 23653
imp 23654 89
all 23655
imp 23656 89
* 1 23653
+ 23658 127
= 17 23659
imp 23660 89
all 23661
imp 23662 89
imp 23663 89
imp 23657 23664
imp 23665 89
imp 23666 89
imp 23650 23667
imp 23668 89
imp 23669 89
imp 807 23670
imp 23671 89
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
all 23676
imp 23677 89
imp 23678 5387
imp 23679 89
imp 23680 89
all 23681
imp 23682 89
imp 22499 5471
imp 23684 89
imp 23685 89
all 23686
imp 23687 89
imp 23688 3201
imp 23683 23689
+ 23259 1090
= 184 23691
imp 23692 89
all 23693
imp 23694 89
imp 23695 831
all 23696
all 23697
s 23517
* 23699 5
s 23700
= 695 23701
imp 23702 89
all 23703
imp 23704 89
* 1 23701
+ 23706 127
= 17 23707
imp 23708 89
all 23709
imp 23710 89
imp 23711 89
imp 23705 23712
imp 23713 89
imp 23714 89
imp 23698 23715
imp 23716 89
imp 23717 89
imp 807 23718
imp 23719 89
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
imp 23726 21328
imp 23727 89
imp 23728 89
all 23729
imp 23730 89
imp 23294 21353
imp 23732 89
imp 23733 89
all 23734
imp 23735 89
imp 23736 119
imp 23731 23737
all 23738
= 695 720
imp 23740 89
all 23741
imp 23742 89
* 5321 1092
+ 23744 720
= 184 23745
imp 23746 89
all 23747
imp 23748 89
imp 23749 831
all 23750
all 23751
+ 22464 542
s 23753
* 23754 5
s 23755
= 695 23756
imp 23757 89
all 23758
imp 23759 89
* 1 23756
+ 23761 127
= 17 23762
imp 23763 89
all 23764
imp 23765 89
imp 23766 89
imp 23760 23767
imp 23768 89
imp 23769 89
imp 23752 23770
imp 23771 89
imp 23772 89
imp 807 23773
imp 23774 89
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
all 23779
imp 23780 89
imp 23781 21750
imp 23782 89
imp 23783 89
all 23784
imp 23785 89
= 184 23744
imp 23787 89
all 23788
imp 23789 89
imp 23790 831
all 23791
all 23792
s 22464
* 23794 5
s 23795
= 695 23796
imp 23797 89
all 23798
imp 23799 89
* 1 23796
+ 23801 127
= 17 23802
imp 23803 89
all 23804
imp 23805 89
imp 23806 89
imp 23800 23807
imp 23808 89
imp 23809 89
imp 23793 23810
imp 23811 89
imp 23812 89
imp 807 23813
imp 23814 89
imp 23815 89
all 23816
imp 23817 89
imp 23818 89
all 23819
imp 23820 89
imp 23821 21810
imp 23822 89
imp 23823 89
all 23824
imp 23825 89
imp 23826 119
imp 23786 23827
all 23828
all 23829
imp 19012 23830
* 7255 853
+ 23832 720
= 184 23833
imp 23834 89
all 23835
imp 23836 89
imp 23837 831
all 23838
all 23839
* 1092 549
+ 23841 542
s 23842
* 23843 5
s 23844
= 695 23845
imp 23846 89
all 23847
imp 23848 89
* 1 23845
+ 23850 127
= 17 23851
imp 23852 89
all 23853
imp 23854 89
imp 23855 89
imp 23849 23856
imp 23857 89
imp 23858 89
imp 23840 23859
imp 23860 89
imp 23861 89
imp 807 23862
imp 23863 89
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
all 23868
imp 23869 89
imp 8501 4019
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
imp 3580 7651
imp 7645 23876
imp 23877 89
imp 23875 23878
imp 23879 89
imp 23880 89
imp 4141 23881
imp 23882 89
imp 23883 89
imp 8487 23884
imp 23885 89
imp 23886 89
all 23887
imp 23888 89
imp 7599 23889
imp 23890 8523
imp 23891 89
imp 23892 89
imp 23870 23893
imp 23894 89
imp 23895 89
all 23896
imp 23897 89
= 184 23832
imp 23899 89
all 23900
imp 23901 89
imp 23902 831
all 23903
all 23904
s 23841
* 23906 5
s 23907
= 695 23908
imp 23909 89
all 23910
imp 23911 89
* 1 23908
+ 23913 127
= 17 23914
imp 23915 89
all 23916
imp 23917 89
imp 23918 89
imp 23912 23919
imp 23920 89
imp 23921 89
imp 23905 23922
imp 23923 89
imp 23924 89
imp 807 23925
imp 23926 89
imp 23927 89
all 23928
imp 23929 89
imp 23930 89
all 23931
imp 23932 89
imp 7636 4019
imp 23934 89
imp 23935 89
all 23936
imp 23937 89
imp 23938 23878
imp 23939 89
imp 23940 89
imp 4017 23941
imp 23942 89
imp 23943 89
imp 7605 23944
imp 23945 89
imp 23946 89
all 23947
imp 23948 89
imp 7599 23949
imp 23950 7669
imp 23951 89
imp 23952 89
imp 23933 23953
imp 23954 89
imp 23955 89
all 23956
imp 23957 89
imp 23958 119
imp 23898 23959
all 23960
all 23961
imp 19294 23962
all 23963
spec 4549 549 5729
spec 23964 542 23965
spec 23831 17 23966
subst 6446 549 183 5729 17344
subst 5998 183 549 23968 20246
mp 23743 23967 23969
spec 23739 5 23970
spec 23690 142 23971
mp 23642 23972 5729
mp 23637 23973 5729
subst 1835 5 142 23974 8484
= 2199 23631
imp 22273 1082
imp 21163 22276
imp 23978 89
imp 23979 89
all 23980
imp 23981 89
imp 23982 22593
imp 23983 89
imp 23984 89
imp 23977 23985
imp 23986 89
imp 23987 89
imp 21149 23988
imp 23989 89
imp 23990 89
all 23991
imp 23992 89
imp 23596 1762
imp 6586 23599
imp 23995 89
imp 23996 89
all 23997
imp 23998 89
imp 23605 6600
imp 5303 24000
imp 24001 89
imp 23999 24002
imp 24003 89
imp 24004 89
imp 23994 24005
imp 24006 89
imp 24007 89
imp 6556 24008
imp 24009 89
imp 24010 89
all 24011
imp 24012 89
imp 22669 4775
imp 24013 24014
= 4784 0
imp 24016 1762
= 64 23058
imp 24018 89
imp 5449 24019
imp 24020 89
imp 24021 89
all 24022
imp 24023 89
imp 24016 89
imp 24025 5366
imp 5360 24026
imp 24027 89
imp 24024 24028
imp 24029 89
imp 24030 89
imp 24017 24031
imp 24032 89
imp 24033 89
imp 5435 24034
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
imp 22769 4775
imp 24039 24040
all 24041
* 1233 127
= 24043 0
imp 24044 1762
* 1138 142
= 64 24046
imp 24047 89
imp 7285 24048
imp 24049 89
imp 24050 89
all 24051
imp 24052 89
imp 24044 89
imp 24054 7300
imp 7294 24055
imp 24056 89
imp 24053 24057
imp 24058 89
imp 24059 89
imp 24045 24060
imp 24061 89
imp 24062 89
imp 7254 24063
imp 24064 89
imp 24065 89
all 24066
imp 24067 89
imp 7337 1880
imp 24069 89
imp 24070 89
all 24071
imp 24072 89
imp 24073 7303
imp 24074 89
imp 24075 89
imp 1848 24076
imp 24077 89
imp 24078 89
imp 7321 24079
imp 24080 89
imp 24081 89
all 24082
imp 24083 89
imp 24084 4775
imp 24068 24085
all 24086
all 24087
imp 207 24088
imp 6497 24089
spec 4782 549 5729
spec 24090 903 24091
mp 5533 5729 5729
intro 24093
intro 24094
mp 6451 5729 24095
intro 24096
dne 24097
mp 5533 24092 24098
= 0 903
= 246 1076
imp 24101 89
all 24102
imp 24103 89
spec 9622 903 9623
spec 250 542 5729
mp 24104 24105 24106
= 1 1076
refl 903
law 24109
subst 24108 903 0 5729 24110
mp 24100 24107 24111
intro 24112
mp 22253 24099 24113
spec 24042 1 24114
spec 24015 127 24115
mp 23591 5729 5729
intro 24117
intro 24118
mp 23592 5729 24119
intro 24120
dne 24121
mp 6452 24122 5729
mp 23590 24116 24123
imp 6452 23993
imp 24125 21182
mp 24125 5729 5729
intro 24127
intro 24128
mp 24126 5729 24129
intro 24130
dne 24131
mp 6452 24132 5729
mp 23993 24124 24133
subst 779 1 18510 24134 6270
+ 394 18773
= 24136 1
= 1 23631
= 23631 1
= 23631 4774
refl 23629
law 24141
subst 24140 1598 15845 15949 24142
subst 24139 18821 18730 18850 24143
subst 24138 23629 18730 24144 24142
= 24136 2199
+ 142 18510
refl 24147
law 24148
subst 24146 18510 18735 18772 24149
subst 24137 18740 18730 18757 24150
subst 24137 18730 23629 24145 24151
subst 23976 18510 1 24135 24152
subst 23632 142 5 23975 24153
+ 4425 127
s 24155
= 24156 0
imp 24157 1360
+ 4908 142
s 24159
= 64 24160
imp 24161 89
imp 6870 24162
imp 24163 89
imp 24164 89
all 24165
imp 24166 89
imp 24157 89
imp 24168 6503
imp 6497 24169
imp 24170 89
imp 24167 24171
imp 24172 89
imp 24173 89
imp 24158 24174
imp 24175 89
imp 24176 89
imp 6856 24177
imp 24178 89
imp 24179 89
all 24180
imp 24181 89
imp 6452 24182
imp 24183 6889
imp 24184 89
= 184 23699
imp 24186 89
all 24187
imp 24188 89
imp 24189 831
all 24190
all 24191
s 23526
* 24193 5
s 24194
= 695 24195
imp 24196 89
all 24197
imp 24198 89
* 1 24195
+ 24200 127
= 17 24201
imp 24202 89
all 24203
imp 24204 89
imp 24205 89
imp 24199 24206
imp 24207 89
imp 24208 89
imp 24192 24209
imp 24210 89
imp 24211 89
imp 807 24212
imp 24213 89
imp 24214 89
all 24215
imp 24216 89
imp 24217 89
all 24218
imp 24219 89
imp 24220 23123
imp 24221 89
imp 24222 89
all 24223
imp 24224 89
s 23643
= 184 24226
imp 24227 89
all 24228
imp 24229 89
imp 24230 831
all 24231
all 24232
s 23651
* 24234 5
s 24235
= 695 24236
imp 24237 89
all 24238
imp 24239 89
* 1 24236
+ 24241 127
= 17 24242
imp 24243 89
all 24244
imp 24245 89
imp 24246 89
imp 24240 24247
imp 24248 89
imp 24249 89
imp 24233 24250
imp 24251 89
imp 24252 89
imp 807 24253
imp 24254 89
imp 24255 89
all 24256
imp 24257 89
imp 24258 89
all 24259
imp 24260 89
imp 24261 23207
imp 24262 89
imp 24263 89
all 24264
imp 24265 89
= 24160 0
imp 24267 1360
= 64 23482
imp 24269 89
imp 6933 24270
imp 24271 89
imp 24272 89
all 24273
imp 24274 89
imp 24267 89
imp 24276 6600
imp 5303 24277
imp 24278 89
imp 24275 24279
imp 24280 89
imp 24281 89
imp 24268 24282
imp 24283 89
imp 24284 89
imp 6919 24285
imp 24286 89
imp 24287 89
all 24288
imp 24289 89
imp 6550 24290
imp 24291 6952
imp 24292 89
= 542 25
imp 24293 24294
imp 24266 24295
imp 23683 24296
imp 7253 3400
imp 1237 7271
all 24299
all 24300
imp 24301 5288
imp 24302 89
imp 24303 89
imp 807 24304
imp 24305 89
imp 24306 89
all 24307
imp 24308 89
imp 24309 89
all 24310
imp 24311 89
imp 24312 4019
imp 24313 89
imp 24314 89
all 24315
imp 24316 89
imp 24317 21311
imp 24318 89
imp 24319 89
imp 12557 24320
imp 24321 89
imp 24322 89
imp 24298 24323
imp 24324 89
imp 24325 89
all 24326
imp 24327 89
imp 7248 24328
imp 7316 1082
imp 24330 89
imp 24329 24331
imp 24332 89
imp 24333 89
imp 23726 24334
imp 24335 89
imp 24336 89
all 24337
imp 24338 89
s 23691
= 184 24340
imp 24341 89
all 24342
imp 24343 89
imp 24344 831
all 24345
all 24346
s 23699
* 24348 5
s 24349
= 695 24350
imp 24351 89
all 24352
imp 24353 89
* 1 24350
+ 24355 127
= 17 24356
imp 24357 89
all 24358
imp 24359 89
imp 24360 89
imp 24354 24361
imp 24362 89
imp 24363 89
imp 24347 24364
imp 24365 89
imp 24366 89
imp 807 24367
imp 24368 89
imp 24369 89
all 24370
imp 24371 89
imp 24372 89
all 24373
imp 24374 89
imp 24375 21328
imp 24376 89
imp 24377 89
all 24378
imp 24379 89
= 23482 0
imp 24381 1360
= 64 23526
imp 24383 89
imp 7120 24384
imp 24385 89
imp 24386 89
all 24387
imp 24388 89
imp 24381 89
imp 24390 5366
imp 5360 24391
imp 24392 89
imp 24389 24393
imp 24394 89
imp 24395 89
imp 24382 24396
imp 24397 89
imp 24398 89
imp 7105 24399
imp 24400 89
imp 24401 89
all 24402
imp 24403 89
imp 5314 24404
imp 24405 7142
imp 24406 89
imp 24407 22673
imp 24380 24408
imp 24339 24409
all 24410
+ 23744 1233
= 184 24412
imp 24413 89
all 24414
imp 24415 89
imp 24416 831
all 24417
all 24418
* 24226 5
s 24420
= 695 24421
imp 24422 89
all 24423
imp 24424 89
* 1 24421
+ 24426 127
= 17 24427
imp 24428 89
all 24429
imp 24430 89
imp 24431 89
imp 24425 24432
imp 24433 89
imp 24434 89
imp 24419 24435
imp 24436 89
imp 24437 89
imp 807 24438
imp 24439 89
imp 24440 89
all 24441
imp 24442 89
imp 24443 89
all 24444
imp 24445 89
imp 24446 23378
imp 24447 89
imp 24448 89
all 24449
imp 24450 89
s 24412
= 184 24452
imp 24453 89
all 24454
imp 24455 89
imp 24456 831
all 24457
all 24458
s 24226
* 24460 5
s 24461
= 695 24462
imp 24463 89
all 24464
imp 24465 89
* 1 24462
+ 24467 127
= 17 24468
imp 24469 89
all 24470
imp 24471 89
imp 24472 89
imp 24466 24473
imp 24474 89
imp 24475 89
imp 24459 24476
imp 24477 89
imp 24478 89
imp 807 24479
imp 24480 89
imp 24481 89
all 24482
imp 24483 89
imp 24484 89
all 24485
imp 24486 89
imp 24487 21750
imp 24488 89
imp 24489 89
all 24490
imp 24491 89
= 23526 0
imp 24493 1360
= 64 23651
imp 24495 89
imp 7337 24496
imp 24497 89
imp 24498 89
all 24499
imp 24500 89
imp 24493 89
imp 24502 7300
imp 7294 24503
imp 24504 89
imp 24501 24505
imp 24506 89
imp 24507 89
imp 24494 24508
imp 24509 89
imp 24510 89
imp 7321 24511
imp 24512 89
imp 24513 89
all 24514
imp 24515 89
imp 7248 24516
imp 24517 7362
imp 24518 89
imp 24519 4372
imp 24492 24520
imp 24451 24521
all 24522
all 24523
* 7255 5321
+ 24525 1138
= 184 24526
imp 24527 89
all 24528
imp 24529 89
imp 24530 831
all 24531
all 24532
* 24340 5
s 24534
= 695 24535
imp 24536 89
all 24537
imp 24538 89
* 1 24535
+ 24540 127
= 17 24541
imp 24542 89
all 24543
imp 24544 89
imp 24545 89
imp 24539 24546
imp 24547 89
imp 24548 89
imp 24533 24549
imp 24550 89
imp 24551 89
imp 807 24552
imp 24553 89
imp 24554 89
all 24555
imp 24556 89
imp 24557 89
all 24558
imp 24559 89
imp 24560 4277
imp 24561 89
imp 24562 89
all 24563
imp 24564 89
s 24526
= 184 24566
imp 24567 89
all 24568
imp 24569 89
imp 24570 831
all 24571
all 24572
s 24340
* 24574 5
s 24575
= 695 24576
imp 24577 89
all 24578
imp 24579 89
* 1 24576
+ 24581 127
= 17 24582
imp 24583 89
all 24584
imp 24585 89
imp 24586 89
imp 24580 24587
imp 24588 89
imp 24589 89
imp 24573 24590
imp 24591 89
imp 24592 89
imp 807 24593
imp 24594 89
imp 24595 89
all 24596
imp 24597 89
imp 24598 89
all 24599
imp 24600 89
imp 24601 4339
imp 24602 89
imp 24603 89
all 24604
imp 24605 89
= 23651 0
imp 24607 1360
= 64 23699
imp 24609 89
imp 2143 24610
imp 24611 89
imp 24612 89
all 24613
imp 24614 89
imp 24607 89
imp 24616 2151
imp 2113 24617
imp 24618 89
imp 24615 24619
imp 24620 89
imp 24621 89
imp 24608 24622
imp 24623 89
imp 24624 89
imp 3772 24625
imp 24626 89
imp 24627 89
all 24628
imp 24629 89
imp 3810 24630
imp 24631 3814
imp 24632 89
imp 24633 4372
imp 24606 24634
imp 24565 24635
all 24636
all 24637
all 24638
+ 4916 17
spec 4379 24640 5729
spec 24639 549 24641
spec 24524 5 24642
spec 24411 394 24643
spec 24297 1 24644
mp 23642 24645 5729
imp 902 23207
imp 24647 89
imp 24648 89
all 24649
imp 24650 89
s 24640
= 1 24156
+ 18285 127
s 24654
* 1 1076
= 24655 24656
* 313 549
+ 24658 127
s 24659
= 24660 1
+ 17 18380
+ 51 24662
* 183 903
* 313 1076
= 1 24665
= 24665 1
* 18501 22862
+ 51 549
* 18735 24669
= 24670 1
+ 17 18367
+ 22862 24672
+ 127 18384
+ 24669 24674
= 24675 1
+ 542 24672
+ 51 24677
+ 549 24674
+ 51 24679
= 24680 246
= 24679 1
+ 17 18429
+ 127 18431
= 24684 128
refl 24683
law 24686
subst 24685 18429 18380 18434 24687
+ 549 128
+ 127 3402
= 24689 24690
spec 18402 17 18403
spec 24691 18367 24692
subst 24682 24683 24662 24688 24693
refl 24678
law 24695
subst 24681 24677 24662 24694 24696
+ 24669 1
+ 51 3402
= 24698 24699
spec 18533 542 18534
spec 24700 24672 24701
subst 24676 24678 24663 24697 24702
* 51 22862
* 17 22862
+ 24704 24705
* 51 24669
* 127 24669
+ 24707 24708
= 24709 1
+ 22862 24705
+ 24669 24708
= 24712 24698
= 24708 1
+ 20709 18367
+ 20199 18384
= 24716 19413
refl 24715
law 24718
subst 24717 20709 17 20719 24719
spec 20726 542 20732
subst 24714 24715 24672 24720 24721
refl 24711
law 24723
subst 24713 24705 24672 24722 24724
+ 1 24708
= 24709 24726
= 24707 1
* 51 51
+ 24729 18266
+ 24729 18268
= 24731 1
+ 51 18266
+ 51 18268
= 24734 246
refl 24733
law 24736
subst 24735 18266 542 18272 24737
+ 1 18268
= 24731 24739
spec 56 51 5729
refl 24730
law 24742
subst 24740 24729 51 24741 24743
subst 24732 24733 22862 24738 24744
* 51 246
+ 24729 55
= 24746 24747
* 51 8
+ 793 55
= 24749 24750
all 24751
spec 74 51 5729
spec 24752 51 24753
spec 24748 542 24754
subst 24728 24730 22862 24745 24755
refl 24706
law 24757
subst 24727 24704 22862 24756 24758
subst 24710 24711 24673 24725 24759
* 18735 1
+ 55 268
= 24761 24762
spec 18279 17 18280
spec 24763 22862 24764
subst 24671 24706 24673 24760 24765
subst 24671 24673 24663 24703 24766
* 18501 903
* 18735 1076
= 24769 24761
= 1076 1
spec 18263 51 18264
+ 549 51
= 1 24773
= 24773 1
s 15675
= 24776 208
add0 542
law 24778
refl 22893
law 24780
subst 24777 15637 542 24779 24781
addS 542 0
law 24783
subst 24775 22893 903 24782 24784
refl 22890
law 24786
subst 24774 22890 903 24785 24787
subst 24771 22890 22862 24772 24788
refl 24768
law 24790
subst 24770 903 22862 24789 24791
= 24665 24656
refl 24664
law 24794
subst 24793 183 18501 19237 24795
subst 24667 24768 24668 24792 24796
subst 24667 24668 24663 24767 24797
subst 24666 24664 24663 24798 24795
+ 24662 51
+ 127 18385
+ 24801 51
= 24802 1
+ 51 18380
+ 17 24804
+ 127 246
+ 51 128
= 24806 24807
+ 142 8
+ 5 143
= 24809 24810
all 24811
spec 34 17 5729
spec 24812 51 24813
spec 24808 18380 24814
+ 18380 51
+ 17 24816
+ 18385 51
+ 127 24818
= 24819 128
= 24818 1
+ 18367 22862
+ 18384 246
+ 51 18395
= 24823 24824
spec 19120 51 19121
spec 24825 542 24826
+ 18367 22890
+ 18384 24773
= 24829 18395
refl 24828
law 24831
subst 24830 22890 22862 24772 24832
spec 19134 51 19140
subst 24821 24828 24822 24833 24834
subst 24821 24822 24804 24827 24835
refl 24817
law 24837
subst 24820 24816 24804 24836 24838
+ 24801 1
+ 127 19133
= 24840 24841
+ 20673 1
= 24843 24809
all 24844
spec 23 17 5729
spec 24845 18380 24846
spec 24842 51 24847
subst 24803 24817 24805 24839 24848
subst 24803 24805 24663 24815 24849
s 24662
= 1 24802
+ 24662 0
s 24853
+ 24801 0
s 24855
= 24856 208
add0 24662
law 24858
refl 24854
law 24860
subst 24857 24853 24662 24859 24861
addS 24662 0
law 24863
subst 24803 24854 24851 24862 24864
refl 24800
law 24866
subst 24852 24800 24851 24865 24867
= 24660 208
+ 543 17
= 24659 1
+ 18380 17
+ 18385 127
= 24873 1
+ 18367 22518
+ 18384 128
+ 127 18395
= 24876 24877
spec 19120 17 19121
spec 24878 542 24879
+ 18367 15902
+ 18384 2560
= 24882 18395
spec 18263 17 18264
refl 24881
law 24885
subst 24883 15902 22518 24884 24886
spec 19134 17 19140
subst 24874 24881 24875 24887 24888
subst 24874 24875 24662 24880 24889
= 24659 4702
= 24658 1
* 18501 542
* 18735 549
= 24894 1
+ 18266 18367
+ 18268 18384
= 24897 19413
refl 24896
law 24899
subst 24898 18266 542 18272 24900
spec 24763 542 24764
subst 24895 24896 18429 24901 24902
subst 24895 18429 18380 18434 24903
= 24658 18285
refl 543
law 24906
subst 24905 183 18501 19237 24907
subst 24892 24893 18380 24904 24908
refl 24870
law 24910
subst 24891 543 18380 24909 24911
subst 24871 24872 24662 24890 24912
s 24870
refl 24914
law 24915
subst 24869 24870 24662 24913 24916
subst 24661 24851 24800 24868 24917
subst 24661 24800 24663 24850 24918
subst 24661 24663 24664 24799 24919
subst 24657 183 549 23968 24920
refl 24652
law 24922
subst 24653 24652 21979 24921 24923
subst 24651 21979 24652 24924 5729
mp 24225 24646 24925
subst 15547 21979 24652 24924 5729
mp 24185 24926 24927
subst 6702 8 23629 24154 24928
mp 23630 5729 24929
intro 24930
gen 24931
mp 23595 23628 24932
intro 24933
dne 24934
mp 23566 5729 24935
intro 24936
gen 24937
mp 23516 23564 24938
intro 24939
dne 24940
mp 23472 5729 24941
intro 24942
gen 24943
mp 23459 23470 24944
intro 24945
dne 24946
intro 24947
intro 24948
intro 24949
gen 24950
gen 24951
gen 24952
intro 24953
gen 24954
gen 24955
mp 4907 23456 24956
intro 24957
imp 4718 1864
all 24959
all 24960
= 5575 4723
imp 24962 89
all 24963
imp 24964 89
+ 4728 542
= 17 24966
imp 24967 89
all 24968
imp 24969 89
imp 24970 89
imp 24965 24971
imp 24972 89
imp 24973 89
imp 24961 24974
imp 24975 89
imp 24976 89
imp 807 24977
imp 24978 89
imp 24979 89
all 24980
imp 24981 89
imp 24982 89
all 24983
imp 24984 89
imp 4718 1779
all 24986
all 24987
= 1077 4723
imp 24989 89
all 24990
imp 24991 89
+ 4728 549
= 17 24993
imp 24994 89
all 24995
imp 24996 89
imp 24997 89
imp 24992 24998
imp 24999 89
imp 25000 89
imp 24988 25001
imp 25002 89
imp 25003 89
imp 807 25004
imp 25005 89
imp 25006 89
all 25007
imp 25008 89
imp 25009 89
all 25010
imp 25011 89
imp 2334 3583
imp 25013 89
imp 25014 89
all 25015
imp 25016 89
imp 3551 2391
imp 2345 25018
imp 25019 89
imp 25017 25020
imp 25021 89
imp 25022 89
imp 3581 25023
imp 25024 89
imp 25025 89
imp 2303 25026
imp 25027 89
imp 25028 89
all 25029
imp 25030 89
= 17 4774
imp 2939 25032
imp 25031 25033
imp 25012 25034
imp 4718 2129
all 25036
all 25037
= 6677 4723
imp 25039 89
all 25040
imp 25041 89
+ 4728 720
= 17 25043
imp 25044 89
all 25045
imp 25046 89
imp 25047 89
imp 25042 25048
imp 25049 89
imp 25050 89
imp 25038 25051
imp 25052 89
imp 25053 89
imp 807 25054
imp 25055 89
imp 25056 89
all 25057
imp 25058 89
imp 25059 89
all 25060
imp 25061 89
= 3543 0
imp 25063 1762
= 64 4916
imp 25065 89
imp 3477 25066
imp 25067 89
imp 25068 89
all 25069
imp 25070 89
imp 25063 89
imp 25072 3487
imp 3388 25073
imp 25074 89
imp 25071 25075
imp 25076 89
imp 25077 89
imp 25064 25078
imp 25079 89
imp 25080 89
imp 3463 25081
imp 25082 89
imp 25083 89
all 25084
imp 25085 89
imp 4701 4775
imp 25086 25087
imp 25062 25088
all 25089
imp 4718 2320
all 25091
all 25092
= 1100 4723
imp 25094 89
all 25095
imp 25096 89
+ 4728 394
= 17 25098
imp 25099 89
all 25100
imp 25101 89
imp 25102 89
imp 25097 25103
imp 25104 89
imp 25105 89
imp 25093 25106
imp 25107 89
imp 25108 89
imp 807 25109
imp 25110 89
imp 25111 89
all 25112
imp 25113 89
imp 25114 89
all 25115
imp 25116 89
* 127 542
= 25118 0
imp 25119 1762
* 142 549
= 64 25121
imp 25122 89
imp 5650 25123
imp 25124 89
imp 25125 89
all 25126
imp 25127 89
imp 25119 89
imp 25129 5539
imp 5533 25130
imp 25131 89
imp 25128 25132
imp 25133 89
imp 25134 89
imp 25120 25135
imp 25136 89
imp 25137 89
imp 5636 25138
imp 25139 89
imp 25140 89
all 25141
imp 25142 89
imp 5524 6588
imp 25144 89
imp 25145 89
all 25146
imp 25147 89
imp 6594 5539
imp 5533 25149
imp 25150 89
imp 25148 25151
imp 25152 89
imp 25153 89
imp 5187 25154
imp 25155 89
imp 25156 89
imp 5510 25157
imp 25158 89
imp 25159 89
all 25160
imp 25161 89
imp 25162 4775
imp 25143 25163
imp 25117 25164
all 25165
all 25166
imp 3466 4648
imp 25168 89
imp 25169 89
imp 807 25170
imp 25171 89
imp 25172 89
all 25173
imp 25174 89
imp 25175 89
all 25176
imp 25177 89
= 18384 0
imp 25179 1762
= 64 19115
imp 25181 89
imp 6488 25182
imp 25183 89
imp 25184 89
all 25185
imp 25186 89
imp 25179 89
imp 25188 6503
imp 6497 25189
imp 25190 89
imp 25187 25191
imp 25192 89
imp 25193 89
imp 25180 25194
imp 25195 89
imp 25196 89
imp 6458 25197
imp 25198 89
imp 25199 89
all 25200
imp 25201 89
imp 6870 6641
imp 25203 89
imp 25204 89
all 25205
imp 25206 89
imp 6647 6503
imp 6497 25208
imp 25209 89
imp 25207 25210
imp 25211 89
imp 25212 89
imp 7106 25213
imp 25214 89
imp 25215 89
imp 6856 25216
imp 25217 89
imp 25218 89
all 25219
imp 25220 89
imp 25221 4703
imp 25202 25222
imp 25178 25223
all 25224
all 25225
all 25226
imp 1890 25227
imp 2113 25228
imp 5639 4648
imp 25230 89
imp 25231 89
imp 807 25232
imp 25233 89
imp 25234 89
all 25235
imp 25236 89
imp 25237 89
all 25238
imp 25239 89
imp 6586 4664
imp 25241 89
imp 25242 89
all 25243
imp 25244 89
imp 4670 6600
imp 5303 25246
imp 25247 89
imp 25245 25248
imp 25249 89
imp 25250 89
imp 4661 25251
imp 25252 89
imp 25253 89
imp 6556 25254
imp 25255 89
imp 25256 89
all 25257
imp 25258 89
imp 6933 3605
imp 25260 89
imp 25261 89
all 25262
imp 25263 89
imp 25264 6904
imp 25265 89
imp 25266 89
imp 4685 25267
imp 25268 89
imp 25269 89
imp 6919 25270
imp 25271 89
imp 25272 89
all 25273
imp 25274 89
imp 25275 4703
imp 25259 25276
imp 25240 25277
all 25278
all 25279
all 25280
imp 3580 25281
imp 2345 25282
all 25283
spec 4713 127 5729
spec 25284 17 25285
spec 25229 51 25286
mp 1804 25287 5729
mp 1805 25288 5729
spec 25167 127 25289
spec 25090 5 25290
spec 25035 1 25291
spec 4748 127 5729
mp 24985 25292 25293
mp 4773 25294 5729
mp 4095 25295 5729
intro 25296
intro 25297
gen 25298
gen 25299
intro 25300
intro 25301
gen 25302
gen 25303
mp 4783 24958 25304
intro 25305
imp 4718 1946
all 25307
all 25308
imp 25309 4737
imp 25310 89
imp 25311 89
imp 807 25312
imp 25313 89
imp 25314 89
all 25315
imp 25316 89
imp 25317 89
all 25318
imp 25319 89
spec 56 1 5729
* 127 142
s 25322
+ 25323 1
= 25324 4723
imp 25325 89
all 25326
imp 25327 89
+ 4728 25322
= 17 25329
imp 25330 89
all 25331
imp 25332 89
imp 25333 89
imp 25328 25334
imp 25335 89
imp 25336 89
imp 25309 25337
imp 25338 89
imp 25339 89
imp 807 25340
imp 25341 89
imp 25342 89
all 25343
imp 25344 89
imp 25345 89
all 25346
imp 25347 89
imp 1960 25348
spec 1755 1 5729
spec 1754 0 25350
spec 25349 51 25351
spec 1678 1 5729
mp 1678 25352 25353
subst 25320 55 1 25321 25354
gen 25355
mp 4749 25306 25356
intro 25357
= 17 16250
imp 5509 1847
= 4662 0
imp 25361 1847
imp 1511 5246
all 25363
all 25364
imp 25365 2167
imp 25366 89
imp 25367 89
imp 807 25368
imp 25369 89
imp 25370 89
all 25371
imp 25372 89
imp 25373 89
all 25374
imp 25375 89
* 394 549
= 64 25377
imp 25378 89
imp 25376 25379
imp 25380 89
imp 25381 89
all 25382
imp 25383 89
imp 25361 89
imp 25385 5539
imp 5533 25386
imp 25387 89
imp 25384 25388
imp 25389 89
imp 25390 89
imp 25362 25391
imp 25392 89
imp 25393 89
imp 25360 25394
imp 25395 89
imp 25396 89
all 25397
imp 25398 89
= 25377 0
imp 25400 1360
* 542 720
= 64 25402
imp 25403 89
imp 6870 25404
imp 25405 89
imp 25406 89
all 25407
imp 25408 89
imp 25400 89
imp 25410 6503
imp 6497 25411
imp 25412 89
imp 25409 25413
imp 25414 89
imp 25415 89
imp 25401 25416
imp 25417 89
imp 25418 89
imp 6856 25419
imp 25420 89
imp 25421 89
all 25422
imp 25423 89
= 1 16244
imp 25424 25425
= 16250 0
imp 3406 25427
imp 4660 25427
= 184 13497
imp 25430 89
all 25431
imp 25432 89
imp 25433 3424
all 25434
all 25435
+ 394 720
s 25437
* 25438 5
s 25439
= 695 25440
imp 25441 89
all 25442
imp 25443 89
* 1 25440
+ 25445 127
= 17 25446
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
imp 25444 25451
imp 25452 89
imp 25453 89
imp 25436 25454
imp 25455 89
imp 25456 89
imp 807 25457
imp 25458 89
imp 25459 89
all 25460
imp 25461 89
imp 25462 89
all 25463
imp 25464 89
imp 25465 4664
imp 25466 89
imp 25467 89
all 25468
imp 25469 89
imp 25470 4673
imp 25471 89
imp 25472 89
imp 25429 25473
imp 25474 89
imp 25475 89
imp 25428 25476
imp 25477 89
= 16244 0
imp 5509 25479
imp 25361 25479
= 184 12619
imp 25482 89
all 25483
imp 25484 89
imp 25485 5246
all 25486
all 25487
+ 542 853
s 25489
* 25490 5
s 25491
= 695 25492
imp 25493 89
all 25494
imp 25495 89
* 1 25492
+ 25497 127
= 17 25498
imp 25499 89
all 25500
imp 25501 89
imp 25502 89
imp 25496 25503
imp 25504 89
imp 25505 89
imp 25488 25506
imp 25507 89
imp 25508 89
imp 807 25509
imp 25510 89
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
all 25515
imp 25516 89
imp 25517 25379
imp 25518 89
imp 25519 89
all 25520
imp 25521 89
imp 25522 25388
imp 25523 89
imp 25524 89
imp 25481 25525
imp 25526 89
imp 25527 89
imp 25480 25528
imp 25529 89
= 25402 0
imp 25531 1360
* 549 853
= 64 25533
imp 25534 89
imp 6933 25535
imp 25536 89
imp 25537 89
all 25538
imp 25539 89
imp 25531 89
imp 25541 6600
imp 5303 25542
imp 25543 89
imp 25540 25544
imp 25545 89
imp 25546 89
imp 25532 25547
imp 25548 89
imp 25549 89
imp 6919 25550
imp 25551 89
imp 25552 89
all 25553
imp 25554 89
= 1 16245
imp 25555 25556
all 25557
imp 25530 25558
= 25533 0
imp 25560 1360
= 64 10475
imp 25562 89
imp 7120 25563
imp 25564 89
imp 25565 89
all 25566
imp 25567 89
imp 25560 89
imp 25569 5366
imp 5360 25570
imp 25571 89
imp 25568 25572
imp 25573 89
imp 25574 89
imp 25561 25575
imp 25576 89
imp 25577 89
imp 7105 25578
imp 25579 89
imp 25580 89
all 25581
imp 25582 89
imp 25583 1835
all 25584
imp 25421 25585
all 25586
imp 6933 1795
imp 25588 89
imp 25589 89
all 25590
imp 25591 89
imp 1805 6600
imp 5303 25593
imp 25594 89
imp 25592 25595
imp 25596 89
imp 25597 89
imp 1763 25598
imp 25599 89
imp 25600 89
imp 6919 25601
imp 25602 89
imp 7337 2381
imp 25604 89
imp 25605 89
all 25606
imp 25607 89
imp 2346 7300
imp 7294 25609
imp 25610 89
imp 25608 25611
imp 25612 89
imp 25613 89
imp 2365 25614
imp 25615 89
imp 25616 89
imp 7321 25617
imp 25618 89
imp 25619 89
all 25620
imp 25621 89
imp 25622 1835
all 25623
imp 25603 25624
all 25625
all 25626
spec 2945 542 5729
spec 25627 1726 25628
spec 25587 16250 25629
spec 25559 1 25630
= 5575 1516
imp 25632 89
all 25633
imp 25634 89
+ 1521 542
= 17 25636
imp 25637 89
all 25638
imp 25639 89
imp 25640 89
imp 25635 25641
imp 25642 89
imp 25643 89
imp 2323 25644
imp 25645 89
imp 25646 89
imp 807 25647
imp 25648 89
imp 25649 89
all 25650
imp 25651 89
imp 25652 89
all 25653
imp 25654 89
= 2220 549
imp 25656 89
imp 5650 25657
imp 25658 89
imp 25659 89
all 25660
imp 25661 89
= 5534 17
imp 25663 89
all 25664
imp 25665 89
imp 25666 89
imp 6594 25667
imp 5533 25668
imp 25669 89
imp 25662 25670
imp 25671 89
imp 25672 89
imp 5169 25673
imp 25674 89
imp 25675 89
imp 5636 25676
imp 25677 89
= 18254 0
imp 25679 25479
= 2220 1693
imp 25681 89
imp 25517 25682
imp 25683 89
imp 25684 89
all 25685
imp 25686 89
imp 25679 89
imp 25688 25667
imp 5533 25689
imp 25690 89
imp 25687 25691
imp 25692 89
imp 25693 89
imp 25680 25694
imp 25695 89
imp 25696 89
imp 25480 25697
imp 25698 89
imp 4835 25699
imp 25678 25700
imp 6594 25701
imp 5533 25702
imp 6638 1847
= 1975 720
imp 25705 89
imp 6831 25706
imp 25707 89
imp 25708 89
all 25709
imp 25710 89
= 6498 127
imp 25712 89
all 25713
imp 25714 89
imp 25715 89
imp 6647 25716
imp 6497 25717
imp 25718 89
imp 25711 25719
imp 25720 89
imp 25721 89
imp 25704 25722
imp 25723 89
imp 25724 89
imp 6817 25725
imp 25726 89
imp 6457 4565
= 18285 0
imp 25729 4565
imp 4574 6474
all 25731
all 25732
imp 25733 4595
imp 25734 89
imp 25735 89
imp 807 25736
imp 25737 89
imp 25738 89
all 25739
imp 25740 89
imp 25741 89
all 25742
imp 25743 89
= 1975 1849
imp 25745 89
imp 25744 25746
imp 25747 89
imp 25748 89
all 25749
imp 25750 89
imp 25729 89
imp 25752 25716
imp 6497 25753
imp 25754 89
imp 25751 25755
imp 25756 89
imp 25757 89
imp 25730 25758
imp 25759 89
imp 25760 89
imp 25728 25761
imp 25762 89
imp 6634 25763
imp 25727 25764
imp 6647 25765
imp 6497 25766
all 25767
imp 7322 1082
= 1975 853
imp 25770 89
imp 15456 25771
imp 25772 89
imp 25773 89
all 25774
imp 25775 89
= 6595 127
imp 25777 89
all 25778
imp 25779 89
imp 25780 89
imp 7345 25781
imp 5303 25782
imp 25783 89
imp 25776 25784
imp 25785 89
imp 25786 89
imp 25769 25787
imp 25788 89
imp 25789 89
imp 15442 25790
imp 25791 89
imp 713 6474
all 25793
all 25794
imp 25795 891
imp 25796 89
imp 25797 89
imp 807 25798
imp 25799 89
imp 25800 89
all 25801
imp 25802 89
imp 25803 89
all 25804
imp 25805 89
= 20673 0
imp 6555 25807
* 1 720
= 25809 0
imp 25810 25807
= 184 13499
imp 25812 89
all 25813
imp 25814 89
imp 25815 6572
all 25816
all 25817
+ 720 394
s 25819
* 25820 5
s 25821
= 695 25822
imp 25823 89
all 25824
imp 25825 89
* 1 25822
+ 25827 127
= 17 25828
imp 25829 89
all 25830
imp 25831 89
imp 25832 89
imp 25826 25833
imp 25834 89
imp 25835 89
imp 25818 25836
imp 25837 89
imp 25838 89
imp 807 25839
imp 25840 89
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
all 25845
imp 25846 89
= 1975 1764
imp 25848 89
imp 25847 25849
imp 25850 89
imp 25851 89
all 25852
imp 25853 89
imp 25810 89
imp 25855 25781
imp 5303 25856
imp 25857 89
imp 25854 25858
imp 25859 89
imp 25860 89
imp 25811 25861
imp 25862 89
imp 25863 89
imp 25808 25864
imp 25865 89
imp 25806 25866
imp 25792 25867
imp 7345 25868
imp 5303 25869
all 25870
all 25871
imp 7948 1847
= 1975 1090
imp 25874 89
imp 5407 25875
imp 25876 89
imp 25877 89
all 25878
imp 25879 89
= 5361 127
imp 25881 89
all 25882
imp 25883 89
imp 25884 89
imp 7957 25885
imp 5360 25886
imp 25887 89
imp 25880 25888
imp 25889 89
imp 25890 89
imp 25873 25891
imp 25892 89
imp 25893 89
imp 5393 25894
imp 25895 89
imp 5319 4565
* 1 853
= 25898 0
imp 25899 4565
imp 4574 5337
all 25901
all 25902
imp 25903 4595
imp 25904 89
imp 25905 89
imp 807 25906
imp 25907 89
imp 25908 89
all 25909
imp 25910 89
imp 25911 89
all 25912
imp 25913 89
= 1975 2114
imp 25915 89
imp 25914 25916
imp 25917 89
imp 25918 89
all 25919
imp 25920 89
imp 25899 89
imp 25922 25885
imp 5360 25923
imp 25924 89
imp 25921 25925
imp 25926 89
imp 25927 89
imp 25900 25928
imp 25929 89
imp 25930 89
imp 25897 25931
imp 25932 89
imp 16047 25933
imp 25896 25934
imp 7957 25935
imp 5360 25936
all 25937
all 25938
all 25939
imp 21303 2336
imp 25941 89
imp 25942 89
all 25943
imp 25944 89
= 7295 127
imp 25946 89
all 25947
imp 25948 89
imp 25949 89
imp 2346 25950
imp 7294 25951
imp 25952 89
imp 25945 25953
imp 25954 89
imp 25955 89
imp 2304 25956
imp 25957 89
imp 25958 89
imp 21289 25959
imp 25960 89
imp 7253 4565
imp 4574 7271
all 25963
all 25964
imp 25965 4595
imp 25966 89
imp 25967 89
imp 807 25968
imp 25969 89
imp 25970 89
all 25971
imp 25972 89
imp 25973 89
all 25974
imp 25975 89
imp 25976 4608
imp 25977 89
imp 25978 89
all 25979
imp 25980 89
imp 4614 25950
imp 7294 25982
imp 25983 89
imp 25981 25984
imp 25985 89
imp 25986 89
imp 4569 25987
imp 25988 89
imp 25989 89
imp 25962 25990
imp 25991 89
imp 16079 25992
imp 25961 25993
imp 2346 25994
imp 7294 25995
all 25996
all 25997
all 25998
all 25999
spec 4634 542 5729
spec 26000 394 26001
spec 25940 5 26002
spec 25872 1 26003
spec 25768 142 26004
spec 25703 127 26005
mp 3388 26006 5729
mp 3401 26007 5729
mp 4698 26008 5729
mp 25655 26009 5729
mp 25478 25631 26010
spec 25426 17 26011
mp 25399 26012 5729
mp 25359 5729 26013
intro 26014
gen 26015
mp 4700 5729 26016
intro 26017
dne 26018
intro 26019
intro 26020
intro 26021
gen 26022
gen 26023
gen 26024
intro 26025
intro 26026
gen 26027
gen 26028
gen 26029
mp 4714 25358 26030
intro 26031
= 148 0
imp 3406 26033
= 1649 0
imp 26035 26033
+ 1090 720
= 184 26037
imp 26038 89
all 26039
imp 26040 89
imp 26041 3424
all 26042
all 26043
s 2018
* 26045 5
s 26046
= 695 26047
imp 26048 89
all 26049
imp 26050 89
* 1 26047
+ 26052 127
= 17 26053
imp 26054 89
all 26055
imp 26056 89
imp 26057 89
imp 26051 26058
imp 26059 89
imp 26060 89
imp 26044 26061
imp 26062 89
imp 26063 89
imp 807 26064
imp 26065 89
imp 26066 89
all 26067
imp 26068 89
imp 26069 89
all 26070
imp 26071 89
= 4567 18367
imp 26073 89
imp 26072 26074
imp 26075 89
imp 26076 89
all 26077
imp 26078 89
imp 26035 89
= 3446 142
imp 26081 89
all 26082
imp 26083 89
imp 26084 89
imp 26080 26085
imp 3388 26086
imp 26087 89
imp 26079 26088
imp 26089 89
imp 26090 89
imp 26036 26091
imp 26092 89
imp 26093 89
imp 26034 26094
imp 26095 89
= 773 51
imp 26097 89
all 26098
imp 26099 89
spec 196 51 5729
= 5505 5
imp 26102 89
all 26103
imp 26104 89
imp 26105 777
imp 5533 26106
imp 123 777
imp 1834 26108
all 26109
spec 140 772 5729
spec 26110 542 26111
spec 26107 51 26112
mp 3388 26113 5729
mp 3406 26114 5729
mp 26100 26101 26115
intro 26116
dne 26117
intro 26118
mp 26034 5729 26119
= 0 1649
= 246 18367
imp 26122 89
all 26123
imp 26124 89
spec 9622 1649 9623
= 246 163
imp 26127 89
all 26128
imp 26129 89
imp 259 26130
imp 523 26131
spec 266 5 5729
spec 26132 394 26133
imp 3477 259
mp 3388 7864 5729
mp 5167 7850 26136
spec 7849 17 26137
spec 26135 5 26138
mp 19808 26139 5729
mp 255 26134 26140
imp 12502 89
= 2 542
imp 26143 89
all 26144
imp 26145 89
imp 9621 259
imp 112 26147
spec 225 0 5729
spec 26148 394 26149
spec 112 394 5729
mp 26146 26150 26151
refl 0
law 26153
subst 206 0 394 5729 26154
mp 3400 5729 26155
intro 26156
mp 26142 26152 26157
mp 12506 26141 26158
mp 26125 26126 26159
= 1 18367
refl 1649
law 26162
subst 26161 1649 0 5729 26163
mp 26121 26160 26164
intro 26165
mp 26035 26166 5729
intro 26167
dne 26168
intro 26169
mp 26036 5729 26170
= 25324 4581
imp 26172 89
all 26173
imp 26174 89
+ 4586 25322
= 17 26176
imp 26177 89
all 26178
imp 26179 89
imp 26180 89
imp 26175 26181
imp 26182 89
imp 26183 89
imp 4577 26184
imp 26185 89
imp 26186 89
imp 807 26187
imp 26188 89
imp 26189 89
all 26190
imp 26191 89
imp 26192 89
all 26193
imp 26194 89
* 64 127
= 26196 1649
imp 26197 89
imp 26195 26198
imp 26199 89
spec 26077 64 5729
s 3186
+ 26202 1
= 26203 26047
imp 26204 89
all 26205
imp 26206 89
+ 26052 3186
= 17 26208
imp 26209 89
all 26210
imp 26211 89
imp 26212 89
imp 26207 26213
imp 26214 89
imp 26215 89
imp 26044 26216
imp 26217 89
imp 26218 89
imp 807 26219
imp 26220 89
imp 26221 89
all 26222
imp 26223 89
imp 26224 89
all 26225
imp 26226 89
imp 3477 26227
+ 1233 542
= 184 26229
imp 26230 89
all 26231
imp 26232 89
imp 26233 5246
all 26234
all 26235
+ 853 142
s 26237
* 26238 5
s 26239
= 2028 26240
imp 26241 89
all 26242
imp 26243 89
* 1 26240
+ 26245 2026
= 17 26246
imp 26247 89
all 26248
imp 26249 89
imp 26250 89
imp 26244 26251
imp 26252 89
imp 26253 89
imp 26236 26254
imp 26255 89
imp 26256 89
imp 807 26257
imp 26258 89
imp 26259 89
all 26260
imp 26261 89
imp 26262 89
all 26263
imp 26264 89
imp 6634 26265
all 26266
+ 1138 542
= 184 26268
imp 26269 89
all 26270
imp 26271 89
imp 26272 6474
all 26273
all 26274
+ 1090 142
s 26276
* 26277 5
s 26278
= 2028 26279
imp 26280 89
all 26281
imp 26282 89
* 1 26279
+ 26284 2026
= 17 26285
imp 26286 89
all 26287
imp 26288 89
imp 26289 89
imp 26283 26290
imp 26291 89
imp 26292 89
imp 26275 26293
imp 26294 89
imp 26295 89
imp 807 26296
imp 26297 89
imp 26298 89
all 26299
imp 26300 89
imp 26301 89
all 26302
imp 26303 89
imp 25806 26304
all 26305
all 26306
imp 4835 26307
imp 2022 6572
all 26309
all 26310
imp 26311 2046
imp 26312 89
imp 26313 89
imp 807 26314
imp 26315 89
imp 26316 89
all 26317
imp 26318 89
imp 26319 89
all 26320
imp 26321 89
imp 16047 26322
all 26323
all 26324
imp 6634 26325
all 26326
spec 2063 542 5729
spec 26327 142 26328
spec 26308 1 26329
mp 2334 26330 5729
spec 26267 17 26331
spec 26228 5 26332
mp 19808 26333 5729
mp 26195 5729 26334
* 20598 142
= 26336 1
* 5 1975
* 5 142
* 17 26339
= 26340 70
refl 26338
law 26342
subst 26341 1975 394 5729 26343
* 1 5146
= 1 26340
= 26340 1
* 20598 1
* 5 70
= 26348 26349
spec 86 1 5729
spec 85 5 26351
spec 26350 127 26352
* 59 127
* 69 142
= 26355 4567
= 70 2220
spec 66 5 5729
spec 26357 1 26358
refl 26354
law 26360
subst 26356 59 64 26359 26361
= 1 26355
* 163 1
* 127 59
= 26364 26365
all 26366
spec 86 5 5729
spec 26367 1 26368
spec 84 127 26369
subst 26363 26354 26338 26370 26361
subst 26347 26354 26196 26362 26371
subst 26347 26196 26345 26353 26372
subst 26346 26338 26345 26373 26343
subst 26337 26345 26338 26374 26353
subst 26337 26338 1649 26344 26375
mp 26197 26335 26376
intro 26377
mp 26200 26201 26378
intro 26379
mp 26079 5729 26380
imp 3400 1082
= 4567 542
imp 26383 89
imp 4835 26384
imp 26385 89
imp 26386 89
all 26387
imp 26388 89
imp 3401 26085
imp 3388 26390
imp 26391 89
imp 26389 26392
imp 26393 89
imp 26394 89
imp 26382 26395
imp 26396 89
imp 26397 89
imp 4821 26398
imp 26399 89
imp 5509 3400
imp 5168 3400
imp 1237 5246
all 26403
all 26404
imp 26405 5288
imp 26406 89
imp 26407 89
imp 807 26408
imp 26409 89
imp 26410 89
all 26411
imp 26412 89
imp 26413 89
all 26414
imp 26415 89
imp 26416 6588
imp 26417 89
imp 26418 89
all 26419
imp 26420 89
imp 26421 25151
imp 26422 89
imp 26423 89
imp 26402 26424
imp 26425 89
imp 26426 89
imp 26401 26427
imp 26428 89
imp 26429 25150
imp 25218 25209
all 26431
imp 25603 25594
all 26433
all 26434
spec 2260 542 5729
spec 26435 394 26436
spec 26432 142 26437
spec 26430 127 26438
mp 26400 26439 5729
mp 3388 26440 5729
mp 3401 26441 5729
intro 26442
intro 26443
mp 26087 26381 26444
intro 26445
mp 26090 26171 26446
intro 26447
mp 26093 26120 26448
intro 26449
intro 26450
mp 2335 5729 5729
intro 26452
intro 26453
mp 2337 5729 26454
intro 26455
dne 26456
mp 2335 26451 26457
intro 26458
mp 2334 5729 5729
intro 26460
intro 26461
mp 2337 5729 26462
intro 26463
dne 26464
mp 2334 26459 26465
intro 26466
mp 2338 26467 5729
mp 26096 5729 26468
intro 26469
gen 26470
mp 2340 5729 26471
intro 26472
dne 26473
intro 26474
mp 2354 5729 5729
intro 26476
intro 26477
mp 2356 5729 26478
intro 26479
dne 26480
mp 2354 26475 26481
intro 26482
mp 2341 5729 5729
intro 26484
intro 26485
mp 2356 5729 26486
intro 26487
dne 26488
mp 2341 26483 26489
intro 26490
mp 2357 5729 5729
intro 26492
intro 26493
mp 2359 5729 26494
intro 26495
dne 26496
mp 2357 26491 26497
intro 26498
mp 2304 5729 5729
intro 26500
intro 26501
mp 2359 5729 26502
intro 26503
dne 26504
mp 2304 26499 26505
intro 26506
mp 2360 5729 5729
intro 26508
intro 26509
mp 2362 5729 26510
intro 26511
dne 26512
mp 2360 26507 26513
intro 26514
mp 2303 5729 5729
intro 26516
intro 26517
mp 2362 5729 26518
intro 26519
dne 26520
mp 2303 26515 26521
intro 26522
mp 2363 26523 5729
intro 26524
intro 26525
intro 26526
intro 26527
gen 26528
gen 26529
gen 26530
gen 26531
gen 26532
gen 26533
mp 4635 26032 26534
intro 26535
= 18194 127
imp 26537 89
all 26538
imp 26539 89
+ 4416 1276
= 184 26541
imp 26542 89
all 26543
imp 26544 89
imp 26545 831
all 26546
all 26547
+ 4425 903
s 26549
* 26550 5
s 26551
= 695 26552
imp 26553 89
all 26554
imp 26555 89
* 1 26552
+ 26557 127
= 17 26558
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
imp 26556 26563
imp 26564 89
imp 26565 89
imp 26548 26566
imp 26567 89
imp 26568 89
imp 807 26569
imp 26570 89
imp 26571 89
all 26572
imp 26573 89
imp 26574 89
all 26575
imp 26576 89
imp 26577 4477
imp 26578 89
imp 26579 89
all 26580
imp 26581 89
imp 26582 4543
all 26583
all 26584
imp 26540 26585
imp 4547 26586
all 26587
+ 4908 0
= 184 26589
imp 26590 89
all 26591
imp 26592 89
imp 26593 831
all 26594
all 26595
+ 4916 0
s 26597
* 26598 5
s 26599
= 695 26600
imp 26601 89
all 26602
imp 26603 89
* 1 26600
+ 26605 127
= 17 26606
imp 26607 89
all 26608
imp 26609 89
imp 26610 89
imp 26604 26611
imp 26612 89
imp 26613 89
imp 26596 26614
imp 26615 89
imp 26616 89
imp 807 26617
imp 26618 89
imp 26619 89
all 26620
imp 26621 89
imp 26622 89
all 26623
imp 26624 89
imp 26625 4339
imp 26626 89
imp 26627 89
all 26628
imp 26629 89
imp 4944 4986
imp 26631 89
imp 26632 89
all 26633
imp 26634 89
imp 26635 119
imp 26630 26636
all 26637
all 26638
imp 255 26639
ind 4547
imp 4517 4857
imp 26642 89
imp 26643 89
all 26644
imp 26645 89
imp 4542 3201
imp 26646 26647
imp 25376 4019
imp 26649 89
imp 26650 89
all 26651
imp 26652 89
imp 26653 22209
imp 26654 89
imp 26655 89
imp 4141 26656
imp 26657 89
imp 26658 89
imp 25360 26659
imp 26660 89
imp 26661 89
all 26662
imp 26663 89
imp 3399 26664
imp 5555 1762
imp 26666 89
imp 26665 26667
imp 26668 89
imp 26669 89
imp 22189 26670
imp 26671 89
imp 26672 89
all 26673
imp 26674 89
imp 22189 22224
imp 26676 89
imp 26677 89
all 26678
imp 26679 89
imp 26680 119
imp 26675 26681
all 26682
imp 22372 4166
imp 26684 89
imp 26685 89
all 26686
imp 26687 89
imp 22372 4193
imp 26689 89
imp 26690 89
all 26691
imp 26692 89
imp 26693 119
imp 26688 26694
all 26695
all 26696
spec 4203 378 5729
spec 26697 127 26698
spec 26683 5 26699
spec 26648 1 26700
imp 902 4857
imp 26702 89
imp 26703 89
all 26704
imp 26705 89
+ 378 0
+ 3186 0
= 26708 1
= 1 3186
spec 20052 17 20053
refl 378
law 26712
subst 26710 378 3314 26711 26713
+ 3314 0
add0 3314
law 26716
= 26708 18293
refl 26707
law 26719
subst 26718 378 3314 26711 26720
subst 26709 26715 3314 26717 26721
subst 26709 3314 378 26714 26722
subst 26706 26707 378 26723 5729
mp 4949 26701 26724
mp 26635 26725 5729
intro 26726
intro 26727
gen 26728
gen 26729
intro 26730
mp 26640 26641 26731
+ 22154 853
= 184 26733
imp 26734 89
all 26735
imp 26736 89
imp 26737 831
all 26738
all 26739
+ 4908 549
s 26741
* 26742 5
s 26743
= 695 26744
imp 26745 89
all 26746
imp 26747 89
* 1 26744
+ 26749 127
= 17 26750
imp 26751 89
all 26752
imp 26753 89
imp 26754 89
imp 26748 26755
imp 26756 89
imp 26757 89
imp 26740 26758
imp 26759 89
imp 26760 89
imp 807 26761
imp 26762 89
imp 26763 89
all 26764
imp 26765 89
imp 26766 89
all 26767
imp 26768 89
imp 26769 22224
imp 26770 89
imp 26771 89
all 26772
imp 26773 89
imp 26774 89
all 26775
+ 22337 1090
= 184 26777
imp 26778 89
all 26779
imp 26780 89
imp 26781 831
all 26782
all 26783
s 4417
* 26785 5
s 26786
= 695 26787
imp 26788 89
all 26789
imp 26790 89
* 1 26787
+ 26792 127
= 17 26793
imp 26794 89
all 26795
imp 26796 89
imp 26797 89
imp 26791 26798
imp 26799 89
imp 26800 89
imp 26784 26801
imp 26802 89
imp 26803 89
imp 807 26804
imp 26805 89
imp 26806 89
all 26807
imp 26808 89
imp 26809 89
all 26810
imp 26811 89
imp 26812 4042
imp 26813 89
imp 26814 89
all 26815
imp 26816 89
imp 26817 89
all 26818
imp 26819 89
spec 4059 3187 5729
spec 26820 142 26821
+ 4916 593
= 26823 0
imp 26824 1360
= 64 26549
imp 26826 89
imp 5524 26827
imp 26828 89
imp 26829 89
all 26830
imp 26831 89
imp 26824 89
imp 26833 5539
imp 5533 26834
imp 26835 89
imp 26832 26836
imp 26837 89
imp 26838 89
imp 26825 26839
imp 26840 89
imp 26841 89
imp 5510 26842
imp 26843 89
imp 26844 89
all 26845
imp 26846 89
imp 3399 26847
imp 26848 5557
imp 26849 89
imp 26850 89
all 26851
= 26549 0
imp 26853 1360
+ 4908 1076
= 64 26855
imp 26856 89
imp 1878 26857
imp 26858 89
imp 26859 89
all 26860
imp 26861 89
imp 26853 89
imp 26863 1895
imp 1889 26864
imp 26865 89
imp 26862 26866
imp 26867 89
imp 26868 89
imp 26854 26869
imp 26870 89
imp 26871 89
imp 1846 26872
imp 26873 89
imp 26874 89
all 26875
imp 26876 89
imp 1841 26877
imp 26878 1913
imp 26879 89
imp 26880 89
all 26881
imp 26882 89
+ 3502 313
spec 1919 26884 5729
spec 26883 394 26885
= 127 17
= 13 127
imp 26812 22331
imp 26889 89
imp 26890 89
all 26891
imp 26892 89
+ 22378 1233
= 184 26894
imp 26895 89
all 26896
imp 26897 89
imp 26898 831
all 26899
all 26900
s 26733
* 26902 5
s 26903
= 695 26904
imp 26905 89
all 26906
imp 26907 89
* 1 26904
+ 26909 127
= 17 26910
imp 26911 89
all 26912
imp 26913 89
imp 26914 89
imp 26908 26915
imp 26916 89
imp 26917 89
imp 26901 26918
imp 26919 89
imp 26920 89
imp 807 26921
imp 26922 89
imp 26923 89
all 26924
imp 26925 89
imp 26926 89
all 26927
imp 26928 89
imp 26929 15481
imp 26930 89
imp 26931 89
all 26932
imp 26933 89
imp 22413 15548
imp 26935 89
imp 26936 89
all 26937
imp 26938 89
imp 26939 3201
imp 26934 26940
+ 22464 1138
= 184 26942
imp 26943 89
all 26944
imp 26945 89
imp 26946 831
all 26947
all 26948
s 26777
* 26950 5
s 26951
= 695 26952
imp 26953 89
all 26954
imp 26955 89
* 1 26952
+ 26957 127
= 17 26958
imp 26959 89
all 26960
imp 26961 89
imp 26962 89
imp 26956 26963
imp 26964 89
imp 26965 89
imp 26949 26966
imp 26967 89
imp 26968 89
imp 807 26969
imp 26970 89
imp 26971 89
all 26972
imp 26973 89
imp 26974 89
all 26975
imp 26976 89
imp 26977 5429
imp 26978 89
imp 26979 89
all 26980
imp 26981 89
imp 23688 119
imp 26982 26983
all 26984
= 1100 549
imp 26986 89
all 26987
imp 26988 89
= 1100 593
imp 26990 89
all 26991
imp 26992 89
= 5575 903
imp 26994 89
all 26995
imp 26996 89
imp 6375 6375
imp 26997 26998
= 1077 17
imp 27000 89
all 27001
imp 27002 89
imp 123 15772
imp 27003 27004
all 27005
spec 140 591 5729
spec 27006 591 27007
spec 26999 542 27008
spec 107 591 5729
mp 26993 27009 27010
= 2716 549
imp 27012 89
all 27013
imp 27014 89
= 1100 2715
imp 27016 89
all 27017
imp 27018 89
= 5575 10489
imp 27020 89
all 27021
imp 27022 89
= 10490 5
imp 27024 89
all 27025
imp 27026 89
imp 27027 6375
imp 27023 27028
spec 27006 914 27007
spec 27029 542 27030
spec 117 591 5729
mp 27019 27031 27032
mp 27015 27033 5729
mp 26989 27011 27034
mp 26989 5729 27035
spec 26985 5 27036
spec 26941 17 27037
mp 26893 27038 5729
mp 22377 27039 5729
subst 1835 5 17 27040 8484
imp 6870 26857
imp 27042 89
imp 27043 89
all 27044
imp 27045 89
imp 26863 6503
imp 6497 27047
imp 27048 89
imp 27046 27049
imp 27050 89
imp 27051 89
imp 26854 27052
imp 27053 89
imp 27054 89
imp 6856 27055
imp 27056 89
imp 27057 89
all 27058
imp 27059 89
imp 6452 27060
imp 27061 6889
imp 27062 89
imp 27063 206
= 246 593
imp 27065 89
all 27066
imp 27067 89
+ 4908 17
= 27069 0
imp 27070 1360
+ 4416 127
= 64 27072
imp 27073 89
imp 6933 27074
imp 27075 89
imp 27076 89
all 27077
imp 27078 89
imp 27070 89
imp 27080 6600
imp 5303 27081
imp 27082 89
imp 27079 27083
imp 27084 89
imp 27085 89
imp 27071 27086
imp 27087 89
imp 27088 89
imp 6919 27089
imp 27090 89
imp 27091 89
all 27092
imp 27093 89
imp 6550 27094
imp 27095 6952
imp 27096 89
imp 27097 206
all 27098
imp 5173 27099
imp 259 27100
* 1090 127
+ 27102 17
= 27103 0
imp 27104 1360
* 1233 142
+ 27106 127
= 64 27107
imp 27108 89
imp 7120 27109
imp 27110 89
imp 27111 89
all 27112
imp 27113 89
imp 27104 89
imp 27115 5366
imp 5360 27116
imp 27117 89
imp 27114 27118
imp 27119 89
imp 27120 89
imp 27105 27121
imp 27122 89
imp 27123 89
imp 7105 27124
imp 27125 89
imp 27126 89
all 27127
imp 27128 89
imp 5314 27129
imp 27130 7142
imp 27131 89
imp 27132 206
all 27133
imp 19012 27134
imp 259 27135
all 27136
spec 4414 542 5729
spec 27137 394 27138
spec 27101 591 27139
spec 250 142 5729
mp 27068 27140 27141
mp 27015 27142 5729
spec 27064 1 27143
mp 26850 27144 5729
subst 779 1 0 27145 6270
subst 6038 0 1 27146 19227
subst 26888 17 5 27041 27147
+ 4916 394
s 27149
= 27150 0
imp 27151 1360
= 64 4427
imp 27153 89
imp 5524 27154
imp 27155 89
imp 27156 89
all 27157
imp 27158 89
imp 27151 89
imp 27160 5539
imp 5533 27161
imp 27162 89
imp 27159 27163
imp 27164 89
imp 27165 89
imp 27152 27166
imp 27167 89
imp 27168 89
imp 5510 27169
imp 27170 89
imp 27171 89
all 27172
imp 27173 89
imp 3399 27174
imp 27175 5557
imp 27176 89
= 184 26950
imp 27178 89
all 27179
imp 27180 89
imp 27181 831
all 27182
all 27183
s 26785
* 27185 5
s 27186
= 695 27187
imp 27188 89
all 27189
imp 27190 89
* 1 27187
+ 27192 127
= 17 27193
imp 27194 89
all 27195
imp 27196 89
imp 27197 89
imp 27191 27198
imp 27199 89
imp 27200 89
imp 27184 27201
imp 27202 89
imp 27203 89
imp 807 27204
imp 27205 89
imp 27206 89
all 27207
imp 27208 89
imp 27209 89
all 27210
imp 27211 89
imp 27212 21443
imp 27213 89
imp 27214 89
all 27215
imp 27216 89
s 26894
= 184 27218
imp 27219 89
all 27220
imp 27221 89
imp 27222 831
all 27223
all 27224
s 26902
* 27226 5
s 27227
= 695 27228
imp 27229 89
all 27230
imp 27231 89
* 1 27228
+ 27233 127
= 17 27234
imp 27235 89
all 27236
imp 27237 89
imp 27238 89
imp 27232 27239
imp 27240 89
imp 27241 89
imp 27225 27242
imp 27243 89
imp 27244 89
imp 807 27245
imp 27246 89
imp 27247 89
all 27248
imp 27249 89
imp 27250 89
all 27251
imp 27252 89
imp 27253 21522
imp 27254 89
imp 27255 89
all 27256
imp 27257 89
= 4427 0
imp 27259 1360
= 64 26742
imp 27261 89
imp 6870 27262
imp 27263 89
imp 27264 89
all 27265
imp 27266 89
imp 27259 89
imp 27268 6503
imp 6497 27269
imp 27270 89
imp 27267 27271
imp 27272 89
imp 27273 89
imp 27260 27274
imp 27275 89
imp 27276 89
imp 6856 27277
imp 27278 89
imp 27279 89
all 27280
imp 27281 89
imp 6452 27282
imp 27283 6889
imp 27284 89
imp 27285 22608
imp 27258 27286
imp 26934 27287
imp 26977 16009
imp 27289 89
imp 27290 89
all 27291
imp 27292 89
s 26942
= 184 27294
imp 27295 89
all 27296
imp 27297 89
imp 27298 831
all 27299
all 27300
s 26950
* 27302 5
s 27303
= 695 27304
imp 27305 89
all 27306
imp 27307 89
* 1 27304
+ 27309 127
= 17 27310
imp 27311 89
all 27312
imp 27313 89
imp 27314 89
imp 27308 27315
imp 27316 89
imp 27317 89
imp 27301 27318
imp 27319 89
imp 27320 89
imp 807 27321
imp 27322 89
imp 27323 89
all 27324
imp 27325 89
imp 27326 89
all 27327
imp 27328 89
imp 27329 5429
imp 27330 89
imp 27331 89
all 27332
imp 27333 89
= 26742 0
imp 27335 1360
= 64 26785
imp 27337 89
imp 6933 27338
imp 27339 89
imp 27340 89
all 27341
imp 27342 89
imp 27335 89
imp 27344 6600
imp 5303 27345
imp 27346 89
imp 27343 27347
imp 27348 89
imp 27349 89
imp 27336 27350
imp 27351 89
imp 27352 89
imp 6919 27353
imp 27354 89
imp 27355 89
all 27356
imp 27357 89
imp 6550 27358
imp 27359 6952
imp 27360 89
imp 27361 22673
imp 27334 27362
imp 27293 27363
all 27364
+ 23259 1101
= 184 27366
imp 27367 89
all 27368
imp 27369 89
imp 27370 831
all 27371
all 27372
* 27218 5
s 27374
= 695 27375
imp 27376 89
all 27377
imp 27378 89
* 1 27375
+ 27380 127
= 17 27381
imp 27382 89
all 27383
imp 27384 89
imp 27385 89
imp 27379 27386
imp 27387 89
imp 27388 89
imp 27373 27389
imp 27390 89
imp 27391 89
imp 807 27392
imp 27393 89
imp 27394 89
all 27395
imp 27396 89
imp 27397 89
all 27398
imp 27399 89
imp 27400 22711
imp 27401 89
imp 27402 89
all 27403
imp 27404 89
s 27366
= 184 27406
imp 27407 89
all 27408
imp 27409 89
imp 27410 831
all 27411
all 27412
s 27218
* 27414 5
s 27415
= 695 27416
imp 27417 89
all 27418
imp 27419 89
* 1 27416
+ 27421 127
= 17 27422
imp 27423 89
all 27424
imp 27425 89
imp 27426 89
imp 27420 27427
imp 27428 89
imp 27429 89
imp 27413 27430
imp 27431 89
imp 27432 89
imp 807 27433
imp 27434 89
imp 27435 89
all 27436
imp 27437 89
imp 27438 89
all 27439
imp 27440 89
imp 27441 21328
imp 27442 89
imp 27443 89
all 27444
imp 27445 89
= 26785 0
imp 27447 1360
= 64 26902
imp 27449 89
imp 7120 27450
imp 27451 89
imp 27452 89
all 27453
imp 27454 89
imp 27447 89
imp 27456 5366
imp 5360 27457
imp 27458 89
imp 27455 27459
imp 27460 89
imp 27461 89
imp 27448 27462
imp 27463 89
imp 27464 89
imp 7105 27465
imp 27466 89
imp 27467 89
all 27468
imp 27469 89
imp 5314 27470
imp 27471 7142
imp 27472 89
imp 27473 4372
imp 27446 27474
imp 27405 27475
all 27476
all 27477
+ 23744 1130
= 184 27479
imp 27480 89
all 27481
imp 27482 89
imp 27483 831
all 27484
all 27485
* 27294 5
s 27487
= 695 27488
imp 27489 89
all 27490
imp 27491 89
* 1 27488
+ 27493 127
= 17 27494
imp 27495 89
all 27496
imp 27497 89
imp 27498 89
imp 27492 27499
imp 27500 89
imp 27501 89
imp 27486 27502
imp 27503 89
imp 27504 89
imp 807 27505
imp 27506 89
imp 27507 89
all 27508
imp 27509 89
imp 27510 89
all 27511
imp 27512 89
imp 27513 4277
imp 27514 89
imp 27515 89
all 27516
imp 27517 89
s 27479
= 184 27519
imp 27520 89
all 27521
imp 27522 89
imp 27523 831
all 27524
all 27525
s 27294
* 27527 5
s 27528
= 695 27529
imp 27530 89
all 27531
imp 27532 89
* 1 27529
+ 27534 127
= 17 27535
imp 27536 89
all 27537
imp 27538 89
imp 27539 89
imp 27533 27540
imp 27541 89
imp 27542 89
imp 27526 27543
imp 27544 89
imp 27545 89
imp 807 27546
imp 27547 89
imp 27548 89
all 27549
imp 27550 89
imp 27551 89
all 27552
imp 27553 89
imp 27554 4339
imp 27555 89
imp 27556 89
all 27557
imp 27558 89
= 26902 0
imp 27560 1360
= 64 26950
imp 27562 89
imp 2143 27563
imp 27564 89
imp 27565 89
all 27566
imp 27567 89
imp 27560 89
imp 27569 2151
imp 2113 27570
imp 27571 89
imp 27568 27572
imp 27573 89
imp 27574 89
imp 27561 27575
imp 27576 89
imp 27577 89
imp 3772 27578
imp 27579 89
imp 27580 89
all 27581
imp 27582 89
imp 3810 27583
imp 27584 3814
imp 27585 89
imp 27586 4372
imp 27559 27587
imp 27518 27588
all 27589
all 27590
all 27591
+ 3543 142
spec 4379 27593 5729
spec 27592 542 27594
spec 27478 5 27595
spec 27365 127 27596
spec 27288 1 27597
mp 26893 27598 5729
+ 3543 591
s 27593
= 26823 1
* 394 542
+ 142 27603
+ 51 27604
= 1 27150
= 27150 1
+ 27604 51
* 542 549
+ 394 27609
+ 27610 51
= 27611 1
+ 51 27603
+ 142 27613
spec 18754 27603 18755
+ 27603 51
+ 142 27616
+ 27609 51
+ 394 27618
= 27619 2199
+ 27609 1
+ 1 27609
= 27621 27622
spec 15 27603 5729
spec 27623 51 27624
refl 27617
law 27626
subst 27620 27616 27613 27625 27627
+ 27610 1
+ 394 27621
= 27629 27630
+ 15695 1
= 27632 16671
all 27633
spec 23 142 5729
spec 27634 27603 27635
spec 27631 51 27636
subst 27612 27617 27614 27628 27637
subst 27612 27614 27605 27615 27638
s 27604
= 1 27611
+ 27604 0
s 27642
+ 27610 0
s 27644
= 27645 208
add0 27604
law 27647
refl 27643
law 27649
subst 27646 27642 27604 27648 27650
addS 27604 0
law 27652
subst 27612 27643 27640 27651 27653
refl 27608
law 27655
subst 27641 27608 27640 27654 27656
= 27150 208
= 27149 1
+ 27603 142
spec 27623 142 27624
= 27149 15946
spec 18326 394 18327
refl 27593
law 27664
subst 27662 3543 27603 27663 27665
subst 27659 27660 27604 27661 27666
refl 27601
law 27668
subst 27658 27593 27604 27667 27669
subst 27607 27640 27608 27657 27670
subst 27607 27608 27605 27639 27671
subst 27606 27601 27605 27672 27669
+ 27603 18734
+ 27609 18737
= 27675 1
+ 51 27660
+ 27609 394
+ 51 27678
= 27679 246
refl 27677
law 27681
subst 27680 27660 27604 27661 27682
+ 27609 246
+ 51 27621
= 27684 27685
* 549 720
+ 27687 8
+ 27687 1
+ 5 27689
= 27688 27690
all 27691
spec 34 27603 5729
spec 27692 51 27693
spec 27686 142 27694
subst 27676 27677 27605 27683 27695
+ 27603 591
+ 27609 593
= 27698 27621
refl 27697
law 27700
subst 27699 591 18734 18810 27701
+ 1 593
= 26823 27703
refl 27600
law 27705
subst 27704 3543 27603 27663 27706
subst 27602 27697 27674 27702 27707
subst 27602 27674 27605 27696 27708
subst 27602 27605 27601 27673 27709
subst 21858 27600 27601 27710 5729
mp 27217 27599 27711
subst 21091 27600 27601 27710 5729
mp 27177 27712 27713
subst 6388 8 17 27148 27714
mp 26887 5729 27715
intro 27716
gen 27717
mp 26852 26886 27718
intro 27719
dne 27720
mp 37 5729 27721
intro 27722
gen 27723
mp 26776 26822 27724
intro 27725
dne 27726
intro 27727
intro 27728
gen 27729
gen 27730
intro 27731
intro 27732
gen 27733
mp 26588 26732 27734
gen 27735
gen 27736
mp 4550 26536 27737
intro 27738
= 268 475
imp 27740 89
all 27741
imp 27742 89
imp 27743 89
= 59 3187
imp 27745 89
all 27746
imp 27747 89
imp 27748 89
= 4383 0
imp 27750 1360
= 64 27593
imp 27752 89
imp 1878 27753
imp 27754 89
imp 27755 89
all 27756
imp 27757 89
imp 27750 89
imp 27759 1895
imp 1889 27760
imp 27761 89
imp 27758 27762
imp 27763 89
imp 27764 89
imp 27751 27765
imp 27766 89
imp 27767 89
imp 1846 27768
imp 27769 89
imp 27770 89
all 27771
imp 27772 89
imp 1841 27773
imp 27774 1913
imp 27775 89
imp 27776 206
all 27777
imp 27749 27778
spec 2422 2962 5729
spec 27779 17 27780
spec 196 1 5729
imp 665 201
imp 3243 27783
imp 123 20263
imp 1321 27785
all 27786
spec 140 208 5729
spec 27787 17 27788
spec 27784 1 27789
mp 453 27790 5729
imp 207 665
imp 1810 27792
spec 753 17 5729
spec 27793 1 27794
= 268 378
imp 27796 89
all 27797
imp 27798 89
= 1806 3186
imp 27800 89
all 27801
imp 27802 89
+ 3186 5
= 1806 27804
imp 27805 89
all 27806
imp 27807 89
imp 27808 1810
imp 27803 27809
= 2146 18
imp 27811 89
all 27812
imp 27813 89
imp 27814 2150
imp 2231 27815
all 27816
spec 3041 17 5729
spec 27817 69 27818
spec 27810 1 27819
= 69 69
spec 27797 5 5729
refl 69
law 27823
mp 27821 27822 27824
intro 27825
mp 27799 27820 27826
mp 27743 27827 5729
mp 1894 27795 27828
spec 9622 1 9623
mp 259 27830 5729
subst 779 1 0 5729 6270
mp 9620 27831 27832
intro 27833
mp 207 27829 27834
mp 136 27791 27835
mp 195 27782 27836
intro 27837
mp 27744 27781 27838
intro 27839
intro 27840
gen 27841
gen 27842
gen 27843
mp 4415 27739 27844
intro 27845
= 17 150
imp 22546 4857
imp 27848 89
imp 27849 89
all 27850
= 127 148
= 1 1231
spec 15947 17 15948
refl 148
law 27855
subst 27853 148 21147 27854 27856
imp 3406 3400
imp 1762 3400
imp 7383 1795
imp 27860 89
imp 27861 89
all 27862
imp 27863 89
imp 27864 6283
imp 27865 89
imp 27866 89
imp 27859 27867
imp 27868 89
imp 27869 89
imp 27858 27870
imp 27871 89
imp 27872 89
all 27873
imp 27874 89
imp 3679 27875
imp 3681 1082
imp 27877 89
imp 27876 27878
imp 27879 89
imp 22273 1847
imp 3438 22276
imp 27882 89
imp 27883 89
all 27884
imp 27885 89
imp 22282 3487
imp 3388 27887
imp 27888 89
imp 27886 27889
imp 27890 89
imp 27891 89
imp 27881 27892
imp 27893 89
imp 27894 89
imp 3407 27895
imp 27896 89
imp 27897 89
all 27898
imp 27899 89
imp 3679 27900
imp 27901 3683
imp 27902 89
* 1076 17
= 27904 0
imp 27905 1082
* 1276 127
= 64 27907
imp 27908 89
imp 4835 27909
imp 27910 89
imp 27911 89
all 27912
imp 27913 89
imp 27905 89
imp 27915 3487
imp 3388 27916
imp 27917 89
imp 27914 27918
imp 27919 89
imp 27920 89
imp 27906 27921
imp 27922 89
imp 27923 89
imp 4821 27924
imp 27925 89
imp 27926 89
all 27927
imp 27928 89
imp 3679 27929
imp 27930 4854
imp 27931 89
= 27907 0
imp 27933 3400
* 1241 142
= 64 27935
imp 27936 89
imp 26416 27937
imp 27938 89
imp 27939 89
all 27940
imp 27941 89
imp 27933 89
imp 27943 5539
imp 5533 27944
imp 27945 89
imp 27942 27946
imp 27947 89
imp 27948 89
imp 27934 27949
imp 27950 89
imp 27951 89
imp 26401 27952
imp 27953 89
imp 27954 89
all 27955
imp 27956 89
imp 3399 27957
imp 5555 1082
imp 27959 89
imp 27958 27960
imp 27961 89
imp 5509 1082
imp 22646 1082
imp 1272 5246
all 27965
all 27966
imp 27967 4217
imp 27968 89
imp 27969 89
imp 807 27970
imp 27971 89
imp 27972 89
all 27973
imp 27974 89
imp 27975 89
all 27976
imp 27977 89
imp 27978 22649
imp 27979 89
imp 27980 89
all 27981
imp 27982 89
imp 22655 5539
imp 5533 27984
imp 27985 89
imp 27983 27986
imp 27987 89
imp 27988 89
imp 27964 27989
imp 27990 89
imp 27991 89
imp 27963 27992
imp 27993 89
imp 27994 89
all 27995
imp 27996 89
imp 3399 27997
imp 5555 1847
imp 27999 89
imp 27998 28000
imp 28001 89
imp 5524 1880
imp 28003 89
imp 28004 89
all 28005
imp 28006 89
imp 28007 5658
imp 28008 89
imp 28009 89
imp 1848 28010
imp 28011 89
imp 28012 89
imp 5510 28013
imp 28014 89
imp 28015 89
all 28016
imp 28017 89
imp 3399 28018
imp 28019 5557
imp 28020 89
imp 28021 13857
imp 28002 28022
imp 27962 28023
= 27935 0
imp 28025 5168
* 1375 394
= 64 28027
imp 28028 89
imp 23022 28029
imp 28030 89
imp 28031 89
all 28032
imp 28033 89
imp 28025 89
imp 28035 6503
imp 6497 28036
imp 28037 89
imp 28034 28038
imp 28039 89
imp 28040 89
imp 28026 28041
imp 28042 89
imp 28043 89
imp 23008 28044
imp 28045 89
imp 28046 89
all 28047
imp 28048 89
imp 6452 28049
imp 28050 23041
imp 28051 89
imp 22746 1762
imp 6488 22749
imp 28054 89
imp 28055 89
all 28056
imp 28057 89
imp 22755 6503
imp 6497 28059
imp 28060 89
imp 28058 28061
imp 28062 89
imp 28063 89
imp 28053 28064
imp 28065 89
imp 28066 89
imp 6458 28067
imp 28068 89
imp 28069 89
all 28070
imp 28071 89
imp 6452 28072
imp 28073 6521
imp 28074 89
imp 6870 2381
imp 28076 89
imp 28077 89
all 28078
imp 28079 89
imp 28080 6839
imp 28081 89
imp 28082 89
imp 2365 28083
imp 28084 89
imp 28085 89
imp 6856 28086
imp 28087 89
imp 28088 89
all 28089
imp 28090 89
imp 6452 28091
imp 28092 6889
imp 28093 89
imp 28094 12324
imp 28075 28095
imp 28052 28096
all 28097
= 28027 0
imp 28099 1847
* 2569 542
= 64 28101
imp 28102 89
imp 15501 28103
imp 28104 89
imp 28105 89
all 28106
imp 28107 89
imp 28099 89
imp 28109 6600
imp 5303 28110
imp 28111 89
imp 28108 28112
imp 28113 89
imp 28114 89
imp 28100 28115
imp 28116 89
imp 28117 89
imp 15487 28118
imp 28119 89
imp 28120 89
all 28121
imp 28122 89
imp 6550 28123
imp 28124 15520
imp 28125 89
imp 22812 1762
imp 6586 22815
imp 28128 89
imp 28129 89
all 28130
imp 28131 89
imp 22821 6600
imp 5303 28133
imp 28134 89
imp 28132 28135
imp 28136 89
imp 28137 89
imp 28127 28138
imp 28139 89
imp 28140 89
imp 6556 28141
imp 28142 89
imp 28143 89
all 28144
imp 28145 89
imp 6550 28146
imp 28147 6618
imp 28148 89
imp 6550 25275
imp 28150 6952
imp 28151 89
imp 28152 3656
imp 28149 28153
imp 28126 28154
all 28155
all 28156
* 2569 142
= 28158 0
imp 28159 1847
* 1139 394
= 64 28161
imp 28162 89
imp 5407 28163
imp 28164 89
imp 28165 89
all 28166
imp 28167 89
imp 28159 89
imp 28169 5366
imp 5360 28170
imp 28171 89
imp 28168 28172
imp 28173 89
imp 28174 89
imp 28160 28175
imp 28176 89
imp 28177 89
imp 5393 28178
imp 28179 89
imp 28180 89
all 28181
imp 28182 89
imp 5314 28183
imp 28184 5426
imp 28185 89
= 2569 0
imp 28187 1762
= 64 1139
imp 28189 89
imp 5449 28190
imp 28191 89
imp 28192 89
all 28193
imp 28194 89
imp 28187 89
imp 28196 5366
imp 5360 28197
imp 28198 89
imp 28195 28199
imp 28200 89
imp 28201 89
imp 28188 28202
imp 28203 89
imp 28204 89
imp 5435 28205
imp 28206 89
imp 28207 89
all 28208
imp 28209 89
imp 5314 28210
imp 28211 5468
imp 28212 89
imp 7120 2381
imp 28214 89
imp 28215 89
all 28216
imp 28217 89
imp 2346 5366
imp 5360 28219
imp 28220 89
imp 28218 28221
imp 28222 89
imp 28223 89
imp 2365 28224
imp 28225 89
imp 28226 89
imp 7105 28227
imp 28228 89
imp 28229 89
all 28230
imp 28231 89
imp 5314 28232
imp 28233 7142
imp 28234 89
imp 28235 3656
imp 28213 28236
imp 28186 28237
all 28238
all 28239
all 28240
imp 207 28241
imp 22282 28242
imp 21303 3583
imp 28244 89
imp 28245 89
all 28246
imp 28247 89
imp 3551 7300
imp 7294 28249
imp 28250 89
imp 28248 28251
imp 28252 89
imp 28253 89
imp 3581 28254
imp 28255 89
imp 28256 89
imp 21289 28257
imp 28258 89
imp 28259 89
all 28260
imp 28261 89
imp 7248 28262
imp 28263 21325
imp 28264 89
imp 7285 3605
imp 28266 89
imp 28267 89
all 28268
imp 28269 89
imp 3401 7300
imp 7294 28271
imp 28272 89
imp 28270 28273
imp 28274 89
imp 28275 89
imp 3603 28276
imp 28277 89
imp 28278 89
imp 7254 28279
imp 28280 89
imp 28281 89
all 28282
imp 28283 89
imp 7248 28284
imp 28285 7318
imp 28286 89
imp 7248 25622
imp 28288 7362
imp 28289 89
imp 28290 3656
imp 28287 28291
imp 28265 28292
all 28293
all 28294
all 28295
imp 207 28296
imp 3580 28297
all 28298
spec 3705 394 5729
spec 28299 903 28300
spec 28243 5 28301
mp 22253 28302 24113
= 0 5
spec 9622 5 9623
imp 16363 259
spec 1045 542 5729
spec 28306 5 28307
mp 1426 28308 5729
mp 255 28305 28309
subst 1835 5 0 5729 8484
mp 28304 28310 28311
intro 28312
mp 3580 28303 28313
spec 28157 127 28314
spec 28098 17 28315
spec 28024 142 28316
imp 26416 4019
imp 28318 89
imp 28319 89
all 28320
imp 28321 89
imp 28322 22209
imp 28323 89
imp 28324 89
imp 12557 28325
imp 28326 89
imp 28327 89
imp 26401 28328
imp 28329 89
imp 28330 89
all 28331
imp 28332 89
imp 3399 28333
imp 28334 27960
imp 28335 89
s 27935
+ 28337 1
= 28338 2817
imp 28339 89
all 28340
imp 28341 89
+ 2822 27935
= 17 28343
imp 28344 89
all 28345
imp 28346 89
imp 28347 89
imp 28342 28348
imp 28349 89
imp 28350 89
imp 2814 28351
imp 28352 89
imp 28353 89
imp 807 28354
imp 28355 89
imp 28356 89
all 28357
imp 28358 89
imp 28359 89
all 28360
imp 28361 89
imp 22580 119
imp 2690 28363
imp 22640 119
imp 10556 28365
all 28366
spec 1074 903 5729
spec 28367 1 28368
spec 28364 1174 28369
mp 22546 28370 5729
* 1375 127
s 28372
+ 28373 1
= 28374 2665
imp 28375 89
all 28376
imp 28377 89
+ 2670 28372
= 17 28379
imp 28380 89
all 28381
imp 28382 89
imp 28383 89
imp 28378 28384
imp 28385 89
imp 28386 89
imp 2662 28387
imp 28388 89
imp 28389 89
imp 807 28390
imp 28391 89
imp 28392 89
all 28393
imp 28394 89
imp 28395 89
all 28396
imp 28397 89
imp 16363 28398
spec 943 542 5729
spec 28399 5 28400
mp 1426 28401 5729
mp 28362 28371 28402
subst 28336 1 1174 28403 5729
mp 27932 28317 28404
mp 27903 28405 5729
mp 27880 28406 5729
subst 6388 21147 148 27857 28407
intro 28408
mp 4856 5729 5729
intro 28410
intro 28411
mp 27848 5729 28412
intro 28413
dne 28414
mp 4856 28409 28415
intro 28416
mp 22546 5729 5729
intro 28418
intro 28419
mp 27848 5729 28420
intro 28421
dne 28422
mp 22546 28417 28423
intro 28424
mp 27849 28425 5729
mp 27852 5729 28426
intro 28427
gen 28428
mp 27851 5729 28429
intro 28430
dne 28431
intro 28432
mp 4276 5729 5729
intro 28434
intro 28435
mp 4278 5729 28436
intro 28437
dne 28438
mp 4276 28433 28439
intro 28440
mp 4228 5729 5729
intro 28442
intro 28443
mp 4278 5729 28444
intro 28445
dne 28446
mp 4228 28441 28447
intro 28448
mp 4279 28449 5729
mp 27847 5729 28450
intro 28451
gen 28452
mp 4281 5729 28453
intro 28454
dne 28455
intro 28456
intro 28457
intro 28458
gen 28459
gen 28460
gen 28461
gen 28462
gen 28463
mp 4380 27846 28464
intro 28465
imp 4228 4339
imp 28467 89
imp 28468 89
all 28469
imp 6297 6388
imp 27880 28471
imp 28021 119
imp 5674 28473
all 28474
spec 4127 1 5729
spec 4126 142 28476
spec 28475 127 28477
spec 28472 17 28478
imp 7383 4019
imp 28480 89
imp 28481 89
all 28482
imp 28483 89
imp 28484 4462
imp 28485 89
imp 28486 89
imp 12557 28487
imp 28488 89
imp 28489 89
imp 27858 28490
imp 28491 89
imp 28492 89
all 28493
imp 28494 89
imp 3679 28495
imp 28496 27878
imp 28497 89
imp 5299 3201
imp 1268 28499
imp 16363 119
imp 2620 28501
all 28502
spec 1074 394 5729
spec 28503 5 28504
spec 28500 1 28505
mp 1303 28506 5729
mp 4228 28507 5729
subst 28498 5 1 28508 5729
mp 4276 28479 28509
mp 4338 28510 5729
intro 28511
mp 4338 5729 5729
intro 28513
intro 28514
mp 28467 5729 28515
intro 28516
dne 28517
mp 4338 28512 28518
intro 28519
mp 28467 5729 28444
intro 28521
dne 28522
mp 4228 28520 28523
intro 28524
mp 28468 28525 5729
mp 26887 5729 28526
intro 28527
gen 28528
mp 28470 5729 28529
intro 28530
dne 28531
intro 28532
mp 4165 5729 5729
intro 28534
intro 28535
mp 4167 5729 28536
intro 28537
dne 28538
mp 4165 28533 28539
intro 28540
mp 4139 5729 5729
intro 28542
intro 28543
mp 4167 5729 28544
intro 28545
dne 28546
mp 4139 28541 28547
intro 28548
mp 4168 28549 5729
mp 37 5729 28550
intro 28551
gen 28552
mp 4170 5729 28553
intro 28554
dne 28555
intro 28556
intro 28557
gen 28558
gen 28559
gen 28560
gen 28561
mp 4204 28466 28562
intro 28563
mp 4119 5729 5729
intro 28565
intro 28566
mp 4121 5729 28567
intro 28568
dne 28569
mp 2474 28570 5729
subst 779 1 0 28571 6270
mp 2475 5729 5729
intro 28573
intro 28574
mp 2477 5729 28575
intro 28576
dne 28577
mp 2474 28578 5729
subst 3201 0 1 28572 28579
mp 119 5729 28580
intro 28581
imp 2178 3605
imp 28583 89
imp 28584 89
all 28585
imp 28586 89
imp 3401 2151
imp 2113 28588
imp 28589 89
imp 28587 28590
imp 28591 89
imp 28592 89
imp 3408 28593
imp 28594 89
imp 28595 89
imp 4140 28596
imp 28597 89
imp 28598 89
all 28599
imp 28600 89
imp 2143 3605
imp 28602 89
imp 28603 89
all 28604
imp 28605 89
imp 28606 28590
imp 28607 89
imp 28608 89
imp 4685 28609
imp 28610 89
imp 28611 89
imp 3772 28612
imp 28613 89
imp 28614 89
all 28615
imp 28616 89
imp 28617 3201
imp 28601 28618
imp 4964 6588
imp 28620 89
imp 28621 89
all 28622
imp 28623 89
imp 6594 2391
imp 2345 28625
imp 28626 89
imp 28624 28627
imp 28628 89
imp 28629 89
imp 5169 28630
imp 28631 89
imp 28632 89
imp 4950 28633
imp 28634 89
imp 28635 89
all 28636
imp 28637 89
imp 2379 6588
imp 28639 89
imp 28640 89
all 28641
imp 28642 89
imp 28643 28627
imp 28644 89
imp 28645 89
imp 5187 28646
imp 28647 89
imp 28648 89
imp 2364 28649
imp 28650 89
imp 28651 89
all 28652
imp 28653 89
imp 28654 119
imp 28638 28655
all 28656
imp 3477 1880
imp 28658 89
imp 28659 89
all 28660
imp 28661 89
imp 1890 3487
imp 3388 28663
imp 28664 89
imp 28662 28665
imp 28666 89
imp 28667 89
imp 2205 28668
imp 28669 89
imp 28670 89
imp 3463 28671
imp 28672 89
imp 28673 89
all 28674
imp 28675 89
imp 3639 1880
imp 28677 89
imp 28678 89
all 28679
imp 28680 89
imp 28681 28665
imp 28682 89
imp 28683 89
imp 1848 28684
imp 28685 89
imp 28686 89
imp 3625 28687
imp 28688 89
imp 28689 89
all 28690
imp 28691 89
imp 28692 119
imp 28676 28693
all 28694
all 28695
spec 4100 17 5729
spec 28696 127 28697
spec 28657 5 28698
spec 28619 1 28699
mp 2473 5729 5729
intro 28701
intro 28702
mp 2477 5729 28703
intro 28704
dne 28705
mp 2440 28706 5729
mp 2472 28700 28707
mp 4118 5729 5729
intro 28709
intro 28710
mp 4121 5729 28711
intro 28712
dne 28713
mp 2440 28714 5729
mp 4117 28708 28715
mp 119 5729 28716
intro 28717
mp 2474 28582 28718
intro 28719
dne 28720
intro 28721
intro 28722
gen 28723
gen 28724
gen 28725
gen 28726
mp 4128 28564 28727
intro 28728
imp 4964 2381
imp 28730 89
imp 28731 89
all 28732
imp 28733 89
imp 28734 2394
imp 28735 89
imp 28736 89
imp 2442 28737
imp 28738 89
imp 28739 89
imp 4950 28740
imp 28741 89
imp 28742 89
all 28743
= 2220 394
imp 28745 89
imp 2334 28746
imp 28747 89
imp 28748 89
all 28749
imp 28750 89
= 2347 17
imp 28752 89
all 28753
imp 28754 89
imp 28755 89
imp 2346 28756
imp 2345 28757
imp 28758 89
imp 28751 28759
imp 28760 89
imp 28761 89
imp 2304 28762
imp 28763 89
imp 28764 89
imp 2303 28765
imp 28766 89
= 1975 542
imp 28768 89
imp 4835 28769
imp 28770 89
imp 28771 89
all 28772
imp 28773 89
= 3446 127
imp 28775 89
all 28776
imp 28777 89
imp 28778 89
imp 3401 28779
imp 3388 28780
imp 28781 89
imp 28774 28782
imp 28783 89
imp 28784 89
imp 26382 28785
imp 28786 89
imp 28787 89
imp 4821 28788
imp 28789 89
imp 3438 3605
imp 28791 89
imp 28792 89
all 28793
imp 28794 89
imp 28795 3613
imp 28796 89
imp 28797 89
imp 3408 28798
imp 28799 89
imp 28800 89
imp 3407 28801
imp 28802 89
= 142 127
imp 28803 28804
imp 28790 28805
= 4567 549
imp 28807 89
imp 26416 28808
imp 28809 89
imp 28810 89
all 28811
imp 28812 89
= 5534 142
imp 28814 89
all 28815
imp 28816 89
imp 28817 89
imp 6594 28818
imp 5533 28819
imp 28820 89
imp 28813 28821
imp 28822 89
imp 28823 89
imp 26402 28824
imp 28825 89
imp 28826 89
imp 26401 28827
imp 28828 89
= 394 5
imp 25159 28830
imp 28829 28831
all 28832
imp 6638 5168
imp 23022 25706
imp 28835 89
imp 28836 89
all 28837
imp 28838 89
imp 28839 25719
imp 28840 89
imp 28841 89
imp 28834 28842
imp 28843 89
imp 28844 89
imp 23008 28845
imp 28846 89
= 542 5
imp 25218 28848
imp 28847 28849
all 28850
all 28851
imp 7322 1847
imp 15501 25771
imp 28854 89
imp 28855 89
all 28856
imp 28857 89
imp 28858 25784
imp 28859 89
imp 28860 89
imp 28853 28861
imp 28862 89
imp 28863 89
imp 15487 28864
imp 28865 89
imp 6933 7339
imp 28867 89
imp 28868 89
all 28869
imp 28870 89
imp 7345 6600
imp 5303 28872
imp 28873 89
imp 28871 28874
imp 28875 89
imp 28876 89
imp 7323 28877
imp 28878 89
imp 28879 89
imp 6919 28880
imp 28881 89
imp 28882 2403
imp 28866 28883
all 28884
all 28885
all 28886
imp 5407 2336
imp 28888 89
imp 28889 89
all 28890
imp 28891 89
imp 2346 25885
imp 5360 28893
imp 28894 89
imp 28892 28895
imp 28896 89
imp 28897 89
imp 2304 28898
imp 28899 89
imp 28900 89
imp 5393 28901
imp 28902 89
imp 28229 2403
imp 28903 28904
all 28905
all 28906
all 28907
all 28908
spec 2410 394 5729
spec 28909 142 28910
spec 28887 127 28911
spec 28852 5 28912
spec 28833 17 28913
spec 28806 1 28914
mp 28767 28915 5729
mp 28742 28916 5729
mp 26887 5729 28917
intro 28918
gen 28919
mp 28744 5729 28920
intro 28921
dne 28922
mp 37 5729 28923
intro 28924
gen 28925
mp 4078 5729 28926
intro 28927
dne 28928
intro 28929
intro 28930
gen 28931
gen 28932
gen 28933
gen 28934
mp 4101 28729 28935
intro 28936
imp 1032 89
all 28938
spec 947 5 5729
imp 4198 89
all 28941
imp 28942 89
imp 2440 1825
imp 28944 4120
imp 28945 89
imp 28946 89
all 28947
spec 1918 5 7945
imp 4228 4986
imp 28950 89
imp 28951 89
all 28952
imp 28953 89
imp 28954 89
all 28955
imp 28956 89
spec 28955 1 5729
imp 1173 2080
imp 28959 89
imp 28960 89
imp 807 28961
imp 28962 89
imp 28963 89
all 28964
imp 28965 89
imp 28966 89
all 28967
imp 28968 89
imp 28969 28947
imp 28970 89
spec 4196 5 5729
mp 28969 5729 5729
mp 28946 28973 5729
intro 28974
mp 28971 28972 28975
intro 28976
mp 4198 28958 28977
intro 28978
mp 28957 5729 28979
intro 28980
gen 28981
mp 28948 28949 28982
intro 28983
dne 28984
mp 28943 5729 28985
intro 28986
gen 28987
mp 28939 28940 28988
intro 28989
dne 28990
gen 28991
gen 28992
mp 4060 28937 28993
intro 28994
imp 1504 1762
imp 2453 3987
imp 28997 89
imp 28998 89
all 28999
imp 29000 89
imp 3993 1811
imp 1804 29002
imp 29003 89
imp 29001 29004
imp 29005 89
imp 29006 89
imp 28996 29007
imp 29008 89
imp 29009 89
imp 2441 29010
imp 29011 89
imp 29012 89
all 29013
imp 29014 89
imp 2440 29015
imp 29016 2476
imp 29017 89
imp 2143 3987
imp 29019 89
imp 29020 89
all 29021
imp 29022 89
imp 3993 2151
imp 2113 29024
imp 29025 89
imp 29023 29026
imp 29027 89
imp 29028 89
imp 3985 29029
imp 29030 89
imp 29031 89
imp 3772 29032
imp 29033 89
imp 29034 89
all 29035
imp 29036 89
imp 3810 29037
imp 29038 3814
imp 29039 89
imp 29040 206
spec 4015 17 5729
spec 29041 5 29042
imp 972 119
imp 1565 29044
all 29045
spec 1074 0 5729
spec 29046 1 29047
spec 29045 51 29048
mp 972 29049 5729
mp 846 29050 5729
subst 4165 1 51 29051 5729
mp 29018 29043 29052
intro 29053
mp 4041 5729 5729
intro 29055
intro 29056
mp 4043 5729 29057
intro 29058
dne 29059
mp 4041 29054 29060
intro 29061
mp 972 5729 5729
intro 29063
intro 29064
mp 4043 5729 29065
intro 29066
dne 29067
mp 972 29062 29068
intro 29069
mp 4044 29070 5729
mp 1360 5729 29071
intro 29072
gen 29073
mp 4046 5729 29074
intro 29075
dne 29076
intro 29077
gen 29078
gen 29079
mp 4050 28995 29080
intro 29081
mp 1912 5729 5729
intro 29083
intro 29084
mp 4012 5729 29085
intro 29086
dne 29087
mp 1911 29088 5729
mp 206 5729 29089
intro 29090
imp 1793 3987
imp 29092 89
imp 29093 89
all 29094
imp 29095 89
imp 29096 29004
imp 29097 89
imp 29098 89
imp 3985 29099
imp 29100 89
imp 29101 89
imp 1761 29102
imp 29103 89
imp 29104 89
all 29105
imp 29106 89
imp 29107 206
spec 4009 5 5729
spec 29108 1 29109
mp 4011 5729 5729
intro 29111
intro 29112
mp 4012 5729 29113
intro 29114
dne 29115
mp 1841 29116 5729
mp 4007 29110 29117
mp 206 5729 29118
intro 29119
mp 1911 29091 29120
intro 29121
dne 29122
intro 29123
gen 29124
gen 29125
mp 4016 29082 29126
intro 29127
= 8 51
imp 29129 89
all 29130
imp 29131 89
imp 29132 89
spec 2416 1 5729
spec 2415 51 29134
spec 125 1 5729
spec 124 51 29136
spec 770 1 5729
mp 768 29138 5729
mp 769 29137 29139
mp 29132 5729 29140
intro 29141
mp 786 29135 29142
mp 4009 5729 29143
intro 29144
spec 3983 1 5729
spec 3982 51 29146
mp 29132 29147 5729
mp 4009 5729 29148
intro 29149
mp 29133 29145 29150
intro 29151
dne 29152
gen 29153
mp 4010 29128 29154
intro 29155
imp 4076 2204
imp 2402 2364
all 29158
imp 6291 3625
all 29160
all 29161
spec 2297 127 5729
spec 29162 17 29163
spec 29159 5 29164
spec 29157 1 29165
mp 1822 29166 5729
mp 1760 29167 5729
mp 1360 5729 29168
intro 29169
gen 29170
mp 1824 5729 29171
intro 29172
dne 29173
intro 29174
gen 29175
intro 29176
gen 29177
gen 29178
mp 3984 29156 29179
intro 29180
* 3186 17
= 29182 1
* 69 127
* 378 142
= 29185 1
* 20598 127
= 15823 2758
+ 3514 1
= 29189 542
imp 29190 89
all 29191
imp 29192 89
imp 29193 1082
= 1084 3513
imp 29195 89
all 29196
imp 29197 89
= 1089 3929
= 184 17714
imp 29200 89
all 29201
imp 29202 89
imp 29203 831
all 29204
all 29205
s 17637
* 29207 5
s 29208
= 1100 29209
imp 29210 89
all 29211
imp 29212 89
* 1 29209
+ 29214 394
= 17 29215
imp 29216 89
all 29217
imp 29218 89
imp 29219 89
imp 29213 29220
imp 29221 89
imp 29222 89
imp 29206 29223
imp 29224 89
imp 29225 89
imp 807 29226
imp 29227 89
imp 29228 89
all 29229
imp 29230 89
imp 29231 89
all 29232
imp 29233 89
imp 29234 1209
imp 29235 89
imp 29236 89
imp 29199 29237
imp 29238 89
imp 29239 89
all 29240
imp 29241 89
imp 29242 89
all 29243
imp 29244 89
imp 29245 89
all 29246
imp 29247 89
imp 29248 89
all 29249
imp 29250 89
imp 29198 29251
imp 29252 89
imp 29194 29253
imp 29254 89
= 15833 3824
+ 1233 1090
= 184 29257
imp 29258 89
all 29259
imp 29260 89
imp 29261 831
all 29262
all 29263
s 3505
* 29265 5
s 29266
= 592 29267
imp 29268 89
all 29269
imp 29270 89
* 1 29267
+ 29272 142
= 17 29273
imp 29274 89
all 29275
imp 29276 89
imp 29277 89
imp 29271 29278
imp 29279 89
imp 29280 89
imp 29264 29281
imp 29282 89
imp 29283 89
imp 807 29284
imp 29285 89
imp 29286 89
all 29287
imp 29288 89
imp 29289 89
all 29290
imp 29291 89
* 70 142
= 29293 5
imp 5299 29294
imp 2515 29295
imp 29292 29296
imp 29256 29297
imp 29255 29298
+ 3938 1
= 29300 549
imp 29301 89
all 29302
imp 29303 89
imp 29304 3400
= 3402 3937
imp 29306 89
all 29307
imp 29308 89
= 6998 29257
+ 5321 1092
= 184 29311
imp 29312 89
all 29313
imp 29314 89
imp 29315 831
all 29316
all 29317
s 3838
* 29319 5
s 29320
= 1100 29321
imp 29322 89
all 29323
imp 29324 89
* 1 29321
+ 29326 394
= 17 29327
imp 29328 89
all 29329
imp 29330 89
imp 29331 89
imp 29325 29332
imp 29333 89
imp 29334 89
imp 29318 29335
imp 29336 89
imp 29337 89
imp 807 29338
imp 29339 89
imp 29340 89
all 29341
imp 29342 89
imp 29343 89
all 29344
imp 29345 89
* 59 853
= 29347 17
imp 29348 89
imp 1200 29349
imp 29350 89
imp 29351 89
imp 7058 29352
imp 29353 89
imp 29354 89
imp 29346 29355
imp 29356 89
imp 29357 89
imp 29310 29358
imp 29359 89
imp 29360 89
all 29361
imp 29362 89
imp 29363 89
all 29364
imp 29365 89
imp 29366 89
all 29367
imp 29368 89
imp 29369 89
all 29370
imp 29371 89
imp 29309 29372
imp 29373 89
imp 29305 29374
imp 29375 89
+ 542 549
= 29377 3513
= 184 3846
imp 29379 89
all 29380
imp 29381 89
imp 29382 831
all 29383
all 29384
s 3929
* 29386 5
s 29387
= 1100 29388
imp 29389 89
all 29390
imp 29391 89
* 1 29388
+ 29393 394
= 17 29394
imp 29395 89
all 29396
imp 29397 89
imp 29398 89
imp 29392 29399
imp 29400 89
imp 29401 89
imp 29385 29402
imp 29403 89
imp 29404 89
imp 807 29405
imp 29406 89
imp 29407 89
all 29408
imp 29409 89
imp 29410 89
all 29411
imp 29412 89
imp 16363 1428
imp 1426 29414
imp 29413 29415
imp 29378 29416
imp 29376 29417
all 29418
+ 29265 1
= 29420 720
imp 29421 89
all 29422
imp 29423 89
imp 29424 5168
= 5505 3505
imp 29426 89
all 29427
imp 29428 89
= 7188 3846
+ 7255 5321
= 184 29431
imp 29432 89
all 29433
imp 29434 89
imp 29435 831
all 29436
all 29437
s 17714
* 29439 5
s 29440
= 1100 29441
imp 29442 89
all 29443
imp 29444 89
* 1 29441
+ 29446 394
= 17 29447
imp 29448 89
all 29449
imp 29450 89
imp 29451 89
imp 29445 29452
imp 29453 89
imp 29454 89
imp 29438 29455
imp 29456 89
imp 29457 89
imp 807 29458
imp 29459 89
imp 29460 89
all 29461
imp 29462 89
imp 29463 89
all 29464
imp 29465 89
* 59 1090
= 29467 17
imp 29468 89
imp 1200 29469
imp 29470 89
imp 29471 89
imp 7213 29472
imp 29473 89
imp 29474 89
imp 29466 29475
imp 29476 89
imp 29477 89
imp 29430 29478
imp 29479 89
imp 29480 89
all 29481
imp 29482 89
imp 29483 89
all 29484
imp 29485 89
imp 29486 89
all 29487
imp 29488 89
imp 29489 89
all 29490
imp 29491 89
imp 29429 29492
imp 29493 89
imp 29425 29494
imp 29495 89
+ 549 720
= 29497 3937
= 184 17637
imp 29499 89
all 29500
imp 29501 89
imp 29502 831
all 29503
all 29504
s 29257
* 29506 5
s 29507
= 1100 29508
imp 29509 89
all 29510
imp 29511 89
* 1 29508
+ 29513 394
= 17 29514
imp 29515 89
all 29516
imp 29517 89
imp 29518 89
imp 29512 29519
imp 29520 89
imp 29521 89
imp 29505 29522
imp 29523 89
imp 29524 89
imp 807 29525
imp 29526 89
imp 29527 89
all 29528
imp 29529 89
imp 29530 89
all 29531
imp 29532 89
imp 12100 5607
imp 2620 29534
imp 29533 29535
imp 29498 29536
imp 29496 29537
all 29538
all 29539
+ 29386 1
= 29541 853
imp 29542 89
all 29543
imp 29544 89
imp 29545 6638
= 6453 3929
imp 29547 89
all 29548
imp 29549 89
+ 1138 127
= 29551 17637
+ 7456 7255
= 184 29553
imp 29554 89
all 29555
imp 29556 89
imp 29557 831
all 29558
all 29559
s 29311
* 29561 5
s 29562
= 1100 29563
imp 29564 89
all 29565
imp 29566 89
* 1 29563
+ 29568 394
= 17 29569
imp 29570 89
all 29571
imp 29572 89
imp 29573 89
imp 29567 29574
imp 29575 89
imp 29576 89
imp 29560 29577
imp 29578 89
imp 29579 89
imp 807 29580
imp 29581 89
imp 29582 89
all 29583
imp 29584 89
imp 29585 89
all 29586
imp 29587 89
* 59 1233
= 29589 17
imp 29590 89
imp 1200 29591
imp 29592 89
imp 29593 89
imp 13009 29594
imp 29595 89
imp 29596 89
imp 29588 29597
imp 29598 89
imp 29599 89
imp 29552 29600
imp 29601 89
imp 29602 89
all 29603
imp 29604 89
imp 29605 89
all 29606
imp 29607 89
imp 29608 89
all 29609
imp 29610 89
imp 29611 89
all 29612
imp 29613 89
imp 29550 29614
imp 29615 89
imp 29546 29616
imp 29617 89
imp 1200 3900
imp 3898 29619
imp 3874 29620
imp 3837 29621
imp 29618 29622
all 29623
all 29624
all 29625
+ 29506 1
= 29627 1090
imp 29628 89
all 29629
imp 29630 89
imp 29631 1082
= 6551 29257
imp 29633 89
all 29634
imp 29635 89
+ 1101 127
= 29637 3838
+ 7606 7456
= 184 29639
imp 29640 89
all 29641
imp 29642 89
imp 29643 831
all 29644
all 29645
s 29431
* 29647 5
s 29648
= 1100 29649
imp 29650 89
all 29651
imp 29652 89
* 1 29649
+ 29654 394
= 17 29655
imp 29656 89
all 29657
imp 29658 89
imp 29659 89
imp 29653 29660
imp 29661 89
imp 29662 89
imp 29646 29663
imp 29664 89
imp 29665 89
imp 807 29666
imp 29667 89
imp 29668 89
all 29669
imp 29670 89
imp 29671 89
all 29672
imp 29673 89
imp 13164 1206
imp 29675 89
imp 29676 89
imp 29674 29677
imp 29678 89
imp 29679 89
imp 29638 29680
imp 29681 89
imp 29682 89
all 29683
imp 29684 89
imp 29685 89
all 29686
imp 29687 89
imp 29688 89
all 29689
imp 29690 89
imp 29691 89
all 29692
imp 29693 89
imp 29636 29694
imp 29695 89
imp 29632 29696
imp 29697 89
imp 1166 1306
imp 29234 29699
imp 29199 29700
imp 29698 29701
all 29702
all 29703
all 29704
all 29705
+ 3847 1
= 29707 542
imp 29708 89
all 29709
imp 29710 89
imp 29711 1082
= 1084 3846
imp 29713 89
all 29714
imp 29715 89
= 1089 17714
+ 8185 7606
= 184 29718
imp 29719 89
all 29720
imp 29721 89
imp 29722 831
all 29723
all 29724
s 29553
* 29726 5
s 29727
= 1100 29728
imp 29729 89
all 29730
imp 29731 89
* 1 29728
+ 29733 394
= 17 29734
imp 29735 89
all 29736
imp 29737 89
imp 29738 89
imp 29732 29739
imp 29740 89
imp 29741 89
imp 29725 29742
imp 29743 89
imp 29744 89
imp 807 29745
imp 29746 89
imp 29747 89
all 29748
imp 29749 89
imp 29750 89
all 29751
imp 29752 89
imp 29753 1209
imp 29754 89
imp 29755 89
imp 29717 29756
imp 29757 89
imp 29758 89
all 29759
imp 29760 89
imp 29761 89
all 29762
imp 29763 89
imp 29764 89
all 29765
imp 29766 89
imp 29767 89
all 29768
imp 29769 89
imp 29716 29770
imp 29771 89
imp 29712 29772
imp 29773 89
= 1231 29257
imp 29346 1307
imp 29775 29776
imp 29774 29777
all 29778
all 29779
all 29780
all 29781
all 29782
spec 1316 2758 5729
spec 29783 142 29784
spec 29706 127 29785
spec 29626 394 29786
spec 29540 1 29787
spec 29419 5 29788
spec 29299 17 29789
mp 3928 29790 5729
= 1 3824
spec 22887 142 22888
refl 2758
law 29794
subst 29792 2758 15823 29793 29795
mp 29188 29791 29796
mp 3965 29797 5729
mp 1623 29798 5729
mp 2515 29799 5729
* 5 3314
* 3314 142
= 1 29802
* 3314 1
* 17 268
= 29804 29805
spec 26367 17 26368
spec 29806 127 29807
refl 29187
law 29809
subst 29803 29187 29801 29808 29810
= 29185 4567
refl 29184
law 29813
subst 29812 69 20598 20604 29814
subst 29186 29187 29801 29808 29815
subst 29186 29801 29187 29811 29816
subst 29186 29187 1 29800 29817
= 1 29185
subst 29819 29184 29801 29816 29814
* 3314 5
* 25322 17
= 29822 1
* 17 5146
* 127 3309
= 29825 1
* 127 70
= 2100 29827
* 3092 1
* 142 59
= 29829 29830
all 29831
spec 86 17 5729
spec 29832 5 29833
spec 29828 127 29834
subst 29819 29184 29824 29835 29814
subst 29826 29184 29187 29815 29836
subst 29826 29187 29801 29808 29837
* 17 163
* 127 161
= 29840 268
refl 29839
law 29842
subst 29841 163 5146 20054 29843
* 25322 1
* 127 1806
= 29845 29846
spec 29832 127 29833
spec 29847 5 29848
subst 29823 29839 29824 29844 29849
subst 29823 29824 29801 29838 29850
= 29182 2220
refl 3966
law 29853
subst 29852 378 3314 26711 29854
subst 29183 29821 29801 29851 29855
subst 29183 29801 29184 29820 29856
subst 29183 29184 1 29818 29857
intro 29858
intro 29859
intro 29860
intro 29861
gen 29862
gen 29863
gen 29864
gen 29865
gen 29866
gen 29867
mp 3977 29181 29868
intro 29869
imp 2379 1880
imp 29871 89
imp 29872 89
all 29873
imp 29874 89
imp 1890 2391
imp 2345 29876
imp 29877 89
imp 29875 29878
imp 29879 89
imp 29880 89
imp 1848 29881
imp 29882 89
imp 29883 89
imp 2364 29884
imp 29885 89
imp 29886 89
all 29887
imp 29888 89
imp 29889 2434
imp 5503 29890
imp 2154 1612
imp 29892 89
imp 29893 89
imp 807 29894
imp 29895 89
imp 29896 89
all 29897
imp 29898 89
imp 29899 89
all 29900
imp 29901 89
imp 6294 3804
imp 29902 29903
all 29904
imp 5553 1835
imp 19808 29906
all 29907
all 29908
imp 2113 29909
spec 3797 127 5729
spec 29910 17 29911
mp 1804 5729 5729
intro 29913
intro 29914
mp 3809 5729 29915
intro 29916
dne 29917
mp 1804 29912 29918
spec 29905 5 29919
spec 29891 1 29920
mp 1997 29921 5729
imp 4235 29889
imp 29923 4894
imp 29924 89
imp 29925 29889
imp 4235 29926
imp 1878 2381
imp 29928 89
imp 29929 89
all 29930
imp 29931 89
imp 2346 1895
imp 1889 29933
imp 29934 89
imp 29932 29935
imp 29936 89
imp 29937 89
imp 2365 29938
imp 29939 89
imp 29940 89
imp 1846 29941
imp 29942 89
imp 29943 89
all 29944
imp 29945 89
imp 1841 29946
imp 29947 1913
imp 29948 89
imp 29949 29946
imp 1841 29950
all 29951
spec 3802 5 5729
spec 29952 127 29953
spec 29927 1 29954
mp 3810 29955 5729
mp 3816 29956 5729
mp 3791 29922 29957
intro 29958
intro 29959
gen 29960
gen 29961
intro 29962
gen 29963
gen 29964
mp 3823 29870 29965
intro 29966
mp 1910 5729 5729
intro 29968
intro 29969
mp 1914 5729 29970
intro 29971
dne 29972
mp 1841 29973 5729
intro 29974
intro 29975
gen 29976
gen 29977
gen 29978
mp 3803 29967 29979
intro 29980
= 52 17
imp 29982 89
imp 2453 29983
imp 29984 89
imp 29985 89
all 29986
imp 29987 89
= 1806 51
imp 29989 89
all 29990
imp 29991 89
imp 29992 89
imp 3580 29993
imp 1804 29994
imp 29995 89
imp 29988 29996
imp 29997 89
imp 29998 89
imp 4017 29999
imp 30000 89
imp 30001 89
imp 2441 30002
imp 30003 89
imp 1762 1847
imp 2178 1795
imp 30006 89
imp 30007 89
all 30008
imp 30009 89
imp 30010 3780
imp 30011 89
imp 30012 89
imp 30005 30013
imp 30014 89
imp 30015 89
imp 4140 30016
imp 30017 89
imp 3655 3804
all 30019
imp 30018 30020
imp 5693 1835
all 30022
imp 29886 30023
all 30024
imp 28091 1835
all 30026
imp 6291 30027
all 30028
all 30029
spec 2945 127 5729
spec 30030 5 30031
spec 30025 17 30032
spec 30021 51 30033
imp 206 1847
imp 2178 3745
imp 30036 89
imp 30037 89
all 30038
imp 30039 89
imp 5737 89
imp 207 30041
imp 2113 30042
imp 30043 89
imp 30040 30044
imp 30045 89
imp 30046 89
imp 30035 30047
imp 30048 89
imp 30049 89
imp 4140 30050
imp 30051 89
imp 2453 30052
imp 2113 30053
imp 2379 3745
imp 30055 89
imp 30056 89
all 30057
imp 30058 89
= 2347 51
imp 30060 89
all 30061
imp 30062 89
imp 30063 89
imp 207 30064
imp 2345 30065
imp 30066 89
imp 30059 30067
imp 30068 89
imp 30069 89
imp 3743 30070
imp 30071 89
imp 30072 89
imp 2364 30073
imp 30074 89
imp 4564 30075
imp 2345 30076
all 30077
spec 3770 127 5729
spec 30078 17 30079
spec 30054 5 30080
mp 1804 30081 5729
mp 1997 30082 5729
mp 30004 30034 30083
spec 29890 1 30084
mp 3791 30085 5729
intro 30086
intro 30087
gen 30088
gen 30089
intro 30090
gen 30091
gen 30092
mp 3798 29981 30093
intro 30094
imp 665 777
imp 1804 30096
spec 26110 17 26111
spec 30097 51 30098
mp 1889 30099 5729
mp 1845 30100 5729
mp 26100 26101 30101
intro 30102
dne 30103
intro 30104
mp 1846 5729 30105
imp 1878 259
imp 2017 259
all 30108
spec 2488 17 5729
spec 7856 17 7861
mp 7854 30111 7863
mp 1889 30112 5729
mp 523 30110 30113
spec 30109 5 30114
spec 30107 1 30115
mp 1722 30116 5729
mp 259 27830 30117
mp 9620 30118 27832
intro 30119
mp 206 30120 5729
intro 30121
dne 30122
intro 30123
mp 3743 5729 30124
imp 53 89
imp 1722 30126
imp 30127 89
spec 3748 1 5729
mp 1722 5729 5729
spec 53 1 5729
mp 53 30130 30131
intro 30132
mp 30128 30129 30133
intro 30134
mp 3750 5729 30135
= 17 51
= 51 17
= 51 1
imp 30139 89
imp 777 30140
spec 204 51 5729
spec 30141 17 30142
mp 1889 30143 5729
subst 2434 17 51 5729 9069
mp 30138 30144 30145
intro 30146
spec 770 17 5729
mp 3754 30148 5729
mp 30137 30147 30149
intro 30150
intro 30151
intro 30152
mp 3757 30136 30153
intro 30154
mp 3760 30125 30155
intro 30156
mp 3763 30106 30157
intro 30158
intro 30159
intro 30160
gen 30161
gen 30162
gen 30163
mp 3771 30095 30164
intro 30165
imp 1359 89
imp 6365 89
imp 5697 89
all 30169
imp 30170 89
imp 30168 30171
spec 791 127 5729
spec 30172 17 30173
mp 30167 30174 5729
* 591 17
* 5 313
= 30176 30177
* 17 591
= 10477 30179
* 127 593
= 10478 30181
* 1076 394
* 142 903
= 30183 30184
= 69 208
imp 30186 89
all 30187
spec 213 59 5729
= 0 59
spec 9622 59 9623
spec 26132 1 26133
mp 255 30192 28309
imp 4139 259
spec 1045 127 5729
spec 30194 1 30195
mp 1200 30196 5729
mp 259 30193 30197
mp 263 30191 30198
= 1 69
refl 59
law 30201
subst 30200 59 0 5729 30202
mp 30190 30199 30203
intro 30204
mp 100 30189 30205
* 1276 542
* 394 1076
= 30207 30208
* 30207 208
* 30208 208
= 30210 30211
* 1241 549
* 30213 208
* 542 1276
* 30215 208
= 30214 30216
= 30213 30215
imp 30217 30218
* 1375 720
* 30220 208
= 30221 236
= 30220 5
imp 30222 30223
all 30224
spec 244 30207 5729
spec 30225 30208 30226
spec 30219 1 30227
* 30213 1
* 30215 1
= 30229 30230
* 30213 378
= 30232 1
* 69 542
* 1276 30234
* 30208 69
* 378 549
* 1241 30237
= 30238 1
= 27935 1
* 27904 5
* 30241 394
* 27907 17
* 30243 542
= 30244 1
* 5 3304
* 17 25377
* 5 30247
+ 30246 30248
* 30215 378
= 1 30250
= 30250 1
+ 394 25377
* 30253 20598
+ 542 25402
* 30255 3314
= 30256 1
* 394 20598
* 25377 20598
+ 30258 30259
* 542 3314
* 25402 3314
+ 30261 30262
= 30263 1
+ 30246 30259
* 17 25118
+ 30266 30262
+ 30266 1
= 30267 30268
= 30262 1
* 5 18383
* 394 30271
* 17 19848
* 542 30273
= 30274 1
* 394 18383
* 5 30276
* 542 19848
* 17 30278
= 30279 70
= 30278 1
* 3304 549
* 25118 1
* 127 2347
= 30283 30284
spec 29832 394 29833
spec 30285 549 30286
* 19624 549
* 542 127
* 30289 720
= 30290 25809
= 2347 18254
spec 66 394 5729
spec 30292 17 30293
refl 30288
law 30295
subst 30291 19624 3304 30294 30296
= 1 30290
* 30289 1
* 542 268
= 30299 30300
* 5202 1
* 549 59
= 30302 30303
all 30304
spec 86 394 5729
spec 30305 17 30306
spec 30301 549 30307
subst 30298 30288 30276 30308 30296
subst 30281 30288 30282 30297 30309
subst 30281 30282 30247 30287 30310
refl 30277
law 30312
subst 30280 30276 30247 30311 30313
* 1649 18383
* 18367 1
* 17 2347
= 30316 30317
spec 26367 394 26368
spec 30318 18383 30319
* 3060 18383
* 18614 19848
* 1 19848
= 30322 30323
spec 30292 5 30293
refl 30321
law 30326
subst 30324 3060 1649 30325 30327
= 1 30322
* 18614 1
* 542 70
= 30330 30331
spec 30305 5 30306
spec 30332 18383 30333
subst 30329 30321 30272 30334 30327
subst 30275 30321 30315 30328 30335
subst 30275 30315 30277 30320 30336
subst 30275 30277 30248 30314 30337
* 549 20598
* 394 30339
* 720 3314
* 542 30341
= 30342 2347
= 30341 1
* 5 5188
* 17 11131
= 30346 70
= 5534 25809
spec 66 549 5729
spec 30348 17 30349
refl 30345
law 30351
subst 30347 5188 18383 30350 30352
* 1693 17
* 17 720
* 30355 1
* 17 5534
= 30356 30357
spec 26367 549 26368
spec 30358 17 30359
* 5202 17
* 8072 127
= 30362 1975
spec 30348 5 30349
refl 30361
law 30365
subst 30363 5202 1693 30364 30366
= 1 30362
* 8072 1
* 720 70
= 30369 30370
* 19308 1
* 853 59
= 30372 30373
all 30374
spec 86 549 5729
spec 30375 5 30376
spec 30371 17 30377
subst 30368 30361 30339 30378 30366
subst 30344 30361 30354 30367 30379
subst 30344 30354 30345 30360 30380
subst 30344 30345 30271 30353 30381
refl 30340
law 30383
subst 30343 30339 30271 30382 30384
* 25402 1
* 542 5534
= 30386 30387
spec 30305 549 30306
spec 30388 20598 30389
subst 30270 30340 30272 30385 30390
subst 30270 30272 30248 30338 30391
refl 30265
law 30393
subst 30269 30259 30248 30392 30394
+ 1 30262
= 30263 30396
= 30261 1
* 5 19624
* 17 30289
= 30400 70
refl 30399
law 30402
subst 30401 19624 3304 30294 30403
* 1649 17
spec 30318 17 30319
* 3060 17
* 18614 127
= 30408 1975
refl 30407
law 30410
subst 30409 3060 1649 30325 30411
= 1 30408
spec 30332 17 30333
subst 30413 30407 30258 30414 30411
subst 30398 30407 30405 30412 30415
subst 30398 30405 30399 30406 30416
subst 30398 30399 30246 30404 30417
refl 30260
law 30419
subst 30397 30258 30246 30418 30420
subst 30264 30265 30249 30395 30421
* 30255 1
+ 2347 30386
= 30423 30424
* 15708 1
+ 3446 59
= 30426 30427
all 30428
spec 80 394 5729
spec 30429 25377 30430
spec 30425 20598 30431
subst 30257 30260 30249 30422 30432
* 30253 69
* 30255 378
= 30435 30423
refl 30434
law 30437
subst 30436 69 20598 20604 30438
* 1 378
= 30250 30440
= 30215 1
* 394 24669
+ 51 720
* 542 30444
= 30445 1
* 394 51
+ 30447 25377
+ 18318 25402
+ 1 25402
= 30449 30450
spec 53 394 5729
refl 30448
law 30453
subst 30451 30447 394 30452 30454
= 18315 18319
* 549 8
+ 5202 3446
= 30457 30458
all 30459
spec 74 394 5729
spec 30460 51 30461
spec 30456 549 30462
subst 30446 30448 30253 30455 30463
= 30215 2347
= 1276 1
+ 1 720
= 5505 30467
spec 15 549 5729
spec 30468 51 30469
+ 720 51
= 1 30471
= 30471 1
+ 720 0
s 30474
= 30475 208
add0 549
law 30477
refl 24776
law 30479
subst 30476 15675 549 30478 30480
addS 549 0
law 30482
subst 30473 24776 1076 30481 30483
refl 24773
law 30485
subst 30472 24773 1076 30484 30486
subst 30466 24773 24669 30470 30487
refl 30208
law 30489
subst 30465 1076 24669 30488 30490
subst 30442 30443 30253 30464 30491
refl 30236
law 30493
subst 30441 30208 30253 30492 30494
subst 30252 30434 30254 30439 30495
subst 30252 30254 30249 30433 30496
subst 30251 30236 30249 30497 30494
+ 20598 30271
* 30499 394
+ 3314 30273
* 30501 542
= 30502 1
* 20598 394
* 30271 394
+ 30504 30505
* 3314 542
* 30273 542
+ 30507 30508
= 30509 1
+ 30246 30505
+ 30266 30508
= 30512 30268
= 30508 1
* 18383 394
* 5 30515
* 19848 542
* 17 30517
= 30518 70
= 30517 1
* 17 20158
* 127 21874
= 30522 268
spec 30348 394 30349
refl 30521
law 30525
subst 30523 20158 25377 30524 30526
* 19848 1
* 127 5534
= 30528 30529
spec 29832 549 29833
spec 30530 394 30531
subst 30520 30521 30247 30527 30532
refl 30516
law 30534
subst 30519 30515 30247 30533 30535
* 30273 1
* 17 30528
= 30537 30538
spec 26367 18383 26368
spec 30539 394 30540
subst 30514 30516 30248 30536 30541
refl 30511
law 30543
subst 30513 30505 30248 30542 30544
+ 1 30508
= 30509 30546
spec 29806 394 29807
refl 30506
law 30549
subst 30547 30504 30246 30548 30550
subst 30510 30511 30249 30545 30551
* 30501 1
+ 29804 30537
= 30553 30554
+ 25322 5
* 30556 1
+ 29845 59
= 30557 30558
all 30559
spec 80 20598 5729
spec 30560 30271 30561
spec 30555 394 30562
subst 30503 30506 30249 30552 30563
= 30244 18254
= 30243 1
+ 17 18383
* 30567 5
+ 127 19848
* 30569 17
= 30570 1
* 18383 5
+ 69 30572
* 19848 17
+ 378 30574
= 30575 1
+ 20598 30572
+ 3314 30574
= 30578 20610
= 30574 1
* 17 1693
* 127 30355
= 30582 1
* 20598 549
spec 29806 549 29807
* 69 549
* 378 720
= 30587 25809
refl 30586
law 30589
subst 30588 69 20598 20604 30590
= 1 30587
spec 29828 549 29834
subst 30592 30586 30581 30593 30590
subst 30583 30586 30584 30591 30594
subst 30583 30584 30271 30585 30595
* 17 5202
* 127 8072
= 30598 268
refl 30597
law 30600
subst 30599 5202 1693 30364 30601
spec 30530 5 30531
subst 30580 30597 30581 30602 30603
subst 30580 30581 30271 30596 30604
refl 30577
law 30606
subst 30579 30572 30271 30605 30607
+ 1 30574
= 30575 30609
refl 30573
law 30611
subst 30610 69 20598 20604 30612
subst 30576 30577 30499 30608 30613
* 30569 1
+ 268 30528
= 30615 30616
* 20673 1
+ 1806 59
= 30618 30619
all 30620
spec 80 17 5729
spec 30621 18383 30622
spec 30617 5 30623
subst 30571 30573 30499 30614 30624
= 30243 2220
= 27907 1
* 24669 17
* 30444 127
= 30629 1
* 51 17
+ 30631 5188
* 51 127
+ 30633 11131
= 30634 1
+ 17 5188
+ 127 11131
= 30637 128
refl 30636
law 30639
subst 30638 5188 18383 30350 30640
+ 1 11131
= 30634 30642
spec 56 17 5729
refl 30632
law 30645
subst 30643 30631 17 30644 30646
subst 30635 30636 30567 30641 30647
* 30444 1
+ 55 5534
= 30649 30650
spec 18279 549 18280
spec 30651 17 30652
subst 30630 30632 30567 30648 30653
= 27907 1975
refl 27904
law 30656
subst 30655 1076 24669 30488 30657
subst 30627 30628 30567 30654 30658
refl 30241
law 30660
subst 30626 27904 30567 30659 30661
subst 30566 30568 30499 30625 30662
refl 30242
law 30664
subst 30565 30241 30499 30663 30665
subst 30245 30500 30249 30564 30666
subst 30245 30249 30236 30498 30667
= 1 30244
s 28027
+ 30670 1
= 30671 2665
imp 30672 89
all 30673
imp 30674 89
+ 2670 28027
= 17 30676
imp 30677 89
all 30678
imp 30679 89
imp 30680 89
imp 30675 30681
imp 30682 89
imp 30683 89
imp 2662 30684
imp 30685 89
imp 30686 89
imp 807 30687
imp 30688 89
imp 30689 89
all 30690
imp 30691 89
imp 30692 89
all 30693
imp 30694 89
s 28101
+ 30696 1
= 30697 2732
imp 30698 89
all 30699
imp 30700 89
+ 2737 28101
= 17 30702
imp 30703 89
all 30704
imp 30705 89
imp 30706 89
imp 30701 30707
imp 30708 89
imp 30709 89
imp 2729 30710
imp 30711 89
imp 30712 89
imp 807 30713
imp 30714 89
imp 30715 89
all 30716
imp 30717 89
imp 30718 89
all 30719
imp 30720 89
+ 1076 142
= 30722 1276
= 10781 1276
imp 30724 89
all 30725
imp 30726 89
imp 30727 3400
= 6677 1241
imp 30729 89
all 30730
imp 30731 89
+ 2569 127
= 30733 1139
= 592 10702
imp 30735 89
all 30736
imp 30737 89
+ 10707 142
= 17 30739
imp 30740 89
all 30741
imp 30742 89
imp 30743 89
imp 30738 30744
imp 30745 89
imp 30746 89
imp 10699 30747
imp 30748 89
imp 30749 89
imp 807 30750
imp 30751 89
imp 30752 89
all 30753
imp 30754 89
imp 30755 89
all 30756
imp 30757 89
imp 30758 29352
imp 30759 89
imp 30760 89
imp 10826 30761
imp 30762 89
imp 30763 89
imp 30734 30764
imp 30765 89
imp 30766 89
all 30767
imp 30768 89
imp 30769 89
all 30770
imp 30771 89
imp 30772 89
all 30773
imp 30774 89
imp 30775 89
all 30776
imp 30777 89
imp 30732 30778
imp 30779 89
imp 30728 30780
imp 30781 89
+ 2663 1
= 30783 1241
imp 30784 89
all 30785
imp 30786 89
imp 30787 5168
= 5250 1375
imp 30789 89
all 30790
imp 30791 89
+ 1139 127
= 30793 1102
= 184 10324
imp 30795 89
all 30796
imp 30797 89
imp 30798 831
all 30799
all 30800
s 8263
* 30802 5
s 30803
= 1100 30804
imp 30805 89
all 30806
imp 30807 89
* 1 30804
+ 30809 394
= 17 30810
imp 30811 89
all 30812
imp 30813 89
imp 30814 89
imp 30808 30815
imp 30816 89
imp 30817 89
imp 30801 30818
imp 30819 89
imp 30820 89
imp 807 30821
imp 30822 89
imp 30823 89
all 30824
imp 30825 89
imp 30826 89
all 30827
imp 30828 89
= 592 10801
imp 30830 89
all 30831
imp 30832 89
+ 10806 142
= 17 30834
imp 30835 89
all 30836
imp 30837 89
imp 30838 89
imp 30833 30839
imp 30840 89
imp 30841 89
imp 10798 30842
imp 30843 89
imp 30844 89
imp 807 30845
imp 30846 89
imp 30847 89
all 30848
imp 30849 89
imp 30850 89
all 30851
imp 30852 89
imp 30853 29472
imp 30854 89
imp 30855 89
imp 30829 30856
imp 30857 89
imp 30858 89
imp 30794 30859
imp 30860 89
imp 30861 89
all 30862
imp 30863 89
imp 30864 89
all 30865
imp 30866 89
imp 30867 89
all 30868
imp 30869 89
imp 30870 89
all 30871
imp 30872 89
imp 30792 30873
imp 30874 89
imp 30788 30875
imp 30876 89
+ 1276 394
= 30878 1241
* 1139 549
s 30880
+ 30881 1
= 30882 10507
imp 30883 89
all 30884
imp 30885 89
+ 10512 30880
= 17 30887
imp 30888 89
all 30889
imp 30890 89
imp 30891 89
imp 30886 30892
imp 30893 89
imp 30894 89
imp 10504 30895
imp 30896 89
imp 30897 89
imp 807 30898
imp 30899 89
imp 30900 89
all 30901
imp 30902 89
imp 30903 89
all 30904
imp 30905 89
* 27907 1
* 30907 542
= 30908 27935
imp 4228 30909
imp 30721 30910
imp 30906 30911
imp 30879 30912
imp 30877 30913
+ 2730 1
= 30915 1375
imp 30916 89
all 30917
imp 30918 89
imp 30919 6638
= 6964 2569
imp 30921 89
all 30922
imp 30923 89
+ 1102 127
= 30925 7007
= 184 11931
imp 30927 89
all 30928
imp 30929 89
imp 30930 831
all 30931
all 30932
s 8774
* 30934 5
s 30935
= 1100 30936
imp 30937 89
all 30938
imp 30939 89
* 1 30936
+ 30941 394
= 17 30942
imp 30943 89
all 30944
imp 30945 89
imp 30946 89
imp 30940 30947
imp 30948 89
imp 30949 89
imp 30933 30950
imp 30951 89
imp 30952 89
imp 807 30953
imp 30954 89
imp 30955 89
all 30956
imp 30957 89
imp 30958 89
all 30959
imp 30960 89
= 592 30804
imp 30962 89
all 30963
imp 30964 89
+ 30809 142
= 17 30966
imp 30967 89
all 30968
imp 30969 89
imp 30970 89
imp 30965 30971
imp 30972 89
imp 30973 89
imp 30801 30974
imp 30975 89
imp 30976 89
imp 807 30977
imp 30978 89
imp 30979 89
all 30980
imp 30981 89
imp 30982 89
all 30983
imp 30984 89
imp 30985 29594
imp 30986 89
imp 30987 89
imp 30961 30988
imp 30989 89
imp 30990 89
imp 30926 30991
imp 30992 89
imp 30993 89
all 30994
imp 30995 89
imp 30996 89
all 30997
imp 30998 89
imp 30999 89
all 31000
imp 31001 89
imp 31002 89
all 31003
imp 31004 89
imp 30924 31005
imp 31006 89
imp 30920 31007
imp 31008 89
+ 1241 542
= 31010 1375
* 1102 720
s 31012
+ 31013 1
= 31014 10603
imp 31015 89
all 31016
imp 31017 89
+ 10608 31012
= 17 31019
imp 31020 89
all 31021
imp 31022 89
imp 31023 89
imp 31018 31024
imp 31025 89
imp 31026 89
imp 10600 31027
imp 31028 89
imp 31029 89
imp 807 31030
imp 31031 89
imp 31032 89
all 31033
imp 31034 89
imp 31035 89
all 31036
imp 31037 89
= 3899 28027
imp 5299 31039
imp 10652 31040
imp 31038 31041
imp 31011 31042
imp 31009 31043
all 31044
+ 10505 1
= 31046 2569
imp 31047 89
all 31048
imp 31049 89
imp 31050 7322
= 10298 1139
imp 31052 89
all 31053
imp 31054 89
+ 7007 127
= 31056 8138
imp 17467 831
all 31058
all 31059
= 1100 17473
imp 31061 89
all 31062
imp 31063 89
+ 17478 394
= 17 31065
imp 31066 89
all 31067
imp 31068 89
imp 31069 89
imp 31064 31070
imp 31071 89
imp 31072 89
imp 31060 31073
imp 31074 89
imp 31075 89
imp 807 31076
imp 31077 89
imp 31078 89
all 31079
imp 31080 89
imp 31081 89
all 31082
imp 31083 89
= 592 30936
imp 31085 89
all 31086
imp 31087 89
+ 30941 142
= 17 31089
imp 31090 89
all 31091
imp 31092 89
imp 31093 89
imp 31088 31094
imp 31095 89
imp 31096 89
imp 30933 31097
imp 31098 89
imp 31099 89
imp 807 31100
imp 31101 89
imp 31102 89
all 31103
imp 31104 89
imp 31105 89
all 31106
imp 31107 89
imp 31108 10269
imp 31109 89
imp 31110 89
imp 31084 31111
imp 31112 89
imp 31113 89
imp 31057 31114
imp 31115 89
imp 31116 89
all 31117
imp 31118 89
imp 31119 89
all 31120
imp 31121 89
imp 31122 89
all 31123
imp 31124 89
imp 31125 89
all 31126
imp 31127 89
imp 31055 31128
imp 31129 89
imp 31051 31130
imp 31131 89
+ 1375 549
= 31133 2569
imp 16363 1202
imp 10751 31135
imp 10727 31136
imp 31134 31137
imp 31132 31138
all 31139
all 31140
+ 10601 1
= 31142 1139
imp 31143 89
all 31144
imp 31145 89
imp 31146 7948
= 8105 1102
imp 31148 89
all 31149
imp 31150 89
+ 8138 127
= 31152 8263
imp 17502 831
all 31154
all 31155
= 1100 17508
imp 31157 89
all 31158
imp 31159 89
+ 17513 394
= 17 31161
imp 31162 89
all 31163
imp 31164 89
imp 31165 89
imp 31160 31166
imp 31167 89
imp 31168 89
imp 31156 31169
imp 31170 89
imp 31171 89
imp 807 31172
imp 31173 89
imp 31174 89
all 31175
imp 31176 89
imp 31177 89
all 31178
imp 31179 89
= 592 17473
imp 31181 89
all 31182
imp 31183 89
+ 17478 142
= 17 31185
imp 31186 89
all 31187
imp 31188 89
imp 31189 89
imp 31184 31190
imp 31191 89
imp 31192 89
imp 31060 31193
imp 31194 89
imp 31195 89
imp 807 31196
imp 31197 89
imp 31198 89
all 31199
imp 31200 89
imp 31201 89
all 31202
imp 31203 89
imp 31204 10869
imp 31205 89
imp 31206 89
imp 31180 31207
imp 31208 89
imp 31209 89
imp 31153 31210
imp 31211 89
imp 31212 89
all 31213
imp 31214 89
imp 31215 89
all 31216
imp 31217 89
imp 31218 89
all 31219
imp 31220 89
imp 31221 89
all 31222
imp 31223 89
imp 31151 31224
imp 31225 89
imp 31147 31226
imp 31227 89
imp 1200 29348
imp 30758 31229
imp 10826 31230
imp 30734 31231
imp 31228 31232
all 31233
all 31234
all 31235
+ 10700 1
= 31237 1102
imp 31238 89
all 31239
imp 31240 89
imp 31241 1082
= 8137 7007
imp 31243 89
all 31244
imp 31245 89
+ 8263 127
= 31247 8774
imp 17552 831
all 31249
all 31250
= 1100 17558
imp 31252 89
all 31253
imp 31254 89
+ 17563 394
= 17 31256
imp 31257 89
all 31258
imp 31259 89
imp 31260 89
imp 31255 31261
imp 31262 89
imp 31263 89
imp 31251 31264
imp 31265 89
imp 31266 89
imp 807 31267
imp 31268 89
imp 31269 89
all 31270
imp 31271 89
imp 31272 89
all 31273
imp 31274 89
= 592 17508
imp 31276 89
all 31277
imp 31278 89
+ 17513 142
= 17 31280
imp 31281 89
all 31282
imp 31283 89
imp 31284 89
imp 31279 31285
imp 31286 89
imp 31287 89
imp 31156 31288
imp 31289 89
imp 31290 89
imp 807 31291
imp 31292 89
imp 31293 89
all 31294
imp 31295 89
imp 31296 89
all 31297
imp 31298 89
imp 31299 1206
imp 31300 89
imp 31301 89
imp 31275 31302
imp 31303 89
imp 31304 89
imp 31248 31305
imp 31306 89
imp 31307 89
all 31308
imp 31309 89
imp 31310 89
all 31311
imp 31312 89
imp 31313 89
all 31314
imp 31315 89
imp 31316 89
all 31317
imp 31318 89
imp 31246 31319
imp 31320 89
imp 31242 31321
imp 31322 89
imp 30853 1306
imp 30829 31324
imp 30794 31325
imp 31323 31326
all 31327
all 31328
all 31329
all 31330
+ 10799 1
= 31332 542
imp 31333 89
all 31334
imp 31335 89
imp 31336 1082
= 1084 8138
imp 31338 89
all 31339
imp 31340 89
= 1089 10324
= 184 14813
imp 31343 89
all 31344
imp 31345 89
imp 31346 831
all 31347
all 31348
s 13264
* 31350 5
s 31351
= 1100 31352
imp 31353 89
all 31354
imp 31355 89
* 1 31352
+ 31357 394
= 17 31358
imp 31359 89
all 31360
imp 31361 89
imp 31362 89
imp 31356 31363
imp 31364 89
imp 31365 89
imp 31349 31366
imp 31367 89
imp 31368 89
imp 807 31369
imp 31370 89
imp 31371 89
all 31372
imp 31373 89
imp 31374 89
all 31375
imp 31376 89
imp 31377 1209
imp 31378 89
imp 31379 89
imp 31342 31380
imp 31381 89
imp 31382 89
all 31383
imp 31384 89
imp 31385 89
all 31386
imp 31387 89
imp 31388 89
all 31389
imp 31390 89
imp 31391 89
all 31392
imp 31393 89
imp 31341 31394
imp 31395 89
imp 31337 31396
imp 31397 89
= 1231 7007
imp 30961 1307
imp 31399 31400
imp 31398 31401
all 31402
all 31403
all 31404
all 31405
all 31406
spec 1316 1276 5729
spec 31407 1076 31408
spec 31331 394 31409
spec 31236 142 31410
spec 31141 27907 31411
spec 31045 27904 31412
spec 30914 5 31413
mp 30782 31414 5729
= 30878 1
+ 549 142
s 31417
= 25820 208
refl 31418
law 31420
subst 31419 31417 720 5729 31421
+ 142 549
+ 51 31423
= 1 25820
= 25820 1
+ 31423 51
+ 25437 51
= 31428 1
+ 142 24669
spec 18754 549 18755
+ 142 24773
+ 394 30471
= 31433 2199
refl 31432
law 31435
subst 31434 24773 24669 30470 31436
+ 25437 1
+ 394 5505
= 31438 31439
spec 27634 549 27635
spec 31440 51 31441
subst 31429 31432 31430 31437 31442
subst 31429 31430 31424 31431 31443
s 31423
= 1 31428
+ 31423 0
s 31447
+ 25437 0
s 31449
= 31450 208
add0 31423
law 31452
refl 31448
law 31454
subst 31451 31447 31423 31453 31455
addS 31423 0
law 31457
subst 31429 31448 31445 31456 31458
refl 31427
law 31460
subst 31446 31427 31445 31459 31461
spec 30468 142 30469
subst 31419 31417 31423 31463 31421
subst 31426 31445 31427 31462 31464
subst 31426 31427 31424 31444 31465
subst 31425 31418 31424 31466 31421
+ 24669 142
+ 30444 394
= 31469 1
+ 51 31417
+ 51 25819
= 31472 246
refl 31471
law 31474
subst 31473 31417 31423 31463 31475
+ 30444 1
+ 51 5505
= 31477 31478
spec 18533 549 18534
spec 31479 142 31480
subst 31470 31471 31424 31476 31481
= 30878 15946
refl 30722
law 31484
subst 31483 1076 24669 30488 31485
subst 31416 31468 31424 31482 31486
subst 31416 31424 31418 31467 31487
subst 31416 31418 1276 31422 31488
mp 30723 31415 31489
= 5575 2571
imp 31491 89
all 31492
imp 31493 89
+ 2576 542
= 17 31495
imp 31496 89
all 31497
imp 31498 89
imp 31499 89
imp 31494 31500
imp 31501 89
imp 31502 89
imp 2568 31503
imp 31504 89
imp 31505 89
imp 807 31506
imp 31507 89
imp 31508 89
all 31509
imp 31510 89
imp 31511 89
all 31512
imp 31513 89
* 1139 127
s 31515
+ 31516 1
= 31517 10507
imp 31518 89
all 31519
imp 31520 89
+ 10512 31515
= 17 31522
imp 31523 89
all 31524
imp 31525 89
imp 31526 89
imp 31521 31527
imp 31528 89
imp 31529 89
imp 10504 31530
imp 31531 89
imp 31532 89
imp 807 31533
imp 31534 89
imp 31535 89
all 31536
imp 31537 89
imp 31538 89
all 31539
imp 31540 89
imp 13831 31541
spec 943 720 5729
spec 31542 127 31543
mp 31514 31544 5729
mp 30721 31490 31545
* 2569 127
s 31547
+ 31548 1
= 31549 2732
imp 31550 89
all 31551
imp 31552 89
+ 2737 31547
= 17 31554
imp 31555 89
all 31556
imp 31557 89
imp 31558 89
imp 31553 31559
imp 31560 89
imp 31561 89
imp 2729 31562
imp 31563 89
imp 31564 89
imp 807 31565
imp 31566 89
imp 31567 89
all 31568
imp 31569 89
imp 31570 89
all 31571
imp 31572 89
imp 12100 31573
spec 943 549 5729
spec 31574 17 31575
mp 1402 31576 5729
mp 30695 31546 31577
mp 1623 31578 5729
subst 30669 30242 27907 31579 30665
subst 30240 30242 30236 30668 31580
* 1241 1
= 30238 31582
= 31417 720
= 5250 720
imp 31585 89
all 31586
imp 31587 89
imp 31588 5168
= 5505 853
imp 31590 89
all 31591
imp 31592 89
= 7188 1138
imp 8619 29475
imp 31595 89
imp 31596 89
imp 31594 31597
imp 31598 89
imp 31599 89
all 31600
imp 31601 89
imp 31602 89
all 31603
imp 31604 89
imp 31605 89
all 31606
imp 31607 89
imp 31608 89
all 31609
imp 31610 89
imp 31593 31611
imp 31612 89
imp 31589 31613
imp 31614 89
= 6964 853
imp 31616 89
all 31617
imp 31618 89
imp 31619 6638
= 6453 1090
imp 31621 89
all 31622
imp 31623 89
= 29551 1101
imp 10236 29597
imp 31626 89
imp 31627 89
imp 31625 31628
imp 31629 89
imp 31630 89
all 31631
imp 31632 89
imp 31633 89
all 31634
imp 31635 89
imp 31636 89
all 31637
imp 31638 89
imp 31639 89
all 31640
imp 31641 89
imp 31624 31642
imp 31643 89
imp 31620 31644
imp 31645 89
= 25819 853
= 1077 1141
imp 31648 89
all 31649
imp 31650 89
+ 1146 549
= 17 31652
imp 31653 89
all 31654
imp 31655 89
imp 31656 89
imp 31651 31657
imp 31658 89
imp 31659 89
imp 1137 31660
imp 31661 89
imp 31662 89
imp 807 31663
imp 31664 89
imp 31665 89
all 31666
imp 31667 89
imp 31668 89
all 31669
imp 31670 89
* 268 549
= 31672 142
imp 4228 31673
imp 31514 31674
imp 31671 31675
imp 31647 31676
imp 31646 31677
= 10298 1090
imp 31679 89
all 31680
imp 31681 89
imp 31682 7322
= 6551 1233
imp 31684 89
all 31685
imp 31686 89
= 29637 1130
imp 13164 10269
imp 31689 89
imp 31690 89
imp 10316 31691
imp 31692 89
imp 31693 89
imp 31688 31694
imp 31695 89
imp 31696 89
all 31697
imp 31698 89
imp 31699 89
all 31700
imp 31701 89
imp 31702 89
all 31703
imp 31704 89
imp 31705 89
all 31706
imp 31707 89
imp 31687 31708
imp 31709 89
imp 31683 31710
imp 31711 89
+ 853 542
= 31713 1090
= 1201 394
imp 5299 31715
imp 1166 31716
imp 12531 31717
imp 31714 31718
imp 31712 31719
all 31720
imp 16363 29348
imp 7058 31722
imp 7034 31723
imp 13672 31724
imp 11913 31725
all 31726
all 31727
imp 11921 7977
imp 11958 12749
imp 31730 89
imp 31731 89
imp 11923 31732
imp 31733 89
imp 31734 89
all 31735
imp 31736 89
imp 31737 89
all 31738
imp 31739 89
imp 31740 89
all 31741
imp 31742 89
imp 31743 89
all 31744
imp 31745 89
imp 11917 31746
imp 31747 89
imp 31729 31748
imp 31749 89
imp 1200 29468
imp 7213 31751
imp 8619 31752
imp 31594 31753
imp 31750 31754
all 31755
all 31756
all 31757
= 8649 1101
imp 31759 89
all 31760
imp 31761 89
imp 31762 1082
= 7450 1130
imp 31764 89
all 31765
imp 31766 89
imp 12931 1206
imp 31768 89
imp 31769 89
imp 12026 31770
imp 31771 89
imp 31772 89
imp 17769 31773
imp 31774 89
imp 31775 89
all 31776
imp 31777 89
imp 31778 89
all 31779
imp 31780 89
imp 31781 89
all 31782
imp 31783 89
imp 31784 89
all 31785
imp 31786 89
imp 31767 31787
imp 31788 89
imp 31763 31789
imp 31790 89
imp 13009 1306
imp 10236 31792
imp 31625 31793
imp 31791 31794
all 31795
all 31796
all 31797
all 31798
= 13674 542
imp 31800 89
all 31801
imp 31802 89
imp 31803 1082
= 1084 1092
imp 31805 89
all 31806
imp 31807 89
= 1089 7456
= 1100 13266
imp 31810 89
all 31811
imp 31812 89
+ 13271 394
= 17 31814
imp 31815 89
all 31816
imp 31817 89
imp 31818 89
imp 31813 31819
imp 31820 89
imp 31821 89
imp 13263 31822
imp 31823 89
imp 31824 89
imp 807 31825
imp 31826 89
imp 31827 89
all 31828
imp 31829 89
imp 31830 89
all 31831
imp 31832 89
imp 31833 1209
imp 31834 89
imp 31835 89
imp 31809 31836
imp 31837 89
imp 31838 89
all 31839
imp 31840 89
imp 31841 89
all 31842
imp 31843 89
imp 31844 89
all 31845
imp 31846 89
imp 31847 89
all 31848
imp 31849 89
imp 31808 31850
imp 31851 89
imp 31804 31852
imp 31853 89
= 1231 1130
imp 10316 1307
imp 31855 31856
imp 31854 31857
all 31858
all 31859
all 31860
all 31861
all 31862
spec 1316 720 5729
spec 31863 549 31864
spec 31799 542 31865
spec 31758 142 31866
spec 31728 127 31867
spec 31721 17 31868
spec 31678 5 31869
mp 31615 31870 5729
mp 31584 31871 5729
mp 31514 31872 5729
mp 1402 31873 5729
mp 1623 31874 5729
refl 30235
law 31876
subst 31583 30234 127 31875 31877
subst 30239 27907 30236 31581 31878
* 5 18367
* 17 25402
* 5 31881
+ 31880 31882
= 1 30238
* 30444 31880
+ 51 853
* 17 18384
* 31886 31887
= 31888 1
* 51 31880
* 720 31880
+ 31890 31891
* 51 31887
* 853 31887
+ 31893 31894
= 31895 1
+ 31880 31891
+ 31887 31894
+ 31887 1
= 31898 31899
= 31894 1
* 720 18367
* 5 31902
* 853 18384
* 17 31904
= 31905 70
= 31904 1
* 17 21874
* 853 549
* 127 31909
= 31910 268
= 6498 25898
spec 66 720 5729
spec 31912 542 31913
refl 31908
law 31915
subst 31911 21874 25402 31914 31916
* 30355 542
* 127 853
* 31919 1
* 127 6498
= 31920 31921
spec 29832 720 29833
spec 31922 542 31923
* 8072 542
* 10474 549
= 31926 18285
spec 31912 17 31913
refl 31925
law 31929
subst 31927 8072 30355 31928 31930
= 1 31926
* 10474 1
* 853 268
= 31933 31934
* 1090 5
* 31936 1
* 1090 59
= 31937 31938
all 31939
spec 86 720 5729
spec 31940 17 31941
spec 31935 542 31942
subst 31932 31925 31902 31943 31930
subst 31907 31925 31918 31931 31944
subst 31907 31918 31908 31924 31945
subst 31907 31908 31881 31917 31946
refl 31903
law 31948
subst 31906 31902 31881 31947 31949
* 1849 18367
* 17 853
* 31952 1
* 17 6498
= 31953 31954
spec 26367 720 26368
spec 31955 18367 31956
* 18343 18367
* 19295 18384
* 1 18384
= 31959 31960
spec 31912 5 31913
refl 31958
law 31963
subst 31961 18343 1849 31962 31964
= 1 31959
* 19295 1
* 853 70
= 31967 31968
spec 31940 5 31941
spec 31969 18367 31970
subst 31966 31958 31891 31971 31964
subst 31901 31958 31951 31965 31972
subst 31901 31951 31903 31957 31973
subst 31901 31903 31882 31950 31974
refl 31897
law 31976
subst 31900 31891 31882 31975 31977
+ 1 31894
= 31895 31979
spec 56 31880 5729
refl 31892
law 31982
subst 31980 31890 31880 31981 31983
subst 31896 31897 31883 31978 31984
* 31886 1
+ 55 6498
= 31986 31987
spec 18279 720 18280
spec 31988 31880 31989
subst 31889 31892 31883 31985 31990
* 30444 30234
* 31886 30237
= 31993 31986
= 30237 1
* 20598 542
spec 29806 542 29807
= 30237 18285
refl 30234
law 31999
subst 31998 69 20598 20604 32000
subst 31995 31996 31880 31997 32001
refl 31992
law 32003
subst 31994 30234 31880 32002 32004
* 1 30237
= 30238 32006
= 1241 1
spec 11235 51 11236
+ 853 51
= 1 32010
= 32010 1
+ 853 0
s 32013
= 32014 208
add0 720
law 32016
refl 30475
law 32018
subst 32015 30474 720 32017 32019
addS 720 0
law 32021
subst 32012 30475 1276 32020 32022
refl 30471
law 32024
subst 32011 30471 1276 32023 32025
subst 32008 30471 30444 32009 32026
subst 32007 1276 30444 32027 31877
subst 30239 31992 31885 32005 32028
subst 30239 31885 31883 31991 32029
subst 31884 30235 31883 32030 31877
* 30255 20598
+ 549 25533
* 32033 3314
= 32034 1
* 542 20598
* 25402 20598
+ 32036 32037
* 549 3314
* 25533 3314
+ 32039 32040
= 32041 1
+ 31880 32037
+ 31887 32040
= 32044 31899
= 32040 1
* 5 30355
* 542 32047
* 17 31919
* 549 32049
= 32050 1
* 542 30355
* 5 32052
* 549 31919
* 17 32054
= 32055 70
= 32054 1
* 18367 720
* 18384 1
* 127 3446
= 32059 32060
spec 29832 542 29833
spec 32061 720 32062
* 18614 720
* 5174 853
= 32065 25898
refl 32064
law 32067
subst 32066 18614 18367 18621 32068
= 1 32065
* 5174 1
* 549 268
= 32071 32072
* 18343 1
* 720 59
= 32074 32075
all 32076
spec 86 542 5729
spec 32077 17 32078
spec 32073 720 32079
subst 32070 32064 32052 32080 32068
subst 32057 32064 32058 32069 32081
subst 32057 32058 31881 32063 32082
refl 32053
law 32084
subst 32056 32052 31881 32083 32085
* 1931 30355
* 18383 1
* 17 3446
= 32088 32089
spec 26367 542 26368
spec 32090 30355 32091
* 18613 30355
* 5188 31919
* 1 31919
= 32094 32095
refl 32093
law 32097
subst 32096 18613 1931 18627 32098
= 1 32094
* 5188 1
* 549 70
= 32101 32102
spec 32077 5 32078
spec 32103 30355 32104
subst 32100 32093 32048 32105 32098
subst 32051 32093 32087 32099 32106
subst 32051 32087 32053 32092 32107
subst 32051 32053 31882 32086 32108
* 720 20598
* 542 32110
* 853 3314
* 549 32112
= 32113 3446
= 32112 1
* 5 8072
* 17 10474
= 32117 70
refl 32116
law 32119
subst 32118 8072 30355 31928 32120
* 1849 17
spec 31955 17 31956
* 18343 17
* 19295 127
= 32125 1975
refl 32124
law 32127
subst 32126 18343 1849 31962 32128
= 1 32125
spec 31969 17 31970
subst 32130 32124 32110 32131 32128
subst 32115 32124 32122 32129 32132
subst 32115 32122 32116 32123 32133
subst 32115 32116 32047 32121 32134
refl 32111
law 32136
subst 32114 32110 32047 32135 32137
* 25533 1
* 549 6498
= 32139 32140
spec 32077 720 32078
spec 32141 20598 32142
subst 32046 32111 32048 32138 32143
subst 32046 32048 31882 32109 32144
refl 32043
law 32146
subst 32045 32037 31882 32145 32147
+ 1 32040
= 32041 32149
= 32039 1
* 5 18614
* 17 5174
= 32153 70
refl 32152
law 32155
subst 32154 18614 18367 18621 32156
* 1931 17
spec 32090 17 32091
* 18613 17
* 5188 127
= 32161 1975
refl 32160
law 32163
subst 32162 18613 1931 18627 32164
= 1 32161
spec 32103 17 32104
subst 32166 32160 32036 32167 32164
subst 32151 32160 32158 32165 32168
subst 32151 32158 32152 32159 32169
subst 32151 32152 31880 32157 32170
refl 32038
law 32172
subst 32150 32036 31880 32171 32173
subst 32042 32043 31883 32148 32174
* 32033 1
+ 3446 32139
= 32176 32177
* 11218 1
+ 5534 59
= 32179 32180
all 32181
spec 80 542 5729
spec 32182 25402 32183
spec 32178 20598 32184
subst 32035 32038 31883 32175 32185
* 30255 69
* 32033 378
= 32188 32176
refl 32187
law 32190
subst 32189 69 20598 20604 32191
= 30232 30440
= 30213 1
* 30444 542
* 31886 549
= 32196 1
+ 18266 21874
+ 18268 31909
= 32199 1
+ 542 21874
+ 549 31909
= 32202 3402
refl 32201
law 32204
subst 32203 21874 25402 31914 32205
+ 1 31909
= 32199 32207
refl 32198
law 32209
subst 32208 18266 542 18272 32210
subst 32200 32201 30255 32206 32211
spec 31988 542 31989
subst 32197 32198 30255 32212 32213
= 30213 18285
refl 30207
law 32216
subst 32215 1276 30444 32027 32217
subst 32194 32195 30255 32214 32218
* 30207 69
refl 32220
law 32221
subst 32193 30207 30255 32219 32222
subst 30233 32187 32032 32192 32223
subst 30233 32032 31883 32186 32224
subst 30233 31883 30235 32031 32225
subst 30233 30235 30236 31879 32226
subst 30231 69 208 5729 32227
mp 30212 30228 32228
mp 30209 5729 32229
intro 32230
gen 32231
mp 30188 30206 32232
intro 32233
dne 32234
mp 30185 5729 32235
intro 32236
gen 32237
mp 10995 10996 32238
intro 32239
dne 32240
mp 30182 5729 32241
intro 32242
gen 32243
mp 10992 10993 32244
intro 32245
dne 32246
mp 30180 5729 32247
intro 32248
gen 32249
mp 10992 10993 32250
intro 32251
dne 32252
mp 30178 5729 32253
intro 32254
gen 32255
mp 1364 30175 32256
intro 32257
dne 32258
mp 3736 5729 32259
intro 32260
= 601 30177
imp 2554 206
imp 2596 6123
imp 32264 89
imp 32265 89
imp 2561 32266
imp 32267 89
imp 32268 89
all 32269
imp 32270 89
imp 32271 89
all 32272
imp 32273 89
imp 32274 89
all 32275
imp 32276 89
imp 32277 89
all 32278
imp 32279 89
imp 2559 32280
imp 32281 89
imp 32263 32282
imp 32283 89
imp 32284 206
imp 2554 32285
imp 6371 206
imp 6892 89
all 32288
imp 32289 89
= 1231 853
imp 5943 1329
imp 32292 89
imp 32293 89
imp 32291 32294
imp 32295 89
imp 32296 89
all 32297
imp 32298 89
imp 32299 89
all 32300
imp 32301 89
imp 32302 89
all 32303
imp 32304 89
imp 32305 89
all 32306
imp 32307 89
imp 32290 32308
imp 32309 89
imp 32287 32310
imp 32311 89
imp 32312 206
imp 6371 32313
all 32314
spec 1354 127 5729
spec 32315 17 32316
spec 32286 5 32317
mp 1359 32318 5729
mp 1456 32319 5729
subst 1835 5 0 32320 8484
* 591 0
* 1 313
= 32322 32323
imp 2720 206
imp 2757 2693
imp 32326 89
imp 32327 89
imp 2722 32328
imp 32329 89
imp 32330 89
all 32331
imp 32332 89
imp 32333 89
all 32334
imp 32335 89
imp 32336 89
all 32337
imp 32338 89
imp 32339 89
all 32340
imp 32341 89
imp 597 32342
imp 32343 89
imp 32325 32344
imp 32345 89
imp 32346 206
imp 2720 32347
= 10490 17
imp 32349 89
all 32350
imp 32351 89
imp 32352 206
= 25 903
imp 32354 89
all 32355
imp 32356 89
= 1231 1241
imp 10532 1329
imp 32359 89
imp 32360 89
imp 32358 32361
imp 32362 89
imp 32363 89
all 32364
imp 32365 89
imp 32366 89
all 32367
imp 32368 89
imp 32369 89
all 32370
imp 32371 89
imp 32372 89
all 32373
imp 32374 89
imp 32357 32375
imp 32376 89
imp 32353 32377
imp 32378 89
imp 32379 206
imp 32352 32380
all 32381
spec 1354 313 5729
spec 32382 183 32383
spec 32348 1 32384
= 2716 6
imp 32386 89
all 32387
imp 32388 89
imp 6365 32389
spec 190 313 5729
spec 32390 17 32391
mp 1359 32392 5729
mp 2871 32385 32393
mp 3733 32394 5729
subst 779 1 0 32395 6270
= 32322 1
* 0 183
* 0 313
= 1 32399
= 32399 1
* 0 18501
spec 49 18501 5729
= 32399 48
refl 32398
law 32405
subst 32404 183 18501 19237 32406
subst 32401 32402 0 32403 32407
subst 32400 32398 0 32408 32406
* 18735 0
mul0 18735
law 32411
* 1 0
= 32322 32413
* 313 0
refl 32415
law 32416
subst 32414 313 18735 18788 32417
subst 32397 32410 0 32412 32418
subst 32397 0 32398 32409 32419
subst 32324 0 1 32396 32420
subst 32262 0 5 32321 32421
mp 3736 5729 32422
intro 32423
mp 30167 32261 32424
intro 32425
dne 32426
intro 32427
intro 32428
gen 32429
gen 32430
gen 32431
gen 32432
mp 3742 30166 32433
intro 32434
imp 4139 89
all 32436
spec 947 127 5729
imp 12060 89
spec 26148 142 26149
mp 5862 32440 15929
= 0 17
spec 9622 17 9623
spec 28306 17 28307
mp 1268 32444 5729
mp 523 32443 32445
subst 2434 17 0 5729 9069
mp 32442 32446 32447
intro 32448
= 82 0
* 69 0
= 32451 1
* 64 0
mul0 64
law 32454
= 32451 32413
refl 2516
law 32457
subst 32456 59 64 26359 32458
subst 32452 32453 0 32455 32459
subst 32450 0 142 12108 32460
* 69 394
= 1 32462
imp 6992 3400
imp 7034 29355
imp 32465 89
imp 32466 89
imp 6999 32467
imp 32468 89
imp 32469 89
all 32470
imp 32471 89
imp 32472 89
all 32473
imp 32474 89
imp 32475 89
all 32476
imp 32477 89
imp 32478 89
all 32479
imp 32480 89
imp 6997 32481
imp 32482 89
imp 32464 32483
imp 32484 89
= 2029 549
= 5575 1377
imp 32487 89
all 32488
imp 32489 89
+ 1382 542
= 17 32491
imp 32492 89
all 32493
imp 32494 89
imp 32495 89
imp 32490 32496
imp 32497 89
imp 32498 89
imp 1374 32499
imp 32500 89
imp 32501 89
imp 807 32502
imp 32503 89
imp 32504 89
all 32505
imp 32506 89
imp 32507 89
all 32508
imp 32509 89
* 70 394
= 32511 127
imp 4139 32512
imp 1268 32513
imp 32510 32514
imp 32486 32515
imp 32485 32516
= 4578 720
= 1077 2571
imp 32519 89
all 32520
imp 32521 89
+ 2576 549
= 17 32523
imp 32524 89
all 32525
imp 32526 89
imp 32527 89
imp 32522 32528
imp 32529 89
imp 32530 89
imp 2568 32531
imp 32532 89
imp 32533 89
imp 807 32534
imp 32535 89
imp 32536 89
all 32537
imp 32538 89
imp 32539 89
all 32540
imp 32541 89
= 5606 142
imp 4228 32543
imp 2620 32544
imp 32542 32545
imp 32518 32546
imp 31615 32547
all 32548
= 2018 853
imp 5299 3900
imp 3898 32551
imp 5943 32552
imp 32550 32553
imp 31646 32554
all 32555
all 32556
imp 1200 1202
imp 1166 32558
imp 1129 32559
imp 1091 32560
imp 31712 32561
all 32562
all 32563
all 32564
imp 11883 1082
imp 10263 1206
imp 32567 89
imp 32568 89
imp 10411 32569
imp 32570 89
imp 32571 89
imp 11889 32572
imp 32573 89
imp 32574 89
all 32575
imp 32576 89
imp 32577 89
all 32578
imp 32579 89
imp 32580 89
all 32581
imp 32582 89
imp 32583 89
all 32584
imp 32585 89
imp 11888 32586
imp 32587 89
imp 32566 32588
imp 32589 89
imp 7058 1306
imp 7034 32591
imp 6999 32592
imp 32590 32593
all 32594
all 32595
all 32596
all 32597
= 8137 542
imp 32599 89
all 32600
imp 32601 89
imp 32602 1082
= 1084 1101
imp 32604 89
all 32605
imp 32606 89
= 1089 5321
imp 11958 1209
imp 32609 89
imp 32610 89
imp 32608 32611
imp 32612 89
imp 32613 89
all 32614
imp 32615 89
imp 32616 89
all 32617
imp 32618 89
imp 32619 89
all 32620
imp 32621 89
imp 32622 89
all 32623
imp 32624 89
imp 32607 32625
imp 32626 89
imp 32603 32627
imp 32628 89
= 1231 1138
imp 8619 1307
imp 32630 32631
imp 32629 32632
all 32633
all 32634
all 32635
all 32636
all 32637
spec 1316 542 5729
spec 32638 394 32639
spec 32598 142 32640
spec 32565 127 32641
spec 32557 17 32642
spec 32549 5 32643
spec 32517 1 32644
mp 1230 32645 5729
mp 1232 32646 5729
mp 1268 32647 5729
mp 1303 32648 5729
mp 1200 32649 5729
refl 1304
law 32651
subst 32463 1304 17 32650 32652
subst 15568 1304 0 32461 32653
mp 1762 32449 32654
intro 32655
subst 206 0 142 5729 26154
mp 1082 32656 32657
intro 32658
mp 32439 32441 32659
mp 12064 5729 32660
intro 32661
gen 32662
mp 10995 10996 32663
intro 32664
dne 32665
mp 389 5729 32666
intro 32667
gen 32668
mp 32437 32438 32669
intro 32670
dne 32671
mp 523 5729 32672
intro 32673
gen 32674
mp 32437 32438 32675
intro 32676
dne 32677
mp 255 5729 32678
intro 32679
gen 32680
mp 404 5729 32681
intro 32682
dne 32683
intro 32684
intro 32685
gen 32686
gen 32687
gen 32688
mp 3711 32435 32689
intro 32690
= 13 0
mp 3687 5729 5729
intro 32693
intro 32694
mp 3689 5729 32695
intro 32696
dne 32697
mp 3681 32698 5729
subst 1835 5 0 32699 8484
= 2 0
mp 3692 5729 5729
intro 32702
intro 32703
mp 3694 5729 32704
intro 32705
dne 32706
mp 3681 32707 5729
subst 779 1 0 32708 6270
subst 32701 0 1 32709 15961
subst 32692 0 5 32700 32710
subst 5217 8 0 32711 6707
mp 3682 5729 5729
intro 32713
intro 32714
mp 3684 5729 32715
intro 32716
dne 32717
mp 3681 32718 5729
subst 15568 0 8 32712 32719
mp 3656 5729 32720
intro 32721
imp 25063 1082
imp 27978 25066
imp 32724 89
imp 32725 89
all 32726
imp 32727 89
imp 25072 5539
imp 5533 32729
imp 32730 89
imp 32728 32731
imp 32732 89
imp 32733 89
imp 32723 32734
imp 32735 89
imp 32736 89
imp 27963 32737
imp 32738 89
imp 32739 89
all 32740
imp 32741 89
imp 25376 6588
imp 32743 89
imp 32744 89
all 32745
imp 32746 89
imp 32747 25151
imp 32748 89
imp 32749 89
imp 12122 32750
imp 32751 89
imp 32752 89
imp 25360 32753
imp 32754 89
imp 32755 89
all 32756
imp 32757 89
imp 5693 16854
imp 32758 32759
imp 32742 32760
= 4916 0
imp 32762 3400
= 64 4425
imp 32764 89
imp 21421 32765
imp 32766 89
imp 32767 89
all 32768
imp 32769 89
imp 32762 89
imp 32771 6503
imp 6497 32772
imp 32773 89
imp 32770 32774
imp 32775 89
imp 32776 89
imp 32763 32777
imp 32778 89
imp 32779 89
imp 21407 32780
imp 32781 89
imp 32782 89
all 32783
imp 32784 89
imp 6488 6641
imp 32786 89
imp 32787 89
all 32788
imp 32789 89
imp 32790 25210
imp 32791 89
imp 32792 89
imp 6639 32793
imp 32794 89
imp 32795 89
imp 6458 32796
imp 32797 89
imp 32798 89
all 32799
imp 32800 89
imp 6870 6588
imp 32802 89
imp 32803 89
all 32804
imp 32805 89
imp 6594 6503
imp 6497 32807
imp 32808 89
imp 32806 32809
imp 32810 89
imp 32811 89
imp 5187 32812
imp 32813 89
imp 32814 89
imp 6856 32815
imp 32816 89
imp 32817 89
all 32818
imp 32819 89
imp 32820 12233
imp 32801 32821
imp 32785 32822
all 32823
= 4425 0
imp 32825 1847
= 64 4908
imp 32827 89
imp 15501 32828
imp 32829 89
imp 32830 89
all 32831
imp 32832 89
imp 32825 89
imp 32834 6600
imp 5303 32835
imp 32836 89
imp 32833 32837
imp 32838 89
imp 32839 89
imp 32826 32840
imp 32841 89
imp 32842 89
imp 15487 32843
imp 32844 89
imp 32845 89
all 32846
imp 32847 89
imp 7322 1762
imp 6586 7339
imp 32850 89
imp 32851 89
all 32852
imp 32853 89
imp 32854 28874
imp 32855 89
imp 32856 89
imp 32849 32857
imp 32858 89
imp 32859 89
imp 6556 32860
imp 32861 89
imp 32862 89
all 32863
imp 32864 89
imp 6933 6641
imp 32866 89
imp 32867 89
all 32868
imp 32869 89
imp 6647 6600
imp 5303 32871
imp 32872 89
imp 32870 32873
imp 32874 89
imp 32875 89
imp 7106 32876
imp 32877 89
imp 32878 89
imp 6919 32879
imp 32880 89
imp 32881 89
all 32882
imp 32883 89
imp 32884 3656
imp 32865 32885
imp 32848 32886
all 32887
all 32888
imp 12405 1847
= 64 11069
imp 32891 89
imp 5407 32892
imp 32893 89
imp 32894 89
all 32895
imp 32896 89
imp 12406 5366
imp 5360 32898
imp 32899 89
imp 32897 32900
imp 32901 89
imp 32902 89
imp 32890 32903
imp 32904 89
imp 32905 89
imp 5393 32906
imp 32907 89
imp 32908 89
all 32909
imp 32910 89
imp 7948 1762
imp 5449 7951
imp 32913 89
imp 32914 89
all 32915
imp 32916 89
imp 7957 5366
imp 5360 32918
imp 32919 89
imp 32917 32920
imp 32921 89
imp 32922 89
imp 32912 32923
imp 32924 89
imp 32925 89
imp 5435 32926
imp 32927 89
imp 32928 89
all 32929
imp 32930 89
imp 28232 3656
imp 32931 32932
imp 32911 32933
all 32934
all 32935
all 32936
imp 207 32937
imp 3401 32938
imp 3399 32939
imp 25622 3656
imp 28284 32941
imp 28262 32942
all 32943
all 32944
all 32945
imp 207 32946
imp 3580 32947
imp 6452 32948
all 32949
spec 3667 394 5729
spec 32950 142 32951
spec 32940 127 32952
mp 3679 32953 5729
mp 2346 32954 5729
mp 1890 32955 5729
spec 32889 17 32956
spec 32824 5 32957
spec 32761 1 32958
mp 3680 5729 5729
intro 32960
intro 32961
mp 3684 5729 32962
intro 32963
dne 32964
mp 3679 32965 5729
mp 3602 32959 32966
mp 3686 5729 5729
intro 32968
intro 32969
mp 3689 5729 32970
intro 32971
dne 32972
mp 3679 32973 5729
mp 3624 32967 32974
mp 3691 5729 5729
intro 32976
intro 32977
mp 3694 5729 32978
intro 32979
dne 32980
mp 3679 32981 5729
mp 3655 32975 32982
mp 3656 5729 32983
intro 32984
mp 3681 32722 32985
intro 32986
dne 32987
intro 32988
intro 32989
intro 32990
gen 32991
gen 32992
gen 32993
intro 32994
intro 32995
gen 32996
gen 32997
gen 32998
mp 3706 32691 32999
intro 33000
imp 5650 3605
imp 33002 89
imp 33003 89
all 33004
imp 33005 89
imp 33006 5682
imp 33007 89
imp 33008 89
imp 3603 33009
imp 33010 89
imp 33011 89
imp 5636 33012
imp 33013 89
imp 33014 89
all 33015
imp 32825 1360
imp 6933 32828
imp 33018 89
imp 33019 89
all 33020
imp 33021 89
imp 33022 32837
imp 33023 89
imp 33024 89
imp 33017 33025
imp 33026 89
imp 33027 89
imp 6919 33028
imp 33029 89
imp 33030 89
all 33031
imp 33032 89
= 1 1598
imp 33033 33034
imp 5509 3500
imp 25063 3500
imp 3509 5246
all 33038
all 33039
imp 33040 3530
imp 33041 89
imp 33042 89
imp 807 33043
imp 33044 89
imp 33045 89
all 33046
imp 33047 89
imp 33048 89
all 33049
imp 33050 89
= 3542 4916
imp 33052 89
imp 33051 33053
imp 33054 89
imp 33055 89
all 33056
imp 33057 89
= 5534 69
imp 33059 89
all 33060
imp 33061 89
imp 33062 89
imp 25072 33063
imp 5533 33064
imp 33065 89
imp 33058 33066
imp 33067 89
imp 33068 89
imp 33037 33069
imp 33070 89
imp 33071 89
imp 33036 33072
imp 33073 89
imp 6457 15749
imp 32762 15749
imp 3933 6474
all 33077
all 33078
imp 33079 3954
imp 33080 89
imp 33081 89
imp 807 33082
imp 33083 89
imp 33084 89
all 33085
imp 33086 89
imp 33087 89
all 33088
imp 33089 89
imp 33090 32765
imp 33091 89
imp 33092 89
all 33093
imp 33094 89
imp 33095 32774
imp 33096 89
imp 33097 89
imp 33076 33098
imp 33099 89
imp 33100 89
imp 33075 33101
imp 33102 89
= 4908 0
imp 33104 1360
= 64 4416
imp 33106 89
imp 7120 33107
imp 33108 89
imp 33109 89
all 33110
imp 33111 89
imp 33104 89
imp 33113 5366
imp 5360 33114
imp 33115 89
imp 33112 33116
imp 33117 89
imp 33118 89
imp 33105 33119
imp 33120 89
imp 33121 89
imp 7105 33122
imp 33123 89
imp 33124 89
all 33125
imp 33126 89
imp 33127 15945
all 33128
imp 33103 33129
= 4416 0
imp 33131 1360
= 64 22154
imp 33133 89
imp 7337 33134
imp 33135 89
imp 33136 89
all 33137
imp 33138 89
imp 33131 89
imp 33140 7300
imp 7294 33141
imp 33142 89
imp 33139 33143
imp 33144 89
imp 33145 89
imp 33132 33146
imp 33147 89
imp 33148 89
imp 7321 33149
imp 33150 89
imp 33151 89
all 33152
imp 33153 89
imp 33154 1835
all 33155
imp 33030 33156
all 33157
imp 7120 1795
imp 33159 89
imp 33160 89
all 33161
imp 33162 89
imp 1805 5366
imp 5360 33164
imp 33165 89
imp 33163 33166
imp 33167 89
imp 33168 89
imp 1763 33169
imp 33170 89
imp 33171 89
imp 7105 33172
imp 33173 89
imp 11015 1835
all 33175
imp 33174 33176
all 33177
all 33178
spec 2945 549 5729
spec 33179 3543 33180
spec 33158 3499 33181
spec 33130 59 33182
imp 25376 25657
imp 33184 89
imp 33185 89
all 33186
imp 33187 89
imp 33188 25670
imp 33189 89
imp 33190 89
imp 12122 33191
imp 33192 89
imp 33193 89
imp 25360 33194
imp 33195 89
imp 21163 25706
imp 33197 89
imp 33198 89
all 33199
imp 33200 89
imp 33201 25719
imp 33202 89
imp 33203 89
imp 15239 33204
imp 33205 89
imp 33206 89
imp 21149 33207
imp 33208 89
imp 6831 6588
imp 33210 89
imp 33211 89
all 33212
imp 33213 89
imp 33214 32809
imp 33215 89
imp 33216 89
imp 12122 33217
imp 33218 89
imp 33219 89
imp 6817 33220
imp 33221 89
* 1 163
= 33223 4425
imp 33224 89
imp 33090 33225
imp 33226 89
imp 33227 89
all 33228
imp 33229 89
= 6498 163
imp 33231 89
all 33232
imp 33233 89
imp 33234 89
imp 32771 33235
imp 6497 33236
imp 33237 89
imp 33230 33238
imp 33239 89
imp 33240 89
imp 33076 33241
imp 33242 89
imp 33243 89
imp 33075 33244
imp 33245 89
imp 33222 33246
imp 33209 33247
imp 6594 33248
imp 6647 33249
imp 6550 33250
imp 7322 3400
= 2220 853
imp 33253 89
imp 22428 33254
imp 33255 89
imp 33256 89
all 33257
imp 33258 89
= 6595 17
imp 33260 89
all 33261
imp 33262 89
imp 33263 89
imp 7345 33264
imp 5303 33265
imp 33266 89
imp 33259 33267
imp 33268 89
imp 33269 89
imp 33252 33270
imp 33271 89
imp 33272 89
imp 22414 33273
imp 33274 89
imp 15456 6641
imp 33276 89
imp 33277 89
all 33278
imp 33279 89
imp 33280 32873
imp 33281 89
imp 33282 89
imp 15239 33283
imp 33284 89
imp 33285 89
imp 15442 33286
imp 33287 89
= 2758 0
imp 6555 33289
imp 32825 33289
imp 29261 6572
all 33292
all 33293
= 695 29267
imp 33295 89
all 33296
imp 33297 89
+ 29272 127
= 17 33299
imp 33300 89
all 33301
imp 33302 89
imp 33303 89
imp 33298 33304
imp 33305 89
imp 33306 89
imp 33294 33307
imp 33308 89
imp 33309 89
imp 807 33310
imp 33311 89
imp 33312 89
all 33313
imp 33314 89
imp 33315 89
all 33316
imp 33317 89
= 3542 4908
imp 33319 89
imp 33318 33320
imp 33321 89
imp 33322 89
all 33323
imp 33324 89
= 6595 69
imp 33326 89
all 33327
imp 33328 89
imp 33329 89
imp 32834 33330
imp 5303 33331
imp 33332 89
imp 33325 33333
imp 33334 89
imp 33335 89
imp 33291 33336
imp 33337 89
imp 33338 89
imp 33290 33339
imp 33340 89
imp 33288 33341
imp 33275 33342
imp 6647 33343
imp 7345 33344
imp 5314 33345
all 33346
imp 5319 5168
imp 7948 5168
imp 1371 5337
all 33350
all 33351
imp 33352 7398
imp 33353 89
imp 33354 89
imp 807 33355
imp 33356 89
imp 33357 89
all 33358
imp 33359 89
imp 33360 89
all 33361
imp 33362 89
= 2220 1090
imp 33364 89
imp 33363 33365
imp 33366 89
imp 33367 89
all 33368
imp 33369 89
= 5361 17
imp 33371 89
all 33372
imp 33373 89
imp 33374 89
imp 7957 33375
imp 5360 33376
imp 33377 89
imp 33370 33378
imp 33379 89
imp 33380 89
imp 33349 33381
imp 33382 89
imp 33383 89
imp 33348 33384
imp 33385 89
imp 5449 7339
imp 33387 89
imp 33388 89
all 33389
imp 33390 89
imp 7345 5366
imp 5360 33392
imp 33393 89
imp 33391 33394
imp 33395 89
imp 33396 89
imp 32849 33397
imp 33398 89
imp 33399 89
imp 5435 33400
imp 33401 89
= 15902 0
imp 5319 33403
imp 33104 33403
+ 1138 720
= 184 33406
imp 33407 89
all 33408
imp 33409 89
imp 33410 5337
all 33411
all 33412
+ 1090 542
s 33414
* 33415 5
s 33416
= 695 33417
imp 33418 89
all 33419
imp 33420 89
* 1 33417
+ 33422 127
= 17 33423
imp 33424 89
all 33425
imp 33426 89
imp 33427 89
imp 33421 33428
imp 33429 89
imp 33430 89
imp 33413 33431
imp 33432 89
imp 33433 89
imp 807 33434
imp 33435 89
imp 33436 89
all 33437
imp 33438 89
imp 33439 89
all 33440
imp 33441 89
= 3542 4416
imp 33443 89
imp 33442 33444
imp 33445 89
imp 33446 89
all 33447
imp 33448 89
= 5361 69
imp 33450 89
all 33451
imp 33452 89
imp 33453 89
imp 33113 33454
imp 5360 33455
imp 33456 89
imp 33449 33457
imp 33458 89
imp 33459 89
imp 33405 33460
imp 33461 89
imp 33462 89
imp 33404 33463
imp 33464 89
imp 33402 33465
imp 33386 33466
imp 7345 33467
imp 7957 33468
imp 7248 33469
all 33470
all 33471
imp 7977 1847
= 2220 1233
imp 33474 89
imp 21303 33475
imp 33476 89
imp 33477 89
all 33478
imp 33479 89
= 7295 17
imp 33481 89
all 33482
imp 33483 89
imp 33484 89
imp 7986 33485
imp 7294 33486
imp 33487 89
imp 33480 33488
imp 33489 89
imp 33490 89
imp 33473 33491
imp 33492 89
imp 33493 89
imp 21289 33494
imp 33495 89
imp 7285 7951
imp 33497 89
imp 33498 89
all 33499
imp 33500 89
imp 7957 7300
imp 7294 33502
imp 33503 89
imp 33501 33504
imp 33505 89
imp 33506 89
imp 32912 33507
imp 33508 89
imp 33509 89
imp 7254 33510
imp 33511 89
imp 7253 3500
imp 33131 3500
imp 3509 7271
all 33515
all 33516
imp 33517 3530
imp 33518 89
imp 33519 89
imp 807 33520
imp 33521 89
imp 33522 89
all 33523
imp 33524 89
imp 33525 89
all 33526
imp 33527 89
= 3542 22154
imp 33529 89
imp 33528 33530
imp 33531 89
imp 33532 89
all 33533
imp 33534 89
= 7295 69
imp 33536 89
all 33537
imp 33538 89
imp 33539 89
imp 33140 33540
imp 7294 33541
imp 33542 89
imp 33535 33543
imp 33544 89
imp 33545 89
imp 33514 33546
imp 33547 89
imp 33548 89
imp 33513 33549
imp 33550 89
imp 33512 33551
imp 33496 33552
imp 7957 33553
imp 7986 33554
imp 7449 33555
all 33556
all 33557
all 33558
= 2220 1138
imp 33560 89
imp 21725 33561
imp 33562 89
imp 33563 89
all 33564
imp 33565 89
= 7496 17
imp 33567 89
all 33568
imp 33569 89
imp 33570 89
imp 8227 33571
imp 7495 33572
imp 33573 89
imp 33566 33574
imp 33575 89
imp 33576 89
imp 9116 33577
imp 33578 89
imp 33579 89
imp 21711 33580
imp 33581 89
imp 7486 2381
imp 33583 89
imp 33584 89
all 33585
imp 33586 89
imp 33587 11004
imp 33588 89
imp 33589 89
imp 2442 33590
imp 33591 89
imp 33592 89
imp 7455 33593
imp 33594 89
imp 7454 3500
= 27106 0
imp 33597 3500
imp 3509 7472
all 33599
all 33600
imp 33601 3530
imp 33602 89
imp 33603 89
imp 807 33604
imp 33605 89
imp 33606 89
all 33607
imp 33608 89
imp 33609 89
all 33610
imp 33611 89
* 1138 394
= 3542 33613
imp 33614 89
imp 33612 33615
imp 33616 89
imp 33617 89
all 33618
imp 33619 89
imp 33597 89
= 7496 69
imp 33622 89
all 33623
imp 33624 89
imp 33625 89
imp 33621 33626
imp 7495 33627
imp 33628 89
imp 33620 33629
imp 33630 89
imp 33631 89
imp 33598 33632
imp 33633 89
imp 33634 89
imp 33596 33635
imp 33636 89
imp 33595 33637
imp 33582 33638
imp 2346 33639
imp 8227 33640
imp 7599 33641
all 33642
all 33643
all 33644
all 33645
imp 8501 3440
imp 33647 89
imp 33648 89
all 33649
imp 33650 89
= 7646 17
imp 33652 89
all 33653
imp 33654 89
imp 33655 89
imp 3401 33656
imp 7645 33657
imp 33658 89
imp 33651 33659
imp 33660 89
imp 33661 89
imp 3408 33662
imp 33663 89
imp 33664 89
imp 8487 33665
imp 33666 89
imp 7636 2381
imp 33668 89
imp 33669 89
all 33670
imp 33671 89
imp 33672 8509
imp 33673 89
imp 33674 89
imp 2442 33675
imp 33676 89
imp 33677 89
imp 7605 33678
imp 33679 89
imp 7604 3500
imp 3509 7622
all 33682
all 33683
imp 33684 3530
imp 33685 89
imp 33686 89
imp 807 33687
imp 33688 89
imp 33689 89
all 33690
imp 33691 89
imp 33692 89
all 33693
imp 33694 89
imp 33695 3545
imp 33696 89
imp 33697 89
all 33698
imp 33699 89
= 7646 69
imp 33701 89
all 33702
imp 33703 89
imp 33704 89
imp 3551 33705
imp 7645 33706
imp 33707 89
imp 33700 33708
imp 33709 89
imp 33710 89
imp 3504 33711
imp 33712 89
imp 33713 89
imp 33681 33714
imp 33715 89
imp 33680 33716
imp 33667 33717
imp 2346 33718
imp 3401 33719
imp 8176 33720
all 33721
all 33722
all 33723
all 33724
all 33725
spec 3578 549 5729
spec 33726 542 33727
spec 33646 394 33728
spec 33559 127 33729
spec 33472 17 33730
spec 33347 5 33731
spec 33251 1 33732
mp 6452 33733 5729
mp 6594 33734 5729
mp 3401 33735 5729
mp 33196 33736 5729
mp 33014 33737 5729
mp 33074 33183 33738
spec 33035 142 33739
mp 32785 33740 5729
mp 16097 5729 33741
intro 33742
gen 33743
mp 33016 5729 33744
intro 33745
dne 33746
mp 13584 5729 33747
intro 33748
gen 33749
mp 3623 5729 33750
intro 33751
dne 33752
intro 33753
intro 33754
intro 33755
gen 33756
gen 33757
gen 33758
intro 33759
intro 33760
intro 33761
gen 33762
gen 33763
gen 33764
mp 3668 33001 33765
intro 33766
imp 5509 15749
imp 25063 15749
imp 3933 5246
all 33770
all 33771
imp 33772 3954
imp 33773 89
imp 33774 89
imp 807 33775
imp 33776 89
imp 33777 89
all 33778
imp 33779 89
imp 33780 89
all 33781
imp 33782 89
= 30440 4916
imp 33784 89
imp 33783 33785
imp 33786 89
imp 33787 89
all 33788
imp 33789 89
= 5534 378
imp 33791 89
all 33792
imp 33793 89
imp 33794 89
imp 25072 33795
imp 5533 33796
imp 33797 89
imp 33790 33798
imp 33799 89
imp 33800 89
imp 33769 33801
imp 33802 89
imp 33803 89
imp 33768 33804
imp 33805 89
imp 25376 3440
imp 33807 89
imp 33808 89
all 33809
imp 33810 89
imp 3401 25667
imp 5533 33812
imp 33813 89
imp 33811 33814
imp 33815 89
imp 33816 89
imp 3408 33817
imp 33818 89
imp 33819 89
imp 25360 33820
imp 33821 89
imp 6457 33289
imp 32762 33289
imp 29261 6474
all 33825
all 33826
imp 33827 33307
imp 33828 89
imp 33829 89
imp 807 33830
imp 33831 89
imp 33832 89
all 33833
imp 33834 89
imp 33835 89
all 33836
imp 33837 89
* 1 3186
= 33839 4425
imp 33840 89
imp 33838 33841
imp 33842 89
imp 33843 89
all 33844
imp 33845 89
= 6498 3186
imp 33847 89
all 33848
imp 33849 89
imp 33850 89
imp 32771 33851
imp 6497 33852
imp 33853 89
imp 33846 33854
imp 33855 89
imp 33856 89
imp 33824 33857
imp 33858 89
imp 33859 89
imp 33823 33860
imp 33861 89
= 6551 5
imp 33863 89
all 33864
imp 33865 89
imp 33866 777
imp 5303 33867
spec 26110 720 26111
spec 33868 51 33869
mp 6497 5729 5729
intro 33871
intro 33872
mp 6549 5729 33873
intro 33874
dne 33875
mp 6497 33870 33876
mp 6457 33877 5729
mp 26100 26101 33878
intro 33879
dne 33880
intro 33881
mp 33823 5729 33882
= 0 4916
= 246 4425
imp 33885 89
all 33886
imp 33887 89
spec 9622 4916 9623
= 246 19308
imp 33890 89
all 33891
imp 33892 89
imp 259 33893
imp 10197 33894
spec 266 549 5729
spec 33895 542 33896
= 0 549
imp 33898 89
= 2 720
imp 33900 89
all 33901
imp 33902 89
spec 26148 549 26149
spec 112 549 5729
mp 33903 33904 33905
subst 206 0 549 5729 26154
mp 6638 5729 33907
intro 33908
mp 33899 33906 33909
mp 19007 33897 33910
= 0 542
imp 33912 89
= 2 549
imp 33914 89
all 33915
imp 33916 89
spec 26148 542 26149
spec 112 542 5729
mp 33917 33918 33919
subst 206 0 542 5729 26154
mp 5168 5729 33921
intro 33922
mp 33913 33920 33923
mp 5167 33911 33924
mp 33888 33889 33925
= 1 4425
refl 4916
law 33928
subst 33927 4916 0 5729 33929
mp 33884 33926 33930
intro 33931
mp 32762 33932 5729
intro 33933
dne 33934
intro 33935
mp 33824 5729 33936
= 26203 3940
imp 33938 89
all 33939
imp 33940 89
+ 3945 3186
= 17 33942
imp 33943 89
all 33944
imp 33945 89
imp 33946 89
imp 33941 33947
imp 33948 89
imp 33949 89
imp 33772 33950
imp 33951 89
imp 33952 89
imp 807 33953
imp 33954 89
imp 33955 89
all 33956
imp 33957 89
imp 33958 89
all 33959
imp 33960 89
* 59 378
= 33962 4916
imp 33963 89
imp 33961 33964
imp 33965 89
spec 33844 59 5729
= 2028 29267
imp 33968 89
all 33969
imp 33970 89
+ 29272 2026
= 17 33972
imp 33973 89
all 33974
imp 33975 89
imp 33976 89
imp 33971 33977
imp 33978 89
imp 33979 89
imp 33827 33980
imp 33981 89
imp 33982 89
imp 807 33983
imp 33984 89
imp 33985 89
all 33986
imp 33987 89
imp 33988 89
all 33989
imp 33990 89
imp 21163 33991
imp 26272 6572
all 33993
all 33994
s 30289
+ 33996 1
= 33997 26279
imp 33998 89
all 33999
imp 34000 89
+ 26284 30289
= 17 34002
imp 34003 89
all 34004
imp 34005 89
imp 34006 89
imp 34001 34007
imp 34008 89
imp 34009 89
imp 33995 34010
imp 34011 89
imp 34012 89
imp 807 34013
imp 34014 89
imp 34015 89
all 34016
imp 34017 89
imp 34018 89
all 34019
imp 34020 89
imp 16047 34021
all 34022
imp 27967 1292
imp 34024 89
imp 34025 89
imp 807 34026
imp 34027 89
imp 34028 89
all 34029
imp 34030 89
imp 34031 89
all 34032
imp 34033 89
+ 1101 542
= 184 34035
imp 34036 89
all 34037
imp 34038 89
imp 34039 5337
all 34040
all 34041
+ 1233 142
s 34043
* 34044 5
s 34045
= 2028 34046
imp 34047 89
all 34048
imp 34049 89
* 1 34046
+ 34051 2026
= 17 34052
imp 34053 89
all 34054
imp 34055 89
imp 34056 89
imp 34050 34057
imp 34058 89
imp 34059 89
imp 34042 34060
imp 34061 89
imp 34062 89
imp 807 34063
imp 34064 89
imp 34065 89
all 34066
imp 34067 89
imp 34068 89
all 34069
imp 34070 89
imp 16079 34071
all 34072
all 34073
imp 21421 34074
imp 713 7271
all 34076
all 34077
imp 34078 891
imp 34079 89
imp 34080 89
imp 807 34081
imp 34082 89
imp 34083 89
all 34084
imp 34085 89
imp 34086 89
all 34087
imp 34088 89
imp 2022 7271
all 34090
all 34091
imp 34092 2046
imp 34093 89
imp 34094 89
imp 807 34095
imp 34096 89
imp 34097 89
all 34098
imp 34099 89
imp 34100 89
all 34101
imp 34102 89
imp 34089 34103
all 34104
all 34105
imp 16047 34106
all 34107
spec 2063 720 5729
spec 34108 394 34109
spec 34075 5 34110
mp 34034 34111 5729
spec 34023 142 34112
spec 33992 1 34113
mp 25376 34114 5729
mp 33961 5729 34115
* 69 3186
= 34117 1
* 5146 2220
* 3309 5146
= 34120 1
* 549 2220
* 720 5146
= 34123 5534
refl 34122
law 34125
subst 34124 2220 542 5729 34126
= 34120 26345
refl 34119
law 34129
subst 34128 5146 549 5729 34130
subst 34121 34122 4916 34127 34131
* 1 29801
= 1 34120
* 1 3314
* 5 34135
* 5 25322
* 17 34137
= 34138 1
* 64 3314
spec 26350 3314 26352
* 59 3314
* 69 25322
* 1 25322
= 34143 34144
refl 34142
law 34146
subst 34145 59 64 26359 34147
= 1 34143
spec 84 3314 26369
subst 34149 34142 34136 34150 34147
subst 34139 34142 34140 34148 34151
subst 34139 34140 34133 34141 34152
* 127 2220
* 5 34154
* 142 5146
* 17 34156
= 34157 70
= 34156 1
* 5 3186
= 34160 59
refl 30440
law 34162
subst 34161 378 3314 26711 34163
* 1975 17
* 26339 1
* 5 1806
= 34166 34167
spec 85 127 26351
spec 34168 17 34169
* 268 17
* 3092 127
= 34172 1975
spec 20052 1 20053
refl 34171
law 34175
subst 34173 268 1975 34174 34176
= 1 34172
* 3060 1
* 394 59
= 34179 34180
all 34181
spec 86 127 5729
spec 34182 1 34183
spec 29831 17 34184
subst 34178 34171 34154 34185 34176
subst 34159 34171 34165 34177 34186
subst 34159 34165 30440 34170 34187
subst 34159 30440 34135 34164 34188
refl 34155
law 34190
subst 34158 34154 34135 34189 34191
* 3309 1
* 17 1806
= 34193 34194
spec 26367 127 26368
spec 34195 2220 34196
subst 34121 34155 34136 34192 34197
subst 34121 34136 34133 34153 34198
subst 34134 34119 34133 34199 34130
* 64 378
* 20598 3186
= 34202 26348
refl 34201
law 34204
subst 34203 378 3314 26711 34205
= 34117 33839
refl 33962
law 34208
subst 34207 59 64 26359 34209
subst 34118 34201 34140 34206 34210
subst 34118 34140 34133 34141 34211
subst 34118 34133 34119 34200 34212
subst 34118 34119 4916 34132 34213
mp 33963 34116 34214
intro 34215
mp 33966 33967 34216
intro 34217
mp 33846 5729 34218
= 6498 142
imp 34220 89
all 34221
imp 34222 89
imp 34223 89
= 6595 394
imp 34225 89
all 34226
imp 34227 89
imp 34228 89
= 6595 3060
imp 34230 89
all 34231
imp 34232 89
imp 34233 89
imp 6600 34234
imp 34229 34235
imp 5314 34236
imp 5366 33454
imp 33375 34238
imp 7248 34239
all 34240
spec 3383 720 5729
spec 34241 127 34242
spec 34237 17 34243
mp 6550 34244 5729
= 4567 720
imp 34246 89
imp 21421 34247
imp 34248 89
imp 34249 89
all 34250
imp 34251 89
imp 6647 34224
imp 6497 34253
imp 34254 89
imp 34252 34255
imp 34256 89
imp 34257 89
imp 21873 34258
imp 34259 89
imp 34260 89
imp 21407 34261
imp 34262 89
imp 7322 5168
imp 21500 7339
imp 34265 89
imp 34266 89
all 34267
imp 34268 89
imp 34269 28874
imp 34270 89
imp 34271 89
imp 34264 34272
imp 34273 89
imp 34274 89
imp 21486 34275
imp 34276 89
imp 34277 28873
imp 7120 7951
imp 34279 89
imp 34280 89
all 34281
imp 34282 89
imp 34283 32920
imp 34284 89
imp 34285 89
imp 7949 34286
imp 34287 89
imp 34288 89
imp 7105 34289
imp 34290 89
imp 34291 32919
all 34292
imp 7936 7927
all 34294
all 34295
spec 2260 720 5729
spec 34296 549 34297
spec 34293 394 34298
spec 34278 127 34299
mp 34263 34300 5729
mp 6497 34301 33876
mp 6647 34302 5729
mp 34224 34245 34303
= 1975 549
imp 34305 89
imp 21163 34306
imp 34307 89
imp 34308 89
all 34309
imp 34310 89
imp 6594 25716
imp 6497 34312
imp 34313 89
imp 34311 34314
imp 34315 89
imp 34316 89
imp 21861 34317
imp 34318 89
imp 34319 89
imp 21149 34320
imp 34321 89
imp 22428 6641
imp 34323 89
imp 34324 89
all 34325
imp 34326 89
imp 34327 32873
imp 34328 89
imp 34329 89
imp 21873 34330
imp 34331 89
imp 34332 89
imp 22414 34333
imp 34334 89
imp 34335 32872
imp 7120 7339
imp 34337 89
imp 34338 89
all 34339
imp 34340 89
imp 34341 33394
imp 34342 89
imp 34343 89
imp 7323 34344
imp 34345 89
imp 34346 89
imp 7105 34347
imp 34348 89
imp 34349 33393
all 34350
spec 34296 542 34297
spec 34351 142 34352
spec 34336 17 34353
mp 34322 34354 5729
mp 6497 34355 33876
mp 6594 34356 5729
mp 25716 34304 34357
intro 34358
intro 34359
mp 33853 34219 34360
intro 34361
mp 33856 33937 34362
intro 34363
mp 33859 33883 34364
intro 34365
intro 34366
mp 3439 5729 5729
intro 34368
intro 34369
mp 33807 5729 34370
intro 34371
dne 34372
mp 3439 34367 34373
intro 34374
mp 25376 5729 5729
intro 34376
intro 34377
mp 33807 5729 34378
intro 34379
dne 34380
mp 25376 34375 34381
intro 34382
mp 33808 34383 5729
mp 33862 5729 34384
intro 34385
gen 34386
mp 33810 5729 34387
intro 34388
dne 34389
intro 34390
mp 33813 5729 5729
intro 34392
intro 34393
mp 33815 5729 34394
intro 34395
dne 34396
mp 33813 34391 34397
intro 34398
mp 33811 5729 5729
intro 34400
intro 34401
mp 33815 5729 34402
intro 34403
dne 34404
mp 33811 34399 34405
intro 34406
mp 33816 5729 5729
intro 34408
intro 34409
mp 33818 5729 34410
intro 34411
dne 34412
mp 33816 34407 34413
intro 34414
mp 3408 5729 5729
intro 34416
intro 34417
mp 33818 5729 34418
intro 34419
dne 34420
mp 3408 34415 34421
intro 34422
mp 33819 5729 5729
intro 34424
intro 34425
mp 33821 5729 34426
intro 34427
dne 34428
mp 33819 34423 34429
intro 34430
mp 25360 5729 5729
intro 34432
intro 34433
mp 33821 5729 34434
intro 34435
dne 34436
mp 25360 34431 34437
intro 34438
mp 33822 34439 5729
intro 34440
mp 3441 5729 34370
intro 34442
dne 34443
mp 3439 34441 34444
intro 34445
mp 3438 5729 5729
intro 34447
intro 34448
mp 3441 5729 34449
intro 34450
dne 34451
mp 3438 34446 34452
intro 34453
mp 3442 34454 5729
mp 33806 5729 34455
intro 34456
gen 34457
mp 3444 5729 34458
intro 34459
dne 34460
intro 34461
mp 3453 5729 5729
intro 34463
intro 34464
mp 3455 5729 34465
intro 34466
dne 34467
mp 3453 34462 34468
intro 34469
mp 3445 5729 5729
intro 34471
intro 34472
mp 3455 5729 34473
intro 34474
dne 34475
mp 3445 34470 34476
intro 34477
mp 3456 5729 5729
intro 34479
intro 34480
mp 3458 5729 34481
intro 34482
dne 34483
mp 3456 34478 34484
intro 34485
mp 3458 5729 34418
intro 34487
dne 34488
mp 3408 34486 34489
intro 34490
mp 3459 5729 5729
intro 34492
intro 34493
mp 3461 5729 34494
intro 34495
dne 34496
mp 3459 34491 34497
intro 34498
mp 3407 5729 5729
intro 34500
intro 34501
mp 3461 5729 34502
intro 34503
dne 34504
mp 3407 34499 34505
intro 34506
mp 3462 34507 5729
intro 34508
intro 34509
intro 34510
intro 34511
intro 34512
gen 34513
gen 34514
gen 34515
gen 34516
gen 34517
gen 34518
gen 34519
mp 3579 33767 34520
intro 34521
imp 276 1894
imp 1894 276
imp 34524 89
imp 34523 34525
imp 527 3349
all 34527
imp 398 769
imp 298 34529
all 34530
= 59 161
imp 34532 89
all 34533
imp 34534 89
imp 34535 298
imp 298 34535
imp 34537 89
imp 34536 34538
imp 34539 89
imp 34531 34540
all 34541
spec 3375 5 5729
spec 34542 1 34543
spec 3373 17 34544
mp 3807 5729 5729
intro 34546
intro 34547
mp 3809 5729 34548
intro 34549
dne 34550
spec 3806 1 34551
mp 527 34552 5729
mp 778 34553 5729
subst 527 1 127 34554 5729
mp 3118 5729 34555
intro 34556
dne 34557
intro 34558
intro 34559
gen 34560
mp 34528 34545 34561
mp 34523 5729 5729
intro 34563
intro 34564
mp 34526 34562 34565
intro 34566
dne 34567
mp 276 34568 5729
mp 1894 5729 34569
intro 34570
intro 34571
intro 34572
intro 34573
gen 34574
gen 34575
gen 34576
mp 3384 34522 34577
intro 34578
imp 3318 298
imp 298 3318
imp 34581 89
imp 34580 34582
= 59 25322
imp 34584 89
all 34585
imp 34586 89
imp 34587 446
imp 446 34587
imp 34589 89
imp 34588 34590
imp 34591 89
imp 34531 34592
imp 34535 527
imp 527 34535
imp 34595 89
imp 34594 34596
imp 34597 89
imp 3351 34598
all 34599
spec 3363 5 5729
spec 34600 17 34601
spec 34593 1 34602
mp 3367 34603 5729
mp 34580 5729 5729
intro 34605
intro 34606
mp 34583 34604 34607
intro 34608
dne 34609
subst 750 69 20598 20604 5729
mp 3318 34610 34611
intro 34612
mp 3368 5729 34613
= 1 378
subst 34615 69 20598 20604 27824
= 70 127
imp 34617 89
all 34618
imp 34619 89
= 70 163
imp 34621 89
all 34622
imp 34623 89
imp 34620 34624
spec 279 1 5729
spec 278 5 34626
spec 34625 17 34627
mp 298 34628 5729
subst 750 20598 69 34616 34629
intro 34630
mp 3369 34614 34631
intro 34632
intro 34633
gen 34634
gen 34635
gen 34636
mp 3376 34579 34637
intro 34638
= 59 163
imp 34640 89
all 34641
imp 34642 89
imp 446 768
imp 298 34644
all 34645
imp 34646 89
imp 3336 34647
imp 34648 89
imp 34649 89
imp 97 34650
imp 34651 89
= 55 127
imp 34653 89
all 34654
imp 34655 89
imp 527 768
imp 446 34657
all 34658
imp 34659 89
imp 34656 34660
imp 34661 89
imp 34662 89
imp 3336 34663
imp 34664 89
= 59 3186
imp 34666 89
all 34667
imp 34668 89
= 59 20201
imp 34670 89
all 34671
imp 34672 89
imp 34669 34673
imp 34535 34674
imp 34665 34675
= 55 142
imp 34677 89
all 34678
imp 34679 89
imp 398 768
imp 527 34681
all 34682
imp 34683 89
imp 34680 34684
imp 34685 89
imp 34686 89
imp 34656 34687
imp 34688 89
= 59 20709
imp 34690 89
all 34691
imp 34692 89
imp 3313 34693
imp 3318 34694
imp 34689 34695
all 34696
imp 3294 527
imp 398 34698
all 34699
imp 34700 89
imp 3286 34701
imp 34702 89
imp 34703 89
imp 3290 34704
imp 34705 89
imp 3308 3318
imp 3313 34707
imp 34706 34708
all 34709
all 34710
spec 3325 1 5729
spec 3324 5 34712
spec 34711 51 34713
spec 34697 17 34714
spec 34676 1 34715
spec 3347 1 5729
spec 3346 5 34717
mp 3351 34718 5729
mp 34652 34716 34719
= 2220 70
spec 34641 17 5729
= 1 163
spec 20602 1 20603
refl 70
law 34725
subst 34723 70 2220 34724 34726
mp 34721 34722 34727
intro 34728
mp 34643 34720 34729
mp 3355 34730 5729
subst 750 20709 17 20719 34731
intro 34732
mp 3356 5729 34733
= 70 142
imp 34735 89
all 34736
imp 34737 89
= 70 3092
imp 34739 89
all 34740
imp 34741 89
imp 34738 34742
spec 278 17 34626
spec 34743 5 34744
mp 446 34745 5729
intro 34746
mp 3357 34734 34747
intro 34748
intro 34749
gen 34750
gen 34751
gen 34752
mp 3364 34639 34753
intro 34754
spec 97 5 5729
mp 3336 5729 34756
spec 97 1 5729
mp 97 5729 34758
spec 3328 1 5729
spec 3327 51 34760
spec 34527 1 5729
mp 446 34762 5729
mp 298 34763 5729
mp 769 34761 34764
intro 34765
intro 34766
gen 34767
mp 3339 34759 34768
intro 34769
mp 3342 34757 34770
intro 34771
intro 34772
gen 34773
gen 34774
mp 3348 34755 34775
intro 34776
spec 92 5 5729
subst 1894 5 1 5729 34778
intro 34779
gen 34780
gen 34781
mp 3329 34777 34782
intro 34783
= 59 25118
imp 34785 89
all 34786
imp 34787 89
= 59 1726
imp 34789 89
all 34790
imp 34791 89
= 59 25121
imp 34793 89
all 34794
imp 34795 89
= 59 4662
imp 34797 89
all 34798
imp 34799 89
imp 34800 298
imp 34796 34801
all 34802
imp 34803 89
imp 34792 34804
imp 34805 89
imp 34806 89
imp 34788 34807
imp 34808 89
imp 34809 89
all 34810
* 394 720
= 59 34812
imp 34813 89
all 34814
imp 34815 89
imp 34816 3012
all 34817
imp 34818 89
imp 298 34819
imp 34820 89
imp 34821 89
imp 34796 34822
imp 34823 89
imp 34824 89
all 34825
imp 34826 89
spec 3277 26339 5729
spec 34827 5146 34828
= 70 25322
imp 34830 89
all 34831
imp 34832 89
= 268 1726
imp 34834 89
all 34835
imp 34836 89
= 268 25118
imp 34838 89
all 34839
imp 34840 89
mp 34806 5729 5729
intro 34842
intro 34843
mp 34808 5729 34844
intro 34845
dne 34846
mp 34803 5729 5729
intro 34848
intro 34849
mp 34805 34847 34850
intro 34851
dne 34852
spec 34802 17 34853
= 3304 3304
spec 34839 394 5729
refl 3304
law 34857
mp 34855 34856 34858
intro 34859
mp 34841 34854 34860
= 3309 3309
spec 34835 142 5729
refl 3309
law 34864
mp 34862 34863 34865
intro 34866
mp 34837 34861 34867
* 142 394
= 268 34869
imp 34870 89
all 34871
imp 34872 89
= 70 34869
imp 34874 89
all 34875
imp 34876 89
imp 1894 1810
imp 3118 34878
imp 750 2150
imp 2231 34880
all 34881
spec 1929 17 5729
spec 34882 5 34883
spec 34879 25322 34884
= 268 4662
imp 34886 89
all 34887
imp 34888 89
= 268 25121
imp 34890 89
all 34891
imp 34892 89
= 59 25377
imp 34894 89
all 34895
imp 34896 89
imp 34897 446
imp 34816 34898
= 70 4662
imp 34900 89
all 34901
imp 34902 89
all 34899
imp 34904 89
imp 34903 34905
= 70 25121
imp 34907 89
all 34908
imp 34909 89
imp 34906 89
imp 34911 89
imp 34910 34912
mp 34911 5729 5729
intro 34914
intro 34915
mp 34913 5729 34916
intro 34917
dne 34918
mp 34904 5729 5729
intro 34920
intro 34921
mp 34906 34919 34922
intro 34923
dne 34924
spec 34899 17 34925
mp 34893 34926 5729
mp 34889 34927 5729
mp 272 34885 34928
= 59 27603
imp 34930 89
all 34931
imp 34932 89
* 19624 1
= 34934 3060
imp 34935 89
all 34936
imp 34937 89
imp 750 34938
= 30330 18613
imp 34940 89
all 34941
imp 34942 89
imp 750 34943
all 34944
spec 3281 127 5729
spec 34945 1 34946
spec 34939 142 34947
imp 3672 3294
imp 3392 34949
= 2146 542
imp 34951 89
all 34952
imp 34953 89
all 34950
imp 34955 89
imp 34954 34956
= 2146 549
imp 34958 89
all 34959
imp 34960 89
imp 34957 89
imp 34962 89
imp 34961 34963
mp 34962 5729 5729
intro 34965
intro 34966
mp 34964 5729 34967
intro 34968
dne 34969
mp 34955 5729 5729
intro 34971
intro 34972
mp 34957 34970 34973
intro 34974
dne 34975
spec 34950 1 34976
= 29829 25121
imp 34978 89
all 34979
imp 34980 89
imp 34938 750
imp 2346 34982
imp 34943 750
imp 3401 34984
all 34985
spec 2108 127 5729
spec 34986 1 34987
spec 34983 542 34988
mp 1890 34989 5729
= 1 3092
refl 268
law 34992
subst 34991 268 5 5729 34993
mp 34910 5729 5729
intro 34995
intro 34996
mp 34913 5729 34997
intro 34998
dne 34999
subst 34816 5 268 34994 35000
mp 34981 34990 35001
mp 3672 34977 35002
= 29829 4662
imp 35004 89
all 35005
imp 35006 89
spec 34983 394 34988
mp 1890 35008 5729
mp 34903 5729 5729
intro 35010
intro 35011
mp 34906 34919 35012
intro 35013
dne 35014
subst 34897 5 268 34994 35015
mp 35007 35009 35016
mp 3294 35003 35017
mp 398 34948 35018
subst 34933 268 5 5729 35019
mp 34877 34929 35020
mp 34873 5729 35021
intro 35022
gen 35023
mp 1893 34868 35024
intro 35025
dne 35026
mp 34833 5729 35027
intro 35028
gen 35029
mp 34811 34829 35030
intro 35031
dne 35032
mp 3318 5729 35033
intro 35034
= 1 3314
= 1975 0
spec 49 17 5729
subst 35037 0 5 28311 35038
refl 20598
law 35040
subst 35036 20598 0 35039 35041
spec 102 1 5729
subst 750 0 20598 35042 35043
mp 3318 5729 35044
intro 35045
mp 3580 35035 35046
intro 35047
dne 35048
intro 35049
intro 35050
intro 35051
gen 35052
gen 35053
gen 35054
gen 35055
gen 35056
mp 3326 34784 35057
intro 35058
* 3186 1
= 35060 161
imp 35061 89
all 35062
imp 35063 89
spec 35062 1 5729
* 3186 5
= 35066 1
* 142 163
= 35068 1806
refl 29827
law 35070
subst 35069 70 5 5729 35071
= 1 35068
= 35068 1
subst 35069 70 2220 34724 35071
subst 35074 34154 34135 34189 35075
subst 35073 29827 34135 35076 35071
* 25322 5
= 35078 1
* 17 1975
* 127 26339
= 35081 1
* 2220 127
* 5146 1
* 5 268
= 35084 35085
spec 85 17 26351
spec 35086 127 35087
* 70 127
* 163 142
= 35090 4567
refl 35089
law 35092
subst 35091 70 2220 34724 35093
= 1 35090
spec 29832 1 29833
spec 26366 127 35096
subst 35095 35089 35080 35097 35093
subst 35082 35089 35083 35094 35098
subst 35082 35083 34135 35088 35099
* 127 3092
= 35101 268
refl 29805
law 35103
subst 35102 268 1975 34174 35104
spec 29847 1 29848
subst 35079 29805 35080 35105 35106
subst 35079 35080 34135 35100 35107
= 35066 64
refl 2100
law 35110
subst 35109 378 3314 26711 35111
subst 35067 29804 34135 35108 35112
subst 35067 34135 29827 35077 35113
subst 35067 29827 163 35072 35114
mp 2101 35065 35115
intro 35116
mp 35064 5729 35117
intro 35118
gen 35119
mp 749 5729 35120
intro 35121
dne 35122
intro 35123
gen 35124
gen 35125
gen 35126
mp 3282 35059 35127
intro 35128
= 25 17
imp 35130 89
all 35131
imp 35132 89
imp 398 3012
all 35134
imp 35135 89
imp 298 35136
imp 35137 89
imp 35138 89
imp 527 35139
imp 35140 89
imp 35141 89
all 35142
imp 35143 89
imp 6041 35144
imp 7892 3272
all 35146
spec 3275 5 5729
spec 35147 5 35148
spec 35145 1 35149
spec 107 5 5729
mp 35133 35150 35151
gen 35152
gen 35153
mp 3278 35129 35154
intro 35155
= 25 313
imp 35157 89
all 35158
imp 35159 89
imp 35160 3272
all 35161
all 35162
imp 3275 35163
all 35164
= 25 0
imp 35166 89
all 35167
imp 35168 89
imp 35169 3272
all 35170
all 35171
ind 3275
imp 446 2952
all 35174
imp 35175 89
imp 92 35176
imp 35177 89
imp 35178 89
imp 298 35179
imp 35180 89
spec 3270 1 5729
= 70 17
imp 35183 89
all 35184
imp 35185 89
imp 446 446
imp 298 35187
all 35188
imp 35189 89
imp 35186 35190
imp 35191 89
imp 35192 89
imp 750 35193
imp 35194 89
spec 2950 5 5729
mp 35169 35196 5729
subst 1835 5 0 35197 8484
spec 2960 1 5729
subst 35195 0 5 35198 35199
mp 35181 35182 35200
intro 35201
intro 35202
gen 35203
gen 35204
mp 35172 35173 35205
imp 1762 779
= 2977 17
imp 35208 89
all 35209
imp 35210 89
imp 35211 89
imp 453 35212
imp 35213 89
imp 523 35214
imp 35215 89
imp 35207 35216
imp 35217 89
imp 35218 89
all 35219
spec 3010 1 5729
spec 3009 5 35221
imp 3263 89
all 35223
imp 35224 89
imp 3144 89
all 35226
imp 6234 3272
imp 32290 3272
all 35229
spec 35230 1 5729
spec 35228 17 35231
= 7 591
imp 35233 89
all 35234
imp 35235 89
spec 281 127 18191
= 128 591
imp 35238 89
all 35239
imp 35240 89
spec 27784 313 27789
mp 35215 5729 5729
intro 35243
intro 35244
mp 35217 5729 35245
intro 35246
dne 35247
imp 32442 89
spec 26148 17 26149
spec 112 17 5729
mp 5748 35250 35251
subst 206 0 17 5729 26154
mp 1762 5729 35253
intro 35254
mp 35249 35252 35255
mp 523 35248 35256
mp 35213 35257 20758
intro 35258
dne 35259
mp 453 35242 35260
mp 35241 35261 5729
mp 35236 35237 35262
mp 393 35232 35263
imp 3294 3128
all 35265
imp 35266 89
imp 527 35267
imp 35268 89
imp 35269 89
imp 398 35270
imp 35271 89
imp 35272 89
all 35273
imp 35274 89
spec 35273 1 5729
= 17 127
imp 1082 35277
+ 2146 127
= 35279 142
imp 35280 89
all 35281
imp 35282 89
imp 35283 89
imp 3185 35284
imp 35285 89
imp 12064 35286
imp 35287 89
imp 35278 35288
imp 35289 89
imp 3294 298
imp 527 35291
all 35292
imp 35293 89
imp 398 35294
imp 35295 89
imp 35296 89
imp 446 35297
imp 35298 89
imp 35299 35272
imp 35290 35300
= 5 142
imp 3400 35302
+ 2347 17
= 35304 394
imp 35305 89
all 35306
imp 35307 89
imp 35308 89
imp 713 35309
imp 35310 89
imp 12506 35311
imp 35312 89
imp 35303 35313
imp 35314 89
imp 3672 298
imp 446 35316
all 35317
imp 35318 89
imp 3294 35319
imp 35320 89
imp 35321 89
imp 298 35322
imp 35323 89
imp 3672 35291
all 35325
imp 35326 89
imp 398 35327
imp 35328 89
imp 35329 89
imp 3294 35330
imp 35331 89
imp 35324 35332
imp 35315 35333
all 35334
imp 5168 3238
= 21825 127
imp 35337 89
all 35338
imp 35339 89
imp 35340 89
imp 1002 35341
imp 35342 89
imp 5167 35343
imp 35344 89
imp 35336 35345
imp 35346 89
imp 3392 298
imp 446 35348
all 35349
imp 35350 89
imp 3672 35351
imp 35352 89
imp 35353 89
imp 298 35354
imp 35355 89
imp 3392 3021
all 35357
imp 35358 89
imp 446 35359
imp 35360 89
imp 35361 89
imp 3672 35362
imp 35363 89
imp 35356 35364
imp 35347 35365
all 35366
all 35367
spec 3268 127 5729
spec 35368 17 35369
spec 35335 5 35370
spec 35301 1 35371
mp 3255 35372 5729
mp 3144 35373 5729
mp 3263 35276 35374
intro 35375
mp 35275 5729 35376
intro 35377
gen 35378
mp 35227 35264 35379
intro 35380
dne 35381
mp 35225 5729 35382
intro 35383
gen 35384
mp 35220 35222 35385
intro 35386
dne 35387
mp 3272 5729 35388
intro 35389
subst 35195 0 5 28311 35199
mp 35181 35182 35391
intro 35392
mp 3272 5729 35393
intro 35394
mp 3580 35390 35395
intro 35396
dne 35397
intro 35398
gen 35399
gen 35400
intro 35401
gen 35402
mp 35165 35206 35403
mp 3276 35156 35404
intro 35405
imp 398 35291
all 35407
imp 35408 89
imp 398 35409
imp 35410 89
imp 35411 89
imp 527 35412
imp 35413 89
imp 35414 35272
imp 3294 3012
all 35416
imp 35417 89
imp 298 35418
imp 35419 89
imp 35420 89
imp 398 35421
imp 35422 89
imp 446 35291
all 35424
imp 35425 89
imp 398 35426
imp 35427 89
imp 35428 89
imp 298 35429
imp 35430 89
imp 35423 35431
all 35432
spec 3032 17 5729
spec 35433 127 35434
spec 35415 1 35435
+ 142 2146
= 3070 35437
imp 35438 89
all 35439
imp 35440 89
imp 35441 89
all 35442
imp 35443 89
+ 142 18613
+ 394 2347
= 35445 35446
imp 35447 89
all 35448
imp 35449 89
imp 35450 89
all 35451
imp 35452 89
imp 35299 35414
imp 35453 35454
+ 394 5202
+ 127 3446
= 35456 35457
imp 35458 89
all 35459
imp 35460 89
imp 35461 89
all 35462
imp 35463 89
imp 398 35316
all 35465
imp 35466 89
imp 3294 35467
imp 35468 89
imp 35469 89
imp 527 35470
imp 35471 89
imp 35472 35324
imp 35464 35473
all 35474
+ 142 18343
+ 127 5534
= 35476 35477
imp 35478 89
all 35479
imp 35480 89
imp 35481 89
all 35482
imp 35483 89
imp 527 35348
all 35485
imp 35486 89
imp 3672 35487
imp 35488 89
imp 35489 89
imp 446 35490
imp 35491 89
imp 35492 35356
imp 35484 35493
all 35494
all 35495
spec 3149 127 5729
spec 35496 5 35497
spec 35475 17 35498
spec 35455 1 35499
imp 1082 2434
= 20938 142
imp 35502 89
all 35503
imp 35504 89
imp 35505 89
imp 3195 35506
imp 35507 89
imp 12064 35508
imp 35509 89
imp 35501 35510
imp 35511 89
+ 17 18613
= 35513 35446
imp 35514 89
all 35515
imp 35516 89
imp 35517 89
all 35518
imp 35519 89
imp 35512 35520
+ 542 268
= 3048 35522
imp 35523 89
all 35524
imp 35525 89
imp 35526 89
all 35527
imp 35528 89
imp 20893 35529
all 35530
spec 3236 17 5729
spec 35531 127 35532
spec 35521 5 35533
mp 3255 35534 5729
mp 35444 35500 35535
mp 3144 35536 5729
mp 3136 35436 35537
intro 35538
intro 35539
gen 35540
gen 35541
gen 35542
gen 35543
mp 3269 35406 35544
intro 35545
imp 3154 5061
imp 35547 89
imp 35548 89
all 35549
imp 35550 89
imp 523 35551
imp 35552 89
imp 5000 35553
imp 35554 89
imp 35555 89
all 35556
= 2962 394
imp 35558 89
imp 453 35559
imp 35560 89
imp 35561 89
all 35562
imp 35563 89
imp 255 35564
imp 35565 89
imp 3172 35566
imp 35567 89
imp 35568 89
all 35569
imp 35570 89
spec 3180 17 5729
spec 35571 5 35572
+ 394 1806
= 3093 35574
imp 35575 89
all 35576
imp 35577 89
imp 35578 89
all 35579
imp 35580 89
spec 35579 1 5729
+ 5 70
+ 127 22140
= 35583 35584
spec 3228 0 5729
= 3048 1
+ 163 17
= 35588 1
* 127 0
+ 142 35590
= 1 35591
= 35591 1
= 35591 143
refl 35584
law 35595
subst 35594 22140 0 22142 35596
subst 35593 15863 127 15870 35597
subst 35592 35584 127 35598 35596
= 5 127
imp 1762 35600
+ 268 17
= 35602 142
imp 35603 89
all 35604
imp 35605 89
imp 35606 89
imp 870 35607
imp 35608 89
imp 523 35609
imp 35610 89
imp 35601 35611
imp 35612 89
= 162 394
imp 35614 89
imp 3195 35615
imp 35616 89
imp 35617 89
all 35618
imp 35619 89
imp 389 35620
imp 35621 89
imp 1848 35622
imp 35623 89
imp 20923 5060
imp 35624 35625
spec 20952 1 20981
spec 35626 5 35627
mp 35555 35628 5729
mp 35613 35629 5729
subst 35589 127 35584 35599 35630
+ 2220 5
= 1 35588
= 35588 42
refl 2995
law 35635
subst 35634 70 2220 34724 35636
subst 35633 2995 35632 35637 35636
+ 5 2220
spec 16703 2220 16704
= 3048 25
refl 35583
law 35642
subst 35641 70 2220 34724 35643
subst 35587 35639 35632 35640 35644
subst 35587 35632 2995 35638 35645
subst 35587 2995 35584 35631 35646
mp 35585 35586 35647
intro 35648
mp 3230 35582 35649
intro 35650
mp 35581 5729 35651
intro 35652
gen 35653
mp 35557 35573 35654
intro 35655
dne 35656
intro 35657
gen 35658
gen 35659
gen 35660
mp 3237 35546 35661
intro 35662
imp 20923 3159
imp 20910 35664
imp 389 35665
imp 20949 3200
imp 20936 35667
imp 12064 35668
all 35669
imp 20975 19076
imp 20963 35671
imp 523 35672
all 35673
all 35674
spec 3218 127 5729
spec 35675 17 35676
spec 35670 5 35677
spec 35666 1 35678
mp 523 35679 35256
mp 3166 35680 5729
mp 2988 35681 5729
mp 2965 35682 20750
intro 35683
dne 35684
mp 2963 5729 35685
intro 35686
mp 2976 5729 5729
intro 35688
intro 35689
mp 2987 5729 35690
intro 35691
dne 35692
mp 1762 35693 5729
= 378 1
* 0 5
spec 49 5 5729
= 378 2220
subst 35698 17 0 5729 27824
subst 35695 35696 0 35697 35699
subst 20615 69 0 35700 20617
subst 20597 2 1 6704 35701
subst 20597 1 127 35694 35702
mp 2963 5729 35703
intro 35704
mp 1805 35687 35705
intro 35706
dne 35707
intro 35708
intro 35709
gen 35710
gen 35711
gen 35712
gen 35713
mp 3225 35663 35714
intro 35715
mp 3163 5729 5729
intro 35717
intro 35718
mp 3165 5729 35719
intro 35720
dne 35721
mp 523 35722 5729
= 475 142
imp 35724 89
imp 3243 35725
imp 35726 89
= 3244 394
imp 35728 89
all 35729
imp 35730 89
imp 35731 89
imp 3243 35732
imp 35733 89
imp 3185 35729
imp 35735 89
= 23562 542
imp 35737 89
imp 19904 35738
imp 35739 89
imp 15568 5712
= 27804 394
imp 35742 89
imp 541 35743
imp 35744 89
= 695 542
imp 35746 89
all 35747
imp 35748 89
+ 3502 17
= 35750 542
imp 35751 89
imp 35749 35752
imp 35753 89
= 19905 542
imp 35755 89
imp 19904 35756
imp 35757 89
= 142 5
imp 35759 3202
imp 35760 89
imp 35758 35761
imp 35754 35762
= 592 549
imp 35764 89
all 35765
imp 35766 89
+ 3543 127
= 35768 549
imp 35769 89
imp 35767 35770
imp 35771 89
= 19935 549
imp 35773 89
imp 19934 35774
imp 35775 89
imp 15568 89
imp 28830 35777
imp 35778 89
imp 35776 35779
imp 35772 35780
all 35781
= 24640 720
imp 35783 89
imp 23743 35784
imp 35785 89
= 5203 720
imp 35787 89
imp 5173 35788
imp 35789 89
imp 28848 3202
imp 35791 89
imp 35790 35792
imp 35786 35793
all 35794
all 35795
= 695 853
imp 35797 89
all 35798
imp 35799 89
+ 11131 17
= 35801 853
imp 35802 89
imp 35800 35803
imp 35804 89
= 19013 853
imp 35806 89
imp 19012 35807
imp 35808 89
imp 35809 3204
imp 35805 35810
all 35811
all 35812
all 35813
= 3187 1090
imp 35815 89
imp 3185 35816
imp 35817 89
= 3196 1090
imp 35819 89
imp 3195 35820
imp 35821 89
imp 35822 3204
imp 35818 35823
all 35824
all 35825
all 35826
all 35827
spec 3211 394 5729
spec 35828 142 35829
spec 35814 127 35830
spec 35796 5 35831
spec 35782 1 35832
spec 35763 17 35833
mp 35745 35834 5729
mp 35736 35835 5729
mp 3238 5729 5729
intro 35837
intro 35838
mp 35741 35836 35839
intro 35840
dne 35841
subst 35740 5 17 35842 5729
intro 35843
mp 3185 5729 5729
mp 35728 35845 5729
intro 35846
mp 35736 35844 35847
mp 3191 5729 35848
intro 35849
gen 35850
mp 35730 5729 35851
intro 35852
dne 35853
intro 35854
mp 35731 5729 5729
intro 35856
intro 35857
mp 35733 5729 35858
intro 35859
dne 35860
mp 35731 35855 35861
intro 35862
mp 3243 5729 5729
intro 35864
intro 35865
mp 35733 5729 35866
intro 35867
dne 35868
mp 3243 35863 35869
intro 35870
imp 1847 35302
imp 389 35734
imp 35873 89
imp 35872 35874
mp 35873 5729 5729
intro 35876
intro 35877
mp 35875 5729 35878
intro 35879
dne 35880
mp 389 35881 5729
mp 35734 35871 35882
intro 35883
mp 3156 5729 5729
intro 35885
intro 35886
mp 3158 5729 35887
intro 35888
dne 35889
mp 3156 35884 35890
intro 35891
mp 3154 5729 5729
intro 35893
intro 35894
mp 3158 5729 35895
intro 35896
dne 35897
mp 3154 35892 35898
intro 35899
mp 3159 35900 5729
mp 35727 5729 35901
intro 35902
gen 35903
mp 3161 35723 35904
intro 35905
dne 35906
intro 35907
intro 35908
intro 35909
gen 35910
gen 35911
gen 35912
gen 35913
mp 3219 35716 35914
intro 35915
= 246 313
imp 35917 89
all 35918
imp 35919 89
= 246 591
imp 35921 89
all 35922
imp 35923 89
imp 5998 259
imp 35924 35925
spec 7859 183 7860
spec 35926 142 35927
spec 17435 17 17436
mp 5748 35929 35251
mp 35920 35928 35930
intro 35845
intro 35932
mp 3190 5729 35933
intro 35934
dne 35935
mp 3185 35931 35936
mp 12064 23460 35937
= 142 17
imp 2403 89
imp 35939 35940
imp 35941 89
= 592 6
imp 35943 89
all 35944
imp 35945 89
* 208 142
+ 35947 127
= 35948 542
imp 35949 89
imp 35946 35950
imp 35951 89
* 208 17
+ 35953 5
= 35954 542
imp 35955 89
imp 188 35956
imp 35957 89
= 128 394
imp 35959 89
all 35960
imp 35961 89
= 8 542
imp 35963 89
all 35964
imp 35965 89
imp 35966 15653
imp 6361 35967
spec 229 142 5729
spec 35968 17 35969
= 695 183
imp 35971 89
all 35972
imp 35973 89
* 6 127
+ 35975 17
= 35976 549
+ 58 142
= 35978 549
imp 35979 393
imp 35977 35980
imp 35974 35981
+ 812 127
= 35983 720
+ 1033 394
= 35985 720
imp 35986 219
imp 35984 35987
imp 2800 35988
all 35989
+ 3734 142
= 35991 853
= 617 853
imp 35993 219
imp 35992 35994
imp 2648 35995
all 35996
all 35997
= 599 1090
= 602 1090
imp 36000 219
imp 35999 36001
imp 597 36002
all 36003
all 36004
all 36005
= 599 1233
= 602 1233
imp 36008 219
imp 36007 36009
imp 597 36010
all 36011
all 36012
all 36013
all 36014
spec 611 542 5729
spec 36015 1 36016
spec 36006 5 36017
spec 35998 127 36018
spec 35990 17 36019
spec 35982 142 36020
mp 188 36021 5729
mp 35955 36022 5729
mp 35949 36023 5729
mp 19623 35970 36024
= 1100 183
imp 36026 89
all 36027
imp 36028 89
* 6 394
+ 36030 142
= 36031 549
+ 58 17
= 36033 549
imp 36034 35966
imp 36032 36035
imp 36029 36036
= 5575 313
imp 36038 89
all 36039
imp 36040 89
+ 812 394
= 36042 720
+ 1033 127
= 36044 720
imp 36045 219
imp 36043 36046
imp 36041 36047
all 36048
= 1077 591
imp 36050 89
all 36051
imp 36052 89
+ 3734 542
= 36054 853
imp 36055 35994
imp 36053 36056
all 36057
all 36058
spec 36006 127 36017
spec 36059 5 36060
spec 36049 142 36061
spec 36037 17 36062
mp 35946 36063 5729
mp 35949 36064 5729
mp 35955 36065 5729
mp 35962 36025 36066
mp 35939 5729 36067
+ 35947 5
= 35948 36069
= 16578 42
imp 36071 35939
= 15946 13
imp 36073 28830
all 36074
spec 46 127 5729
spec 36075 5 36076
spec 36072 35947 36077
= 36031 1
= 549 1
= 35976 36033
subst 4229 142 17 36067 12107
refl 35954
law 36083
subst 36081 17 142 36082 36084
= 1 35976
subst 36086 35954 542 5729 36084
subst 36080 35954 36069 36085 36087
subst 36079 542 36069 36088 5729
mp 36070 36078 36089
mp 2403 36068 36090
intro 36091
intro 36092
mp 35955 5729 5729
intro 36094
intro 36095
mp 35957 5729 36096
intro 36097
dne 36098
mp 35955 36093 36099
intro 36100
mp 188 5729 5729
intro 36102
intro 36103
mp 35957 5729 36104
intro 36105
dne 36106
mp 188 36101 36107
intro 36108
+ 1975 17
= 36110 549
imp 36111 89
imp 20263 36112
imp 36113 89
subst 36114 394 208 5729 5729
mp 35958 36109 36115
intro 36116
mp 35949 5729 5729
intro 36118
intro 36119
mp 35951 5729 36120
intro 36121
dne 36122
mp 35949 36117 36123
intro 36124
mp 35946 5729 5729
intro 36126
intro 36127
mp 35951 5729 36128
intro 36129
dne 36130
mp 35946 36125 36131
intro 36132
* 1 394
+ 36134 142
= 36135 549
imp 36136 89
imp 6365 36137
imp 36138 89
subst 36139 394 208 5729 5729
mp 35952 36133 36140
mp 35942 5729 36141
intro 36142
gen 36143
mp 23459 35938 36144
intro 36145
dne 36146
intro 36147
intro 36148
gen 36149
gen 36150
gen 36151
gen 36152
gen 36153
gen 36154
mp 3212 35916 36155
intro 36156
= 2962 142
imp 36158 89
imp 453 36159
imp 36160 89
imp 36161 89
all 36162
imp 36163 89
imp 36164 89
all 36165
imp 36166 89
imp 259 36167
spec 2974 5 5729
spec 36168 1 36169
spec 26148 1 26149
spec 112 1 5729
mp 112 36171 36172
subst 206 0 1 5729 26154
mp 206 5729 36174
intro 36175
mp 9621 36173 36176
mp 259 36170 36177
imp 35557 89
imp 20468 89
all 36180
imp 36181 89
spec 36180 5 5729
imp 3159 20910
imp 3200 20936
all 36185
imp 19076 20963
all 36187
all 36188
spec 3170 127 5729
spec 36189 17 36190
spec 36186 5 36191
spec 36184 1 36192
mp 2966 36193 5729
mp 3166 36183 36194
intro 36195
mp 36182 5729 36196
intro 36197
gen 36198
mp 2968 5729 36199
intro 36200
dne 36201
mp 36179 5729 36202
intro 36203
gen 36204
mp 2971 36178 36205
intro 36206
dne 36207
mp 3179 5729 36208
intro 36209
imp 206 2269
* 5 0
+ 36212 1
= 36213 17
imp 36214 89
imp 409 36215
imp 36216 89
imp 36217 89
all 36218
imp 36219 89
imp 259 36220
imp 36221 89
imp 36211 36222
imp 36223 89
spec 3177 0 5729
intro 26154
mp 36211 5729 36226
dne 27834
intro 36228
mp 36221 36227 36229
intro 36230
mp 36224 36225 36231
intro 36232
mp 3179 5729 36233
intro 36234
mp 207 36210 36235
intro 36236
dne 36237
gen 36238
gen 36239
mp 3181 36157 36240
intro 36241
= 246 183
imp 36243 89
all 36244
imp 36245 89
imp 201 259
imp 36246 36247
spec 7859 208 7860
spec 36248 17 36249
spec 17435 1 17436
mp 112 36251 36172
mp 250 36250 36252
mp 453 36253 20761
mp 523 32443 36254
mp 32442 36255 32447
intro 36256
dne 36257
intro 36258
mp 1763 5729 36259
spec 3160 1 5729
mp 2966 36261 5729
intro 36262
intro 36263
mp 3163 36260 36264
intro 36265
intro 36266
gen 36267
gen 36268
gen 36269
gen 36270
mp 3171 36242 36271
intro 36272
+ 127 69
+ 0 70
= 36274 36275
imp 36276 89
all 36277
imp 36278 89
imp 36279 89
all 36280
imp 36281 89
spec 3058 1 5729
spec 3057 5 36283
+ 142 69
= 36285 36275
imp 36286 89
all 36287
imp 36288 89
imp 36289 89
all 36290
imp 36291 89
+ 142 70
= 36274 36293
imp 36294 89
all 36295
imp 36296 89
imp 36297 89
all 36298
imp 36299 89
+ 142 163
+ 394 268
= 36301 36302
imp 36303 89
all 36304
imp 36305 89
imp 36306 89
all 36307
imp 36308 89
+ 394 163
+ 17 268
= 36310 36311
imp 36312 89
all 36313
imp 36314 89
imp 36315 89
all 36316
imp 36317 89
= 36301 36311
imp 36319 89
all 36320
imp 36321 89
imp 36322 89
all 36323
imp 36324 89
imp 36318 36325
imp 36309 36326
+ 394 3092
= 36328 3103
imp 36329 89
all 36330
imp 36331 89
imp 36332 89
all 36333
imp 36334 89
= 36328 3094
imp 36336 89
all 36337
imp 36338 89
imp 36339 89
all 36340
imp 36341 89
imp 3101 36342
imp 36335 36343
all 36344
spec 3090 1 5729
spec 3089 5 36346
spec 36345 17 36347
spec 36327 0 36348
+ 127 70
= 36285 36350
imp 36351 89
all 36352
imp 36353 89
imp 36354 89
all 36355
imp 36356 89
= 3048 36302
imp 36358 89
all 36359
imp 36360 89
imp 36361 89
all 36362
imp 36363 89
imp 36318 36364
spec 3113 1 5729
spec 3112 17 36366
spec 36365 5 36367
= 70 394
imp 36369 89
all 36370
imp 36371 89
+ 394 18613
+ 17 2347
= 36373 36374
imp 36375 89
all 36376
imp 36377 89
imp 36378 89
all 36379
imp 36380 89
imp 36381 36318
imp 36372 36382
= 268 542
imp 36384 89
all 36385
imp 36386 89
+ 127 5202
+ 17 3446
= 36388 36389
imp 36390 89
all 36391
imp 36392 89
imp 36393 89
all 36394
imp 36395 89
imp 36396 3101
imp 36387 36397
all 36398
spec 3123 1 5729
spec 3122 127 36400
spec 36399 17 36401
spec 36383 5 36402
mp 3133 5729 5729
intro 36404
intro 36405
mp 3135 5729 36406
intro 36407
dne 36408
mp 527 5729 5729
intro 36410
intro 36411
mp 3132 36409 36412
intro 36413
dne 36414
mp 527 36403 36415
mp 3069 36416 5729
mp 36357 36368 36417
mp 36300 36349 36418
spec 3126 1 5729
spec 3125 17 36420
mp 446 5729 5729
intro 36422
intro 36423
mp 3135 5729 36424
intro 36425
dne 36426
mp 446 36421 36427
mp 36292 36419 36428
mp 36282 36284 36429
mp 298 5729 36430
mp 527 5729 36415
imp 3294 446
imp 398 36433
all 36434
imp 36435 89
imp 36372 36436
imp 36437 89
imp 36438 89
imp 34738 36439
mp 36438 5729 5729
intro 36441
intro 36442
mp 36440 5729 36443
intro 36444
dne 36445
mp 36435 5729 5729
intro 36447
intro 36448
mp 36437 36446 36449
intro 36450
dne 36451
spec 36434 1 36452
+ 394 69
= 36454 36275
imp 36455 89
all 36456
imp 36457 89
imp 36458 89
all 36459
imp 36460 89
spec 3057 127 36283
= 36454 36293
imp 36463 89
all 36464
imp 36465 89
imp 36466 89
all 36467
imp 36468 89
+ 542 163
= 36470 36302
imp 36471 89
all 36472
imp 36473 89
imp 36474 89
all 36475
imp 36476 89
= 36470 36311
imp 36478 89
all 36479
imp 36480 89
imp 36481 89
all 36482
imp 36483 89
imp 36318 36484
imp 36477 36485
+ 549 3092
= 36487 3103
imp 36488 89
all 36489
imp 36490 89
imp 36491 89
all 36492
imp 36493 89
= 36487 3094
imp 36495 89
all 36496
imp 36497 89
imp 36498 89
all 36499
imp 36500 89
imp 3101 36501
imp 36494 36502
all 36503
spec 3089 127 36346
spec 36504 17 36505
spec 36486 0 36506
+ 394 70
= 36285 36508
imp 36509 89
all 36510
imp 36511 89
imp 36512 89
all 36513
imp 36514 89
spec 36365 127 36367
= 70 542
imp 36517 89
all 36518
imp 36519 89
= 35456 36389
imp 36521 89
all 36522
imp 36523 89
imp 36524 89
all 36525
imp 36526 89
imp 36527 36318
imp 36520 36528
= 268 549
imp 36530 89
all 36531
imp 36532 89
+ 127 18343
+ 17 5534
= 36534 36535
imp 36536 89
all 36537
imp 36538 89
imp 36539 89
all 36540
imp 36541 89
imp 36542 3101
imp 36533 36543
all 36544
spec 3122 142 36400
spec 36545 17 36546
spec 36529 127 36547
mp 398 36548 5729
+ 142 2347
= 36373 36550
imp 36551 89
all 36552
imp 36553 89
imp 36554 89
all 36555
imp 36556 89
+ 542 5202
= 36558 36389
imp 36559 89
all 36560
imp 36561 89
imp 36562 89
all 36563
imp 36564 89
+ 17 5202
+ 542 3446
= 36566 36567
imp 36568 89
all 36569
imp 36570 89
imp 36571 89
all 36572
imp 36573 89
imp 36565 36574
+ 17 18343
= 36576 35477
imp 36577 89
all 36578
imp 36579 89
imp 36580 89
all 36581
imp 36582 89
imp 36542 36583
all 36584
spec 3113 142 5729
spec 36585 127 36586
spec 36575 17 36587
mp 36557 36588 5729
mp 35453 36549 36589
mp 36515 36516 36590
mp 36469 36507 36591
mp 446 36421 5729
mp 36292 36592 36593
mp 36461 36462 36594
mp 527 36453 36595
mp 398 36596 5729
intro 36597
intro 36598
gen 36599
mp 3138 36432 36600
intro 36601
mp 3141 36431 36602
intro 36603
intro 36604
intro 36605
gen 36606
gen 36607
gen 36608
gen 36609
mp 3150 36273 36610
intro 36611
+ 0 1806
= 3093 36613
imp 36614 89
all 36615
imp 36616 89
imp 36617 89
all 36618
imp 36619 89
+ 17 35590
= 36621 3049
imp 36622 89
all 36623
imp 36624 89
spec 36618 0 5729
+ 5 22140
= 36627 36275
spec 36623 1 5729
= 36621 1
= 163 1
+ 0 163
= 1 36632
= 36632 1
+ 0 2220
spec 3 2220 5729
= 36632 2
refl 36275
law 36638
subst 36637 70 2220 34724 36639
subst 36634 36635 2220 36636 36640
subst 36633 36275 2220 36641 36639
subst 36631 2220 36275 36642 34724
subst 34723 70 5 5729 34726
subst 3201 70 36275 36643 36644
= 36621 25
refl 36627
law 36647
subst 36646 22140 0 22142 36648
subst 36630 18295 5 19180 36649
subst 36630 5 36275 36645 36650
mp 36628 36629 36651
intro 36652
mp 36625 36626 36653
intro 36654
mp 36620 5729 36655
intro 36656
gen 36657
mp 749 5729 36658
intro 36659
dne 36660
intro 36661
gen 36662
gen 36663
mp 3127 36612 36664
intro 36665
+ 127 2347
= 35445 36667
imp 36668 89
all 36669
imp 36670 89
imp 36671 89
all 36672
imp 36673 89
+ 142 3446
= 35456 36675
imp 36676 89
all 36677
imp 36678 89
imp 36679 89
all 36680
imp 36681 89
+ 542 18343
+ 394 5534
= 36683 36684
imp 36685 89
all 36686
imp 36687 89
imp 36688 89
all 36689
imp 36690 89
* 549 378
+ 394 36692
= 36693 36675
imp 36694 89
all 36695
imp 36696 89
spec 36689 69 5729
* 542 69
+ 142 36699
+ 127 30331
= 36700 36701
spec 36695 70 5729
= 36693 1
* 18614 5
+ 142 36705
* 5174 17
+ 394 36707
= 36708 1
+ 394 18614
= 36710 1
= 35445 1
+ 127 30330
* 5174 5
+ 142 36714
= 36715 1
* 1 18367
+ 36717 127
* 549 163
+ 142 36719
= 1 36720
= 36720 1
+ 127 36717
spec 18770 36717 18771
= 36720 143
= 36719 1
* 542 2220
* 549 5146
= 36728 1
* 1 18614
* 5 5174
= 36731 59
refl 36730
law 36733
subst 36732 18614 18367 18621 36734
* 18254 17
* 1693 1
* 5 3446
= 36737 36738
spec 85 542 26351
spec 36739 17 36740
* 2347 17
* 5202 127
= 36743 1975
refl 36742
law 36745
subst 36744 2347 18254 18328 36746
= 1 36743
spec 32077 1 32078
spec 30304 17 36749
subst 36748 36742 36727 36750 36746
subst 36729 36742 36736 36747 36751
subst 36729 36736 36730 36741 36752
subst 36729 36730 36717 36735 36753
= 36719 3446
refl 30331
law 36756
subst 36755 70 2220 34724 36757
subst 36726 36727 36717 36754 36758
refl 36701
law 36760
subst 36725 30331 36717 36759 36761
subst 36722 36723 36718 36724 36762
subst 36721 36701 36718 36763 36761
= 36715 143
= 36714 1
* 18384 5
= 36767 1
* 17 18254
* 127 1693
= 36770 1
* 2220 542
spec 35086 542 35087
* 70 542
* 163 549
= 36775 18285
refl 36774
law 36777
subst 36776 70 2220 34724 36778
= 1 36775
spec 26366 542 35096
subst 36780 36774 36769 36781 36778
subst 36771 36774 36772 36779 36782
subst 36771 36772 36717 36773 36783
* 127 5202
= 36785 268
refl 30317
law 36787
subst 36786 2347 18254 18328 36788
spec 32061 1 32062
subst 36768 30317 36769 36789 36790
subst 36768 36769 36717 36784 36791
= 36714 64
refl 30330
law 36794
subst 36793 18614 18367 18621 36795
subst 36766 30316 36717 36792 36796
refl 36713
law 36798
subst 36765 30330 36717 36797 36799
subst 36716 36723 36718 36724 36800
subst 36716 36718 36701 36764 36801
+ 142 64
= 35445 36803
= 1 5174
refl 18614
law 36806
subst 36805 18614 394 5729 36807
refl 3062
law 36809
subst 36804 394 18614 36808 36810
subst 36712 36713 36701 36802 36811
subst 36711 3062 36701 36812 5729
+ 394 2220
= 36708 36814
refl 36706
law 36816
subst 36815 18614 394 5729 36817
subst 36709 3061 36701 36813 36818
+ 31880 142
= 1 36708
+ 142 31880
spec 15947 31880 15948
= 36708 2199
= 36707 1
* 18367 5
* 18384 17
= 36827 1
* 17 1931
* 127 18383
= 36830 1
= 1 30237
spec 29828 542 29834
subst 36832 30234 36829 36833 32000
subst 36831 30234 31996 32001 36834
subst 36831 31996 31880 31997 36835
* 17 18613
* 127 5188
= 36838 268
refl 36837
law 36840
subst 36839 18613 1931 18627 36841
spec 32061 5 32062
subst 36828 36837 36829 36842 36843
subst 36828 36829 31880 36836 36844
= 36707 2220
refl 36705
law 36847
subst 36846 18614 18367 18621 36848
subst 36825 36826 31880 36845 36849
subst 36824 36705 31880 36850 36817
subst 36709 36822 36820 36823 36851
subst 36821 36706 36820 36852 36817
= 36693 2199
= 36692 1
= 36692 3446
refl 36699
law 36857
subst 36856 69 20598 20604 36858
subst 36855 32036 31880 32171 36859
refl 36700
law 36861
subst 36854 36699 31880 36860 36862
subst 36704 36822 36820 36823 36863
subst 36704 36820 36706 36853 36864
subst 36704 36706 36701 36819 36865
mp 36702 36703 36866
intro 36867
mp 36697 36698 36868
intro 36869
mp 36691 5729 36870
intro 36871
gen 36872
mp 3065 5729 36873
intro 36874
dne 36875
mp 36682 5729 36876
intro 36877
gen 36878
mp 3068 5729 36879
intro 36880
dne 36881
mp 36674 5729 36882
intro 36883
gen 36884
mp 3117 5729 36885
intro 36886
dne 36887
intro 36888
intro 36889
gen 36890
gen 36891
gen 36892
gen 36893
mp 3124 36666 36894
intro 36895
spec 35451 1 5729
= 3094 3093
spec 35439 5 5729
+ 142 19624
= 1 36900
refl 3093
law 36902
subst 36901 3093 3094 5729 36903
mp 36898 36899 36904
intro 36905
mp 35441 36897 36906
intro 36907
mp 35453 5729 36908
intro 36909
gen 36910
mp 3097 5729 36911
intro 36912
dne 36913
mp 35444 5729 36914
intro 36915
gen 36916
mp 3100 5729 36917
intro 36918
dne 36919
intro 36920
gen 36921
gen 36922
gen 36923
mp 3114 36896 36924
intro 36925
= 36373 36667
imp 36927 89
all 36928
imp 36929 89
imp 36930 89
all 36931
imp 36932 89
= 36558 36675
imp 36934 89
all 36935
imp 36936 89
imp 36937 89
all 36938
imp 36939 89
+ 549 18343
= 36941 36684
imp 36942 89
all 36943
imp 36944 89
imp 36945 89
all 36946
imp 36947 89
+ 720 19308
+ 542 6498
= 36949 36950
imp 36951 89
all 36952
imp 36953 89
imp 36954 89
all 36955
imp 36956 89
* 720 148
+ 549 36958
= 36959 36684
imp 36960 89
all 36961
imp 36962 89
spec 36955 150 5729
* 549 150
+ 542 36965
+ 142 18632
= 36966 36967
spec 36961 25 5729
= 36959 1
+ 542 5174
+ 36971 5202
+ 549 19370
+ 36973 8072
= 36974 1
+ 394 5188
+ 36976 5202
+ 542 11131
+ 36978 8072
= 36979 1
+ 35456 5188
+ 542 8072
+ 36982 11131
= 36983 1
+ 36675 5188
+ 394 18343
+ 36986 11131
= 36987 1
+ 18383 142
+ 18285 36989
* 720 150
+ 394 36991
= 1 36992
= 36992 1
+ 18285 18383
+ 142 36995
+ 1849 19848
+ 394 36997
= 36998 1
+ 142 18383
+ 18285 37000
+ 394 19848
+ 1849 37002
+ 1849 1
= 37003 37004
spec 15947 18383 15948
refl 37001
law 37007
subst 37005 37000 36989 37006 37008
+ 394 37004
+ 1849 2199
= 37010 37011
spec 16674 18285 16675
spec 37012 18383 37013
subst 36999 37001 36990 37009 37014
= 36992 2199
= 36991 1
* 549 42
* 720 11216
= 37019 1
+ 3446 5188
+ 18343 11131
= 37022 1
+ 18285 5188
+ 1849 11131
= 37025 37004
refl 37024
law 37027
subst 37026 5188 18383 30350 37028
= 37022 30642
spec 30348 1 30349
refl 37021
law 37032
subst 37030 3446 18285 37031 37033
subst 37023 37024 36995 37029 37034
* 853 8
+ 19308 6498
= 37036 37037
all 37038
spec 74 549 5729
spec 37039 1 37040
spec 18345 17 37041
subst 37020 37021 36995 37035 37042
= 36991 5534
spec 11253 1 11254
refl 18632
law 37046
subst 37044 25 42 37045 37047
subst 37017 37018 36995 37043 37048
refl 36967
law 37050
subst 37016 18632 36995 37049 37051
subst 36994 36996 36990 37015 37052
subst 36993 36967 36990 37053 37051
+ 18285 142
+ 37055 18383
+ 1849 394
+ 37057 19848
= 37058 1
+ 37057 1
= 37060 37011
+ 31952 5
+ 37062 1
+ 31952 8
= 37063 37064
all 37065
spec 23 18285 5729
spec 37066 142 37067
spec 37061 18383 37068
subst 37059 37001 36990 37009 37069
+ 37055 5188
+ 37057 11131
= 37072 37060
refl 37071
law 37074
subst 37073 5188 18383 30350 37075
= 36987 30642
= 36986 1
+ 142 18285
spec 15947 18285 15948
= 36986 2199
refl 36675
law 37082
subst 37081 3446 18285 37031 37083
subst 37078 37079 37055 37080 37084
refl 36985
law 37086
subst 37077 36675 37055 37085 37087
subst 36988 37071 37056 37076 37088
subst 36988 37056 36990 37070 37089
subst 36988 36990 36967 37054 37090
= 36983 30642
refl 36981
law 37093
subst 37092 35456 36675 5729 37094
subst 36984 36985 36967 37091 37095
+ 18383 394
+ 1693 37097
= 1 36983
+ 1693 394
+ 37100 18383
+ 30355 542
+ 37102 19848
= 37103 1
+ 394 18383
+ 1693 37105
+ 542 19848
+ 30355 37107
+ 30355 1
= 37108 37109
spec 22887 18383 22888
refl 37106
law 37112
subst 37110 37105 37097 37111 37113
+ 37102 1
+ 30355 1084
= 37115 37116
+ 31919 5
+ 37118 1
+ 31919 8
= 37119 37120
all 37121
spec 23 1693 5729
spec 37122 394 37123
spec 37117 18383 37124
subst 37104 37106 37098 37114 37125
+ 37100 5188
+ 37102 11131
= 37128 37115
refl 37127
law 37130
subst 37129 5188 18383 30350 37131
= 36982 1
+ 394 1693
spec 22887 1693 22888
= 36982 1084
refl 35456
law 37137
subst 37136 5202 1693 30364 37138
subst 37133 37134 37100 37135 37139
subst 37092 35456 37100 37140 37094
subst 36984 37127 37101 37132 37141
subst 36984 37101 37098 37126 37142
subst 37099 36981 37098 37143 37094
+ 37097 1693
+ 19848 542
+ 37146 30355
= 37147 1
+ 18383 37100
+ 19848 37109
+ 19848 1
+ 30355 37151
= 37150 37152
* 142 853
+ 37154 8
+ 37154 1
+ 5 37156
= 37155 37157
all 37158
spec 34 18383 5729
spec 37159 1693 37160
spec 37153 394 37161
+ 18383 37134
+ 542 30355
+ 19848 37164
= 37165 37151
refl 37163
law 37167
subst 37166 37134 37100 37135 37168
+ 37146 1
+ 19848 1084
= 37170 37171
+ 37154 5
+ 37173 1
= 37174 37155
all 37175
spec 23 18383 5729
spec 37176 394 37177
spec 37172 1693 37178
subst 37148 37163 37149 37169 37179
subst 37148 37149 37098 37162 37180
+ 37097 5202
+ 37146 8072
= 37183 37170
refl 37182
law 37185
subst 37184 5202 1693 30364 37186
+ 1 8072
= 36979 37188
= 36978 1
= 36978 1084
refl 36976
law 37192
subst 37191 5188 18383 30350 37193
subst 37190 37105 37097 37111 37194
refl 36977
law 37196
subst 37189 36976 37097 37195 37197
subst 36980 37182 37145 37187 37198
subst 36980 37145 37098 37181 37199
subst 36980 37098 36981 37144 37200
subst 36980 36981 36967 37096 37201
= 36974 37188
refl 36972
law 37204
subst 37203 36971 36976 5729 37205
subst 36975 36977 36967 37202 37206
+ 18384 542
+ 1693 37208
= 1 36974
+ 37208 1693
+ 19115 549
+ 37212 30355
= 37213 1
+ 1693 542
+ 18384 37215
+ 19115 37109
+ 30355 19117
= 37217 37218
* 394 853
+ 37220 8
+ 37220 1
+ 5 37222
= 37221 37223
all 37224
spec 34 18384 5729
spec 37225 1693 37226
spec 37219 542 37227
+ 542 1693
+ 18384 37229
+ 549 30355
+ 19115 37231
= 37232 19117
spec 18263 1693 18264
refl 37230
law 37235
subst 37233 37229 37215 37234 37236
+ 37212 1
+ 19115 3402
= 37238 37239
+ 37220 5
+ 37241 1
= 37242 37221
all 37243
spec 23 18384 5729
spec 37244 542 37245
spec 37240 1693 37246
subst 37214 37230 37216 37237 37247
subst 37214 37216 37209 37228 37248
+ 37208 5202
+ 37212 8072
= 37251 37238
refl 37250
law 37253
subst 37252 5202 1693 30364 37254
= 36973 1
+ 542 18384
spec 18263 18384 18264
= 36973 3402
spec 30348 127 30349
refl 36971
law 37261
subst 37259 5174 18384 37260 37262
subst 37256 37257 37208 37258 37263
subst 37203 36971 37208 37264 37205
subst 36975 37250 37211 37255 37265
subst 36975 37211 37209 37249 37266
subst 37210 36972 37209 37267 37205
+ 1693 18384
+ 542 37269
+ 30355 19115
+ 549 37271
= 37272 1
+ 1693 37257
+ 549 19115
+ 30355 37275
= 37276 37109
refl 37274
law 37278
subst 37277 37257 37208 37258 37279
+ 549 37109
+ 30355 3402
= 37281 37282
spec 18402 1693 18403
spec 37283 18384 37284
subst 37273 37274 37209 37280 37285
= 36959 3402
= 36958 1
* 549 11216
* 720 21147
= 37290 1
+ 5202 5174
+ 8072 19370
= 37293 1
+ 1693 5174
+ 30355 19370
= 37296 37109
refl 37295
law 37298
subst 37297 5174 18384 37260 37299
+ 1 19370
= 37293 37301
refl 37292
law 37303
subst 37302 5202 1693 30364 37304
subst 37294 37295 37269 37300 37305
* 720 25
+ 8072 5534
= 37307 37308
spec 37039 5 37040
spec 37309 127 37310
subst 37291 37292 37269 37306 37311
= 36958 5534
spec 18770 5 18771
refl 36965
law 37315
subst 37313 150 11216 37314 37316
subst 37288 37289 37269 37312 37317
refl 36966
law 37319
subst 37287 36965 37269 37318 37320
subst 36970 37270 37209 37286 37321
subst 36970 37209 36972 37268 37322
subst 36970 36972 36967 37207 37323
mp 36968 36969 37324
intro 37325
mp 36963 36964 37326
intro 37327
mp 36957 5729 37328
intro 37329
gen 37330
mp 36678 5729 37331
intro 37332
dne 37333
mp 36948 5729 37334
intro 37335
gen 37336
mp 36681 5729 37337
intro 37338
dne 37339
mp 36940 5729 37340
intro 37341
gen 37342
mp 3065 5729 37343
intro 37344
dne 37345
mp 36933 5729 37346
intro 37347
gen 37348
mp 3068 5729 37349
intro 37350
dne 37351
intro 37352
intro 37353
gen 37354
gen 37355
gen 37356
gen 37357
mp 3091 36926 37358
intro 37359
+ 127 161
= 1806 37361
imp 37362 89
all 37363
imp 37364 89
= 1806 161
imp 37366 89
all 37367
imp 37368 89
= 2146 20673
imp 37370 89
all 37371
imp 37372 89
imp 37373 6408
imp 2150 37374
= 2347 18
imp 37376 89
all 37377
imp 37378 89
imp 37379 28755
imp 2390 37380
all 37381
spec 3046 127 5729
spec 37382 17 37383
spec 37375 163 37384
= 163 163
spec 37367 5 5729
refl 163
law 37388
mp 37386 37387 37389
intro 37390
mp 37369 37385 37391
= 268 3048
spec 37363 1 5729
= 3092 1
= 1 37361
refl 3048
law 37397
subst 37396 3048 3049 5729 37398
+ 0 3092
= 1 37400
= 37400 1
+ 0 1975
spec 3 1975 5729
= 37400 2
refl 3049
law 37406
subst 37405 268 1975 34174 37407
subst 37402 37403 1975 37404 37408
subst 37401 3049 1975 37409 37407
subst 37395 1975 3049 37410 34174
subst 37395 3049 3048 37399 37411
mp 37393 37394 37412
intro 37413
mp 37365 37392 37414
mp 3118 5729 37415
intro 37416
gen 37417
mp 3052 5729 37418
intro 37419
dne 37420
mp 272 5729 37421
intro 37422
gen 37423
mp 3055 5729 37424
intro 37425
dne 37426
intro 37427
gen 37428
gen 37429
mp 3059 37360 37430
intro 37431
= 268 8077
imp 37433 89
all 37434
imp 37435 89
= 1806 17
imp 37437 89
all 37438
imp 37439 89
= 1806 18
imp 37441 89
all 37442
imp 37443 89
imp 37444 1810
imp 37440 37445
spec 27817 1 27818
spec 37446 5 37447
mp 1894 37448 5729
subst 1810 8 13 16705 5729
mp 37436 37449 37450
intro 37451
intro 37452
gen 37453
gen 37454
gen 37455
mp 3047 37432 37456
intro 37457
= 1806 3499
imp 37459 89
all 37460
= 2146 127
imp 37462 89
all 37463
imp 37464 89
= 13567 142
imp 37466 89
all 37467
imp 37468 89
subst 2390 0 17 32447 6272
intro 37470
= 128 0
imp 37472 89
all 37473
imp 37474 89
spec 2950 17 5729
+ 15845 1
+ 0 142
= 37477 37478
imp 37479 89
all 37480
imp 37481 89
= 24843 11148
imp 37483 89
all 37484
imp 37485 89
imp 37486 15821
= 18843 18
imp 37488 89
all 37489
imp 37490 89
= 2199 17
imp 37492 89
all 37493
imp 37494 89
imp 37491 37495
all 37496
spec 181 17 5729
spec 37497 0 37498
spec 37487 127 37499
= 13567 37478
imp 37501 89
all 37502
imp 37503 89
= 37477 1598
imp 37505 89
all 37506
imp 37507 89
= 15824 2758
imp 37509 89
all 37510
imp 37511 89
= 15593 5
imp 37513 89
all 37514
imp 37515 89
= 15824 5
imp 37517 89
all 37518
imp 37519 89
imp 37516 37520
imp 37512 37521
= 15838 17
imp 37523 89
all 37524
imp 37525 89
imp 123 15842
imp 37526 37527
all 37528
spec 140 11227 5729
spec 37529 3499 37530
spec 37522 1506 37531
= 11227 3499
= 15845 1
imp 37534 37520
spec 125 11227 5729
spec 37535 3499 37536
spec 18770 17 18771
refl 3499
law 37539
subst 33034 3499 11227 37538 37540
mp 37533 37537 37541
mp 37508 37532 37542
= 143 37478
imp 37544 89
all 37545
imp 37546 89
= 15593 394
imp 37548 89
all 37549
imp 37550 89
imp 6387 37516
imp 37551 37552
= 15606 17
imp 37554 89
all 37555
imp 37556 89
imp 123 15610
imp 37557 37558
all 37559
spec 140 3499 5729
spec 37560 127 37561
spec 37553 1506 37562
mp 37469 37563 5729
= 127 1506
spec 13585 1506 13586
= 1 37478
spec 3 127 5729
refl 1506
law 37569
subst 37567 1506 127 37568 37570
mp 37565 37566 37571
mp 37547 37564 37572
mp 37504 37543 37573
mp 37482 37500 37574
mp 37475 37476 37575
mp 1762 37471 37576
intro 37577
= 13567 3060
imp 37579 89
all 37580
imp 37581 89
= 15593 18614
imp 37583 89
all 37584
imp 37585 89
= 19921 5
imp 37587 89
all 37588
imp 37589 89
imp 37590 37516
imp 37586 37591
spec 37560 1806 37561
spec 37592 127 37593
= 3499 1806
= 1598 1
imp 37596 37516
spec 125 3499 5729
spec 37597 1806 37598
= 1 3060
refl 1806
law 37601
subst 37600 1806 3499 5729 37602
mp 37595 37599 37603
mp 37582 37594 37604
all 20293
imp 37606 89
= 19905 19624
imp 37608 89
all 37609
imp 37610 89
= 19921 30289
imp 37612 89
all 37613
imp 37614 89
+ 30289 1
= 37616 5
imp 37617 89
all 37618
imp 37619 89
imp 37620 37590
imp 37615 37621
= 5175 17
imp 37623 89
all 37624
imp 37625 89
= 5175 5
imp 37627 89
all 37628
imp 37629 89
imp 123 37630
imp 37626 37631
all 37632
spec 140 1806 5729
spec 37633 3092 37634
spec 37622 127 37635
= 19921 18613
imp 37637 89
all 37638
imp 37639 89
imp 123 37640
imp 15694 37641
= 5189 5202
imp 37643 89
all 37644
imp 37645 89
imp 123 37646
imp 15705 37647
all 37648
= 19268 163
imp 37650 89
all 37651
imp 37652 89
imp 123 37653
imp 15719 37654
all 37655
all 37656
spec 172 142 5729
spec 37657 142 37658
spec 37649 1 37659
spec 37642 5 37660
mp 6155 37661 15733
imp 302 294
spec 221 5 5729
spec 37663 1 37664
mp 215 37665 5729
mp 219 37662 37666
mp 37611 37636 37667
= 3092 127
= 19624 1
imp 37670 37620
spec 125 3092 5729
spec 37671 127 37672
mp 37669 37673 5729
mp 37607 37668 37674
mp 20304 37605 37675
mp 37469 37578 37676
mp 37465 5729 37677
intro 37678
= 2347 142
imp 37680 89
all 37681
imp 37682 89
spec 37681 1 5729
= 35437 1598
+ 1 18613
= 37686 16578
= 18613 142
imp 37687 37688
= 19162 13
= 5188 5
imp 37690 37691
all 37692
spec 46 2146 5729
spec 37693 127 37694
spec 37689 142 37695
= 36373 1
+ 19624 2146
+ 30289 18613
= 37699 1
* 394 25
* 542 150
= 37702 1
= 37702 2347
refl 37701
law 37705
subst 37704 25 5 5729 37706
subst 37703 3060 1598 5729 37707
= 1 37702
* 542 128
+ 30289 2347
= 37710 37711
spec 30460 17 30461
spec 37712 1 37713
subst 37709 37701 37698 37714 37706
subst 37700 37701 1598 37708 37715
= 36373 37686
= 1 30289
refl 19624
law 37719
subst 37718 19624 142 5729 37720
refl 35437
law 37722
subst 37717 142 19624 37721 37723
subst 37697 37698 1598 37716 37724
mp 37685 37696 37725
mp 37462 37684 37726
intro 37727
mp 37683 5729 37728
intro 37729
gen 37730
mp 122 5729 37731
intro 37732
dne 37733
mp 37465 5729 37734
intro 37735
mp 215 37679 37736
intro 37737
dne 37738
mp 37465 5729 37739
intro 37740
gen 37741
mp 37461 5729 37742
intro 37743
dne 37744
mp 37440 5729 37745
intro 37746
gen 37747
mp 271 5729 37748
intro 37749
dne 37750
intro 37751
intro 37752
gen 37753
gen 37754
gen 37755
mp 3042 37458 37756
intro 37757
mp 3017 5729 5729
intro 37759
intro 37760
mp 3019 5729 37761
intro 37762
dne 37763
mp 298 5729 5729
intro 37765
intro 37766
mp 3016 37764 37767
intro 37768
dne 37769
mp 298 5729 37770
mp 3019 5729 36424
intro 37772
dne 37773
mp 446 5729 37774
imp 527 446
imp 398 37776
all 37777
imp 37778 89
imp 34620 37779
imp 37780 89
imp 37781 89
imp 34738 37782
mp 37781 5729 5729
intro 37784
intro 37785
mp 37783 5729 37786
intro 37787
dne 37788
mp 37778 5729 5729
intro 37790
intro 37791
mp 37780 37789 37792
intro 37793
dne 37794
spec 37777 1 37795
mp 527 37796 5729
mp 446 37797 5729
intro 37798
intro 37799
gen 37800
mp 3023 37775 37801
intro 37802
mp 3026 37771 37803
intro 37804
intro 37805
gen 37806
gen 37807
gen 37808
mp 3033 37758 37809
intro 37810
imp 20881 89
imp 20923 89
all 37813
imp 37814 89
spec 37813 1 5729
imp 3159 20923
imp 3200 20949
all 37818
imp 19076 20975
all 37820
all 37821
spec 2992 127 5729
spec 37822 17 37823
spec 37819 5 37824
spec 37817 1 37825
mp 2966 37826 5729
mp 2988 37816 37827
intro 37828
mp 37815 5729 37829
intro 37830
gen 37831
mp 2968 5729 37832
intro 37833
dne 37834
mp 37812 5729 37835
intro 37836
gen 37837
mp 2971 36178 37838
intro 37839
dne 37840
mp 3009 5729 37841
intro 37842
= 5 5
imp 206 37844
+ 59 17
= 37846 17
imp 37847 89
all 37848
imp 37849 89
imp 37850 89
imp 201 37851
imp 37852 89
imp 259 37853
imp 37854 89
imp 37845 37855
imp 37856 89
spec 3007 5 5729
intro 8484
mp 37845 5729 37859
mp 37854 37860 36229
intro 37861
mp 37857 37858 37862
intro 37863
mp 3009 5729 37864
intro 37865
mp 207 37843 37866
intro 37867
dne 37868
gen 37869
gen 37870
mp 3011 37811 37871
intro 37872
mp 2976 5729 36259
mp 453 5729 20761
spec 2979 5 5729
mp 2963 37876 20753
intro 37877
mp 2981 37875 37878
intro 37879
intro 37880
mp 2985 37874 37881
intro 37882
intro 37883
gen 37884
gen 37885
gen 37886
gen 37887
mp 2993 37873 37888
intro 37889
mp 259 16053 5729
imp 35551 89
all 37892
imp 37893 89
imp 35564 89
all 37895
imp 37896 89
subst 1835 5 208 5729 8484
= 7 183
imp 37899 89
all 37900
imp 37901 89
+ 1033 5
= 37903 142
imp 37904 89
all 37905
imp 37906 89
imp 37907 89
imp 37902 37908
imp 37909 89
imp 37910 89
all 37911
spec 330 1 5729
spec 329 17 37913
+ 3734 1
= 37915 394
imp 37916 89
imp 35236 37917
imp 37918 89
imp 37919 89
all 37920
imp 37921 89
imp 37922 89
all 37923
imp 37924 89
= 7 593
imp 37926 89
all 37927
imp 37928 89
+ 598 1
= 37930 542
imp 37931 89
imp 37929 37932
imp 37933 89
imp 37934 89
all 37935
imp 37936 89
imp 37937 89
all 37938
imp 37939 89
spec 37938 1 5729
imp 616 37905
imp 37942 89
spec 37920 5 5729
mp 616 5729 5729
mp 37904 37945 5729
intro 37946
mp 37943 37944 37947
intro 37948
mp 37922 37941 37949
intro 37950
mp 37940 5729 37951
intro 37952
gen 37953
mp 37906 5729 37954
intro 37955
dne 37956
intro 37957
mp 37907 5729 5729
intro 37959
intro 37960
mp 37909 5729 37961
intro 37962
dne 37963
mp 37907 37958 37964
intro 37965
mp 37902 5729 5729
intro 37967
intro 37968
mp 37909 5729 37969
intro 37970
dne 37971
mp 37902 37966 37972
intro 37973
mp 37910 37974 5729
mp 37925 5729 37975
intro 37976
gen 37977
mp 37912 37914 37978
intro 37979
dne 37980
subst 37897 208 5 37898 37981
mp 37894 5729 37982
intro 37983
gen 37984
mp 211 37891 37985
intro 37986
dne 37987
intro 37988
gen 37989
gen 37990
mp 2975 37890 37991
intro 37992
mp 102 5729 35043
spec 92 1 5729
mp 92 5729 37995
intro 5729
intro 37997
gen 37998
mp 2954 37996 37999
intro 38000
mp 2957 37994 38001
intro 38002
gen 38003
mp 2961 37993 38004
intro 38005
spec 228 0 18184
mp 2949 38007 5729
mp 112 38008 36172
intro 38009
gen 38010
mp 2951 38006 38011
intro 38012
imp 3477 3440
imp 38014 89
imp 38015 89
all 38016
imp 38017 89
imp 38018 3454
imp 38019 89
imp 38020 89
imp 3603 38021
imp 38022 89
imp 38023 89
imp 3463 38024
imp 38025 89
imp 4835 3605
imp 38027 89
imp 38028 89
all 38029
imp 38030 89
imp 38031 3613
imp 38032 89
imp 38033 89
imp 26382 38034
imp 38035 89
imp 38036 89
imp 4821 38037
imp 38038 89
= 17 142
imp 38039 38040
imp 38026 38041
imp 25376 34306
imp 38043 89
imp 38044 89
all 38045
imp 38046 89
= 5534 127
imp 38048 89
all 38049
imp 38050 89
imp 38051 89
imp 6594 38052
imp 5533 38053
imp 38054 89
imp 38047 38055
imp 38056 89
imp 38057 89
imp 12122 38058
imp 38059 89
imp 38060 89
imp 25360 38061
imp 38062 89
imp 25159 2403
imp 38063 38064
all 38065
imp 25218 35759
imp 33209 38067
all 38068
all 38069
spec 28887 5 28911
spec 38070 1 38071
spec 38066 127 38072
spec 38042 17 38073
mp 2402 38074 5729
mp 2363 38075 5729
mp 35600 5729 38076
intro 38077
gen 38078
mp 2938 5729 38079
intro 38080
dne 38081
intro 38082
gen 38083
intro 38084
gen 38085
gen 38086
gen 38087
gen 38088
mp 2946 38013 38089
intro 38090
imp 18239 206
= 1231 903
= 1100 2817
imp 38094 89
all 38095
imp 38096 89
+ 2822 394
= 17 38098
imp 38099 89
all 38100
imp 38101 89
imp 38102 89
imp 38097 38103
imp 38104 89
imp 38105 89
imp 2814 38106
imp 38107 89
imp 38108 89
imp 807 38109
imp 38110 89
imp 38111 89
all 38112
imp 38113 89
imp 38114 89
all 38115
imp 38116 89
imp 38117 1329
imp 38118 89
imp 38119 89
imp 38093 38120
imp 38121 89
imp 38122 89
all 38123
imp 38124 89
imp 38125 89
all 38126
imp 38127 89
imp 38128 89
all 38129
imp 38130 89
imp 38131 89
all 38132
imp 38133 89
imp 35160 38134
imp 38135 89
imp 38092 38136
imp 38137 89
imp 38138 89
all 38139
imp 38140 89
all 38141
imp 2935 38142
all 38143
imp 255 206
= 1231 0
= 1100 794
imp 38147 89
all 38148
imp 38149 89
+ 799 394
= 17 38151
imp 38152 89
all 38153
imp 38154 89
imp 38155 89
imp 38150 38156
imp 38157 89
imp 38158 89
imp 834 38159
imp 38160 89
imp 38161 89
imp 807 38162
imp 38163 89
imp 38164 89
all 38165
imp 38166 89
imp 38167 89
all 38168
imp 38169 89
imp 38170 1329
imp 38171 89
imp 38172 89
imp 38146 38173
imp 38174 89
imp 38175 89
all 38176
imp 38177 89
imp 38178 89
all 38179
imp 38180 89
imp 38181 89
all 38182
imp 38183 89
imp 38184 89
all 38185
imp 38186 89
imp 35169 38187
imp 38188 89
imp 38145 38189
imp 38190 89
imp 38191 89
all 38192
imp 38193 89
all 38194
ind 2935
imp 259 2269
imp 38170 2524
imp 38198 89
imp 38199 89
imp 15749 38200
imp 38201 89
imp 38202 89
all 38203
imp 38204 89
imp 38205 89
all 38206
imp 38207 89
imp 38208 89
all 38209
imp 38210 89
imp 38211 89
all 38212
imp 38213 89
imp 2949 38214
imp 38215 89
imp 38197 38216
imp 38217 89
spec 38192 0 5729
imp 259 38218
spec 2547 0 5729
spec 38220 1 38221
mp 259 38222 36177
mp 38218 38219 38223
intro 38224
mp 38194 5729 38225
intro 38226
imp 259 1504
imp 38170 1626
imp 38229 89
imp 38230 89
imp 15749 38231
imp 38232 89
imp 38233 89
all 38234
imp 38235 89
imp 38236 89
all 38237
imp 38238 89
imp 38239 89
all 38240
imp 38241 89
imp 38242 89
all 38243
imp 38244 89
imp 2949 38245
imp 38246 89
imp 38228 38247
imp 38248 89
spec 38192 51 5729
spec 1595 0 5729
subst 38249 0 1 27832 38251
mp 38249 38250 38252
intro 38253
mp 38194 5729 38254
intro 38255
mp 207 38227 38256
intro 38257
dne 38258
gen 38259
mp 38195 38196 38260
spec 213 1 5729
mp 207 38262 5729
= 2867 127
imp 38264 89
all 38265
imp 38266 89
imp 38267 206
= 1366 1076
imp 2901 1460
imp 38270 89
imp 38271 89
imp 38269 38272
imp 38273 89
imp 38274 89
all 38275
imp 38276 89
imp 38277 89
all 38278
imp 38279 89
imp 38280 89
all 38281
imp 38282 89
imp 38283 89
all 38284
imp 38285 89
imp 35241 38286
imp 38287 89
imp 38268 38288
imp 38289 89
imp 38290 89
all 38291
imp 38292 89
imp 6256 89
all 38294
imp 38295 89
spec 38296 1 5729
= 2716 142
imp 38298 89
all 38299
imp 38300 89
imp 38301 206
= 143 593
imp 38303 89
all 38304
imp 38305 89
= 2560 1276
imp 2757 6123
imp 38308 89
imp 38309 89
imp 38307 38310
imp 38311 89
imp 38312 89
all 38313
imp 38314 89
imp 38315 89
all 38316
imp 38317 89
imp 38318 89
all 38319
imp 38320 89
imp 38321 89
all 38322
imp 38323 89
imp 38306 38324
imp 38325 89
imp 38302 38326
imp 38327 89
imp 38328 89
all 38329
imp 38330 89
= 1100 313
imp 38332 89
all 38333
imp 38334 89
imp 38335 206
= 2806 720
imp 2596 2845
imp 38338 89
imp 38339 89
imp 38337 38340
imp 38341 89
imp 38342 89
all 38343
imp 38344 89
imp 38345 89
all 38346
imp 38347 89
imp 38348 89
all 38349
imp 38350 89
imp 38351 89
all 38352
imp 38353 89
imp 3185 38354
imp 38355 89
imp 38336 38356
imp 38357 89
imp 38358 89
all 38359
imp 32312 89
all 38361
imp 38362 89
spec 38363 6 5729
= 10490 394
imp 38365 89
all 38366
imp 38367 89
imp 38368 206
= 2199 903
imp 38370 89
all 38371
imp 38372 89
= 3836 1241
imp 10532 6184
imp 38375 89
imp 38376 89
imp 38374 38377
imp 38378 89
imp 38379 89
all 38380
imp 38381 89
imp 38382 89
all 38383
imp 38384 89
imp 38385 89
all 38386
imp 38387 89
imp 38388 89
all 38389
imp 38390 89
imp 38373 38391
imp 38392 89
imp 38369 38393
imp 38394 89
imp 38395 89
all 38396
imp 38397 89
imp 38301 231
imp 2620 2764
imp 38400 89
imp 38401 89
imp 2757 38402
imp 38403 89
imp 38404 89
imp 38307 38405
imp 38406 89
imp 38407 89
all 38408
imp 38409 89
imp 38410 89
all 38411
imp 38412 89
imp 38413 89
all 38414
imp 38415 89
imp 38416 89
all 38417
imp 38418 89
imp 38306 38419
imp 38420 89
imp 38399 38421
imp 38422 89
spec 38396 8 5729
= 18 0
imp 27027 38425
= 8 903
imp 38427 89
all 38428
imp 38429 89
= 1598 1241
* 59 3824
= 38432 17
imp 38433 89
imp 1200 38434
imp 38435 89
imp 38436 89
imp 1623 38437
imp 38438 89
imp 38439 89
imp 10532 38440
imp 38441 89
imp 38442 89
imp 38431 38443
imp 38444 89
imp 38445 89
all 38446
imp 38447 89
imp 38448 89
all 38449
imp 38450 89
imp 38451 89
all 38452
imp 38453 89
imp 38454 89
all 38455
imp 38456 89
imp 38430 38457
imp 38458 89
imp 38426 38459
imp 38460 89
subst 3804 127 183 5729 9735
= 1100 127
imp 38463 89
all 38464
imp 38465 89
imp 38466 1360
= 1366 720
imp 2596 1435
imp 38469 89
imp 38470 89
imp 38468 38471
imp 38472 89
imp 38473 89
all 38474
imp 38475 89
imp 38476 89
all 38477
imp 38478 89
imp 38479 89
all 38480
imp 38481 89
imp 38482 89
all 38483
imp 38484 89
imp 35962 38485
imp 38486 89
imp 38467 38487
imp 38488 89
= 5575 142
imp 38490 89
all 38491
imp 38492 89
imp 38493 1762
= 143 542
imp 38495 89
all 38496
imp 38497 89
= 2560 853
imp 5943 6713
imp 38500 89
imp 38501 89
imp 38499 38502
imp 38503 89
imp 38504 89
all 38505
imp 38506 89
imp 38507 89
all 38508
imp 38509 89
imp 38510 89
all 38511
imp 38512 89
imp 38513 89
all 38514
imp 38515 89
imp 38498 38516
imp 38517 89
imp 38494 38518
imp 38519 89
= 5575 591
imp 38521 89
all 38522
imp 38523 89
imp 38524 206
= 592 542
imp 38526 89
all 38527
imp 38528 89
= 2654 853
imp 5943 2693
imp 38531 89
imp 38532 89
imp 38530 38533
imp 38534 89
imp 38535 89
all 38536
imp 38537 89
imp 38538 89
all 38539
imp 38540 89
imp 38541 89
all 38542
imp 38543 89
imp 38544 89
all 38545
imp 38546 89
imp 38529 38547
imp 38548 89
imp 38525 38549
imp 38550 89
= 10490 591
imp 38552 89
all 38553
imp 38554 89
imp 38555 35166
= 592 903
imp 38557 89
all 38558
imp 38559 89
= 2654 1241
* 59 2029
= 38562 17
imp 38563 89
imp 1200 38564
imp 38565 89
imp 38566 89
imp 2690 38567
imp 38568 89
imp 38569 89
imp 10532 38570
imp 38571 89
imp 38572 89
imp 38561 38573
imp 38574 89
imp 38575 89
all 38576
imp 38577 89
imp 38578 89
all 38579
imp 38580 89
imp 38581 89
all 38582
imp 38583 89
imp 38584 89
all 38585
imp 38586 89
imp 38560 38587
imp 38588 89
imp 38556 38589
imp 38590 89
imp 38551 38591
imp 38520 38592
= 1077 394
imp 38594 89
all 38595
imp 38596 89
imp 38597 1360
= 2199 549
imp 38599 89
all 38600
imp 38601 89
= 3836 1090
imp 1129 6159
imp 38604 89
imp 38605 89
imp 38603 38606
imp 38607 89
imp 38608 89
all 38609
imp 38610 89
imp 38611 89
all 38612
imp 38613 89
imp 38614 89
all 38615
imp 38616 89
imp 38617 89
all 38618
imp 38619 89
imp 38602 38620
imp 38621 89
imp 38598 38622
imp 38623 89
= 1077 593
imp 38625 89
all 38626
imp 38627 89
imp 38628 206
= 10496 1090
imp 10556 1326
imp 38631 89
imp 38632 89
imp 1129 38633
imp 38634 89
imp 38635 89
imp 38630 38636
imp 38637 89
imp 38638 89
all 38639
imp 38640 89
imp 38641 89
all 38642
imp 38643 89
imp 38644 89
all 38645
imp 38646 89
imp 38647 89
all 38648
imp 38649 89
imp 26989 38650
imp 38651 89
imp 38629 38652
imp 38653 89
= 10582 593
imp 38655 89
all 38656
imp 38657 89
imp 38658 231
= 1100 1076
imp 38660 89
all 38661
imp 38662 89
= 10496 1375
imp 10556 2764
imp 38665 89
imp 38666 89
imp 10628 38667
imp 38668 89
imp 38669 89
imp 38664 38670
imp 38671 89
imp 38672 89
all 38673
imp 38674 89
imp 38675 89
all 38676
imp 38677 89
imp 38678 89
all 38679
imp 38680 89
imp 38681 89
all 38682
imp 38683 89
imp 38663 38684
imp 38685 89
imp 38659 38686
imp 38687 89
imp 38654 38688
imp 38624 38689
all 38690
imp 18989 1360
= 128 720
imp 38693 89
all 38694
imp 38695 89
= 1366 1233
imp 7034 1435
imp 38698 89
imp 38699 89
imp 38697 38700
imp 38701 89
imp 38702 89
all 38703
imp 38704 89
imp 38705 89
all 38706
imp 38707 89
imp 38708 89
all 38709
imp 38710 89
imp 38711 89
all 38712
imp 38713 89
imp 38696 38714
imp 38715 89
imp 38692 38716
imp 38717 89
= 6677 313
imp 38719 89
all 38720
imp 38721 89
imp 38722 206
= 2806 1233
imp 7034 2845
imp 38725 89
imp 38726 89
imp 38724 38727
imp 38728 89
imp 38729 89
all 38730
imp 38731 89
imp 38732 89
all 38733
imp 38734 89
imp 38735 89
all 38736
imp 38737 89
imp 38738 89
all 38739
imp 38740 89
imp 23743 38741
imp 38742 89
imp 38723 38743
imp 38744 89
= 10681 313
imp 38746 89
all 38747
imp 38748 89
imp 38749 231
= 695 1276
imp 38751 89
all 38752
imp 38753 89
= 2806 2569
imp 10727 2904
imp 38756 89
imp 38757 89
imp 38755 38758
imp 38759 89
imp 38760 89
all 38761
imp 38762 89
imp 38763 89
all 38764
imp 38765 89
imp 38766 89
all 38767
imp 38768 89
imp 38769 89
all 38770
imp 38771 89
imp 38754 38772
imp 38773 89
imp 38750 38774
imp 38775 89
imp 38745 38776
imp 38718 38777
all 38778
all 38779
spec 2930 142 5729
spec 38780 17 38781
spec 38691 5 38782
spec 38593 1 38783
mp 38489 38784 5729
mp 38358 38785 5729
subst 38461 183 127 38462 38786
mp 38423 38424 38787
intro 38788
mp 38398 5729 38789
intro 38790
gen 38791
mp 38360 38364 38792
intro 38793
dne 38794
mp 38331 5729 38795
intro 38796
gen 38797
mp 7916 38297 38798
intro 38799
dne 38800
mp 38293 5729 38801
intro 38802
gen 38803
mp 211 38263 38804
intro 38805
dne 38806
mp 38141 5729 38807
intro 38808
= 18200 5
imp 38810 89
all 38811
imp 38812 89
imp 38813 1504
= 8 183
imp 38815 89
all 38816
imp 38817 89
= 1598 593
= 1100 4292
imp 38820 89
all 38821
imp 38822 89
+ 4297 394
= 17 38824
imp 38825 89
all 38826
imp 38827 89
imp 38828 89
imp 38823 38829
imp 38830 89
imp 38831 89
imp 4289 38832
imp 38833 89
imp 38834 89
imp 807 38835
imp 38836 89
imp 38837 89
all 38838
imp 38839 89
imp 38840 89
all 38841
imp 38842 89
imp 38843 1626
imp 38844 89
imp 38845 89
imp 38819 38846
imp 38847 89
imp 38848 89
all 38849
imp 38850 89
imp 38851 89
all 38852
imp 38853 89
imp 38854 89
all 38855
imp 38856 89
imp 38857 89
all 38858
imp 38859 89
imp 38818 38860
imp 38861 89
imp 38814 38862
imp 38863 89
spec 38139 51 5729
= 18235 5
imp 38866 89
all 38867
imp 38868 89
imp 38869 1504
= 8 313
imp 38871 89
all 38872
imp 38873 89
= 1598 903
imp 38117 1626
imp 38876 89
imp 38877 89
imp 38875 38878
imp 38879 89
imp 38880 89
all 38881
imp 38882 89
imp 38883 89
all 38884
imp 38885 89
imp 38886 89
all 38887
imp 38888 89
imp 38889 89
all 38890
imp 38891 89
imp 38874 38892
imp 38893 89
imp 38870 38894
imp 38895 89
spec 1595 6 5729
subst 38896 0 1 27832 38897
mp 38864 38865 38898
intro 38899
mp 38141 5729 38900
intro 38901
mp 207 38809 38902
intro 38903
dne 38904
gen 38905
intro 38906
gen 38907
mp 38144 38261 38908
mp 2936 38091 38909
intro 38910
imp 26887 89
imp 35277 89
imp 35777 5998
imp 665 38914
spec 225 17 5729
spec 38915 127 38916
mp 1365 38917 30175
subst 2434 17 127 5729 9069
mp 26887 5729 38919
intro 38920
mp 38913 38918 38921
imp 2720 38425
imp 2690 38437
imp 38924 89
imp 38925 89
imp 2757 38926
imp 38927 89
imp 38928 89
imp 2722 38929
imp 38930 89
imp 38931 89
all 38932
imp 38933 89
imp 38934 89
all 38935
imp 38936 89
imp 38937 89
all 38938
imp 38939 89
imp 38940 89
all 38941
imp 38942 89
imp 597 38943
imp 38944 89
imp 38923 38945
imp 38946 89
imp 2648 1360
imp 2690 1432
imp 38949 89
imp 38950 89
imp 2596 38951
imp 38952 89
imp 38953 89
imp 2655 38954
imp 38955 89
imp 38956 89
all 38957
imp 38958 89
imp 38959 89
all 38960
imp 38961 89
imp 38962 89
all 38963
imp 38964 89
imp 38965 89
all 38966
imp 38967 89
imp 2653 38968
imp 38969 89
imp 38948 38970
imp 38971 89
+ 591 5
= 38973 394
= 5575 593
imp 38975 89
all 38976
imp 38977 89
imp 38978 206
= 10496 853
imp 5943 38633
imp 38981 89
imp 38982 89
imp 38980 38983
imp 38984 89
imp 38985 89
all 38986
imp 38987 89
imp 38988 89
all 38989
imp 38990 89
imp 38991 89
all 38992
imp 38993 89
imp 38994 89
all 38995
imp 38996 89
imp 6357 38997
imp 38998 89
imp 38979 38999
imp 39000 89
imp 10494 37472
* 59 31417
= 39003 17
imp 39004 89
imp 1200 39005
imp 39006 89
imp 39007 89
imp 10556 39008
imp 39009 89
imp 39010 89
imp 10532 39011
imp 39012 89
imp 39013 89
imp 10497 39014
imp 39015 89
imp 39016 89
all 39017
imp 39018 89
imp 39019 89
all 39020
imp 39021 89
imp 39022 89
all 39023
imp 39024 89
imp 39025 89
all 39026
imp 39027 89
imp 9017 39028
imp 39029 89
imp 39002 39030
imp 39031 89
imp 39001 39032
imp 6816 39033
imp 38974 39034
+ 593 17
= 39036 542
imp 1081 1360
imp 1166 1432
imp 39039 89
imp 39040 89
imp 1129 39041
imp 39042 89
imp 39043 89
imp 1091 39044
imp 39045 89
imp 39046 89
all 39047
imp 39048 89
imp 39049 89
all 39050
imp 39051 89
imp 39052 89
all 39053
imp 39054 89
imp 39055 89
all 39056
imp 39057 89
imp 1088 39058
imp 39059 89
imp 39038 39060
imp 39061 89
= 1077 903
imp 39063 89
all 39064
imp 39065 89
imp 39066 206
= 5575 549
imp 39068 89
all 39069
imp 39070 89
= 10592 1090
imp 1129 10655
imp 39073 89
imp 39074 89
imp 39072 39075
imp 39076 89
imp 39077 89
all 39078
imp 39079 89
imp 39080 89
all 39081
imp 39082 89
imp 39083 89
all 39084
imp 39085 89
imp 39086 89
all 39087
imp 39088 89
imp 39071 39089
imp 39090 89
imp 39067 39091
imp 39092 89
imp 10586 231
imp 10652 2764
imp 39095 89
imp 39096 89
imp 10628 39097
imp 39098 89
imp 39099 89
imp 10593 39100
imp 39101 89
imp 39102 89
all 39103
imp 39104 89
imp 39105 89
all 39106
imp 39107 89
imp 39108 89
all 39109
imp 39110 89
imp 39111 89
all 39112
imp 39113 89
imp 10591 39114
imp 39115 89
imp 39094 39116
imp 39117 89
imp 39093 39118
imp 39062 39119
imp 39037 39120
all 39121
= 20844 549
= 6677 1076
imp 39124 89
all 39125
imp 39126 89
imp 39127 206
= 1077 720
imp 39129 89
all 39130
imp 39131 89
= 10691 1233
imp 7034 10754
imp 39134 89
imp 39135 89
imp 39133 39136
imp 39137 89
imp 39138 89
all 39139
imp 39140 89
imp 39141 89
all 39142
imp 39143 89
imp 39144 89
all 39145
imp 39146 89
imp 39147 89
all 39148
imp 39149 89
imp 39132 39150
imp 39151 89
imp 39128 39152
imp 39153 89
imp 10685 231
imp 10751 2764
imp 39156 89
imp 39157 89
imp 10727 39158
imp 39159 89
imp 39160 89
imp 10692 39161
imp 39162 89
imp 39163 89
all 39164
imp 39165 89
imp 39166 89
all 39167
imp 39168 89
imp 39169 89
all 39170
imp 39171 89
imp 39172 89
all 39173
imp 39174 89
imp 10690 39175
imp 39176 89
imp 39155 39177
imp 39178 89
imp 39154 39179
imp 8574 39180
imp 39123 39181
all 39182
all 39183
= 2549 720
= 5250 142
imp 39186 89
all 39187
imp 39188 89
imp 39189 1360
= 143 853
imp 39191 89
all 39192
imp 39193 89
= 2560 1138
imp 8619 2623
imp 39196 89
imp 39197 89
imp 39195 39198
imp 39199 89
imp 39200 89
all 39201
imp 39202 89
imp 39203 89
all 39204
imp 39205 89
imp 39206 89
all 39207
imp 39208 89
imp 39209 89
all 39210
imp 39211 89
imp 39194 39212
imp 39213 89
imp 39190 39214
imp 39215 89
= 5250 591
imp 39217 89
all 39218
imp 39219 89
imp 39220 206
= 592 853
imp 39222 89
all 39223
imp 39224 89
= 2654 1138
imp 8619 2693
imp 39227 89
imp 39228 89
imp 39226 39229
imp 39230 89
imp 39231 89
all 39232
imp 39233 89
imp 39234 89
all 39235
imp 39236 89
imp 39237 89
all 39238
imp 39239 89
imp 39240 89
all 39241
imp 39242 89
imp 39225 39243
imp 39244 89
imp 39221 39245
imp 39246 89
= 10781 591
imp 39248 89
all 39249
imp 39250 89
imp 39251 231
= 592 1241
imp 39253 89
all 39254
imp 39255 89
= 2654 1139
imp 10826 2767
imp 39258 89
imp 39259 89
imp 39257 39260
imp 39261 89
imp 39262 89
all 39263
imp 39264 89
imp 39265 89
all 39266
imp 39267 89
imp 39268 89
all 39269
imp 39270 89
imp 39271 89
all 39272
imp 39273 89
imp 39256 39274
imp 39275 89
imp 39252 39276
imp 39277 89
imp 39247 39278
imp 39216 39279
imp 39185 39280
all 39281
all 39282
all 39283
spec 2795 142 5729
spec 39284 127 39285
spec 39184 1 39286
spec 39122 17 39287
spec 39035 5 39288
mp 2802 39289 5729
mp 6734 39290 5729
mp 38972 39291 5729
mp 38947 5729 39292
intro 39293
gen 39294
mp 2804 38922 39295
intro 39296
dne 39297
mp 2925 5729 39298
intro 39299
= 13 51
imp 6036 1360
imp 1268 1435
imp 39303 89
imp 39304 89
imp 6042 39305
imp 39306 89
imp 39307 89
all 39308
imp 39309 89
imp 39310 89
all 39311
imp 39312 89
imp 39313 89
all 39314
imp 39315 89
imp 39316 89
all 39317
imp 39318 89
imp 6041 39319
imp 39320 89
imp 39302 39321
imp 39322 89
imp 6092 1762
imp 1402 6713
imp 39325 89
imp 39326 89
imp 6098 39327
imp 39328 89
imp 39329 89
all 39330
imp 39331 89
imp 39332 89
all 39333
imp 39334 89
imp 39335 89
all 39336
imp 39337 89
imp 39338 89
all 39339
imp 39340 89
imp 6097 39341
imp 39342 89
imp 39324 39343
imp 39344 89
imp 6144 3201
imp 39345 39346
spec 6208 5 6209
spec 39347 51 39348
imp 3154 1762
= 2560 142
imp 1541 6713
imp 39352 89
imp 39353 89
imp 39351 39354
imp 39355 89
imp 39356 89
all 39357
imp 39358 89
imp 39359 89
all 39360
imp 39361 89
imp 39362 89
all 39363
imp 39364 89
imp 39365 89
all 39366
imp 39367 89
imp 665 39368
imp 39369 89
imp 39350 39370
imp 39371 89
subst 39372 127 17 5729 5729
mp 39323 39349 39373
mp 6066 39374 6214
subst 1835 5 51 39375 8484
= 246 51
imp 2714 206
imp 2648 39378
spec 32315 183 32316
spec 39379 1 39380
subst 3804 127 17 5729 9735
subst 35236 17 127 39382 20246
mp 2800 39381 39383
mp 2866 39384 5729
subst 779 1 0 39385 6270
add0 51
law 39387
subst 39377 0 1 39386 39388
subst 39301 51 5 39376 39389
subst 5217 8 51 39390 6707
imp 35236 1504
= 2654 142
imp 2690 1571
imp 39394 89
imp 39395 89
imp 1541 39396
imp 39397 89
imp 39398 89
imp 39393 39399
imp 39400 89
imp 39401 89
all 39402
imp 39403 89
imp 39404 89
all 39405
imp 39406 89
imp 39407 89
all 39408
imp 39409 89
imp 39410 89
all 39411
imp 39412 89
imp 5998 39413
imp 39414 89
imp 39392 39415
imp 39416 89
= 313 208
subst 39418 17 127 39382 20189
spec 1647 183 5729
subst 39417 183 313 39419 39420
subst 32346 51 8 39391 39421
mp 2925 5729 39422
intro 39423
mp 38912 39300 39424
intro 39425
dne 39426
mp 2925 5729 39427
intro 39428
= 128 313
imp 39430 89
all 39431
imp 39432 89
imp 665 6365
imp 2554 39434
spec 6378 17 6379
spec 39435 183 39436
mp 1359 39437 5729
spec 117 17 5729
mp 39433 39438 39439
mp 2800 39381 39440
mp 2866 39441 5729
subst 779 1 0 39442 6270
subst 32701 0 1 39443 15961
subst 32692 0 5 32321 39444
subst 5217 8 0 39445 6707
= 2716 5
imp 39447 89
all 39448
imp 39449 89
imp 39450 2269
= 8 593
imp 39452 89
all 39453
imp 39454 89
= 1598 1276
imp 2757 2524
imp 39457 89
imp 39458 89
imp 39456 39459
imp 39460 89
imp 39461 89
all 39462
imp 39463 89
imp 39464 89
all 39465
imp 39466 89
imp 39467 89
all 39468
imp 39469 89
imp 39470 89
all 39471
imp 39472 89
imp 39455 39473
imp 39474 89
imp 39451 39475
imp 39476 89
imp 39450 39477
spec 2547 313 5729
spec 39478 183 39479
mp 2871 39480 32393
subst 32346 0 8 39446 39481
mp 2925 5729 39482
intro 39483
mp 30167 39429 39484
intro 39485
dne 39486
intro 39487
intro 39488
gen 39489
gen 39490
gen 39491
gen 39492
mp 2931 38911 39493
intro 39494
imp 10494 38425
imp 10556 38437
imp 39497 89
imp 39498 89
imp 10532 39499
imp 39500 89
imp 39501 89
imp 10497 39502
imp 39503 89
imp 39504 89
all 39505
imp 39506 89
imp 39507 89
all 39508
imp 39509 89
imp 39510 89
all 39511
imp 39512 89
imp 39513 89
all 39514
imp 39515 89
imp 9017 39516
imp 39517 89
imp 39496 39518
imp 39519 89
imp 10586 3500
* 59 3513
= 39522 17
imp 39523 89
imp 1200 39524
imp 39525 89
imp 39526 89
imp 10652 39527
imp 39528 89
imp 39529 89
imp 10628 39530
imp 39531 89
imp 39532 89
imp 10593 39533
imp 39534 89
imp 39535 89
all 39536
imp 39537 89
imp 39538 89
all 39539
imp 39540 89
imp 39541 89
all 39542
imp 39543 89
imp 39544 89
all 39545
imp 39546 89
imp 10591 39547
imp 39548 89
imp 39521 39549
imp 39550 89
imp 10685 15749
* 59 3937
= 39553 17
imp 39554 89
imp 1200 39555
imp 39556 89
imp 39557 89
imp 10751 39558
imp 39559 89
imp 39560 89
imp 10727 39561
imp 39562 89
imp 39563 89
imp 10692 39564
imp 39565 89
imp 39566 89
all 39567
imp 39568 89
imp 39569 89
all 39570
imp 39571 89
imp 39572 89
all 39573
imp 39574 89
imp 39575 89
all 39576
imp 39577 89
imp 10690 39578
imp 39579 89
imp 39552 39580
imp 39581 89
* 593 1
* 1174 39583
* 39584 1598
= 39585 27904
s 27907
+ 39587 1
= 39588 4292
imp 39589 89
all 39590
imp 39591 89
+ 4297 27907
= 17 39593
imp 39594 89
all 39595
imp 39596 89
imp 39597 89
imp 39592 39598
imp 39599 89
imp 39600 89
imp 4289 39601
imp 39602 89
imp 39603 89
imp 807 39604
imp 39605 89
imp 39606 89
all 39607
imp 39608 89
imp 39609 89
all 39610
imp 39611 89
= 18692 1076
= 18934 1276
* 27904 1
* 39615 2758
= 39616 27907
imp 30727 33289
* 59 3505
= 39619 17
imp 39620 89
imp 1200 39621
imp 39622 89
imp 39623 89
imp 30758 39624
imp 39625 89
imp 39626 89
imp 10826 39627
imp 39628 89
imp 39629 89
imp 30734 39630
imp 39631 89
imp 39632 89
all 39633
imp 39634 89
imp 39635 89
all 39636
imp 39637 89
imp 39638 89
all 39639
imp 39640 89
imp 39641 89
all 39642
imp 39643 89
imp 30732 39644
imp 39645 89
imp 39618 39646
imp 39647 89
imp 39617 39648
imp 22546 39649
imp 30695 39650
imp 30721 39651
imp 39614 39652
+ 1276 1076
= 39654 1241
= 38432 27935
= 3824 0
imp 30787 39657
* 59 3929
= 39659 17
imp 39660 89
imp 1200 39661
imp 39662 89
imp 39663 89
imp 30853 39664
imp 39665 89
imp 39666 89
imp 30829 39667
imp 39668 89
imp 39669 89
imp 30794 39670
imp 39671 89
imp 39672 89
all 39673
imp 39674 89
imp 39675 89
all 39676
imp 39677 89
imp 39678 89
all 39679
imp 39680 89
imp 39681 89
all 39682
imp 39683 89
imp 30792 39684
imp 39685 89
imp 39658 39686
imp 39687 89
imp 39656 39688
imp 22580 39689
imp 10556 39690
imp 30906 39691
imp 39655 39692
all 39693
+ 1241 1276
= 39695 1375
= 3513 0
imp 30919 39697
* 59 29257
= 39699 17
imp 39700 89
imp 1200 39701
imp 39702 89
imp 39703 89
imp 30985 39704
imp 39705 89
imp 39706 89
imp 30961 39707
imp 39708 89
imp 39709 89
imp 30926 39710
imp 39711 89
imp 39712 89
all 39713
imp 39714 89
imp 39715 89
all 39716
imp 39717 89
imp 39718 89
all 39719
imp 39720 89
imp 39721 89
all 39722
imp 39723 89
imp 30924 39724
imp 39725 89
imp 39698 39726
imp 39727 89
imp 39523 39728
imp 22640 39729
imp 10652 39730
imp 10628 39731
imp 39696 39732
all 39733
all 39734
= 3937 0
imp 31050 39736
* 59 3846
= 39738 17
imp 39739 89
imp 1200 39740
imp 39741 89
imp 39742 89
imp 31108 39743
imp 39744 89
imp 39745 89
imp 31084 39746
imp 39747 89
imp 39748 89
imp 31057 39749
imp 39750 89
imp 39751 89
all 39752
imp 39753 89
imp 39754 89
all 39755
imp 39756 89
imp 39757 89
all 39758
imp 39759 89
imp 39760 89
all 39761
imp 39762 89
imp 31055 39763
imp 39764 89
imp 39737 39765
imp 39766 89
imp 39554 39767
imp 1200 39768
imp 10751 39769
imp 10727 39770
imp 10692 39771
all 39772
all 39773
all 39774
imp 31146 1082
imp 31204 1206
imp 39777 89
imp 39778 89
imp 31180 39779
imp 39780 89
imp 39781 89
imp 31153 39782
imp 39783 89
imp 39784 89
all 39785
imp 39786 89
imp 39787 89
all 39788
imp 39789 89
imp 39790 89
all 39791
imp 39792 89
imp 39793 89
all 39794
imp 39795 89
imp 31151 39796
imp 39797 89
imp 39776 39798
imp 39799 89
imp 1305 39800
imp 1200 39801
imp 30758 39802
imp 10826 39803
imp 30734 39804
all 39805
all 39806
all 39807
all 39808
= 1231 1102
= 31237 542
imp 39811 89
all 39812
imp 39813 89
imp 39814 1082
= 1084 7007
imp 39816 89
all 39817
imp 39818 89
= 1089 8774
imp 31275 1209
imp 39821 89
imp 39822 89
imp 39820 39823
imp 39824 89
imp 39825 89
all 39826
imp 39827 89
imp 39828 89
all 39829
imp 39830 89
imp 39831 89
all 39832
imp 39833 89
imp 39834 89
all 39835
imp 39836 89
imp 39819 39837
imp 39838 89
imp 39815 39839
imp 39840 89
imp 1305 39841
imp 1200 39842
imp 1303 39843
imp 30829 39844
imp 39810 39845
all 39846
all 39847
all 39848
all 39849
all 39850
spec 1498 1076 5729
spec 39851 903 39852
spec 39809 1598 39853
spec 39775 593 39854
spec 39735 27904 39855
spec 39694 1174 39856
spec 39653 39583 39857
= 18934 1
+ 903 394
s 39860
+ 1076 542
s 39862
= 39863 208
refl 39861
law 39865
subst 39864 39860 549 5729 39866
+ 51 15833
+ 51 39868
= 1 39863
= 39863 1
+ 39868 51
+ 51 29377
+ 39873 51
= 39874 1
+ 15833 51
+ 51 39876
+ 29377 51
+ 51 39878
= 39879 246
= 39878 1
+ 394 22862
+ 542 246
+ 51 1084
= 39883 39884
+ 549 8
+ 5 3402
= 39886 39887
all 39888
spec 34 394 5729
spec 39889 51 39890
spec 39885 542 39891
+ 394 22890
+ 542 24773
= 39894 1084
refl 39893
law 39896
subst 39895 22890 22862 24772 39897
+ 29377 1
+ 542 3402
= 39899 39900
+ 15708 1
= 39902 39886
all 39903
spec 23 394 5729
spec 39904 542 39905
spec 39901 51 39906
subst 39881 39893 39882 39898 39907
subst 39881 39882 39868 39892 39908
refl 39877
law 39910
subst 39880 39876 39868 39909 39911
+ 39873 1
+ 51 39899
= 39913 39914
spec 18533 15833 18534
spec 39915 51 39916
subst 39875 39877 39869 39912 39917
s 39868
= 1 39874
+ 39868 0
s 39921
+ 39873 0
s 39923
= 39924 208
add0 39868
law 39926
refl 39922
law 39928
subst 39925 39921 39868 39927 39929
addS 39868 0
law 39931
subst 39875 39922 39919 39930 39932
refl 39872
law 39934
subst 39920 39872 39919 39933 39935
= 39862 1
+ 22862 394
+ 24669 542
= 39939 1
+ 51 3824
+ 51 3513
= 39942 246
spec 18263 394 18264
refl 39941
law 39945
subst 39943 3824 15833 39944 39946
spec 24700 394 24701
subst 39940 39941 39868 39947 39948
= 39862 16369
refl 39860
law 39951
subst 39950 903 22862 24789 39952
subst 39937 39938 39868 39949 39953
subst 39864 39860 39868 39954 39866
subst 39871 39919 39872 39936 39955
subst 39871 39872 39869 39918 39956
subst 39870 39861 39869 39957 39866
+ 22862 18737
+ 24669 22862
= 39960 1
+ 542 18737
+ 51 39962
+ 549 22862
+ 51 39964
= 39965 246
= 39964 1
+ 549 246
= 39968 24699
spec 18402 51 18403
spec 39969 394 39970
subst 39967 39941 39868 39947 39971
refl 39963
law 39973
subst 39966 39962 39868 39972 39974
spec 24700 18737 24701
subst 39961 39963 39869 39975 39976
+ 22862 593
+ 24669 903
= 39979 24698
refl 39978
law 39981
subst 39980 593 18737 22906 39982
= 18934 22521
refl 18692
law 39985
subst 39984 903 22862 24789 39986
subst 39859 39978 39959 39983 39987
subst 39859 39959 39869 39977 39988
subst 39859 39869 39861 39958 39989
subst 39859 39861 1076 39867 39990
mp 39613 39858 39991
mp 30695 39992 31577
mp 28362 39993 28402
* 1241 127
s 39995
+ 39996 1
= 39997 2817
imp 39998 89
all 39999
imp 40000 89
+ 2822 39995
= 17 40002
imp 40003 89
all 40004
imp 40005 89
imp 40006 89
imp 40001 40007
imp 40008 89
imp 40009 89
imp 2814 40010
imp 40011 89
imp 40012 89
imp 807 40013
imp 40014 89
imp 40015 89
all 40016
imp 40017 89
imp 40018 89
all 40019
imp 40020 89
imp 5299 40021
spec 943 394 5729
spec 40022 1 40023
mp 4228 40024 5729
mp 39612 39994 40025
* 27904 1174
* 40027 2758
= 40028 1
* 5 39583
* 40030 142
* 903 40031
* 1174 1
* 40033 127
* 593 40034
+ 40032 40035
* 17 1174
* 40037 394
* 1076 40038
* 30241 142
* 903 40040
+ 40039 40041
= 40042 1
* 903 17
* 593 17
+ 40044 40045
* 1076 127
* 903 127
+ 40047 40048
* 208 127
= 40049 40050
= 1 39862
subst 40052 39860 549 5729 39952
subst 6446 549 39860 40053 17344
= 40049 1
+ 3304 18367
+ 17 40056
+ 17 40057
* 39861 17
* 39863 127
= 1 40060
= 40060 1
* 39869 17
+ 51 39873
* 40064 127
= 40065 1
* 39868 17
+ 30631 40067
* 39873 127
+ 30633 40069
= 40070 1
+ 17 40067
+ 127 40069
= 40073 128
= 40069 1
* 15833 17
+ 30631 40076
* 29377 127
+ 30633 40078
= 40079 1
+ 17 40076
+ 127 40078
= 40082 128
= 40078 1
+ 19624 18614
+ 30289 5174
= 40086 1
+ 3304 18614
+ 25118 5174
+ 25118 1
= 40089 40090
refl 40088
law 40092
subst 40091 18614 18367 18621 40093
= 40086 18625
refl 40085
law 40096
subst 40095 19624 3304 30294 40097
subst 40087 40088 40056 40094 40098
* 29377 1
+ 2347 3446
= 40100 40101
spec 30429 542 30430
spec 40102 17 40103
subst 40084 40085 40056 40099 40104
refl 40081
law 40106
subst 40083 40076 40056 40105 40107
+ 1 40078
= 40079 40109
refl 40077
law 40111
subst 40110 30631 17 30644 40112
subst 40080 40081 40057 40108 40113
* 39873 1
+ 55 40100
= 40115 40116
spec 18279 15833 18280
spec 40117 17 40118
subst 40075 40077 40057 40114 40119
refl 40072
law 40121
subst 40074 40067 40057 40120 40122
+ 1 40069
= 40070 40124
refl 40068
law 40126
subst 40125 30631 17 30644 40127
subst 40071 40072 40058 40123 40128
* 40064 1
+ 55 40115
= 40130 40131
spec 18279 39868 18280
spec 40132 17 40133
subst 40066 40068 40058 40129 40134
= 40060 1975
refl 40059
law 40137
subst 40136 39861 39869 39957 40138
subst 40062 40063 40058 40135 40139
subst 40061 40059 40058 40140 40138
+ 17 3304
+ 24672 40142
+ 127 25118
+ 24674 40144
= 40145 1
+ 18367 40142
+ 17 40147
+ 18384 40144
+ 127 40149
= 40150 128
= 40149 1
+ 18367 3304
+ 17 40153
+ 18384 25118
+ 127 40155
= 40156 128
spec 19414 3304 19415
refl 40154
law 40159
subst 40157 40153 40056 40158 40160
spec 24878 3304 24879
subst 40152 40154 40057 40161 40162
refl 40148
law 40164
subst 40151 40147 40057 40163 40165
+ 24674 1
= 40167 24877
spec 24845 18367 24846
spec 40168 40142 40169
subst 40146 40148 40058 40166 40170
+ 24672 40045
+ 24674 40048
= 40173 40167
= 40048 1
* 18737 17
* 22862 127
= 40177 1
+ 30631 19624
+ 30633 30289
= 40180 1
+ 17 19624
+ 127 30289
= 40183 128
refl 40182
law 40185
subst 40184 19624 3304 30294 40186
+ 1 30289
= 40180 40188
refl 40179
law 40190
subst 40189 30631 17 30644 40191
subst 40181 40182 40142 40187 40192
* 22862 1
+ 55 2347
= 40194 40195
spec 18279 394 18280
spec 40196 17 40197
subst 40178 40179 40142 40193 40198
= 40048 1975
refl 40045
law 40201
subst 40200 593 18737 22906 40202
subst 40175 40176 40142 40199 40203
refl 40172
law 40205
subst 40174 40045 40142 40204 40206
+ 1 40048
= 40049 40208
= 40047 1
* 22862 17
* 24669 127
= 40212 1
+ 30631 18614
+ 30633 5174
= 40215 1
+ 17 18614
+ 127 5174
= 40218 128
refl 40217
law 40220
subst 40219 18614 18367 18621 40221
= 40215 18625
refl 40214
law 40224
subst 40223 30631 17 30644 40225
subst 40216 40217 24672 40222 40226
* 24669 1
+ 55 3446
= 40228 40229
spec 18279 542 18280
spec 40230 17 40231
subst 40213 40214 24672 40227 40232
= 40047 1975
refl 40044
law 40235
subst 40234 903 22862 24789 40236
subst 40210 40211 24672 40233 40237
refl 40046
law 40239
subst 40209 40044 24672 40238 40240
subst 40055 40172 40143 40207 40241
subst 40055 40143 40058 40171 40242
subst 40055 40058 40059 40141 40243
subst 40051 39860 549 40054 40244
* 1076 1
+ 40246 40041
= 40247 40049
= 1 40038
+ 542 593
= 40250 549
imp 6992 1082
imp 7058 1206
imp 40253 89
imp 40254 89
imp 7034 40255
imp 40256 89
imp 40257 89
imp 6999 40258
imp 40259 89
imp 40260 89
all 40261
imp 40262 89
imp 40263 89
all 40264
imp 40265 89
imp 40266 89
all 40267
imp 40268 89
imp 40269 89
all 40270
imp 40271 89
imp 6997 40272
imp 40273 89
imp 40252 40274
imp 40275 89
imp 31588 3400
imp 7213 29352
imp 40278 89
imp 40279 89
imp 8619 40280
imp 40281 89
imp 40282 89
imp 31594 40283
imp 40284 89
imp 40285 89
all 40286
imp 40287 89
imp 40288 89
all 40289
imp 40290 89
imp 40291 89
all 40292
imp 40293 89
imp 40294 89
all 40295
imp 40296 89
imp 31593 40297
imp 40298 89
imp 40277 40299
imp 40300 89
+ 549 903
= 40302 720
imp 22546 32512
imp 1402 40304
imp 31514 40305
imp 40303 40306
imp 40301 40307
imp 31619 5168
imp 13009 29472
imp 40310 89
imp 40311 89
imp 10236 40312
imp 40313 89
imp 40314 89
imp 31625 40315
imp 40316 89
imp 40317 89
all 40318
imp 40319 89
imp 40320 89
all 40321
imp 40322 89
imp 40323 89
all 40324
imp 40325 89
imp 40326 89
all 40327
imp 40328 89
imp 31624 40329
imp 40330 89
imp 40309 40331
imp 40332 89
+ 720 1076
= 40334 853
imp 22580 32543
imp 3898 40336
imp 31671 40337
imp 40335 40338
imp 40333 40339
all 40340
imp 31682 6638
imp 13164 29594
imp 40343 89
imp 40344 89
imp 10316 40345
imp 40346 89
imp 40347 89
imp 31688 40348
imp 40349 89
imp 40350 89
all 40351
imp 40352 89
imp 40353 89
all 40354
imp 40355 89
imp 40356 89
all 40357
imp 40358 89
imp 40359 89
all 40360
imp 40361 89
imp 31687 40362
imp 40363 89
imp 40342 40364
imp 40365 89
+ 853 1276
= 40367 1090
imp 22640 3900
imp 1166 40369
imp 1129 40370
imp 40368 40371
imp 40366 40372
all 40373
all 40374
imp 11883 7322
imp 10411 10272
imp 40377 89
imp 40378 89
imp 11889 40379
imp 40380 89
imp 40381 89
all 40382
imp 40383 89
imp 40384 89
all 40385
imp 40386 89
imp 40387 89
all 40388
imp 40389 89
imp 40390 89
all 40391
imp 40392 89
imp 11888 40393
imp 40394 89
imp 40376 40395
imp 40396 89
imp 7058 32558
imp 7034 40398
imp 6999 40399
imp 40397 40400
all 40401
all 40402
all 40403
imp 11921 1082
imp 10351 1206
imp 40406 89
imp 40407 89
imp 11958 40408
imp 40409 89
imp 40410 89
imp 11923 40411
imp 40412 89
imp 40413 89
all 40414
imp 40415 89
imp 40416 89
all 40417
imp 40418 89
imp 40419 89
all 40420
imp 40421 89
imp 40422 89
all 40423
imp 40424 89
imp 11917 40425
imp 40426 89
imp 40405 40427
imp 40428 89
imp 7213 1306
imp 8619 40430
imp 31594 40431
imp 40429 40432
all 40433
all 40434
all 40435
all 40436
= 8649 542
imp 40438 89
all 40439
imp 40440 89
imp 40441 1082
= 1084 1130
imp 40443 89
all 40444
imp 40445 89
= 1089 7255
imp 12026 1209
imp 40448 89
imp 40449 89
imp 40447 40450
imp 40451 89
imp 40452 89
all 40453
imp 40454 89
imp 40455 89
all 40456
imp 40457 89
imp 40458 89
all 40459
imp 40460 89
imp 40461 89
all 40462
imp 40463 89
imp 40446 40464
imp 40465 89
imp 40442 40466
imp 40467 89
= 1231 1101
imp 10236 1307
imp 40469 40470
imp 40468 40471
all 40472
all 40473
all 40474
all 40475
all 40476
spec 1316 549 5729
spec 40477 542 40478
spec 40437 142 40479
spec 40404 593 40480
spec 40375 17 40481
spec 40341 5 40482
spec 40308 39583 40483
mp 40276 40484 5729
= 40302 1
subst 40052 39860 39868 39954 39952
= 40302 3402
refl 40250
law 40489
subst 40488 593 18737 22906 40490
subst 40486 39962 39868 39972 40491
subst 40486 39868 39860 40487 40492
subst 40486 39860 549 5729 40493
mp 40251 40485 40494
mp 1402 40495 5729
mp 1426 40496 5729
mp 39612 40497 40025
refl 40031
law 40499
subst 40249 40031 17 40498 40500
* 903 1
+ 40047 40502
= 40503 40049
= 1 40040
= 39860 549
imp 39127 1847
imp 10751 3904
imp 40508 89
imp 40509 89
imp 7034 40510
imp 40511 89
imp 40512 89
imp 39133 40513
imp 40514 89
imp 40515 89
all 40516
imp 40517 89
imp 40518 89
all 40519
imp 40520 89
imp 40521 89
all 40522
imp 40523 89
imp 40524 89
all 40525
imp 40526 89
imp 39132 40527
imp 40528 89
imp 40507 40529
imp 40530 89
= 5250 1276
imp 40532 89
all 40533
imp 40534 89
imp 40535 1082
= 6677 853
imp 40537 89
all 40538
imp 40539 89
= 30733 1138
imp 30758 1206
imp 40542 89
imp 40543 89
imp 8619 40544
imp 40545 89
imp 40546 89
imp 40541 40547
imp 40548 89
imp 40549 89
all 40550
imp 40551 89
imp 40552 89
all 40553
imp 40554 89
imp 40555 89
all 40556
imp 40557 89
imp 40558 89
all 40559
imp 40560 89
imp 40540 40561
imp 40562 89
imp 40536 40563
imp 40564 89
= 39862 720
* 39615 142
= 40567 127
imp 5299 40568
imp 30695 40569
imp 31514 40570
imp 40566 40571
imp 40565 40572
= 6964 1241
imp 40574 89
all 40575
imp 40576 89
imp 40577 3400
= 5250 1090
imp 40579 89
all 40580
imp 40581 89
= 30793 1101
imp 30853 29352
imp 40584 89
imp 40585 89
imp 10236 40586
imp 40587 89
imp 40588 89
imp 40583 40589
imp 40590 89
imp 40591 89
all 40592
imp 40593 89
imp 40594 89
all 40595
imp 40596 89
imp 40597 89
all 40598
imp 40599 89
imp 40600 89
all 40601
imp 40602 89
imp 40582 40603
imp 40604 89
imp 40578 40605
imp 40606 89
+ 1276 549
= 40608 853
= 1427 142
imp 16363 40610
imp 10556 40611
imp 31671 40612
imp 40609 40613
imp 40607 40614
all 40615
= 10298 1375
imp 40617 89
all 40618
imp 40619 89
imp 40620 5168
= 30925 1130
imp 30985 29472
imp 40623 89
imp 40624 89
imp 10316 40625
imp 40626 89
imp 40627 89
imp 40622 40628
imp 40629 89
imp 40630 89
all 40631
imp 40632 89
imp 40633 89
all 40634
imp 40635 89
imp 40636 89
all 40637
imp 40638 89
imp 40639 89
all 40640
imp 40641 89
imp 10202 40642
imp 40643 89
imp 40621 40644
imp 40645 89
+ 1241 720
= 40647 1090
imp 10652 29534
imp 1129 40649
imp 40648 40650
imp 40646 40651
all 40652
all 40653
= 8105 2569
imp 40655 89
all 40656
imp 40657 89
imp 40658 6638
= 31056 1092
imp 31108 29594
imp 40661 89
imp 40662 89
imp 10411 40663
imp 40664 89
imp 40665 89
imp 40660 40666
imp 40667 89
imp 40668 89
all 40669
imp 40670 89
imp 40671 89
all 40672
imp 40673 89
imp 40674 89
all 40675
imp 40676 89
imp 40677 89
all 40678
imp 40679 89
imp 10302 40680
imp 40681 89
imp 40659 40682
imp 40683 89
imp 10751 29619
imp 7034 40685
imp 39133 40686
imp 40684 40687
all 40688
all 40689
all 40690
= 8137 1139
imp 40692 89
all 40693
imp 40694 89
imp 40695 1082
= 8105 1101
imp 40697 89
all 40698
imp 40699 89
= 31152 5321
imp 11958 39779
imp 40702 89
imp 40703 89
imp 40701 40704
imp 40705 89
imp 40706 89
all 40707
imp 40708 89
imp 40709 89
all 40710
imp 40711 89
imp 40712 89
all 40713
imp 40714 89
imp 40715 89
all 40716
imp 40717 89
imp 40700 40718
imp 40719 89
imp 40696 40720
imp 40721 89
imp 30758 1306
imp 8619 40723
imp 40541 40724
imp 40722 40725
all 40726
all 40727
all 40728
all 40729
spec 40477 903 40478
spec 40730 127 40731
spec 40691 394 40732
spec 40654 17 40733
spec 40616 1174 40734
spec 40573 1 40735
mp 40531 40736 5729
mp 40506 40737 5729
mp 1402 40738 5729
mp 28362 40739 28402
mp 4228 40740 5729
refl 40034
law 40742
subst 40505 40034 17 40741 40743
subst 40504 17 40034 40744 40240
subst 40248 17 40031 40501 40745
subst 40043 40046 27904 40245 40746
* 5 1726
* 1 40748
* 127 27603
* 5 40750
* 1 40751
* 5 25118
* 1 40753
* 1 26339
* 5 34869
* 1 40756
* 142 27603
* 5 40758
* 1 40759
* 5 4662
* 1 40761
+ 40760 40762
+ 40757 40763
+ 40755 40764
+ 40754 40765
+ 40752 40766
+ 40749 40767
+ 26345 40768
= 1 40042
+ 40752 40754
+ 40749 40771
+ 26345 40772
+ 40765 40773
* 17 27603
* 5 40775
* 394 27609
* 17 40777
* 5 40778
+ 40779 30248
+ 40776 40780
+ 30246 40781
* 5 3309
* 17 4662
* 5 40784
* 142 27609
* 17 40786
* 5 40787
* 17 25121
* 5 40789
+ 40788 40790
+ 40785 40791
+ 40783 40792
+ 40782 40793
= 40794 1
+ 40754 40764
+ 40752 40796
+ 40749 40797
+ 26345 40798
+ 40755 40799
+ 40790 40781
+ 40788 40801
+ 40785 40802
+ 40783 40803
+ 30246 40804
= 40805 1
+ 40755 40798
+ 26345 40807
+ 30246 40803
+ 40783 40809
+ 40783 1
= 40810 40811
= 40809 1
+ 40755 40797
+ 40749 40814
+ 30246 40802
+ 40785 40816
+ 40785 1
= 40817 40818
= 40816 1
+ 40755 40796
+ 40752 40821
+ 30246 40801
+ 40788 40823
+ 40788 1
= 40824 40825
+ 40790 1
+ 30246 40827
+ 30246 1
+ 40790 40829
= 40828 40830
+ 30266 8
+ 5 30268
= 40832 40833
all 40834
spec 34 40755 5729
spec 40835 40754 40836
spec 40831 40764 40837
refl 40822
law 40839
subst 40826 40821 40766 40838 40840
+ 30246 40825
+ 40788 40829
= 40842 40843
spec 40835 40752 40836
spec 40844 40796 40845
subst 40820 40822 40767 40841 40846
refl 40815
law 40848
subst 40819 40814 40767 40847 40849
+ 30246 40818
+ 40785 40829
= 40851 40852
spec 40835 40749 40836
spec 40853 40797 40854
subst 40813 40815 40768 40850 40855
refl 40808
law 40857
subst 40812 40807 40768 40856 40858
+ 30246 40811
+ 40783 40829
= 40860 40861
spec 40835 26345 40836
spec 40862 40798 40863
subst 40806 40808 40769 40859 40864
+ 40764 40773
+ 40755 40866
+ 40781 40793
+ 30246 40868
= 40869 40829
= 40868 1
+ 40754 40763
+ 40752 40872
+ 40749 40873
+ 26345 40874
+ 40757 40875
+ 40790 40780
+ 40788 40877
+ 40785 40878
+ 40783 40879
+ 40776 40880
= 40881 1
+ 40757 40874
+ 26345 40883
+ 40776 40879
+ 40783 40885
= 40886 40811
= 40885 1
+ 40757 40873
+ 40749 40889
+ 40776 40878
+ 40785 40891
= 40892 40818
= 40891 1
+ 40757 40872
+ 40752 40895
+ 40776 40877
+ 40788 40897
= 40898 40825
+ 40776 40827
+ 40776 1
+ 40790 40901
= 40900 40902
* 127 27609
* 17 40904
+ 40905 8
+ 40905 1
+ 5 40907
= 40906 40908
all 40909
spec 34 40757 5729
spec 40910 40754 40911
spec 40903 40763 40912
refl 40896
law 40914
subst 40899 40895 40796 40913 40915
+ 40776 40825
+ 40788 40901
= 40917 40918
spec 40910 40752 40911
spec 40919 40872 40920
subst 40894 40896 40797 40916 40921
refl 40890
law 40923
subst 40893 40889 40797 40922 40924
+ 40776 40818
+ 40785 40901
= 40926 40927
spec 40910 40749 40911
spec 40928 40873 40929
subst 40888 40890 40798 40925 40930
refl 40884
law 40932
subst 40887 40883 40798 40931 40933
+ 40776 40811
+ 40783 40901
= 40935 40936
spec 40910 26345 40911
spec 40937 40874 40938
subst 40882 40884 40799 40934 40939
+ 40763 40773
+ 40757 40941
+ 40780 40793
+ 40776 40943
= 40944 40901
= 40943 1
+ 40754 40762
+ 40752 40947
+ 40749 40948
+ 26345 40949
+ 40760 40950
+ 40790 30248
+ 40788 40952
+ 40785 40953
+ 40783 40954
+ 40779 40955
= 40956 1
+ 40760 40949
+ 26345 40958
+ 40779 40954
+ 40783 40960
= 40961 40811
= 40960 1
+ 40760 40948
+ 40749 40964
+ 40779 40953
+ 40785 40966
= 40967 40818
= 40966 1
+ 40760 40947
+ 40752 40970
+ 40779 40952
+ 40788 40972
= 40973 40825
+ 40779 40827
+ 40779 1
+ 40790 40976
= 40975 40977
* 542 27687
* 127 40979
* 17 40980
+ 40981 8
+ 40981 1
+ 5 40983
= 40982 40984
all 40985
spec 34 40760 5729
spec 40986 40754 40987
spec 40978 40762 40988
refl 40971
law 40990
subst 40974 40970 40872 40989 40991
+ 40779 40825
+ 40788 40976
= 40993 40994
spec 40986 40752 40987
spec 40995 40947 40996
subst 40969 40971 40873 40992 40997
refl 40965
law 40999
subst 40968 40964 40873 40998 41000
+ 40779 40818
+ 40785 40976
= 41002 41003
spec 40986 40749 40987
spec 41004 40948 41005
subst 40963 40965 40874 41001 41006
refl 40959
law 41008
subst 40962 40958 40874 41007 41009
+ 40779 40811
+ 40783 40976
= 41011 41012
spec 40986 26345 40987
spec 41013 40949 41014
subst 40957 40959 40875 41010 41015
+ 40762 40773
+ 40760 41017
+ 30248 40793
+ 40779 41019
= 41020 40976
= 41019 1
+ 40762 40772
+ 26345 41023
+ 30248 40792
+ 40783 41025
= 41026 40811
= 41025 1
+ 40762 40771
+ 40749 41029
+ 30248 40791
+ 40785 41031
= 41032 40818
= 41031 1
+ 40762 40754
+ 40752 41035
+ 30248 40790
+ 40788 41037
= 41038 40825
+ 30248 1
+ 1 30248
= 41040 41041
spec 15 40762 5729
spec 41042 40754 41043
refl 41036
law 41045
subst 41039 41035 40947 41044 41046
+ 30248 40825
+ 40788 41040
= 41048 41049
* 127 25402
* 17 41051
+ 41052 8
+ 41052 1
+ 5 41054
= 41053 41055
all 41056
spec 34 40762 5729
spec 41057 40752 41058
spec 41050 40754 41059
subst 41034 41036 40948 41047 41060
refl 41030
law 41062
subst 41033 41029 40948 41061 41063
+ 30248 40818
+ 40785 41040
= 41065 41066
spec 41057 40749 41058
spec 41067 40771 41068
subst 41028 41030 40949 41064 41069
refl 41024
law 41071
subst 41027 41023 40949 41070 41072
+ 30248 40811
+ 40783 41040
= 41074 41075
spec 41057 26345 41058
spec 41076 40772 41077
subst 41022 41024 40950 41073 41078
refl 41018
law 41080
subst 41021 41017 40950 41079 41081
+ 40780 1
+ 40779 41040
= 41083 41084
+ 40981 5
+ 41086 1
= 41087 40982
all 41088
spec 23 40760 5729
spec 41089 40762 41090
spec 41085 40773 41091
subst 40946 41018 40951 41082 41092
subst 40946 40951 40875 41016 41093
refl 40942
law 41095
subst 40945 40941 40875 41094 41096
+ 40781 1
+ 40776 41083
= 41098 41099
+ 40905 5
+ 41101 1
= 41102 40906
all 41103
spec 23 40757 5729
spec 41104 40763 41105
spec 41100 40773 41106
subst 40871 40942 40876 41097 41107
subst 40871 40876 40799 40940 41108
refl 40867
law 41110
subst 40870 40866 40799 41109 41111
+ 40782 1
+ 30246 41098
= 41113 41114
+ 30266 5
+ 41116 1
= 41117 40832
all 41118
spec 23 40755 5729
spec 41119 40764 41120
spec 41115 40773 41121
subst 40795 40867 40800 41112 41122
subst 40795 40800 40769 40865 41123
+ 40765 40035
+ 40782 40041
= 41126 41113
= 40041 1
+ 26345 40754
* 18737 41129
+ 40783 40790
* 22862 41131
= 41132 1
+ 40749 40752
+ 41129 41134
+ 40785 40788
+ 41131 41136
= 41137 1
+ 40754 41134
+ 26345 41139
+ 40790 41136
+ 40783 41141
= 41142 40811
= 41141 1
+ 40754 40752
+ 40749 41145
+ 40790 40788
+ 40785 41147
= 41148 40818
+ 1 40790
= 40827 41150
spec 15 40754 5729
spec 41151 40752 41152
refl 41146
law 41154
subst 41149 41145 40771 41153 41155
+ 40790 40818
+ 40785 40827
= 41157 41158
* 127 34812
* 17 41160
+ 41161 8
+ 41161 1
+ 5 41163
= 41162 41164
all 41165
spec 34 40754 5729
spec 41166 40749 41167
spec 41159 40752 41168
subst 41144 41146 40772 41156 41169
refl 41140
law 41171
subst 41143 41139 40772 41170 41172
+ 41131 1
+ 40783 40827
= 41174 41175
* 17 1726
+ 41177 5
+ 41178 1
+ 41177 8
= 41179 41180
all 41181
spec 23 26345 5729
spec 41182 40754 41183
spec 41176 41134 41184
subst 41138 41140 40773 41173 41185
* 51 41129
* 394 41129
+ 41187 41188
* 51 41131
* 542 41131
+ 41190 41191
= 41192 1
+ 41129 41188
+ 41131 41191
= 41195 41174
= 41191 1
* 394 26345
* 394 40754
+ 41198 41199
* 542 40783
* 542 40790
+ 41201 41202
= 41203 1
+ 40749 41199
+ 40785 41202
= 41206 40818
= 41202 1
* 394 40753
* 1 41209
* 542 40789
* 5 41211
= 41212 59
= 41211 1
* 394 25118
* 5 41215
* 542 25121
* 17 41217
= 41218 70
= 41217 1
* 1726 542
* 4662 1
* 142 2347
= 41222 41223
spec 34182 394 34183
spec 41224 542 41225
* 2026 542
* 20019 549
= 41228 18285
spec 30292 127 30293
refl 41227
law 41231
subst 41229 2026 1726 41230 41232
= 1 41228
* 20019 1
* 542 1806
= 41235 41236
spec 30305 127 30306
spec 41237 542 41238
subst 41234 41227 41215 41239 41232
subst 41220 41227 41221 41233 41240
subst 41220 41221 40750 41226 41241
refl 41216
law 41243
subst 41219 41215 40750 41242 41244
* 1649 25118
spec 30318 25118 30319
* 3060 25118
* 18614 25121
* 1 25121
= 41249 41250
refl 41248
law 41252
subst 41251 3060 1649 30325 41253
= 1 41249
spec 30332 25118 30333
subst 41255 41248 41209 41256 41253
subst 41214 41248 41246 41254 41257
subst 41214 41246 41216 41247 41258
subst 41214 41216 40751 41245 41259
refl 41210
law 41261
subst 41213 41209 40751 41260 41262
* 36134 40753
* 1931 1
* 5 2347
= 41265 41266
spec 85 394 26351
spec 41267 40753 41268
* 2146 40753
* 18613 40789
* 1 40789
= 41271 41272
spec 30292 1 30293
refl 41270
law 41275
subst 41273 2146 36134 41274 41276
= 1 41271
* 18613 1
* 542 59
= 41279 41280
spec 30305 1 30306
spec 41281 40753 41282
subst 41278 41270 41199 41283 41276
subst 41208 41270 41264 41277 41284
subst 41208 41264 41210 41269 41285
subst 41208 41210 40752 41263 41286
refl 41205
law 41288
subst 41207 41199 40752 41287 41289
+ 1 41202
= 41203 41291
= 41201 1
* 394 5146
* 1 41294
* 542 3309
* 5 41296
= 41297 59
= 41296 1
* 5 2026
* 17 20019
= 41301 70
refl 41300
law 41303
subst 41302 2026 1726 41230 41304
* 1649 127
spec 30318 127 30319
* 3060 127
* 18614 142
= 41309 4567
refl 41308
law 41311
subst 41310 3060 1649 30325 41312
= 1 41309
spec 30332 127 30333
subst 41314 41308 41294 41315 41312
subst 41299 41308 41306 41313 41316
subst 41299 41306 41300 41307 41317
subst 41299 41300 40748 41305 41318
refl 41295
law 41320
subst 41298 41294 40748 41319 41321
* 36134 5146
spec 41267 5146 41268
* 2146 5146
* 18613 3309
* 1 3309
= 41326 41327
refl 41325
law 41329
subst 41328 2146 36134 41274 41330
= 1 41326
spec 41281 5146 41282
subst 41332 41325 41198 41333 41330
subst 41293 41325 41323 41331 41334
subst 41293 41323 41295 41324 41335
subst 41293 41295 40749 41322 41336
refl 41200
law 41338
subst 41292 41198 40749 41337 41339
subst 41204 41205 41134 41290 41340
* 542 40811
+ 41201 2347
= 41342 41343
spec 30460 26345 30461
spec 41344 40754 41345
subst 41197 41200 41134 41341 41346
refl 41194
law 41348
subst 41196 41188 41134 41347 41349
+ 1 41191
= 41192 41351
= 41190 1
* 51 26345
* 51 40754
+ 41354 41355
* 51 40783
* 51 40790
+ 41357 41358
= 41359 1
+ 26345 41355
+ 40783 41358
= 41362 40811
spec 56 40754 5729
refl 41361
law 41365
subst 41363 41355 40754 41364 41366
+ 1 41358
= 41359 41368
spec 56 26345 5729
refl 41356
law 41371
subst 41369 41354 26345 41370 41372
subst 41360 41361 41129 41367 41373
* 51 40811
+ 41357 55
= 41375 41376
spec 24752 26345 24753
spec 41377 40754 41378
subst 41353 41356 41129 41374 41379
refl 41189
law 41381
subst 41352 41187 41129 41380 41382
subst 41193 41194 41135 41350 41383
spec 40196 41129 40197
subst 41133 41189 41135 41384 41385
subst 41133 41135 40773 41186 41386
* 18737 40034
* 22862 40040
= 41389 40194
= 40040 1
* 1 1931
+ 64 41392
* 41393 127
* 30499 142
= 41395 1
* 41392 127
+ 26196 41397
* 30271 142
+ 26336 41399
= 41400 1
+ 26345 41397
+ 40783 41399
= 41403 40811
= 41399 1
* 1931 127
* 1 41406
* 18383 142
* 5 41408
= 41409 59
= 41408 1
* 5 30289
* 549 142
* 17 41413
= 41414 70
spec 18326 127 18327
refl 41412
law 41417
subst 41415 30289 25118 41416 41418
spec 32090 127 32091
subst 41411 41412 40753 41419 41420
refl 41407
law 41422
subst 41410 41406 40753 41421 41423
* 30271 1
* 5 32088
= 41425 41426
spec 85 1931 26351
spec 41427 127 41428
subst 41405 41407 40754 41424 41429
refl 41402
law 41431
subst 41404 41397 40754 41430 41432
+ 1 41399
= 41400 41434
refl 41398
law 41436
subst 41435 26196 26345 26353 41437
subst 41401 41402 41129 41433 41438
* 30499 1
+ 26348 41425
= 41440 41441
+ 3314 5
* 41443 1
+ 29804 59
= 41444 41445
all 41446
spec 80 64 5729
spec 41447 41392 41448
spec 41442 127 41449
subst 41396 41398 41129 41439 41450
= 40040 4567
= 30241 1
+ 5 1931
* 41454 1
= 30568 1
+ 59 41265
= 30573 1
+ 64 41265
= 30577 20609
= 30572 1
* 5 18254
= 30581 1
* 64 542
spec 26350 542 26352
= 30586 18285
refl 5606
law 41467
subst 41466 59 64 26359 41468
= 1 30586
spec 84 542 26369
subst 41470 5606 41462 41471 41468
subst 41463 5606 41464 41469 41472
subst 41463 41464 41392 41465 41473
= 30597 70
refl 41266
law 41476
subst 41475 2347 18254 18328 41477
spec 32090 1 32091
subst 41461 41266 41462 41478 41479
subst 41461 41462 41392 41474 41480
refl 41459
law 41482
subst 41460 41265 41392 41481 41483
+ 1 30572
= 30573 41485
refl 41457
law 41487
subst 41486 59 64 26359 41488
subst 41458 41459 41393 41484 41489
* 30567 1
+ 70 32088
= 41491 41492
spec 18454 1931 18455
spec 41493 1 41494
subst 41456 41457 41393 41490 41495
= 30241 64
= 27904 1
* 22862 5
= 30628 1
+ 793 18613
= 30632 1
+ 5 18613
= 30636 25
refl 41503
law 41505
subst 41504 18613 1931 18627 41506
= 30632 19162
spec 56 5 5729
refl 41501
law 41510
subst 41508 793 5 41509 41511
subst 41502 41503 41454 41507 41512
spec 40230 5 40231
subst 41500 41501 41454 41513 41514
= 27904 2220
refl 1174
law 41517
subst 41516 903 22862 24789 41518
subst 41498 41499 41454 41515 41519
refl 40033
law 41521
subst 41497 1174 41454 41520 41522
subst 41453 41455 41393 41496 41523
subst 41452 40033 41393 41524 40743
subst 41391 41394 41129 41451 41525
refl 41388
law 41527
subst 41390 40034 41129 41526 41528
* 1 40040
= 40041 41530
refl 40035
law 41532
subst 41531 593 18737 22906 41533
subst 41128 41388 41130 41529 41534
subst 41128 41130 40773 41387 41535
refl 41125
law 41537
subst 41127 40035 40773 41536 41538
+ 1 40041
= 40042 41540
= 40039 1
+ 40755 40757
* 22862 41543
+ 30246 40776
* 24669 41545
= 41546 1
+ 41543 40763
+ 41545 1
+ 30246 40901
= 41549 41550
spec 41119 40757 41120
spec 41551 40763 41552
* 51 41543
* 542 41543
+ 41554 41555
* 51 41545
* 549 41545
+ 41557 41558
= 41559 1
+ 41543 41555
+ 41545 41558
= 41562 41549
= 41558 1
+ 40762 40760
spec 41042 40760 41043
* 542 40755
* 542 40757
+ 41567 41568
* 549 30246
* 549 40776
+ 41570 41571
= 41572 1
+ 40762 41568
+ 30248 41571
= 41575 41040
= 41571 1
* 542 40756
* 1 41578
* 549 40775
* 5 41580
= 41581 59
= 41580 1
* 542 34869
* 5 41584
* 549 27603
* 17 41586
= 41587 70
= 41586 1
* 142 3543
* 394 4916
= 41591 2146
refl 41590
law 41593
subst 41592 3543 27603 27663 41594
* 4662 394
* 25377 1
* 394 3446
= 41597 41598
all 41281
spec 86 142 5729
spec 41600 542 41601
spec 41599 394 41602
* 20019 394
* 20158 542
= 41605 18254
spec 18326 142 18327
refl 41604
law 41608
subst 41606 20019 4662 41607 41609
= 1 41605
* 20158 1
* 549 2146
= 41612 41613
spec 32077 142 32078
spec 41614 394 41615
subst 41611 41604 41584 41616 41609
subst 41589 41604 41596 41610 41617
subst 41589 41596 41590 41603 41618
subst 41589 41590 40758 41595 41619
refl 41585
law 41621
subst 41588 41584 40758 41620 41622
* 1931 34869
spec 32090 34869 32091
* 18613 34869
* 5188 27603
* 1 27603
= 41627 41628
refl 41626
law 41630
subst 41629 18613 1931 18627 41631
= 1 41627
spec 32103 34869 32104
subst 41633 41626 41578 41634 41631
subst 41583 41626 41624 41632 41635
subst 41583 41624 41585 41625 41636
subst 41583 41585 40759 41623 41637
refl 41579
law 41639
subst 41582 41578 40759 41638 41640
* 18254 40756
spec 36739 40756 36740
* 2347 40756
* 5202 40775
* 1 40775
= 41645 41646
refl 41644
law 41648
subst 41647 2347 18254 18328 41649
= 1 41645
spec 30304 40756 36749
subst 41651 41644 41568 41652 41649
subst 41577 41644 41642 41650 41653
subst 41577 41642 41579 41643 41654
subst 41577 41579 40760 41641 41655
refl 41574
law 41657
subst 41576 41568 40760 41656 41658
+ 1 41571
= 41572 41660
= 41570 1
* 542 26339
* 1 41663
* 549 3304
* 5 41665
= 41666 59
= 41665 1
* 5 20019
= 30521 70
refl 41669
law 41671
subst 41670 20019 4662 41607 41672
* 1931 142
spec 32090 142 32091
* 18613 142
* 5188 394
= 41677 36134
refl 41676
law 41679
subst 41678 18613 1931 18627 41680
= 1 41677
spec 32103 142 32104
subst 41682 41676 41663 41683 41680
subst 41668 41676 41674 41681 41684
subst 41668 41674 41669 41675 41685
subst 41668 41669 40761 41673 41686
refl 41664
law 41688
subst 41667 41663 40761 41687 41689
* 18254 26339
spec 36739 26339 36740
* 2347 26339
* 5202 3304
* 1 3304
= 41694 41695
refl 41693
law 41697
subst 41696 2347 18254 18328 41698
= 1 41694
spec 30304 26339 36749
subst 41700 41693 41567 41701 41698
subst 41662 41693 41691 41699 41702
subst 41662 41691 41664 41692 41703
subst 41662 41664 40762 41690 41704
refl 41569
law 41706
subst 41661 41567 40762 41705 41707
subst 41573 41574 41565 41659 41708
* 549 40829
+ 41570 3446
= 41710 41711
spec 18346 40755 18347
spec 41712 40757 41713
subst 41564 41569 41565 41709 41714
subst 41564 41565 40763 41566 41715
refl 41561
law 41717
subst 41563 41555 40763 41716 41718
+ 1 41558
= 41559 41720
= 41557 1
* 51 40755
* 51 40757
+ 41723 41724
* 51 30246
* 51 40776
+ 41726 41727
= 41728 1
+ 40755 41724
+ 30246 41727
= 41731 40829
spec 56 40757 5729
refl 41730
law 41734
subst 41732 41724 40757 41733 41735
+ 1 41727
= 41728 41737
spec 56 40755 5729
refl 41725
law 41740
subst 41738 41723 40755 41739 41741
subst 41729 41730 41543 41736 41742
* 51 40829
+ 41726 55
= 41744 41745
spec 24752 40755 24753
spec 41746 40757 41747
subst 41722 41725 41543 41743 41748
refl 41556
law 41750
subst 41721 41554 41543 41749 41751
subst 41560 41561 41548 41719 41752
spec 40230 41543 40231
subst 41547 41556 41548 41753 41754
subst 41547 41548 40765 41553 41755
* 22862 40031
* 24669 40038
= 41758 40228
= 40038 1
* 1 1649
+ 64 41761
* 41762 142
+ 20598 31880
* 41764 394
= 41765 1
* 64 142
* 41761 142
+ 41767 41768
* 31880 394
+ 30504 41770
= 41771 1
+ 40755 41768
+ 30246 41770
= 41774 40829
= 41770 1
* 1649 142
* 1 41777
* 18367 394
* 5 41779
= 41780 59
= 41779 1
* 5 3502
* 17 3543
= 41784 70
spec 30292 142 30293
refl 41783
law 41787
subst 41785 3502 34869 41786 41788
spec 30318 142 30319
subst 41782 41783 40756 41789 41790
refl 41778
law 41792
subst 41781 41777 40756 41791 41793
* 31880 1
* 5 30316
= 41795 41796
spec 85 1649 26351
spec 41797 142 41798
subst 41776 41778 40757 41794 41799
refl 41773
law 41801
subst 41775 41768 40757 41800 41802
+ 1 41770
= 41771 41804
spec 26350 142 26352
refl 41769
law 41807
subst 41805 41767 40755 41806 41808
subst 41772 41773 41543 41803 41809
* 41764 1
+ 26348 41795
= 41811 41812
spec 41447 41761 41448
spec 41813 142 41814
subst 41766 41769 41543 41810 41815
= 40038 36134
= 40037 1
+ 1 36134
* 5 41819
* 17 41454
= 41821 1
* 5 36134
+ 59 41823
+ 69 36829
= 41825 1
+ 64 41823
+ 20598 36829
= 41828 20609
= 36829 1
* 64 394
spec 26350 394 26352
= 30234 18254
refl 1427
law 41834
subst 41833 59 64 26359 41835
= 1 30234
spec 84 394 26369
subst 41837 1427 41823 41838 41835
subst 41830 1427 41831 41836 41839
subst 41830 41831 41761 41832 41840
refl 41827
law 41842
subst 41829 41823 41761 41841 41843
+ 1 36829
= 41825 41845
refl 41824
law 41847
subst 41846 59 64 26359 41848
subst 41826 41827 41762 41844 41849
* 127 8
+ 163 268
= 41851 41852
all 41853
spec 74 5 5729
spec 41854 1 41855
spec 72 36134 41856
subst 41822 41824 41762 41850 41857
= 40037 70
= 1174 1
* 18737 1
= 41499 1
+ 55 2146
= 41501 1
+ 1 2146
= 41503 8
refl 41865
law 41867
subst 41866 2146 36134 41274 41868
= 41501 37686
refl 41863
law 41871
subst 41870 55 1 25321 41872
subst 41864 41865 41819 41869 41873
spec 40196 1 40197
subst 41862 41863 41819 41874 41875
= 1174 64
refl 39583
law 41878
subst 41877 593 18737 22906 41879
subst 41860 41861 41819 41876 41880
refl 40030
law 41882
subst 41859 39583 41819 41881 41883
subst 41818 41820 41762 41858 41884
subst 41817 40030 41762 41885 40500
subst 41760 41763 41543 41816 41886
refl 41757
law 41888
subst 41759 40031 41543 41887 41889
* 1 40038
= 40039 41891
refl 40032
law 41893
subst 41892 903 22862 24789 41894
subst 41542 41757 41544 41890 41895
subst 41542 41544 40765 41756 41896
refl 40036
law 41898
subst 41541 40032 40765 41897 41899
subst 40043 41125 40774 41539 41900
subst 40043 40774 40769 41124 41901
subst 40770 40036 40769 41902 41899
* 5 27603
* 1 41904
+ 41905 41392
+ 41761 41906
+ 64 41907
* 41908 15845
* 17 27609
* 5 41910
+ 41911 30271
+ 31880 41912
+ 20598 41913
* 41914 15823
= 41915 1
+ 26345 40755
+ 41917 40798
+ 40783 30246
+ 41919 40803
= 41920 1
+ 41919 1
= 41922 40861
spec 41182 40755 41183
spec 41923 40798 41924
subst 41921 40808 40769 40859 41925
* 64 15845
* 41907 15845
+ 41927 41928
* 20598 15823
* 41913 15823
+ 41930 41931
= 41932 1
+ 41917 41928
+ 41919 41931
= 41935 41922
= 41931 1
+ 40749 40757
+ 41938 40873
+ 40785 40776
+ 41940 40878
= 41941 1
+ 41940 1
= 41943 40927
* 127 25377
* 17 41945
+ 41946 5
+ 41947 1
+ 41946 8
= 41948 41949
all 41950
spec 23 40749 5729
spec 41951 40757 41952
spec 41944 40873 41953
subst 41942 40890 40798 40925 41954
* 41761 15845
* 41906 15845
+ 41956 41957
* 31880 15823
* 41912 15823
+ 41959 41960
= 41961 1
+ 41938 41957
+ 41940 41960
= 41964 41943
= 41960 1
+ 40752 40760
+ 41967 40947
+ 40788 40779
+ 41969 40952
= 41970 1
+ 41969 1
= 41972 40994
* 394 27687
* 127 41974
* 17 41975
+ 41976 5
+ 41977 1
+ 41976 8
= 41978 41979
all 41980
spec 23 40752 5729
spec 41981 40760 41982
spec 41973 40947 41983
subst 41971 40971 40873 40992 41984
* 41905 15845
* 41392 15845
+ 41986 41987
* 41911 15823
* 30271 15823
+ 41989 41990
= 41991 1
+ 41967 41987
+ 41969 41990
= 41994 41972
= 41990 1
* 41392 142
+ 41397 41997
+ 41399 30505
= 41999 1
+ 40754 41997
+ 40790 30505
= 42002 40827
= 30505 1
* 1 41674
= 30516 59
= 30515 1
subst 42007 41669 40761 41673 41675
refl 42005
law 42009
subst 42006 41674 40761 42008 42010
spec 41427 142 41428
subst 42004 42005 40762 42011 42012
refl 42001
law 42014
subst 42003 41997 40762 42013 42015
+ 1 30505
= 41999 42017
refl 41998
law 42019
subst 42018 41397 40754 41430 42020
subst 42000 42001 40947 42016 42021
* 30271 143
+ 41399 41425
= 42023 42024
* 30273 8
* 30273 5
+ 42027 30537
= 42026 42028
all 42029
spec 74 41392 5729
spec 42030 127 42031
spec 42025 142 42032
subst 41996 41998 40947 42022 42033
refl 41993
law 42035
subst 41995 41987 40947 42034 42036
+ 1 41990
= 41991 42038
= 41989 1
* 41905 127
* 41905 142
+ 42041 42042
* 41911 142
* 41911 394
+ 42044 42045
= 42046 1
+ 40752 42042
+ 40788 42045
= 42049 40825
= 42045 1
* 41904 142
* 1 42052
* 41910 394
* 5 42054
= 42055 59
= 42054 1
* 27603 142
* 5 42058
* 27609 394
* 17 42060
= 42061 70
= 42060 1
* 394 4662
* 542 25377
= 42065 1
* 34869 542
* 27603 1
* 394 2347
= 42068 42069
spec 41600 394 41601
spec 42070 542 42071
* 3502 542
* 3543 549
= 42074 18285
refl 42073
law 42076
subst 42075 3502 34869 41786 42077
= 1 42074
* 3543 1
* 542 2146
= 42080 42081
spec 30305 142 30306
spec 42082 542 42083
subst 42079 42073 42064 42084 42077
subst 42066 42073 42067 42078 42085
subst 42066 42067 40758 42072 42086
* 394 20019
* 542 20158
= 42089 2347
refl 42088
law 42091
subst 42090 20019 4662 41607 42092
* 27609 1
* 542 3446
= 42094 42095
spec 30305 542 30306
spec 42096 142 42097
subst 42063 42088 42064 42093 42098
subst 42063 42064 40758 42087 42099
refl 42059
law 42101
subst 42062 42058 40758 42100 42102
* 41910 1
* 17 42094
= 42104 42105
spec 26367 27603 26368
spec 42106 142 42107
subst 42057 42059 40759 42103 42108
refl 42053
law 42110
subst 42056 42052 40759 42109 42111
* 41911 1
* 5 42104
= 42113 42114
spec 85 41904 26351
spec 42115 142 42116
subst 42051 42053 40760 42112 42117
refl 42048
law 42119
subst 42050 42042 40760 42118 42120
+ 1 42045
= 42046 42122
= 42044 1
* 41904 127
* 1 42125
* 41910 142
* 5 42127
= 42128 59
= 42127 1
* 27603 127
* 5 42131
* 27609 142
* 17 42133
= 42134 70
= 42133 1
* 394 30289
* 542 41413
= 42138 2347
refl 42137
law 42140
subst 42139 30289 25118 41416 42141
spec 42096 127 42097
subst 42136 42137 41215 42142 42143
subst 42136 41215 40750 41242 42144
refl 42132
law 42146
subst 42135 42131 40750 42145 42147
spec 42106 127 42107
subst 42130 42132 40751 42148 42149
refl 42126
law 42151
subst 42129 42125 40751 42150 42152
spec 42115 127 42116
subst 42124 42126 40752 42153 42154
refl 42043
law 42156
subst 42123 42041 40752 42155 42157
subst 42047 42048 41967 42121 42158
* 41911 143
+ 42044 42113
= 42160 42161
* 127 27687
* 17 42163
* 42164 8
* 42164 5
* 42164 1
+ 42166 42167
= 42165 42168
all 42169
spec 74 41905 5729
spec 42170 127 42171
spec 42162 142 42172
subst 42040 42043 41967 42159 42173
refl 41988
law 42175
subst 42039 41986 41967 42174 42176
subst 41992 41993 41968 42037 42177
* 41912 1
+ 42113 41425
= 42179 42180
+ 42164 5
* 42182 1
+ 42167 59
= 42183 42184
all 42185
spec 80 41905 5729
spec 42186 41392 42187
spec 42181 15845 42188
subst 41966 41988 41968 42178 42189
subst 41966 41968 40873 41985 42190
refl 41963
law 42192
subst 41965 41957 40873 42191 42193
+ 1 41960
= 41961 42195
= 41959 1
* 41761 127
+ 42198 41768
* 31880 142
+ 42200 41770
= 42201 1
+ 40749 41768
+ 40785 41770
= 42204 40818
refl 42203
law 42206
subst 42205 41768 40757 41800 42207
= 42201 41804
= 42200 1
* 1 41306
* 18367 142
* 5 42212
= 42213 59
= 42212 1
subst 42215 41300 40748 41305 41307
refl 42211
law 42217
subst 42214 41306 40748 42216 42218
spec 41797 127 41798
subst 42210 42211 40749 42219 42220
refl 42199
law 42222
subst 42209 42198 40749 42221 42223
subst 42202 42203 41938 42208 42224
* 31880 143
+ 42200 41795
= 42226 42227
* 31887 8
* 31887 5
* 31887 1
+ 42230 42231
= 42229 42232
all 42233
spec 74 41761 5729
spec 42234 127 42235
spec 42228 142 42236
subst 42197 42199 41938 42225 42237
refl 41958
law 42239
subst 42196 41956 41938 42238 42240
subst 41962 41963 41939 42194 42241
* 41913 1
+ 41795 42179
= 42243 42244
+ 31887 5
* 42246 1
+ 42231 59
= 42247 42248
all 42249
spec 80 41761 5729
spec 42250 41906 42251
spec 42245 15845 42252
subst 41937 41958 41939 42242 42253
subst 41937 41939 40798 41955 42254
refl 41934
law 42256
subst 41936 41928 40798 42255 42257
+ 1 41931
= 41932 42259
= 41930 1
+ 26196 41767
+ 26336 30504
= 42263 1
+ 26345 41767
+ 40783 30504
= 42266 40811
refl 42265
law 42268
subst 42267 41767 40755 41806 42269
+ 1 30504
= 42263 42271
refl 42262
law 42273
subst 42272 26196 26345 26353 42274
subst 42264 42265 41917 42270 42275
* 20598 143
+ 26336 26348
= 42277 42278
* 3314 8
+ 29821 29804
= 42280 42281
all 42282
spec 74 64 5729
spec 42283 127 42284
spec 42279 142 42285
subst 42261 42262 41917 42276 42286
refl 41929
law 42288
subst 42260 41927 41917 42287 42289
subst 41933 41934 41918 42258 42290
* 41914 1
+ 26348 42243
= 42292 42293
spec 41447 41907 41448
spec 42294 15845 42295
subst 41916 41929 41918 42291 42296
subst 41916 41918 40769 41926 42297
* 41908 1598
* 41914 2758
= 42300 42292
refl 42299
law 42302
subst 42301 1598 15845 15949 42303
* 1 2758
= 40028 42305
= 40027 1
* 41454 41819
* 30567 41454
= 42309 1
+ 41762 41906
+ 41764 1
+ 31880 1
+ 20598 42313
= 42312 42314
+ 41443 1
+ 3314 8
= 42316 42317
all 42318
spec 23 64 5729
spec 42319 41761 42320
spec 42315 41906 42321
* 1931 41819
+ 41820 42323
* 18383 41454
+ 41821 42325
= 42326 1
+ 41762 42323
+ 41764 42325
= 42329 42312
= 42325 1
+ 41392 41905
+ 30271 1
+ 1 30271
= 42333 42334
spec 15 41392 5729
spec 42335 41905 42336
* 1931 36134
+ 41265 42338
* 18383 1931
+ 30572 42340
= 42341 1
+ 41392 42338
+ 30271 42340
= 42344 42333
= 42340 1
* 5 41628
* 5 27609
* 17 42348
= 42349 1
* 64 27603
spec 26350 27603 26352
* 59 27603
* 69 27609
* 1 27609
= 42354 42355
refl 42353
law 42357
subst 42356 59 64 26359 42358
= 1 42354
spec 84 27603 26369
subst 42360 42353 42347 42361 42358
subst 42350 42353 42351 42359 42362
subst 42350 42351 41905 42352 42363
* 542 36134
* 5 42365
* 549 1931
* 17 42367
= 42368 70
= 42367 1
* 1 3543
* 5 4916
= 42372 59
refl 42371
law 42374
subst 42373 3543 27603 27663 42375
* 18254 394
spec 36739 394 36740
* 2347 394
* 5202 542
= 42380 18254
refl 42379
law 42382
subst 42381 2347 18254 18328 42383
= 1 42380
spec 30304 394 36749
subst 42385 42379 42365 42386 42383
subst 42370 42379 42377 42384 42387
subst 42370 42377 42371 42378 42388
subst 42370 42371 41628 42376 42389
refl 42366
law 42391
subst 42369 42365 41628 42390 42392
spec 32090 36134 32091
subst 42346 42366 42347 42393 42394
subst 42346 42347 41905 42364 42395
refl 42343
law 42397
subst 42345 42338 41905 42396 42398
+ 1 42340
= 42341 42400
refl 42339
law 42402
subst 42401 41265 41392 41481 42403
subst 42342 42343 42332 42399 42404
* 18383 8
+ 30572 32088
= 42406 42407
* 19848 8
* 19848 5
+ 42410 30528
= 42409 42411
all 42412
spec 74 1931 5729
spec 42413 1 42414
spec 42408 36134 42415
subst 42331 42339 42332 42405 42416
subst 42331 42332 41906 42337 42417
refl 42328
law 42419
subst 42330 42323 41906 42418 42420
+ 1 42325
= 42326 42422
refl 42324
law 42424
subst 42423 41820 41762 41858 42425
subst 42327 42328 42311 42421 42426
spec 41493 41819 41494
subst 42310 42324 42311 42427 42428
subst 42310 42311 41908 42322 42429
* 41454 39583
* 30567 1174
= 42432 41491
refl 42431
law 42434
subst 42433 39583 41819 41881 42435
* 1 1174
= 40027 42437
refl 39584
law 42439
subst 42438 1174 41454 41520 42440
subst 42307 42431 42308 42436 42441
subst 42307 42308 41908 42430 42442
refl 39585
law 42444
subst 42306 39584 41908 42443 42445
subst 40029 42299 41909 42304 42446
subst 40029 41909 40769 42298 42447
subst 40029 40769 40036 41903 42448
subst 40029 40036 27904 40747 42449
mp 39586 40026 42450
mp 39582 5729 42451
intro 42452
gen 42453
mp 10992 10993 42454
intro 42455
dne 42456
mp 39551 5729 42457
intro 42458
gen 42459
mp 10992 10993 42460
intro 42461
dne 42462
mp 39520 5729 42463
intro 42464
gen 42465
mp 10992 10993 42466
intro 42467
dne 42468
intro 42469
intro 42470
intro 42471
gen 42472
gen 42473
gen 42474
gen 42475
gen 42476
mp 2796 39495 42477
intro 42478
mp 2490 5729 36226
= 184 17
imp 42481 89
all 42482
imp 42483 89
spec 196 5 5729
imp 123 5998
imp 7887 42486
all 42487
spec 140 6 5729
spec 42488 1 42489
spec 27786 5 42490
mp 201 42491 5729
mp 219 42492 5729
mp 42484 42485 42493
intro 42494
dne 42495
intro 42496
mp 2542 42480 42497
intro 42498
intro 42499
gen 42500
gen 42501
mp 2548 42479 42502
intro 42503
imp 1974 259
all 42505
imp 2486 42506
all 42507
imp 1960 259
all 42509
ind 2486
imp 811 1708
all 42512
all 42513
imp 42514 961
imp 42515 89
imp 42516 89
imp 807 42517
imp 42518 89
imp 42519 89
all 42520
imp 42521 89
imp 42522 89
all 42523
imp 42524 89
imp 42525 769
spec 1962 5 5729
spec 42526 1 42527
mp 1960 42528 5729
subst 779 1 51 42529 6270
spec 107 51 5729
subst 259 51 1 42530 42531
intro 42532
gen 42533
mp 42510 42511 42534
= 5 4567
imp 42536 89
imp 2453 42537
imp 42538 89
imp 42539 89
all 42540
imp 42541 89
imp 5145 42542
imp 907 1779
all 42544
all 42545
imp 42546 987
imp 42547 89
imp 42548 89
imp 807 42549
imp 42550 89
imp 42551 89
all 42552
imp 42553 89
imp 42554 89
all 42555
imp 42556 89
= 5 36134
imp 42558 89
imp 2143 42559
imp 42560 89
imp 42561 89
all 42562
imp 42563 89
imp 42557 42564
all 42565
spec 1985 17 5729
spec 42566 5 42567
spec 42543 1 42568
mp 1974 42569 5729
mp 1976 5729 5729
intro 42571
intro 42572
mp 1978 5729 42573
intro 42574
dne 42575
subst 1835 5 1975 42576 8484
spec 266 1 5729
spec 265 127 42578
imp 2453 259
spec 42580 1 5729
mp 1878 5729 5729
intro 42582
intro 42583
mp 1978 5729 42584
intro 42585
dne 42586
mp 1878 42581 42587
mp 259 42579 42588
mp 389 42589 5729
subst 259 1975 5 42577 42590
mp 255 5729 42591
intro 42592
gen 42593
mp 1981 42570 42594
intro 42595
dne 42596
intro 42597
gen 42598
intro 42599
gen 42600
mp 42508 42535 42601
intro 42602
gen 42603
mp 2489 42504 42604
intro 42605
imp 811 1864
all 42607
all 42608
imp 42609 961
imp 42610 89
imp 42611 89
imp 807 42612
imp 42613 89
imp 42614 89
all 42615
imp 42616 89
imp 42617 89
all 42618
imp 42619 89
imp 42620 769
spec 1962 17 5729
spec 42621 1 42622
imp 541 1864
all 42624
all 42625
= 592 6416
imp 42627 89
all 42628
imp 42629 89
+ 6421 142
= 17 42631
imp 42632 89
all 42633
imp 42634 89
imp 42635 89
imp 42630 42636
imp 42637 89
imp 42638 89
imp 42626 42639
imp 42640 89
imp 42641 89
imp 807 42642
imp 42643 89
imp 42644 89
all 42645
imp 42646 89
imp 42647 89
all 42648
imp 42649 89
subst 42650 5 0 28579 5729
mp 42525 42623 42651
subst 779 1 51 42652 6270
spec 97 127 5729
subst 398 51 1 42653 42654
mp 527 5729 42655
intro 42656
spec 36370 1 5729
imp 2178 3440
imp 42659 89
imp 42660 89
all 42661
imp 42662 89
imp 3401 2232
imp 2113 42664
imp 42665 89
imp 42663 42666
imp 42667 89
imp 42668 89
imp 3408 42669
imp 42670 89
imp 42671 89
imp 4140 42672
imp 42673 89
imp 2453 2380
imp 42674 42675
imp 4251 25657
imp 42677 89
imp 42678 89
all 42679
imp 42680 89
imp 6594 28756
imp 2345 42682
imp 42683 89
imp 42681 42684
imp 42685 89
imp 42686 89
imp 21861 42687
imp 42688 89
imp 42689 89
imp 4236 42690
imp 42691 89
imp 2178 3604
imp 42692 42693
all 42694
= 2220 720
imp 42696 89
imp 3477 42697
imp 42698 89
imp 42699 89
all 42700
imp 42701 89
imp 6647 3451
imp 3388 42703
imp 42704 89
imp 42702 42705
imp 42706 89
imp 42707 89
imp 6639 42708
imp 42709 89
imp 42710 89
imp 3463 42711
imp 42712 89
imp 2379 6587
imp 42713 42714
all 42715
all 42716
imp 5650 2222
imp 42718 89
imp 42719 89
all 42720
imp 42721 89
imp 1890 25667
imp 5533 42723
imp 42724 89
imp 42722 42725
imp 42726 89
imp 42727 89
imp 2205 42728
imp 42729 89
imp 42730 89
imp 5636 42731
imp 42732 89
imp 3639 1794
imp 42733 42734
all 42735
all 42736
all 42737
spec 2249 127 5729
spec 42738 142 42739
spec 42717 17 42740
spec 42695 1 42741
spec 42676 5 42742
mp 2469 42743 5729
mp 1997 42744 5729
mp 524 42658 42745
intro 42746
mp 36372 5729 42747
intro 42748
gen 42749
mp 2471 28707 42750
intro 42751
dne 42752
mp 527 5729 42753
intro 42754
mp 2474 42657 42755
intro 42756
dne 42757
intro 42758
intro 42759
gen 42760
gen 42761
gen 42762
gen 42763
mp 2484 42606 42764
intro 42765
imp 29949 259
all 42767
imp 42768 446
spec 2427 5 5729
spec 42769 1 42770
imp 4122 207
spec 42772 1 5729
mp 1915 42773 5729
mp 206 42774 36174
intro 42775
mp 9621 36173 42776
intro 42777
gen 42778
mp 2425 42771 42779
intro 42780
gen 42781
gen 42782
mp 2433 42766 42783
intro 42784
imp 29949 89
all 42786
imp 42787 89
spec 1919 5 5729
spec 42788 1 42789
imp 4122 259
spec 42791 1 5729
mp 1915 42792 5729
mp 259 27830 42793
imp 4122 206
imp 34620 89
imp 527 89
imp 6347 206
all 42798
imp 42797 42799
spec 2422 17 5729
spec 42800 5 42801
mp 42796 42802 5729
spec 42795 1 42803
mp 1915 42804 5729
subst 779 1 0 42805 6270
mp 9620 42794 42806
mp 89 5729 42807
intro 42808
gen 42809
mp 1917 42790 42810
intro 42811
dne 42812
intro 42813
dne 42814
intro 42815
gen 42816
gen 42817
mp 2428 42785 42818
intro 42819
mp 1914 5729 29085
intro 42821
dne 42822
mp 1911 42823 5729
mp 206 5729 42824
intro 42825
imp 4117 206
imp 3791 206
all 42828
imp 1895 42829
spec 2416 5 5729
spec 42830 17 42831
mp 42796 42832 5729
spec 42827 1 42833
mp 1909 42834 29974
mp 206 5729 42835
intro 42836
mp 1911 42826 42837
intro 42838
dne 42839
intro 42840
gen 42841
intro 42842
gen 42843
gen 42844
mp 2423 42820 42845
intro 42846
imp 1760 2269
imp 1762 2269
imp 811 1779
all 42850
all 42851
imp 42852 961
imp 42853 89
imp 42854 89
imp 807 42855
imp 42856 89
imp 42857 89
all 42858
imp 42859 89
imp 42860 89
all 42861
imp 42862 89
= 1975 127
imp 42864 89
imp 42863 42865
imp 42866 89
imp 42867 89
all 42868
imp 42869 89
imp 3118 89
imp 1805 42871
imp 1804 42872
imp 42873 89
imp 42870 42874
imp 42875 89
imp 42876 89
imp 42849 42877
imp 42878 89
imp 42879 89
imp 42848 42880
imp 42881 89
imp 2203 2269
imp 1847 2269
imp 811 2129
all 42885
all 42886
imp 42887 961
imp 42888 89
imp 42889 89
imp 807 42890
imp 42891 89
imp 42892 89
all 42893
imp 42894 89
imp 42895 89
all 42896
imp 42897 89
imp 42898 1880
imp 42899 89
imp 42900 89
all 42901
imp 42902 89
imp 42903 4068
imp 42904 89
imp 42905 89
imp 42884 42906
imp 42907 89
imp 42908 89
imp 42883 42909
imp 42910 89
imp 42911 1762
imp 2243 42912
imp 4698 35759
imp 28790 42914
all 42915
all 42916
all 38066
all 42918
imp 6831 2336
imp 42920 89
imp 42921 89
all 42922
imp 42923 89
imp 2346 25716
imp 6497 42925
imp 42926 89
imp 42924 42927
imp 42928 89
imp 42929 89
imp 2304 42930
imp 42931 89
imp 42932 89
imp 6817 42933
imp 42934 89
imp 28088 2403
imp 42935 42936
all 42937
all 42938
all 42939
all 42940
spec 2410 127 5729
spec 42941 17 42942
spec 42919 5 42943
spec 42917 1 42944
spec 2406 0 42945
spec 42913 17 42946
mp 1822 42947 5729
mp 42848 5729 36226
mp 42849 5729 36226
imp 42609 835
imp 42951 89
imp 42952 89
imp 807 42953
imp 42954 89
imp 42955 89
all 42956
imp 42957 89
imp 42958 89
all 42959
imp 42960 89
= 30631 17
imp 42962 89
imp 42961 42963
imp 42964 89
spec 42868 51 5729
spec 1678 127 5729
mp 42961 5729 42967
mp 42962 42968 30644
intro 42969
mp 42965 42966 42970
intro 42971
mp 42870 5729 42972
mp 42873 42973 37998
intro 42974
mp 42876 42950 42975
intro 42976
mp 42879 42949 42977
intro 42978
mp 42882 42948 42979
mp 1360 5729 42980
intro 42981
gen 42982
mp 1824 5729 42983
intro 42984
dne 42985
intro 42986
gen 42987
intro 42988
gen 42989
gen 42990
mp 2417 42847 42991
intro 42992
imp 2302 89
imp 30171 6388
imp 6387 42995
spec 229 127 5729
spec 42996 5 42997
imp 2334 3294
all 42999
imp 43000 2184
imp 2184 43000
imp 43002 89
imp 43001 43003
imp 2379 2380
all 43005
imp 3477 3604
all 43007
imp 4835 3672
all 43009
imp 43010 19623
imp 19623 43010
imp 43012 89
imp 43011 43013
imp 43014 89
imp 3487 43015
imp 43008 43016
imp 3401 43017
imp 3388 43018
imp 5524 6587
all 43020
imp 26416 3392
all 43022
imp 43023 13577
imp 13577 43023
imp 43025 89
imp 43024 43026
imp 43027 89
imp 5539 43028
imp 43021 43029
imp 6594 43030
imp 5533 43031
all 43032
imp 6870 1794
all 43034
imp 23022 527
all 43036
imp 43037 15616
imp 15616 43037
imp 43039 89
imp 43038 43040
imp 43041 89
imp 6503 43042
imp 43035 43043
imp 1805 43044
imp 6497 43045
all 43046
all 43047
imp 6933 1794
all 43049
imp 15501 527
all 43051
imp 43052 2184
imp 2184 43052
imp 43054 89
imp 43053 43055
imp 43056 89
imp 6600 43057
imp 43050 43058
imp 1805 43059
imp 5303 43060
all 43061
all 43062
all 43063
spec 2197 394 5729
spec 43064 127 43065
spec 43048 142 43066
spec 43033 5 43067
spec 43019 1 43068
imp 15620 89
imp 43070 19934
spec 589 394 5729
spec 43071 51 43072
mp 42994 43073 5729
mp 2345 43069 43074
mp 2346 43075 5729
imp 3621 43008
imp 25159 43021
all 43078
imp 6870 1795
imp 43080 89
imp 43081 89
all 43082
imp 43083 89
imp 1805 6503
imp 6497 43085
imp 43086 89
imp 43084 43087
imp 43088 89
imp 43089 89
imp 1763 43090
imp 43091 89
imp 43092 89
imp 6856 43093
imp 43094 89
imp 43095 43035
all 43096
all 43097
spec 2255 394 5729
spec 43098 142 43099
spec 43079 5 43100
spec 43077 1 43101
mp 2402 43102 5729
mp 43006 43076 43103
imp 3621 3612
imp 25159 25150
all 43106
imp 43095 43086
all 43108
all 43109
spec 2260 394 5729
spec 43110 142 43111
spec 43107 5 43112
spec 43105 1 43113
mp 2402 43114 5729
mp 2345 43115 43074
mp 2346 43116 5729
mp 2391 43104 43117
mp 43001 5729 5729
intro 43119
intro 43120
mp 43004 43118 43121
intro 43122
dne 43123
imp 38039 43010
imp 5524 3392
all 43126
imp 25159 43127
all 43128
imp 6870 527
all 43130
imp 43095 43131
all 43132
all 43133
spec 2267 394 5729
spec 43134 142 43135
spec 43129 127 43136
spec 43125 17 43137
mp 2363 43138 5729
mp 43000 43124 43139
mp 2184 42998 43140
imp 2379 3294
all 43142
imp 43143 7892
imp 7892 43143
imp 43145 89
imp 43144 43146
imp 2334 2335
all 43148
imp 4835 3604
all 43150
imp 3477 3672
all 43152
imp 43153 35962
imp 35962 43153
imp 43155 89
imp 43154 43156
imp 43157 89
imp 3487 43158
imp 43151 43159
imp 3401 43160
imp 3388 43161
imp 25376 3392
all 43163
imp 43164 2184
imp 2184 43164
imp 43166 89
imp 43165 43167
imp 43168 89
imp 5539 43169
imp 43021 43170
imp 6594 43171
imp 5533 43172
all 43173
imp 21163 527
all 43175
imp 43176 37495
imp 37495 43176
imp 43178 89
imp 43177 43179
imp 43180 89
imp 6503 43181
imp 43035 43182
imp 1805 43183
imp 6497 43184
all 43185
all 43186
spec 43064 5 43065
spec 43187 142 43188
spec 43174 127 43189
spec 43162 17 43190
mp 2345 43191 43074
mp 2346 43192 5729
imp 38039 43151
spec 43079 127 43100
spec 43194 17 43195
mp 2363 43196 5729
mp 43149 43193 43197
imp 38039 3612
spec 43107 127 43112
spec 43199 17 43200
mp 2363 43201 5729
mp 2345 43202 43074
mp 2346 43203 5729
mp 2352 43198 43204
mp 43144 5729 5729
intro 43206
intro 43207
mp 43147 43205 43208
intro 43209
dne 43210
imp 3621 43153
spec 43129 5 43136
spec 43212 1 43213
mp 2402 43214 5729
mp 43143 43211 43215
mp 7892 43141 43216
mp 2403 5729 43217
intro 43218
imp 2379 2272
imp 43220 89
imp 43221 89
all 43222
imp 43223 89
imp 2278 2391
imp 2345 43225
imp 43226 89
imp 43224 43227
imp 43228 89
imp 43229 89
imp 2270 43230
imp 43231 89
imp 43232 89
imp 2364 43233
imp 43234 89
imp 2269 1762
imp 3477 2272
imp 43237 89
imp 43238 89
all 43239
imp 43240 89
imp 2278 3487
imp 3388 43242
imp 43243 89
imp 43241 43244
imp 43245 89
imp 43246 89
imp 43236 43247
imp 43248 89
imp 43249 89
imp 3463 43250
imp 43251 89
imp 43252 1762
imp 5524 2272
imp 43254 89
imp 43255 89
all 43256
imp 43257 89
imp 2278 5539
imp 5533 43259
imp 43260 89
imp 43258 43261
imp 43262 89
imp 43263 89
imp 2270 43264
imp 43265 89
imp 43266 89
imp 5510 43267
imp 43268 89
imp 43269 1360
all 43270
spec 2292 394 5729
spec 43271 5 43272
spec 43253 1 43273
imp 206 1762
= 2220 5
imp 43276 89
imp 3477 43277
imp 43278 89
imp 43279 89
all 43280
imp 43281 89
imp 207 3451
imp 3388 43283
imp 43284 89
imp 43282 43285
imp 43286 89
imp 43287 89
imp 43275 43288
imp 43289 89
imp 43290 89
imp 3463 43291
imp 43292 89
subst 43293 142 0 5729 5729
mp 43235 43274 43294
subst 1835 5 0 43295 8484
imp 2269 1847
imp 35037 89
imp 2334 43298
imp 43299 89
imp 43300 89
all 43301
imp 43302 89
imp 2278 2352
imp 2345 43304
imp 43305 89
imp 43303 43306
imp 43307 89
imp 43308 89
imp 43297 43309
imp 43310 89
imp 43311 89
imp 2303 43312
imp 43313 89
imp 2269 1082
imp 4835 2272
imp 43316 89
imp 43317 89
all 43318
imp 43319 89
imp 43320 43244
imp 43321 89
imp 43322 89
imp 43315 43323
imp 43324 89
imp 43325 89
imp 4821 43326
imp 43327 89
imp 43328 1082
spec 43271 127 43272
spec 43329 17 43330
imp 206 1082
= 4567 5
imp 43333 89
imp 4835 43334
imp 43335 89
imp 43336 89
all 43337
imp 43338 89
imp 207 26085
imp 3388 43340
imp 43341 89
imp 43339 43342
imp 43343 89
imp 43344 89
imp 43332 43345
imp 43346 89
imp 43347 89
imp 4821 43348
imp 43349 89
subst 43350 142 0 5729 5729
mp 43314 43331 43351
subst 6388 0 5 43296 43352
mp 2403 5729 43353
intro 43354
mp 2346 43219 43355
intro 43356
dne 43357
mp 2403 5729 43358
intro 43359
imp 3621 3463
imp 25159 5510
all 43362
imp 43095 6856
all 43364
all 43365
spec 2297 394 5729
spec 43366 142 43367
spec 43363 5 43368
spec 43361 1 43369
mp 2402 43370 5729
mp 2302 43371 5729
subst 1835 5 0 43372 8484
imp 38039 4821
spec 43363 127 43368
spec 43374 17 43375
mp 2363 43376 5729
mp 2302 43377 5729
subst 6388 0 5 43373 43378
mp 2403 5729 43379
intro 43380
mp 42994 43360 43381
intro 43382
dne 43383
intro 43384
intro 43385
gen 43386
gen 43387
gen 43388
gen 43389
gen 43390
gen 43391
mp 2411 42993 43392
intro 43393
mp 1760 5729 5729
intro 43395
mp 1813 5729 5729
intro 43397
intro 43398
mp 1815 5729 43399
intro 43400
dne 43401
mp 1813 43396 43402
intro 43403
mp 1800 5729 5729
intro 43405
intro 43406
mp 1815 5729 43407
intro 43408
dne 43409
mp 1800 43404 43410
intro 43411
mp 1816 5729 5729
intro 43413
intro 43414
mp 1818 5729 43415
intro 43416
dne 43417
mp 1816 43412 43418
intro 43419
mp 1763 5729 5729
intro 43421
intro 43422
mp 1818 5729 43423
intro 43424
dne 43425
mp 1763 43420 43426
intro 43427
mp 1819 5729 5729
intro 43429
intro 43430
mp 1821 5729 43431
intro 43432
dne 43433
mp 1819 43428 43434
intro 43435
mp 1761 5729 5729
intro 43437
intro 43438
mp 1821 5729 43439
intro 43440
dne 43441
mp 1761 43436 43442
intro 43443
mp 1822 43444 5729
intro 43445
intro 43446
gen 43447
gen 43448
gen 43449
gen 43450
mp 2298 43394 43451
intro 43452
mp 2269 5729 26154
intro 43454
mp 2280 5729 5729
intro 43456
intro 43457
mp 2282 5729 43458
intro 43459
dne 43460
mp 2280 43455 43461
intro 43462
mp 2277 5729 5729
intro 43464
intro 43465
mp 2282 5729 43466
intro 43467
dne 43468
mp 2277 43463 43469
intro 43470
mp 2283 5729 5729
intro 43472
intro 43473
mp 2285 5729 43474
intro 43475
dne 43476
mp 2283 43471 43477
intro 43478
mp 2270 5729 5729
intro 43480
intro 43481
mp 2285 5729 43482
intro 43483
dne 43484
mp 2270 43479 43485
intro 43486
mp 2286 5729 5729
intro 43488
intro 43489
mp 2288 5729 43490
intro 43491
dne 43492
mp 2286 43487 43493
intro 43494
mp 1846 5729 5729
intro 43496
intro 43497
mp 2288 5729 43498
intro 43499
dne 43500
mp 1846 43495 43501
intro 43502
mp 2289 43503 5729
intro 43504
gen 43505
gen 43506
gen 43507
mp 2293 43453 43508
intro 43509
spec 525 5 5729
imp 2219 2221
imp 2363 43512
imp 4835 3440
imp 43514 89
imp 43515 89
all 43516
imp 43517 89
imp 43518 3454
imp 43519 89
imp 43520 89
imp 26382 43521
imp 43522 89
imp 43523 89
imp 4821 43524
imp 43525 89
imp 2334 2380
imp 43526 43527
all 43528
imp 3639 3604
imp 25678 43530
all 43531
all 43532
imp 6488 2222
imp 43534 89
imp 43535 89
all 43536
imp 43537 89
= 6498 17
imp 43539 89
all 43540
imp 43541 89
imp 43542 89
imp 1890 43543
imp 6497 43544
imp 43545 89
imp 43538 43546
imp 43547 89
imp 43548 89
imp 2205 43549
imp 43550 89
imp 43551 89
imp 6458 43552
imp 43553 89
imp 5524 1794
imp 43554 43555
all 43556
all 43557
all 43558
spec 2249 142 5729
spec 43559 127 43560
spec 43533 17 43561
spec 43529 5 43562
spec 43513 1 43563
mp 2243 43564 5729
mp 1793 43565 5729
mp 1794 43511 43566
intro 43567
intro 43568
gen 43569
intro 43570
gen 43571
gen 43572
gen 43573
gen 43574
mp 2268 43510 43575
intro 43576
mp 1805 29913 5729
intro 43578
mp 1813 43579 43402
intro 43580
mp 1800 43581 43410
intro 43582
mp 1816 43583 43418
intro 43584
mp 1763 43585 43426
intro 43586
mp 1819 43587 43434
intro 43588
mp 1761 43589 43442
intro 43590
mp 1822 43591 5729
intro 43592
intro 43593
intro 43594
gen 43595
gen 43596
gen 43597
gen 43598
mp 2261 43577 43599
intro 43600
intro 43566
gen 43602
intro 43603
gen 43604
gen 43605
gen 43606
gen 43607
mp 2256 43601 43608
intro 43609
= 20598 142
imp 2208 2080
imp 43612 89
imp 43613 89
imp 807 43614
imp 43615 89
imp 43616 89
all 43617
imp 43618 89
imp 43619 89
all 43620
imp 43621 89
imp 2323 1612
imp 43623 89
imp 43624 89
imp 807 43625
imp 43626 89
imp 43627 89
all 43628
imp 43629 89
imp 43630 89
all 43631
imp 43632 89
imp 2334 119
imp 43633 43634
imp 4824 1292
imp 43636 89
imp 43637 89
imp 807 43638
imp 43639 89
imp 43640 89
all 43641
imp 43642 89
imp 43643 89
all 43644
imp 43645 89
imp 4835 119
imp 43646 43647
all 43648
imp 5513 1059
imp 43650 89
imp 43651 89
imp 807 43652
imp 43653 89
imp 43654 89
all 43655
imp 43656 89
imp 43657 89
all 43658
imp 43659 89
imp 5524 119
imp 43660 43661
all 43662
all 43663
spec 2002 394 5729
spec 43664 127 43665
spec 43649 1 43666
spec 43635 5 43667
mp 2219 43668 5729
mp 43622 43669 5729
subst 2335 1 5 43670 5729
intro 43671
mp 2221 5729 5729
intro 43673
intro 43674
mp 2223 5729 43675
intro 43676
dne 43677
mp 2221 43672 43678
intro 43679
mp 2219 5729 5729
intro 43681
intro 43682
mp 2223 5729 43683
intro 43684
dne 43685
mp 2219 43680 43686
intro 43687
mp 2224 43688 5729
mp 43611 5729 43689
intro 43690
gen 43691
mp 2226 5729 43692
intro 43693
dne 43694
intro 43695
mp 2234 5729 5729
intro 43697
intro 43698
mp 2236 5729 43699
intro 43700
dne 43701
mp 2234 43696 43702
intro 43703
mp 2227 5729 5729
intro 43705
intro 43706
mp 2236 5729 43707
intro 43708
dne 43709
mp 2227 43704 43710
intro 43711
mp 2237 5729 5729
intro 43713
intro 43714
mp 2239 5729 43715
intro 43716
dne 43717
mp 2237 43712 43718
intro 43719
mp 2205 5729 5729
intro 43721
intro 43722
mp 2239 5729 43723
intro 43724
dne 43725
mp 2205 43720 43726
intro 43727
mp 2240 5729 5729
intro 43729
intro 43730
mp 2242 5729 43731
intro 43732
dne 43733
mp 2240 43728 43734
intro 43735
mp 2204 5729 5729
intro 43737
intro 43738
mp 2242 5729 43739
intro 43740
dne 43741
mp 2204 43736 43742
intro 43743
mp 2243 43744 5729
intro 43745
intro 43746
gen 43747
gen 43748
gen 43749
gen 43750
gen 43751
mp 2250 43610 43752
intro 43753
imp 2143 89
all 43755
imp 713 2320
all 43757
all 43758
imp 43759 891
imp 43760 89
imp 43761 89
imp 807 43762
imp 43763 89
imp 43764 89
all 43765
imp 43766 89
imp 43767 89
all 43768
imp 43769 89
imp 43770 89
all 43771
imp 43772 89
spec 1924 142 5729
spec 43773 5 43774
imp 4251 89
all 43776
imp 6537 89
all 43778
imp 43779 89
spec 1924 394 5729
spec 43780 142 43781
= 32088 394
imp 43783 89
all 43784
imp 43785 89
= 32088 3314
imp 43787 89
all 43788
imp 43789 89
= 30528 163
imp 43791 89
all 43792
imp 43793 89
imp 43794 5538
imp 1805 43795
* 161 1
= 43797 3092
imp 43798 89
all 43799
imp 43800 89
imp 43801 750
imp 1890 43802
all 43803
spec 2108 5 5729
spec 43804 542 43805
spec 43796 17 43806
subst 35036 20598 142 5729 35041
subst 15653 20598 0 35039 43808
mp 1082 5729 43809
intro 43810
mp 3580 43807 43811
= 30528 5
imp 43813 89
all 43814
imp 43815 89
subst 43816 142 20598 43808 5729
mp 43790 43812 43817
mp 28778 5729 43818
intro 43819
= 32088 5
imp 43821 89
all 43822
imp 43823 89
= 30528 17
imp 43825 89
all 43826
imp 43827 89
imp 750 43816
imp 43828 43829
* 37154 1
= 43831 17
imp 43832 89
all 43833
imp 43834 89
= 43831 5
imp 43836 89
all 43837
imp 43838 89
imp 750 43839
imp 43835 43840
all 43841
spec 1929 1931 5729
spec 43842 1 43843
spec 43830 142 43844
imp 19680 2320
all 43846
all 43847
s 37154
+ 43849 1
= 43850 19685
imp 43851 89
all 43852
imp 43853 89
+ 19690 37154
= 17 43855
imp 43856 89
all 43857
imp 43858 89
imp 43859 89
imp 43854 43860
imp 43861 89
imp 43862 89
imp 43848 43863
imp 43864 89
imp 43865 89
imp 807 43866
imp 43867 89
imp 43868 89
all 43869
imp 43870 89
imp 43871 89
all 43872
imp 43873 89
imp 19740 3424
all 43875
all 43876
* 394 1090
s 43878
+ 43879 1
= 43880 19745
imp 43881 89
all 43882
imp 43883 89
+ 19750 43878
= 17 43885
imp 43886 89
all 43887
imp 43888 89
imp 43889 89
imp 43884 43890
imp 43891 89
imp 43892 89
imp 43877 43893
imp 43894 89
imp 43895 89
imp 807 43896
imp 43897 89
imp 43898 89
all 43899
imp 43900 89
imp 43901 89
all 43902
imp 43903 89
imp 7383 43816
imp 43904 43905
imp 26989 43906
= 5575 720
imp 43908 89
all 43909
imp 43910 89
imp 4286 5246
all 43912
all 43913
= 592 4292
imp 43915 89
all 43916
imp 43917 89
+ 4297 142
= 17 43919
imp 43920 89
all 43921
imp 43922 89
imp 43923 89
imp 43918 43924
imp 43925 89
imp 43926 89
imp 43914 43927
imp 43928 89
imp 43929 89
imp 807 43930
imp 43931 89
imp 43932 89
all 43933
imp 43934 89
imp 43935 89
all 43936
imp 43937 89
imp 7409 750
imp 43938 43939
imp 43911 43940
all 43941
imp 2811 6474
all 43943
all 43944
imp 43945 2831
imp 43946 89
imp 43947 89
imp 807 43948
imp 43949 89
imp 43950 89
all 43951
imp 43952 89
imp 43953 89
all 43954
imp 43955 89
imp 6870 750
imp 43956 43957
imp 20856 43958
all 43959
all 43960
imp 6575 2080
imp 43962 89
imp 43963 89
imp 807 43964
imp 43965 89
imp 43966 89
all 43967
imp 43968 89
imp 43969 89
all 43970
imp 43971 89
imp 6933 750
imp 43972 43973
imp 147 43974
all 43975
all 43976
all 43977
spec 2098 542 5729
spec 43978 313 43979
spec 43961 394 43980
spec 43942 1931 43981
spec 43907 1 43982
= 1084 142
imp 43984 89
all 43985
imp 43986 89
imp 43987 89
spec 43071 127 43072
mp 43988 43989 5729
mp 38529 43983 43990
imp 4953 2080
imp 43992 89
imp 43993 89
imp 807 43994
imp 43995 89
imp 43996 89
all 43997
imp 43998 89
imp 43999 89
all 44000
imp 44001 89
* 127 1090
s 44003
+ 44004 1
= 44005 19745
imp 44006 89
all 44007
imp 44008 89
+ 19750 44003
= 17 44010
imp 44011 89
all 44012
imp 44013 89
imp 44014 89
imp 44009 44015
imp 44016 89
imp 44017 89
imp 43877 44018
imp 44019 89
imp 44020 89
imp 807 44021
imp 44022 89
imp 44023 89
all 44024
imp 44025 89
imp 44026 89
all 44027
imp 44028 89
imp 3438 44029
imp 907 5246
all 44031
all 44032
* 127 1233
s 44034
+ 44035 1
= 44036 916
imp 44037 89
all 44038
imp 44039 89
+ 921 44034
= 17 44041
imp 44042 89
all 44043
imp 44044 89
imp 44045 89
imp 44040 44046
imp 44047 89
imp 44048 89
imp 44033 44049
imp 44050 89
imp 44051 89
imp 807 44052
imp 44053 89
imp 44054 89
all 44055
imp 44056 89
imp 44057 89
all 44058
imp 44059 89
imp 6634 44060
all 44061
spec 1755 542 5729
spec 44062 127 44063
spec 44030 5 44064
mp 44002 44065 5729
mp 43874 43991 44066
mp 4251 44067 5729
mp 43824 43845 44068
imp 7383 3294
spec 44070 1 5729
mp 4251 44071 5729
mp 398 44069 44072
mp 43786 43820 44073
intro 44074
imp 3438 2335
spec 44076 5 5729
mp 44002 44077 5729
mp 43611 44075 44078
mp 89 5729 44079
intro 44080
gen 44081
mp 43777 43782 44082
intro 44083
dne 44084
mp 89 5729 44085
intro 44086
gen 44087
mp 43756 43775 44088
intro 44089
dne 44090
intro 44091
dne 44092
intro 44093
mp 2185 5729 44094
imp 4964 89
all 44096
spec 43780 17 43781
imp 750 1810
imp 37440 44099
all 44100
spec 1929 5 5729
spec 44101 1 44102
spec 1927 142 44103
imp 4240 1292
imp 44105 89
imp 44106 89
imp 807 44107
imp 44108 89
imp 44109 89
all 44110
imp 44111 89
imp 44112 89
all 44113
imp 44114 89
= 3402 394
imp 44116 89
all 44117
imp 44118 89
imp 6761 1257
imp 44120 89
imp 44121 89
imp 807 44122
imp 44123 89
imp 44124 89
all 44125
imp 44126 89
imp 44127 89
all 44128
imp 44129 89
imp 3438 1894
imp 44130 44131
imp 44119 44132
= 5505 542
imp 44134 89
all 44135
imp 44136 89
imp 5249 2609
imp 44138 89
imp 44139 89
imp 807 44140
imp 44141 89
imp 44142 89
all 44143
imp 44144 89
imp 44145 89
all 44146
imp 44147 89
imp 27978 750
imp 44148 44149
imp 44137 44150
all 44151
= 6453 127
imp 44153 89
all 44154
imp 44155 89
imp 7739 43957
imp 44156 44157
all 44158
all 44159
spec 43978 394 43979
spec 44160 127 44161
spec 44152 5 44162
spec 44133 1 44163
mp 43987 44164 5729
mp 44115 44165 5729
mp 4964 44166 5729
mp 750 44104 44167
spec 396 17 5729
spec 44076 1 5729
mp 4964 44170 5729
mp 2221 44169 44171
intro 44172
mp 398 44168 44173
mp 36372 5729 44174
intro 44175
gen 44176
mp 44097 44098 44177
intro 44178
dne 44179
intro 44180
gen 44181
intro 44182
mp 2186 44095 44183
intro 44184
intro 44185
intro 44186
intro 44187
intro 44188
gen 44189
gen 44190
gen 44191
gen 44192
gen 44193
mp 2198 43754 44194
intro 44195
spec 270 1 5729
spec 213 127 5729
mp 1890 44198 5729
= 163 17
* 163 208
= 44201 235
* 161 208
* 127 208
= 44203 44204
= 161 127
imp 44205 44206
* 2026 208
= 44208 236
= 2026 5
imp 44209 44210
all 44211
spec 244 163 5729
spec 44212 17 44213
spec 44207 1 44214
= 43797 268
* 161 394
= 44217 1
* 3502 17
= 44219 1
= 2146 36134
spec 66 142 5729
spec 44221 17 44222
subst 44220 161 3309 44223 5729
= 1 44219
* 34869 17
= 44226 1
* 142 3304
= 44228 1
* 5146 142
spec 34195 142 34196
= 44217 36134
refl 35090
law 44233
subst 44232 163 5146 20054 44234
= 1 44217
* 142 70
= 43797 44237
spec 34182 5 34183
spec 44238 142 44239
subst 44236 35090 35081 44240 44234
subst 44229 35090 44230 44235 44241
subst 44229 44230 34137 44231 44242
* 142 19624
= 44244 1806
spec 44221 5 44222
refl 35101
law 44247
subst 44245 3092 26339 44246 44248
* 34869 1
* 142 2146
= 44250 44251
spec 34182 142 34183
spec 44252 5 44253
subst 44227 35101 35081 44249 44254
subst 44227 35081 34137 44243 44255
= 44219 2220
spec 44221 127 44222
refl 35066
law 44259
subst 44257 3186 25322 44258 44260
subst 44220 35078 34137 44256 44261
subst 44225 35066 34137 44262 44260
subst 44218 44230 34137 44231 44235
subst 44218 34137 35066 44263 44264
subst 44218 35066 3309 44224 44265
subst 44216 142 208 5729 44266
mp 44202 44215 44267
mp 44200 5729 44268
intro 44269
gen 44270
mp 7845 44199 44271
intro 44272
dne 44273
mp 747 44197 44274
intro 44275
mp 272 5729 44276
intro 44277
gen 44278
mp 2103 5729 44279
intro 44280
dne 44281
intro 44282
intro 44283
gen 44284
gen 44285
gen 44286
mp 2109 44196 44287
intro 44288
spec 43780 1 43781
imp 2323 1530
imp 44291 89
imp 44292 89
imp 807 44293
imp 44294 89
imp 44295 89
all 44296
imp 44297 89
imp 44298 89
all 44299
imp 44300 89
= 33997 1516
imp 44302 89
all 44303
imp 44304 89
+ 1521 30289
= 17 44306
imp 44307 89
all 44308
imp 44309 89
imp 44310 89
imp 44305 44311
imp 44312 89
imp 44313 89
imp 2323 44314
imp 44315 89
imp 44316 89
imp 807 44317
imp 44318 89
imp 44319 89
all 44320
imp 44321 89
imp 44322 89
all 44323
imp 44324 89
s 41413
+ 44326 1
= 44327 1278
imp 44328 89
all 44329
imp 44330 89
+ 1283 41413
= 17 44332
imp 44333 89
all 44334
imp 44335 89
imp 44336 89
imp 44331 44337
imp 44338 89
imp 44339 89
imp 4824 44340
imp 44341 89
imp 44342 89
imp 807 44343
imp 44344 89
imp 44345 89
all 44346
imp 44347 89
imp 44348 89
all 44349
imp 44350 89
imp 4835 37395
imp 44351 44352
imp 26405 1415
imp 44354 89
imp 44355 89
imp 807 44356
imp 44357 89
imp 44358 89
all 44359
imp 44360 89
imp 44361 89
all 44362
imp 44363 89
imp 26416 119
imp 44364 44365
all 44366
imp 6859 1059
imp 44368 89
imp 44369 89
imp 807 44370
imp 44371 89
imp 44372 89
all 44373
imp 44374 89
imp 44375 89
all 44376
imp 44377 89
imp 6870 119
imp 44378 44379
all 44380
all 44381
spec 2002 542 5729
spec 44382 142 44383
spec 44367 268 44384
spec 44353 17 44385
= 44327 6416
imp 44387 89
all 44388
imp 44389 89
+ 6421 41413
= 17 44391
imp 44392 89
all 44393
imp 44394 89
imp 44395 89
imp 44390 44396
imp 44397 89
imp 44398 89
imp 6676 44399
imp 44400 89
imp 44401 89
imp 807 44402
imp 44403 89
imp 44404 89
all 44405
imp 44406 89
imp 44407 89
all 44408
imp 44409 89
+ 1233 549
= 184 44411
imp 44412 89
all 44413
imp 44414 89
imp 44415 3424
all 44416
all 44417
s 5174
+ 44419 1
+ 853 394
s 44421
* 44422 5
s 44423
= 44420 44424
imp 44425 89
all 44426
imp 44427 89
* 1 44424
+ 44429 5174
= 17 44430
imp 44431 89
all 44432
imp 44433 89
imp 44434 89
imp 44428 44435
imp 44436 89
imp 44437 89
imp 44418 44438
imp 44439 89
imp 44440 89
imp 807 44441
imp 44442 89
imp 44443 89
all 44444
imp 44445 89
imp 44446 89
all 44447
imp 44448 89
imp 3639 44449
imp 26272 5246
all 44451
all 44452
s 11131
+ 44454 1
= 44455 26279
imp 44456 89
all 44457
imp 44458 89
+ 26284 11131
= 17 44460
imp 44461 89
all 44462
imp 44463 89
imp 44464 89
imp 44459 44465
imp 44466 89
imp 44467 89
imp 44453 44468
imp 44469 89
imp 44470 89
imp 807 44471
imp 44472 89
imp 44473 89
all 44474
imp 44475 89
imp 44476 89
all 44477
imp 44478 89
imp 6634 44479
all 44480
imp 34039 6474
all 44482
all 44483
imp 44484 34060
imp 44485 89
imp 44486 89
imp 807 44487
imp 44488 89
imp 44489 89
all 44490
imp 44491 89
imp 44492 89
all 44493
imp 44494 89
imp 25806 44495
all 44496
all 44497
imp 7383 44498
spec 26327 394 26328
spec 44499 127 44500
mp 5599 44501 5729
spec 44481 5 44502
spec 44450 1 44503
mp 43770 44504 5729
subst 44410 505 142 5729 44505
mp 44325 44386 44506
mp 44301 44507 5729
= 268 268
= 1806 3092
imp 44510 89
spec 44511 1 5729
mp 44509 44512 34993
intro 44513
subst 2150 268 17 44508 44514
mp 3118 5729 44515
intro 44516
gen 44517
mp 43772 44290 44518
intro 44519
dne 44520
mp 272 5729 44521
intro 44522
gen 44523
mp 146 5729 44524
intro 44525
dne 44526
intro 44527
intro 44528
intro 44529
gen 44530
gen 44531
gen 44532
gen 44533
gen 44534
mp 2099 44289 44535
intro 44536
+ 720 903
= 184 44538
imp 44539 89
all 44540
imp 44541 89
imp 44542 1779
all 44543
all 44544
+ 542 591
s 44546
* 44547 5
s 44548
= 2028 44549
imp 44550 89
all 44551
imp 44552 89
* 1 44549
+ 44554 2026
= 17 44555
imp 44556 89
all 44557
imp 44558 89
imp 44559 89
imp 44553 44560
imp 44561 89
imp 44562 89
imp 44545 44563
imp 44564 89
imp 44565 89
imp 807 44566
imp 44567 89
imp 44568 89
all 44569
imp 44570 89
imp 44571 89
all 44572
imp 44573 89
imp 42557 44574
all 44575
imp 2059 44576
all 44577
= 184 15675
imp 44579 89
all 44580
imp 44581 89
imp 44582 1864
all 44583
all 44584
* 18799 5
s 44586
= 26203 44587
imp 44588 89
all 44589
imp 44590 89
* 1 44587
+ 44592 3186
= 17 44593
imp 44594 89
all 44595
imp 44596 89
imp 44597 89
imp 44591 44598
imp 44599 89
imp 44600 89
imp 44585 44601
imp 44602 89
imp 44603 89
imp 807 44604
imp 44605 89
imp 44606 89
all 44607
imp 44608 89
imp 44609 89
all 44610
imp 44611 89
imp 42620 44612
all 44613
ind 2059
= 184 30474
imp 44616 89
all 44617
imp 44618 89
imp 44619 1779
all 44620
all 44621
* 22893 5
s 44623
= 695 44624
imp 44625 89
all 44626
imp 44627 89
* 1 44624
+ 44629 127
= 17 44630
imp 44631 89
all 44632
imp 44633 89
imp 44634 89
imp 44628 44635
imp 44636 89
imp 44637 89
imp 44622 44638
imp 44639 89
imp 44640 89
imp 807 44641
imp 44642 89
imp 44643 89
all 44644
imp 44645 89
imp 44646 89
all 44647
imp 44648 89
imp 42863 769
spec 1962 127 5729
spec 44650 1 44651
mp 42620 44652 5729
subst 779 1 51 44653 6270
spec 53 5 5729
subst 35183 51 1 44654 44655
subst 30200 59 5 44656 30202
imp 541 1779
all 44658
all 44659
= 1100 6416
imp 44661 89
all 44662
imp 44663 89
+ 6421 394
= 17 44665
imp 44666 89
all 44667
imp 44668 89
imp 44669 89
imp 44664 44670
imp 44671 89
imp 44672 89
imp 44660 44673
imp 44674 89
imp 44675 89
imp 807 44676
imp 44677 89
imp 44678 89
all 44679
imp 44680 89
imp 44681 89
all 44682
imp 44683 89
= 1 15863
refl 19176
law 44686
subst 44685 19176 17 19227 44687
subst 44684 17 19176 44688 5729
subst 44649 5 59 44657 44689
intro 44690
gen 44691
mp 44614 44615 44692
imp 5115 2129
all 44694
all 44695
imp 44696 5134
imp 44697 89
imp 44698 89
imp 807 44699
imp 44700 89
imp 44701 89
all 44702
imp 44703 89
imp 44704 89
all 44705
imp 44706 89
= 5 18254
imp 44708 89
imp 4964 44709
imp 44710 89
imp 44711 89
all 44712
imp 44713 89
imp 44707 44714
imp 907 2320
all 44716
all 44717
imp 44718 987
imp 44719 89
imp 44720 89
imp 807 44721
imp 44722 89
imp 44723 89
all 44724
imp 44725 89
imp 44726 89
all 44727
imp 44728 89
= 5 18285
imp 44730 89
imp 3639 44731
imp 44732 89
imp 44733 89
all 44734
imp 44735 89
imp 44729 44736
all 44737
spec 1985 142 5729
spec 44738 5 44739
spec 44715 1 44740
mp 42557 44741 5729
+ 853 1076
= 184 44743
imp 44744 89
all 44745
imp 44746 89
imp 44747 2129
all 44748
all 44749
+ 549 593
s 44751
* 44752 5
s 44753
= 20021 44754
imp 44755 89
all 44756
imp 44757 89
* 1 44754
+ 44759 20019
= 17 44760
imp 44761 89
all 44762
imp 44763 89
imp 44764 89
imp 44758 44765
imp 44766 89
imp 44767 89
imp 44750 44768
imp 44769 89
imp 44770 89
imp 807 44771
imp 44772 89
imp 44773 89
all 44774
imp 44775 89
imp 44776 89
all 44777
imp 44778 89
+ 1090 1276
= 184 44780
imp 44781 89
all 44782
imp 44783 89
imp 44784 2320
all 44785
all 44786
s 44538
* 44788 5
s 44789
= 695 44790
imp 44791 89
all 44792
imp 44793 89
* 1 44790
+ 44795 127
= 17 44796
imp 44797 89
all 44798
imp 44799 89
imp 44800 89
imp 44794 44801
imp 44802 89
imp 44803 89
imp 44787 44804
imp 44805 89
imp 44806 89
imp 807 44807
imp 44808 89
imp 44809 89
all 44810
imp 44811 89
imp 44812 89
all 44813
imp 44814 89
* 268 394
* 3092 542
= 44817 1
* 127 36134
* 142 1931
= 44820 1806
subst 1835 5 36134 5729 8484
refl 44819
law 44823
subst 44821 36134 5 44822 44824
* 1 1726
= 1 44820
= 44820 1
* 1975 394
spec 34168 394 34169
= 44817 18254
refl 44816
law 44832
subst 44831 268 1975 34174 44833
= 1 44817
spec 29831 394 34184
subst 44835 44816 44819 44836 44833
subst 44828 44816 44829 44834 44837
subst 44828 44829 44826 44830 44838
subst 44827 44819 44826 44839 44824
subst 44818 44829 44826 44830 44834
subst 44818 44826 44819 44840 44841
subst 44818 44819 163 44825 44842
* 41413 853
s 44844
+ 44845 1
= 44846 6416
imp 44847 89
all 44848
imp 44849 89
+ 6421 44844
= 17 44851
imp 44852 89
all 44853
imp 44854 89
imp 44855 89
imp 44850 44856
imp 44857 89
imp 44858 89
imp 6415 44859
imp 44860 89
imp 44861 89
imp 807 44862
imp 44863 89
imp 44864 89
all 44865
imp 44866 89
imp 44867 89
all 44868
imp 44869 89
+ 142 183
= 20788 1
+ 51 21147
+ 394 313
= 1 44874
= 44874 1
+ 142 18501
+ 394 18735
= 44878 1
+ 51 148
+ 51 1231
= 44881 246
refl 44880
law 44883
subst 44882 148 21147 27854 44884
spec 18754 17 18755
subst 44879 44880 44873 44885 44886
= 44874 2199
refl 44871
law 44889
subst 44888 183 18501 19237 44890
subst 44876 44877 44873 44887 44891
subst 44875 44871 44873 44892 44890
+ 21147 51
+ 127 394
+ 44895 51
= 44896 1
+ 17 18734
spec 24808 142 24814
+ 17 18773
+ 127 18796
= 44901 128
refl 44900
law 44903
subst 44902 18773 18734 18795 44904
+ 44895 1
+ 127 2199
= 44906 44907
spec 24845 142 24846
spec 44908 51 44909
subst 44897 44900 44898 44905 44910
subst 44897 44898 44873 44899 44911
s 21147
= 1 44896
+ 21147 0
s 44915
+ 44895 0
s 44917
= 44918 208
add0 21147
law 44920
refl 44916
law 44922
subst 44919 44915 21147 44921 44923
addS 21147 0
law 44925
subst 44897 44916 44913 44924 44926
refl 44894
law 44928
subst 44914 44894 44913 44927 44929
= 20788 208
refl 5038
law 44932
subst 44931 148 21147 27854 44933
subst 44872 44913 44894 44930 44934
subst 44872 44894 44873 44912 44935
subst 44872 44873 44871 44893 44936
imp 4574 2129
all 44938
all 44939
= 33997 4581
imp 44941 89
all 44942
imp 44943 89
+ 4586 30289
= 17 44945
imp 44946 89
all 44947
imp 44948 89
imp 44949 89
imp 44944 44950
imp 44951 89
imp 44952 89
imp 44940 44953
imp 44954 89
imp 44955 89
imp 807 44956
imp 44957 89
imp 44958 89
all 44959
imp 44960 89
imp 44961 89
all 44962
imp 44963 89
imp 26041 2320
all 44965
all 44966
imp 44967 26061
imp 44968 89
imp 44969 89
imp 807 44970
imp 44971 89
imp 44972 89
all 44973
imp 44974 89
imp 44975 89
all 44976
imp 44977 89
s 26037
= 184 44979
imp 44980 89
all 44981
imp 44982 89
imp 44983 2320
all 44984
all 44985
s 31919
+ 44987 1
s 26045
* 44989 5
s 44990
= 44988 44991
imp 44992 89
all 44993
imp 44994 89
* 1 44991
+ 44996 31919
= 17 44997
imp 44998 89
all 44999
imp 45000 89
imp 45001 89
imp 44995 45002
imp 45003 89
imp 45004 89
imp 44986 45005
imp 45006 89
imp 45007 89
imp 807 45008
imp 45009 89
imp 45010 89
all 45011
imp 45012 89
imp 45013 89
all 45014
imp 45015 89
imp 44978 45016
imp 907 3424
all 45018
all 45019
= 44005 916
imp 45021 89
all 45022
imp 45023 89
+ 921 44003
= 17 45025
imp 45026 89
all 45027
imp 45028 89
imp 45029 89
imp 45024 45030
imp 45031 89
imp 45032 89
imp 45020 45033
imp 45034 89
imp 45035 89
imp 807 45036
imp 45037 89
imp 45038 89
all 45039
imp 45040 89
imp 45041 89
all 45042
imp 45043 89
imp 6537 45044
all 45045
spec 1755 394 5729
spec 45046 148 45047
spec 45017 268 45048
= 44420 26047
imp 45050 89
all 45051
imp 45052 89
+ 26052 5174
= 17 45054
imp 45055 89
all 45056
imp 45057 89
imp 45058 89
imp 45053 45059
imp 45060 89
imp 45061 89
imp 44967 45062
imp 45063 89
imp 45064 89
imp 807 45065
imp 45066 89
imp 45067 89
all 45068
imp 45069 89
imp 45070 89
all 45071
imp 45072 89
imp 4964 45073
spec 45074 1 5729
mp 2143 45075 5729
mp 44964 45049 45076
subst 44870 5038 44871 44937 45077
subst 44815 44816 163 44843 45078
intro 45079
mp 42558 5729 5729
intro 45081
intro 45082
mp 42560 5729 45083
intro 45084
dne 45085
mp 42558 45080 45086
intro 45087
mp 2143 5729 5729
intro 45089
intro 45090
mp 42560 5729 45091
intro 45092
dne 45093
mp 2143 45088 45094
intro 45095
mp 42561 45096 5729
mp 44779 5729 45097
intro 45098
gen 45099
mp 42563 44742 45100
intro 45101
dne 45102
intro 45103
gen 45104
intro 45105
gen 45106
mp 44578 44693 45107
intro 45108
gen 45109
gen 45110
gen 45111
mp 2064 44537 45112
intro 45113
= 592 5120
imp 45115 89
all 45116
imp 45117 89
+ 5125 142
= 17 45119
imp 45120 89
all 45121
imp 45122 89
imp 45123 89
imp 45118 45124
imp 45125 89
imp 45126 89
imp 5118 45127
imp 45128 89
imp 45129 89
imp 807 45130
imp 45131 89
imp 45132 89
all 45133
imp 45134 89
imp 45135 89
all 45136
imp 45137 89
imp 5145 119
imp 45138 45139
all 45140
all 45141
imp 2001 45142
all 45143
imp 42514 1554
imp 45145 89
imp 45146 89
imp 807 45147
imp 45148 89
imp 45149 89
all 45150
imp 45151 89
imp 45152 89
all 45153
imp 45154 89
imp 42525 119
imp 45155 45156
all 45157
all 45158
ind 2001
mp 42525 42623 5729
subst 779 1 51 45161 6270
spec 42621 5 42622
mp 45155 45163 5729
subst 3201 51 1 45162 45164
intro 45165
intro 45166
gen 45167
gen 45168
mp 45159 45160 45169
= 17 4567
imp 45171 89
imp 2453 45172
imp 45173 89
imp 45174 89
all 45175
imp 2178 42559
imp 45177 89
imp 45178 89
all 45179
imp 45180 89
imp 19734 45181
imp 19847 987
imp 45183 89
imp 45184 89
imp 807 45185
imp 45186 89
imp 45187 89
all 45188
imp 45189 89
imp 45190 89
all 45191
imp 45192 89
imp 2379 44709
imp 45194 89
imp 45195 89
all 45196
imp 45197 89
imp 45193 45198
all 45199
spec 1985 127 5729
spec 45200 17 45201
spec 45182 5 45202
mp 45138 45203 5729
= 17 36134
imp 45205 89
imp 2178 45206
imp 45207 89
imp 45208 89
all 45209
imp 4251 44709
imp 45211 89
imp 45212 89
all 45213
imp 45214 89
imp 19794 45215
spec 44738 127 44739
spec 45216 5 45217
mp 19710 45218 5729
= 18367 1
mp 45205 5729 5729
intro 45221
intro 45222
mp 45207 5729 45223
intro 45224
dne 45225
subst 2434 17 36134 45226 9069
= 18367 18254
imp 4240 2504
imp 45229 89
imp 45230 89
imp 807 45231
imp 45232 89
imp 45233 89
all 45234
imp 45235 89
imp 45236 89
all 45237
imp 45238 89
imp 4251 3201
imp 45239 45240
imp 6761 1415
imp 45242 89
imp 45243 89
imp 807 45244
imp 45245 89
imp 45246 89
all 45247
imp 45248 89
imp 45249 89
all 45250
imp 45251 89
imp 7383 119
imp 45252 45253
all 45254
spec 45255 5 5729
spec 45241 1 45256
= 127 1649
imp 45258 89
imp 29902 45259
mp 29902 5729 5729
intro 45261
intro 45262
mp 45260 5729 45263
intro 45264
dne 45265
mp 29902 45257 45266
mp 2178 5729 5729
intro 45268
intro 45269
mp 45207 5729 45270
intro 45271
dne 45272
mp 2178 45267 45273
subst 45228 5 1 45274 26163
subst 45220 36134 17 45227 45275
mp 45258 5729 5729
intro 45277
intro 45278
mp 45260 5729 45279
intro 45280
dne 45281
subst 6388 1649 17 45276 45282
mp 26887 5729 45283
intro 45284
gen 45285
mp 45210 45219 45286
intro 45287
dne 45288
mp 37 5729 45289
intro 45290
gen 45291
mp 45176 45204 45292
intro 45293
dne 45294
intro 45295
intro 45296
gen 45297
gen 45298
intro 45299
gen 45300
mp 45144 45170 45301
gen 45302
mp 2003 45114 45303
intro 45304
imp 45176 89
= 127 36134
imp 45307 89
imp 2178 45308
imp 45309 89
imp 45310 89
all 45311
imp 45312 89
s 40045
= 7 45314
imp 45315 89
all 45316
imp 45317 89
* 1 45314
+ 45319 5
= 127 45320
imp 45321 89
all 45322
imp 45323 89
imp 45324 89
imp 45318 45325
imp 45326 89
imp 45327 89
all 45328
= 394 348
imp 45330 89
all 45331
imp 45332 89
imp 45333 89
imp 337 45334
imp 45335 89
imp 45336 89
all 45337
imp 45338 89
all 45339
spec 365 5 5729
spec 45340 1 45341
spec 363 127 45342
= 142 18254
imp 45344 89
imp 4251 45345
imp 45346 89
imp 45347 89
all 45348
imp 45349 89
spec 45348 1 5729
= 142 800
imp 45352 89
all 45353
imp 45354 89
imp 45355 89
imp 798 45356
imp 45357 89
= 542 348
imp 45359 89
all 45360
imp 45361 89
imp 45362 89
imp 337 45363
imp 45364 89
= 542 1771
imp 45366 89
all 45367
imp 45368 89
imp 45369 89
imp 1770 45370
imp 45371 89
imp 45365 45372
imp 1170 45373
all 45374
all 45375
= 184 1175
imp 45377 89
all 45378
imp 45379 89
+ 1180 17
= 142 45381
imp 45382 89
all 45383
imp 45384 89
imp 45385 89
imp 45380 45386
imp 45387 89
imp 45388 89
imp 45376 45389
imp 45390 89
imp 45391 89
imp 45358 45392
imp 45393 89
imp 45394 89
all 45395
imp 45396 89
spec 2176 17 5729
s 30631
= 773 45399
imp 45400 89
all 45401
imp 45402 89
* 1 45399
+ 45404 51
= 127 45405
imp 45406 89
all 45407
imp 45408 89
imp 45409 89
imp 45403 45410
imp 45411 89
* 815 142
s 45413
= 1851 45414
imp 45415 89
all 45416
imp 45417 89
* 1 45414
+ 45419 1849
= 394 45420
imp 45421 89
all 45422
imp 45423 89
imp 45424 89
imp 45418 45425
imp 45426 89
imp 877 45427
imp 1002 45428
all 45429
all 45430
imp 45431 45328
imp 45432 89
imp 45433 89
imp 45412 45434
imp 45435 89
spec 45395 5 5729
mp 45412 5729 5729
= 7 414
imp 45439 89
all 45440
imp 45441 89
* 1 414
+ 45443 5
= 542 45444
imp 45445 89
all 45446
imp 45447 89
imp 45448 89
imp 45442 45449
imp 45450 89
* 18234 394
s 45452
= 1766 45453
imp 45454 89
all 45455
imp 45456 89
* 1 45453
+ 45458 1764
= 542 45459
imp 45460 89
all 45461
imp 45462 89
imp 45463 89
imp 45457 45464
imp 45465 89
imp 45451 45466
imp 38754 45467
* 815 542
s 45469
= 2116 45470
imp 45471 89
all 45472
imp 45473 89
* 1 45470
+ 45475 2114
= 549 45476
imp 45477 89
all 45478
imp 45479 89
imp 45480 89
imp 45474 45481
imp 45482 89
imp 558 45483
imp 19740 45484
all 45485
spec 45486 5 5729
spec 45468 1 45487
= 3402 1076
imp 45489 89
all 45490
imp 45491 89
imp 26105 20263
imp 23743 45493
spec 42488 542 42489
spec 45494 903 45495
mp 1002 45496 5729
spec 117 542 5729
mp 45492 45497 45498
mp 5115 45488 45499
mp 877 45500 5729
intro 45501
intro 45502
gen 45503
gen 45504
mp 45431 5729 45505
mp 45327 45506 5729
intro 45507
mp 45433 45438 45508
intro 45509
mp 45436 45437 45510
intro 45511
mp 45397 45398 45512
intro 45513
mp 2178 5729 45514
* 2715 17
s 45516
= 1933 45517
imp 45518 89
all 45519
imp 45520 89
* 1 45517
+ 45522 1931
= 127 45523
imp 45524 89
all 45525
imp 45526 89
imp 45527 89
imp 45521 45528
imp 45529 89
= 592 45517
imp 45531 89
all 45532
imp 45533 89
+ 45522 142
= 127 45535
imp 45536 89
all 45537
imp 45538 89
imp 45539 89
imp 45534 45540
imp 45541 89
* 10489 127
s 45543
= 1100 45544
imp 45545 89
all 45546
imp 45547 89
* 1 45544
+ 45549 394
= 142 45550
imp 45551 89
all 45552
imp 45553 89
imp 45554 89
imp 45548 45555
imp 45556 89
= 7 45544
imp 45558 89
all 45559
imp 45560 89
+ 45549 5
= 142 45562
imp 45563 89
all 45564
imp 45565 89
imp 45566 89
imp 45561 45567
imp 45568 89
imp 45569 6388
imp 45557 45570
* 10581 142
s 45572
= 184 45573
imp 45574 89
all 45575
imp 45576 89
* 1 45573
+ 45578 17
= 394 45579
imp 45580 89
all 45581
imp 45582 89
imp 45583 89
imp 45577 45584
imp 45585 89
= 7 45573
imp 45587 89
all 45588
imp 45589 89
+ 45578 5
= 394 45591
imp 45592 89
all 45593
imp 45594 89
imp 45595 89
imp 45590 45596
imp 45597 89
imp 45598 119
imp 45586 45599
all 45600
= 184 414
imp 45602 89
all 45603
imp 45604 89
+ 45443 17
= 542 45606
imp 45607 89
all 45608
imp 45609 89
imp 45610 89
imp 45605 45611
imp 45612 89
imp 45451 119
imp 45613 45614
all 45615
all 45616
= 549 492
imp 45618 89
all 45619
imp 45620 89
imp 45621 89
imp 490 45622
imp 45623 89
= 549 647
imp 45625 89
all 45626
imp 45627 89
imp 45628 89
imp 646 45629
imp 45630 89
imp 45631 119
imp 45624 45632
all 45633
all 45634
all 45635
spec 660 17 5729
spec 45636 5 45637
spec 45617 591 45638
spec 45601 127 45639
spec 45571 36134 45640
mp 45542 45641 5729
s 40048
= 7 45643
imp 45644 89
all 45645
imp 45646 89
* 1 45643
+ 45648 5
= 142 45649
imp 45650 89
all 45651
imp 45652 89
imp 45653 89
imp 45647 45654
imp 45655 89
= 1695 45544
imp 45657 89
all 45658
imp 45659 89
+ 45549 1693
= 142 45661
imp 45662 89
all 45663
imp 45664 89
imp 45665 89
imp 45660 45666
imp 45667 89
imp 45656 45668
imp 26997 45669
imp 5115 45428
all 45671
spec 45672 142 5729
spec 45670 1 45673
mp 26993 45674 27010
mp 45327 45675 5729
mp 45530 45642 45676
mp 45307 45515 45677
intro 45678
mp 45310 45351 45679
intro 45680
mp 45350 5729 45681
intro 45682
gen 45683
mp 45329 45343 45684
intro 45685
dne 45686
intro 45687
mp 986 5729 5729
intro 45689
intro 45690
mp 1964 5729 45691
intro 45692
dne 45693
mp 986 45688 45694
intro 45695
mp 1725 5729 5729
intro 45697
intro 45698
mp 1964 5729 45699
intro 45700
dne 45701
mp 1725 45696 45702
intro 45703
mp 1965 5729 5729
intro 45705
intro 45706
mp 1967 5729 45707
intro 45708
dne 45709
mp 1965 45704 45710
intro 45711
mp 807 5729 5729
intro 45713
intro 45714
mp 1967 5729 45715
intro 45716
dne 45717
mp 807 45712 45718
intro 45719
mp 1968 45720 5729
mp 45313 5729 45721
intro 45722
gen 45723
mp 1970 5729 45724
intro 45725
dne 45726
mp 45306 5729 45727
intro 45728
gen 45729
mp 1973 5729 45730
intro 45731
dne 45732
intro 45733
gen 45734
gen 45735
gen 45736
mp 1986 45305 45737
intro 45738
= 5 51
= 592 45399
imp 45741 89
all 45742
imp 45743 89
+ 45404 142
= 127 45745
imp 45746 89
all 45747
imp 45748 89
imp 45749 89
imp 45744 45750
imp 45751 89
= 7 45399
imp 45753 89
all 45754
imp 45755 89
+ 45404 5
= 127 45757
imp 45758 89
all 45759
imp 45760 89
imp 45761 89
imp 45756 45762
imp 45763 89
imp 45764 15568
imp 45752 45765
s 30633
= 184 45767
imp 45768 89
all 45769
imp 45770 89
* 1 45767
+ 45772 17
= 142 45773
imp 45774 89
all 45775
imp 45776 89
imp 45777 89
imp 45771 45778
imp 45779 89
= 7 45767
imp 45781 89
all 45782
imp 45783 89
+ 45772 5
= 142 45785
imp 45786 89
all 45787
imp 45788 89
imp 45789 89
imp 45784 45790
imp 45791 89
imp 45792 119
imp 45780 45793
all 45794
= 542 492
imp 45796 89
all 45797
imp 45798 89
imp 45799 89
imp 490 45800
imp 45801 89
= 542 647
imp 45803 89
all 45804
imp 45805 89
imp 45806 89
imp 646 45807
imp 45808 89
imp 45809 119
imp 45802 45810
all 45811
all 45812
all 45813
spec 660 5 5729
spec 45814 1 45815
spec 658 0 45816
spec 45795 17 45817
spec 45766 51 45818
mp 960 45819 5729
mp 807 45820 5729
intro 45821
mp 960 5729 5729
intro 45823
intro 45824
mp 1950 5729 45825
intro 45826
dne 45827
mp 960 45822 45828
intro 45829
mp 1949 5729 5729
intro 45831
intro 45832
mp 1950 5729 45833
intro 45834
dne 45835
mp 1949 45830 45836
intro 45837
mp 1951 5729 5729
intro 45839
intro 45840
mp 1953 5729 45841
intro 45842
dne 45843
mp 1951 45838 45844
intro 45845
mp 1953 5729 45715
intro 45847
dne 45848
mp 807 45846 45849
intro 45850
mp 1954 45851 5729
mp 30137 5729 45852
intro 45853
gen 45854
mp 1956 5729 45855
intro 45856
dne 45857
mp 45740 5729 45858
intro 45859
gen 45860
mp 1959 5729 45861
intro 45862
dne 45863
intro 45864
gen 45865
gen 45866
mp 1963 45739 45867
intro 45868
= 29830 17
spec 37463 59 5729
* 394 69
= 45872 1
* 19624 5
= 45874 1
= 45874 64
refl 29829
law 45877
subst 45876 3092 127 5729 45878
subst 45875 268 17 5729 45879
= 1 45874
* 394 70
= 34934 45882
spec 41600 5 41601
spec 45883 1 45884
subst 45881 29829 29830 45885 45878
subst 45873 29829 17 45880 45886
mp 45870 45871 45887
intro 45888
mp 37465 5729 45889
intro 45890
gen 45891
mp 271 5729 45892
intro 45893
dne 45894
mp 37440 5729 45895
intro 45896
gen 45897
mp 271 5729 45898
intro 45899
dne 45900
intro 45901
intro 45902
gen 45903
gen 45904
gen 45905
mp 1930 45869 45906
intro 45907
imp 1974 89
all 45909
imp 45910 89
imp 1923 45911
all 45912
imp 1960 89
all 45914
imp 45915 89
ind 1923
spec 45914 51 5729
mp 1678 45918 25353
intro 45919
mp 45916 45917 45920
imp 5145 89
all 45922
imp 45923 89
spec 45922 2220 5729
s 25118
+ 45926 1
= 45927 5120
imp 45928 89
all 45929
imp 45930 89
+ 5125 25118
= 17 45932
imp 45933 89
all 45934
imp 45935 89
imp 45936 89
imp 45931 45937
imp 45938 89
imp 45939 89
imp 5118 45940
imp 45941 89
imp 45942 89
imp 807 45943
imp 45944 89
imp 45945 89
all 45946
imp 45947 89
imp 45948 89
all 45949
imp 45950 89
imp 1878 45951
= 19819 916
imp 45953 89
all 45954
imp 45955 89
+ 921 18384
= 17 45957
imp 45958 89
all 45959
imp 45960 89
imp 45961 89
imp 45956 45962
imp 45963 89
imp 45964 89
imp 42546 45965
imp 45966 89
imp 45967 89
imp 807 45968
imp 45969 89
imp 45970 89
all 45971
imp 45972 89
imp 45973 89
all 45974
imp 45975 89
imp 2017 45976
all 45977
spec 1755 17 5729
spec 45978 5 45979
spec 45952 1 45980
mp 1722 45981 5729
mp 1752 45925 45982
intro 45983
mp 45924 5729 45984
intro 45985
gen 45986
mp 1922 5729 45987
intro 45988
dne 45989
intro 45990
gen 45991
mp 45913 45921 45992
gen 45993
mp 1925 45908 45994
intro 45995
imp 785 89
imp 3981 2269
imp 42525 1795
imp 45999 89
imp 46000 89
all 46001
imp 46002 89
imp 1805 2412
imp 1834 46004
imp 46005 89
imp 46003 46006
imp 46007 89
imp 46008 89
imp 42849 46009
imp 46010 89
imp 46011 89
imp 45998 46012
imp 46013 89
imp 46014 89
all 46015
imp 46016 89
imp 785 46017
imp 45997 2269
imp 46019 89
imp 46018 46020
imp 46021 89
spec 1916 0 5729
mp 785 5729 5729
intro 46024
dne 46025
intro 46026
mp 46018 5729 46027
mp 46019 46028 36226
intro 46029
mp 46022 46023 46030
intro 46031
mp 1918 5729 46032
intro 46033
imp 1909 89
all 46035
spec 1829 1 5729
spec 1828 5 46037
imp 4122 89
all 46039
imp 46040 89
spec 46039 1 5729
mp 1910 5729 37997
mp 1841 5729 5729
intro 46044
dne 46045
intro 46046
mp 1912 46043 46047
intro 46048
mp 1915 46042 46049
intro 46050
mp 46041 5729 46051
intro 46052
gen 46053
mp 46036 46038 46054
intro 46055
dne 46056
mp 1918 5729 46057
intro 46058
mp 45997 46034 46059
intro 46060
dne 46061
gen 46062
gen 46063
mp 1920 45996 46064
intro 46065
imp 3791 89
all 46067
imp 46068 89
spec 1829 5 5729
spec 46069 1 46070
imp 4095 89
all 46072
imp 46073 89
imp 2939 89
all 46075
imp 46076 89
spec 46075 5 5729
spec 4077 1 5729
mp 1822 46079 5729
intro 46080
mp 4079 46078 46081
intro 46082
mp 46077 5729 46083
intro 46084
gen 46085
mp 1824 5729 46086
intro 46087
dne 46088
mp 46074 5729 46089
intro 46090
gen 46091
mp 1827 46071 46092
intro 46093
dne 46094
gen 46095
gen 46096
mp 1830 46066 46097
intro 46098
imp 409 46069
all 46100
all 46101
= 7 6
imp 46103 89
all 46104
imp 46105 89
imp 37902 46069
imp 2379 1795
imp 46108 89
imp 46109 89
all 46110
imp 46111 89
imp 1805 2391
imp 2345 46113
imp 46114 89
imp 46112 46115
imp 46116 89
imp 46117 89
imp 1763 46118
imp 46119 89
imp 46120 89
imp 2364 46121
imp 46122 89
imp 46123 89
all 46124
imp 46125 89
imp 46126 89
all 46127
imp 46128 89
imp 409 46129
all 46130
spec 46131 208 5729
spec 46107 1 46132
spec 107 208 5729
mp 46106 46133 46134
gen 46135
intro 46136
all 46107
imp 46101 46138
all 46139
imp 1503 1828
all 46141
ind 46101
imp 112 201
imp 811 46144
spec 27787 0 27788
spec 46145 1 46146
mp 1503 46147 5729
mp 112 46148 36172
mp 195 27782 46149
intro 46150
dne 46151
intro 46152
gen 46153
mp 46142 46143 46154
imp 1845 89
imp 1360 2269
imp 42863 4019
imp 46158 89
imp 46159 89
all 46160
imp 46161 89
imp 46162 4027
imp 46163 89
imp 46164 89
imp 46157 46165
imp 46166 89
imp 46167 89
imp 42848 46168
imp 46169 89
imp 46170 89
all 46171
imp 46172 89
spec 46067 0 5729
imp 1845 2269
= 64 5
imp 46176 89
imp 42620 46177
imp 46178 89
imp 46179 89
all 46180
imp 46181 89
imp 207 1895
imp 1889 46183
imp 46184 89
imp 46182 46185
imp 46186 89
imp 46187 89
imp 36211 46188
imp 46189 89
imp 46190 89
imp 46175 46191
imp 46192 89
spec 46171 1 5729
mp 46175 5729 36226
imp 42514 835
imp 46196 89
imp 46197 89
imp 807 46198
imp 46199 89
imp 46200 89
all 46201
imp 46202 89
imp 46203 89
all 46204
imp 46205 89
imp 56 89
imp 46206 46207
imp 46208 89
spec 46180 51 5729
spec 1678 17 5729
mp 46206 5729 46211
mp 56 46212 25321
intro 46213
mp 46209 46210 46214
intro 46215
mp 46182 5729 46216
mp 46184 46217 37998
intro 46218
mp 46187 36227 46219
intro 46220
mp 46190 46195 46221
intro 46222
mp 46193 46194 46223
intro 46224
mp 46173 46174 46225
intro 46226
mp 46069 5729 46227
intro 46228
imp 29889 89
all 46230
imp 46231 89
imp 6294 89
all 46233
imp 46234 89
imp 453 46235
spec 46236 1 5729
+ 794 1
= 46238 17
imp 46239 89
all 46240
imp 46241 89
= 7 794
imp 46243 89
all 46244
imp 46245 89
= 184 45399
imp 46247 89
all 46248
imp 46249 89
+ 45399 1
= 46251 5
imp 46252 89
all 46253
imp 46254 89
imp 46255 201
imp 46250 46256
s 55
spec 27787 46258 27788
spec 46257 5 46259
= 208 46258
imp 18287 201
spec 125 208 5729
spec 46262 46258 46263
= 1 794
= 794 1
= 794 208
refl 46258
law 46268
subst 46267 55 1 25321 46269
subst 46266 208 4774 18308 46270
subst 46266 4774 246 18289 46271
subst 46265 46258 246 46272 46269
subst 18287 246 46258 46273 18309
mp 46261 46264 46274
mp 46246 46260 46275
= 3196 17
imp 46277 89
all 46278
imp 46279 89
= 46238 3092
imp 46281 89
all 46282
imp 46283 89
= 46251 19624
imp 46285 89
all 46286
imp 46287 89
= 19625 5
imp 46289 89
all 46290
imp 46291 89
imp 46292 46255
imp 46288 46293
+ 45767 1
= 46295 17
imp 46296 89
all 46297
imp 46298 89
= 46295 5
imp 46300 89
all 46301
imp 46302 89
imp 123 46303
imp 46299 46304
all 46305
spec 140 46258 5729
spec 46306 268 46307
spec 46294 5 46308
= 46251 3060
imp 46310 89
all 46311
imp 46312 89
imp 123 46313
imp 255 46314
imp 2113 46315
= 46251 18613
imp 46317 89
all 46318
imp 46319 89
imp 123 46320
imp 255 46321
imp 2345 46322
all 46323
= 46251 163
imp 46325 89
all 46326
imp 46327 89
imp 123 46328
imp 255 46329
imp 1889 46330
all 46331
all 46332
spec 1691 51 5729
spec 46333 127 46334
spec 46324 1 46335
spec 46316 1 46336
imp 1760 89
imp 6387 89
imp 46339 3195
spec 589 127 5729
spec 46340 51 46341
mp 46338 46342 5729
mp 1804 46337 46343
= 1806 0
mul0 127
law 46346
subst 46345 0 1 27832 46347
subst 3201 268 0 46348 34994
mp 1360 5729 46349
intro 46350
mp 206 46351 36174
intro 46352
mp 9621 36173 46353
mp 259 46344 46354
mp 107 46355 19639
mp 46284 46309 46356
imp 37395 46292
spec 125 268 5729
spec 46358 5 46359
mp 1891 46360 5729
mp 46280 46357 46361
mp 46242 46276 46362
mp 409 46237 46363
imp 3655 89
all 46365
imp 46366 89
imp 5693 89
all 46368
imp 46369 89
imp 32820 89
all 46371
imp 46372 89
= 313 0
imp 5509 46374
imp 3400 46374
imp 19740 5246
all 46377
all 46378
imp 46379 19783
imp 46380 89
imp 46381 89
imp 807 46382
imp 46383 89
imp 46384 89
all 46385
imp 46386 89
imp 46387 89
all 46388
imp 46389 89
imp 46390 3605
imp 46391 89
imp 46392 89
all 46393
imp 46394 89
imp 46395 5682
imp 46396 89
imp 46397 89
imp 46376 46398
imp 46399 89
imp 46400 89
imp 46375 46401
imp 46402 89
imp 46403 89
all 46404
imp 46405 89
spec 46371 183 5729
= 183 0
imp 3406 46408
imp 1082 46408
imp 19680 3424
all 46411
all 46412
imp 46413 19723
imp 46414 89
imp 46415 89
imp 807 46416
imp 46417 89
imp 46418 89
all 46419
imp 46420 89
imp 46421 89
all 46422
imp 46423 89
imp 46424 28746
imp 46425 89
imp 46426 89
all 46427
imp 46428 89
imp 2346 3451
imp 3388 46430
imp 46431 89
imp 46429 46432
imp 46433 89
imp 46434 89
imp 46410 46435
imp 46436 89
imp 46437 89
imp 46409 46438
imp 46439 89
spec 46404 5 5729
mp 3406 5729 5729
intro 46442
dne 46443
intro 46444
mp 46409 5729 46445
mp 1082 5729 5729
intro 46447
dne 46448
intro 46449
mp 46410 5729 46450
imp 5115 2320
all 46452
all 46453
= 44988 5120
imp 46455 89
all 46456
imp 46457 89
+ 5125 31919
= 17 46459
imp 46460 89
all 46461
imp 46462 89
imp 46463 89
imp 46458 46464
imp 46465 89
imp 46466 89
imp 46454 46467
imp 46468 89
imp 46469 89
imp 807 46470
imp 46471 89
imp 46472 89
all 46473
imp 46474 89
imp 46475 89
all 46476
imp 46477 89
* 18254 5
= 46479 142
imp 46480 89
imp 46478 46481
imp 46482 89
spec 46427 18254 5729
= 44005 19685
imp 46485 89
all 46486
imp 46487 89
+ 19690 44003
= 17 46489
imp 46490 89
all 46491
imp 46492 89
imp 46493 89
imp 46488 46494
imp 46495 89
imp 46496 89
imp 46413 46497
imp 46498 89
imp 46499 89
imp 807 46500
imp 46501 89
imp 46502 89
all 46503
imp 46504 89
imp 46505 89
all 46506
imp 46507 89
imp 3477 46508
spec 44062 17 44063
spec 46509 1 46510
mp 2379 46511 5729
mp 46478 5729 46512
= 30354 1
* 542 64
= 30339 1
= 30339 3446
refl 46515
law 46518
subst 46517 64 127 5729 46519
subst 46516 30289 142 5729 46520
= 1 30339
* 1 18613
= 30345 59
refl 46523
law 46525
subst 46524 18613 1931 18627 46526
spec 36739 5 36740
* 2347 5
= 30361 2220
refl 46529
law 46531
subst 46530 2347 18254 18328 46532
= 1 30361
spec 30304 5 36749
subst 46534 46529 46515 46535 46532
subst 46516 46529 46479 46533 46536
subst 46516 46479 46523 46528 46537
subst 46516 46523 41392 46527 46538
subst 46522 46515 41392 46539 46519
subst 46514 46523 41392 46527 46528
subst 46514 41392 46515 46540 46541
subst 46514 46515 142 46521 46542
mp 46480 46513 46543
intro 46544
mp 46483 46484 46545
intro 46546
mp 46429 5729 46547
= 3446 0
mul0 542
law 46550
subst 46549 0 127 9736 46551
= 1 41413
refl 30289
law 46554
subst 46553 30289 142 5729 46555
subst 15653 30289 0 46552 46556
mp 1082 5729 46557
intro 46558
mp 1890 7865 46559
intro 46560
intro 46561
mp 46431 46548 46562
intro 46563
mp 46434 46451 46564
intro 46565
mp 46437 46446 46566
intro 46567
mp 46440 46441 46568
intro 46569
mp 46406 46407 46570
intro 46571
intro 46572
mp 1794 5729 5729
intro 46574
intro 46575
mp 46108 5729 46576
intro 46577
dne 46578
mp 1794 46573 46579
intro 46580
mp 2379 5729 5729
intro 46582
intro 46583
mp 46108 5729 46584
intro 46585
dne 46586
mp 2379 46581 46587
intro 46588
mp 46109 46589 5729
mp 46373 5729 46590
intro 46591
gen 46592
mp 46111 5729 46593
intro 46594
dne 46595
intro 46596
mp 46114 5729 5729
intro 46598
intro 46599
mp 46116 5729 46600
intro 46601
dne 46602
mp 46114 46597 46603
intro 46604
mp 46112 5729 5729
intro 46606
intro 46607
mp 46116 5729 46608
intro 46609
dne 46610
mp 46112 46605 46611
intro 46612
mp 46117 5729 5729
intro 46614
intro 46615
mp 46119 5729 46616
intro 46617
dne 46618
mp 46117 46613 46619
intro 46620
mp 46119 5729 43423
intro 46622
dne 46623
mp 1763 46621 46624
intro 46625
mp 46120 5729 5729
intro 46627
intro 46628
mp 46122 5729 46629
intro 46630
dne 46631
mp 46120 46626 46632
intro 46633
mp 2364 5729 5729
intro 46635
intro 46636
mp 46122 5729 46637
intro 46638
dne 46639
mp 2364 46634 46640
intro 46641
mp 46123 46642 5729
mp 46370 5729 46643
intro 46644
gen 46645
mp 46125 5729 46646
intro 46647
dne 46648
mp 46367 5729 46649
intro 46650
gen 46651
mp 46128 46364 46652
intro 46653
dne 46654
mp 46232 5729 46655
intro 46656
gen 46657
mp 1893 5729 46658
intro 46659
dne 46660
mp 46069 5729 46661
intro 46662
mp 1895 46229 46663
intro 46664
dne 46665
mp 46069 5729 46666
intro 46667
mp 206 5729 5729
intro 46669
dne 46670
intro 46671
intro 46672
mp 46184 46217 46673
intro 46674
mp 46187 36227 46675
intro 46676
mp 46190 46195 46677
intro 46678
mp 46193 46194 46679
intro 46680
mp 46173 46174 46681
intro 46682
mp 46069 5729 46683
intro 46684
mp 207 46668 46685
intro 46686
dne 46687
mp 46069 5729 46688
intro 46689
intro 30105
mp 46184 46217 46691
intro 46692
mp 46187 36227 46693
intro 46694
mp 46190 46195 46695
intro 46696
mp 46193 46194 46697
intro 46698
mp 46173 46174 46699
intro 46700
mp 46069 5729 46701
intro 46702
mp 46156 46690 46703
intro 46704
dne 46705
intro 46706
imp 3154 46235
spec 46708 1 5729
imp 136 201
imp 870 46710
spec 27787 5 27788
spec 46711 17 46712
mp 409 46713 5729
= 695 6
imp 46715 89
all 46716
imp 46717 89
imp 46718 136
spec 282 5 5729
spec 46719 17 46720
mp 616 46721 5729
mp 405 46714 46722
mp 453 46709 46723
intro 46724
gen 46725
mp 46131 46707 46726
intro 46727
gen 46728
intro 46729
gen 46730
mp 46140 46155 46731
mp 46102 46137 46732
gen 46733
mp 1830 46099 46734
intro 46735
s 25377
+ 46737 1
= 46738 19685
imp 46739 89
all 46740
imp 46741 89
+ 19690 25377
= 17 46743
imp 46744 89
all 46745
imp 46746 89
imp 46747 89
imp 46742 46748
imp 46749 89
imp 46750 89
imp 19683 46751
imp 46752 89
imp 46753 89
imp 807 46754
imp 46755 89
imp 46756 89
all 46757
imp 46758 89
imp 46759 89
all 46760
imp 46761 89
= 7 411
imp 46763 89
all 46764
imp 46765 89
* 1 411
+ 46767 5
= 542 46768
imp 46769 89
all 46770
imp 46771 89
imp 46772 89
imp 46766 46773
imp 46774 89
imp 46775 355
imp 19680 46776
all 46777
all 46778
imp 46779 89
imp 46750 46780
imp 46781 89
imp 46782 89
all 46783
imp 46784 89
imp 46785 89
all 46786
imp 558 355
imp 19740 46788
all 46789
all 46790
imp 46791 89
imp 19782 46792
imp 46793 89
imp 46794 89
all 46795
imp 46796 89
imp 46797 89
all 46798
imp 46799 89
= 853 722
imp 46801 89
all 46802
imp 46803 89
imp 46804 89
imp 719 46805
imp 46806 89
imp 46807 355
imp 713 46808
all 46809
all 46810
imp 46811 89
imp 709 46812
imp 46813 89
imp 46814 89
all 46815
imp 46816 89
imp 46817 89
all 46818
imp 46819 89
all 46820
all 46821
spec 745 5 5729
spec 46822 1 46823
spec 743 313 46824
spec 46800 3309 46825
s 25402
+ 46827 1
= 46828 19745
imp 46829 89
all 46830
imp 46831 89
+ 19750 25402
= 17 46833
imp 46834 89
all 46835
imp 46836 89
imp 46837 89
imp 46832 46838
imp 46839 89
imp 46840 89
imp 19743 46841
imp 46842 89
imp 46843 89
imp 807 46844
imp 46845 89
imp 46846 89
all 46847
imp 46848 89
imp 46849 89
all 46850
imp 46851 89
imp 4286 2320
all 46853
all 46854
s 25533
+ 46856 1
= 46857 4292
imp 46858 89
all 46859
imp 46860 89
+ 4297 25533
= 17 46862
imp 46863 89
all 46864
imp 46865 89
imp 46866 89
imp 46861 46867
imp 46868 89
imp 46869 89
imp 46855 46870
imp 46871 89
imp 46872 89
imp 807 46873
imp 46874 89
imp 46875 89
all 46876
imp 46877 89
imp 46878 89
all 46879
imp 46880 89
= 127 800
imp 46882 89
all 46883
imp 46884 89
imp 46885 89
imp 798 46886
imp 46887 89
= 394 2121
imp 46889 89
all 46890
imp 46891 89
imp 46892 89
imp 2120 46893
imp 46894 89
imp 45336 46895
imp 19740 46896
all 46897
all 46898
= 127 46833
imp 46900 89
all 46901
imp 46902 89
imp 46903 89
imp 46832 46904
imp 46905 89
imp 46906 89
imp 46899 46907
imp 46908 89
imp 46909 89
imp 46888 46910
imp 46911 89
imp 46912 89
all 46913
imp 46914 89
spec 46879 5 5729
spec 46913 1 5729
= 773 45767
imp 46918 89
all 46919
imp 46920 89
+ 45772 51
= 142 46922
imp 46923 89
all 46924
imp 46925 89
imp 46926 89
imp 46921 46927
imp 46928 89
= 246 903
imp 46930 89
all 46931
imp 46932 89
* 51 142
s 46934
= 7 46935
imp 46936 89
all 46937
imp 46938 89
* 1 46935
+ 46940 5
= 394 46941
imp 46942 89
all 46943
imp 46944 89
imp 46945 89
imp 46939 46946
imp 46947 89
imp 46948 45764
imp 24104 46949
spec 46778 0 5729
spec 46950 51 46951
spec 250 394 5729
mp 46933 46952 46953
mp 46929 46954 5729
mp 807 5729 46955
= 5 549
imp 46957 89
* 815 394
s 46959
= 1766 46960
imp 46961 89
all 46962
imp 46963 89
* 1 46960
+ 46965 1764
= 542 46966
imp 46967 89
all 46968
imp 46969 89
imp 46970 89
imp 46964 46971
imp 46972 89
= 18200 1276
imp 46974 89
all 46975
imp 46976 89
= 18235 1241
imp 46978 89
all 46979
imp 46980 89
* 18234 542
s 46982
= 7 46983
imp 46984 89
all 46985
imp 46986 89
* 1 46983
+ 46988 5
= 549 46989
imp 46990 89
all 46991
imp 46992 89
imp 46993 89
imp 46987 46994
imp 46995 89
* 18234 142
s 46997
= 7 46998
imp 46999 89
all 47000
imp 47001 89
* 1 46998
+ 47003 5
= 394 47004
imp 47005 89
all 47006
imp 47007 89
imp 47008 89
imp 47002 47009
imp 47010 89
imp 46996 47011
imp 46981 47012
imp 729 46775
imp 4286 47014
all 47015
spec 47016 6 5729
spec 47013 25809 47017
= 18235 6
imp 47019 89
all 47020
imp 47021 89
imp 20263 47022
spec 190 6 5729
spec 47023 549 47024
mp 1170 47025 5729
mp 46977 47018 47026
* 313 542
s 47028
= 7 47029
imp 47030 89
all 47031
imp 47032 89
* 1 47029
+ 47034 5
= 549 47035
imp 47036 89
all 47037
imp 47038 89
imp 47039 89
imp 47033 47040
imp 47041 89
= 2116 46983
imp 47043 89
all 47044
imp 47045 89
+ 46988 2114
= 549 47047
imp 47048 89
all 47049
imp 47050 89
imp 47051 89
imp 47046 47052
imp 47053 89
imp 47042 47054
imp 35800 47055
* 815 549
s 47057
= 2307 47058
imp 47059 89
all 47060
imp 47061 89
* 1 47058
+ 47063 2305
= 720 47064
imp 47065 89
all 47066
imp 47067 89
imp 47068 89
imp 47062 47069
imp 47070 89
imp 729 47071
imp 1272 47072
all 47073
spec 47074 5 5729
spec 47056 1 47075
mp 1170 47076 5729
all 47016
imp 2811 863
all 47079
all 47080
imp 654 47042
imp 10790 47082
imp 47081 47083
* 183 853
s 47085
= 7 47086
imp 47087 89
all 47088
imp 47089 89
* 1 47086
+ 47091 5
= 1090 47092
imp 47093 89
all 47094
imp 47095 89
imp 47096 89
imp 47090 47097
imp 47098 89
imp 47099 729
imp 2659 47100
all 47101
all 47102
imp 46775 729
imp 4286 47104
imp 47103 47105
all 47106
* 183 1090
s 47108
= 7 47109
imp 47110 89
all 47111
imp 47112 89
* 1 47109
+ 47114 5
= 1233 47115
imp 47116 89
all 47117
imp 47118 89
imp 47119 89
imp 47113 47120
imp 47121 89
imp 47122 862
imp 541 47123
all 47124
all 47125
imp 558 862
imp 870 47127
imp 47126 47128
all 47129
all 47130
* 183 1233
s 47132
= 7 47133
imp 47134 89
all 47135
imp 47136 89
* 1 47133
+ 47138 5
= 1138 47139
imp 47140 89
all 47141
imp 47142 89
imp 47143 89
imp 47137 47144
imp 47145 89
= 1090 551
imp 47147 89
all 47148
imp 47149 89
imp 47150 89
imp 548 47151
imp 47152 89
imp 47146 47153
imp 541 47154
all 47155
all 47156
= 720 673
imp 47158 89
all 47159
imp 47160 89
imp 47161 89
imp 671 47162
imp 47163 89
imp 47164 47099
imp 870 47165
imp 47157 47166
all 47167
all 47168
all 47169
* 183 1138
s 47171
= 7 47172
imp 47173 89
all 47174
imp 47175 89
* 1 47172
+ 47177 5
= 1101 47178
imp 47179 89
all 47180
imp 47181 89
imp 47182 89
imp 47176 47183
imp 47184 89
imp 47185 558
imp 541 47186
all 47187
all 47188
imp 877 47122
imp 870 47190
imp 47189 47191
all 47192
all 47193
all 47194
all 47195
= 1130 855
imp 47197 89
all 47198
imp 47199 89
imp 47200 89
imp 852 47201
imp 47202 89
imp 47203 558
imp 541 47204
all 47205
all 47206
= 1138 551
imp 47208 89
all 47209
imp 47210 89
imp 47211 89
imp 548 47212
imp 47213 89
imp 877 47214
imp 870 47215
imp 47207 47216
all 47217
all 47218
all 47219
all 47220
all 47221
spec 886 394 5729
spec 47222 142 47223
spec 47196 127 47224
spec 47170 17 47225
spec 47131 1076 47226
spec 47107 5 47227
spec 47084 1 47228
mp 47078 47229 5729
mp 19680 47230 5729
mp 355 47231 5729
mp 46775 47077 47232
mp 46973 47027 47233
intro 47234
imp 3202 20263
imp 136 47236
spec 225 5 5729
spec 47237 549 47238
spec 46719 549 46720
mp 19680 47240 5729
mp 9697 47239 47241
mp 46958 47242 5729
mp 1170 47235 47243
mp 1778 5729 47244
intro 47245
* 17 1090
s 47247
+ 47248 1
* 18193 142
s 47250
= 47249 47251
imp 47252 89
all 47253
imp 47254 89
* 1 47251
+ 47256 47247
= 394 47257
imp 47258 89
all 47259
imp 47260 89
imp 47261 89
imp 47255 47262
imp 47263 89
subst 1835 5 549 5729 8484
* 2815 142
s 47266
= 2116 47267
imp 47268 89
all 47269
imp 47270 89
* 1 47267
+ 47272 2114
= 394 47273
imp 47274 89
all 47275
imp 47276 89
imp 47277 89
imp 47271 47278
imp 47279 89
= 7 39587
imp 47281 89
all 47282
imp 47283 89
* 1 39587
+ 47285 5
= 142 47286
imp 47287 89
all 47288
imp 47289 89
imp 47290 89
imp 47284 47291
imp 47292 89
= 1077 39587
imp 47294 89
all 47295
imp 47296 89
+ 47285 549
= 142 47298
imp 47299 89
all 47300
imp 47301 89
imp 47302 89
imp 47297 47303
imp 47304 89
= 6677 28337
imp 47306 89
all 47307
imp 47308 89
* 1 28337
+ 47310 720
= 394 47311
imp 47312 89
all 47313
imp 47314 89
imp 47315 89
imp 47309 47316
imp 47317 89
= 7 28337
imp 47319 89
all 47320
imp 47321 89
+ 47310 5
= 394 47323
imp 47324 89
all 47325
imp 47326 89
imp 47327 89
imp 47322 47328
imp 47329 89
imp 47330 36080
imp 47318 47331
= 184 30670
imp 47333 89
all 47334
imp 47335 89
* 1 30670
+ 47337 17
= 542 47338
imp 47339 89
all 47340
imp 47341 89
imp 47342 89
imp 47336 47343
imp 47344 89
= 7 30670
imp 47346 89
all 47347
imp 47348 89
+ 47337 5
= 542 47350
imp 47351 89
all 47352
imp 47353 89
imp 47354 89
imp 47349 47355
imp 47356 89
imp 47357 119
imp 47345 47358
all 47359
= 184 47029
imp 47361 89
all 47362
imp 47363 89
+ 47034 17
= 549 47365
imp 47366 89
all 47367
imp 47368 89
imp 47369 89
imp 47364 47370
imp 47371 89
imp 47042 119
imp 47372 47373
all 47374
all 47375
= 720 492
imp 47377 89
all 47378
imp 47379 89
imp 47380 89
imp 490 47381
imp 47382 89
= 720 647
imp 47384 89
all 47385
imp 47386 89
imp 47387 89
imp 646 47388
imp 47389 89
imp 47390 119
imp 47383 47391
all 47392
all 47393
all 47394
spec 660 127 5729
spec 47395 17 47396
spec 47376 549 47397
spec 47360 542 47398
spec 47332 1 47399
* 1276 394
s 47401
= 1077 47402
imp 47403 89
all 47404
imp 47405 89
* 1 47402
+ 47407 549
= 542 47408
imp 47409 89
all 47410
imp 47411 89
imp 47412 89
imp 47406 47413
imp 47414 89
= 6677 1276
imp 47416 89
all 47417
imp 47418 89
= 5250 1241
imp 47420 89
all 47421
imp 47422 89
* 1241 542
s 47424
= 7 47425
imp 47426 89
all 47427
imp 47428 89
* 1 47425
+ 47430 5
= 549 47431
imp 47432 89
all 47433
imp 47434 89
imp 47435 89
imp 47429 47436
imp 47437 89
imp 47438 47330
imp 47423 47439
spec 47016 549 5729
spec 47440 542 47441
spec 107 1076 5729
mp 47419 47442 47443
mp 47415 47444 5729
mp 47305 47400 47445
= 184 455
imp 47447 89
all 47448
imp 47449 89
* 1 455
+ 47451 17
= 394 47452
imp 47453 89
all 47454
imp 47455 89
imp 47456 89
imp 47450 47457
imp 47458 89
subst 47459 5 549 5729 5729
mp 47293 47446 47460
subst 47280 542 1 47461 5729
subst 47264 549 5 47265 47462
mp 1778 5729 47463
intro 47464
mp 46958 47246 47465
intro 47466
dne 47467
intro 47468
intro 47469
gen 47470
gen 47471
mp 19683 5729 47472
mp 46750 47473 5729
intro 47474
mp 46753 46956 47475
intro 47476
mp 46756 46917 47477
intro 47478
mp 46915 46916 47479
intro 47480
intro 47481
mp 46779 5729 5729
intro 47483
intro 47484
mp 46781 5729 47485
intro 47486
dne 47487
mp 46779 47482 47488
intro 47489
mp 46750 5729 5729
intro 47491
intro 47492
mp 46781 5729 47493
intro 47494
dne 47495
mp 46750 47490 47496
intro 47497
mp 46782 47498 5729
mp 46881 5729 47499
intro 47500
gen 47501
mp 46784 5729 47502
intro 47503
dne 47504
mp 46852 5729 47505
intro 47506
gen 47507
mp 46787 46826 47508
intro 47509
dne 47510
intro 47511
mp 709 5729 5729
intro 47513
intro 47514
mp 1712 5729 47515
intro 47516
dne 47517
mp 709 47512 47518
intro 47519
mp 1711 5729 5729
intro 47521
intro 47522
mp 1712 5729 47523
intro 47524
dne 47525
mp 1711 47520 47526
intro 47527
mp 1713 5729 5729
intro 47529
intro 47530
mp 1715 5729 47531
intro 47532
dne 47533
mp 1713 47528 47534
intro 47535
mp 1715 5729 45715
intro 47537
dne 47538
mp 807 47536 47539
intro 47540
mp 1716 47541 5729
mp 46762 5729 47542
intro 47543
gen 47544
mp 1718 5729 47545
intro 47546
dne 47547
mp 19676 5729 47548
intro 47549
gen 47550
mp 1721 5729 47551
intro 47552
dne 47553
intro 47554
gen 47555
gen 47556
gen 47557
mp 1756 46736 47558
intro 47559
+ 30176 1
= 47561 163
imp 47562 89
all 47563
imp 47564 89
= 1681 30176
imp 47566 89
all 47567
imp 47568 89
= 2028 10477
imp 47570 89
all 47571
imp 47572 89
+ 10477 1
= 47574 5
imp 47575 89
all 47576
imp 47577 89
imp 47578 19599
imp 47573 47579
spec 20032 3734 20034
spec 47580 70 47581
= 19998 30176
imp 47583 89
all 47584
imp 47585 89
spec 20018 3734 20035
mp 20006 47587 20087
+ 161 17
+ 47589 1
= 47590 30176
imp 47591 89
all 47592
imp 47593 89
= 19998 47589
imp 47595 89
all 47596
imp 47597 89
+ 2026 127
= 20012 47599
imp 47600 89
all 47601
imp 47602 89
+ 47599 1
= 47604 5
imp 47605 89
all 47606
imp 47607 89
imp 47608 20016
imp 47603 47609
+ 163 5
spec 20123 47611 20125
spec 47610 3734 47612
spec 20142 5 20176
mp 20131 47614 20178
mp 255 47615 5729
mp 47598 47613 47616
= 47611 3734
= 47589 1
imp 47619 47608
spec 125 47611 5729
spec 47620 3734 47621
+ 5 5146
= 1 30176
= 30176 1
* 18735 5
* 18734 17
= 47627 1
+ 793 163
+ 30631 161
= 47630 1
+ 5 163
+ 17 161
= 47633 25
refl 47632
law 47635
subst 47634 163 5146 20054 47636
= 47630 20210
refl 47629
law 47639
subst 47638 793 5 41509 47640
subst 47631 47632 47623 47637 47641
* 18734 1
+ 55 1806
= 47643 47644
spec 18279 127 18280
spec 47645 5 47646
subst 47628 47629 47623 47642 47647
= 30176 2220
refl 3734
law 47650
subst 47649 313 18735 18788 47651
subst 47625 47626 47623 47648 47652
subst 47624 3734 47623 47653 47651
+ 5146 5
spec 20048 5 20049
= 47589 42
refl 47611
law 47658
subst 47657 163 5146 20054 47659
subst 47619 47655 47623 47656 47660
subst 47619 47623 3734 47654 47661
mp 47618 47622 47662
mp 47594 47617 47663
mp 47586 47588 47664
mp 47569 47582 47665
= 47574 3092
imp 47667 89
all 47668
imp 47669 89
imp 136 47670
imp 2554 47671
+ 40044 1
= 47673 3060
imp 47674 89
all 47675
imp 47676 89
imp 123 47677
imp 6789 47678
all 47679
+ 27904 1
= 47681 163
imp 47682 89
all 47683
imp 47684 89
imp 123 47685
imp 20856 47686
all 47687
all 47688
spec 172 313 5729
spec 47689 17 47690
spec 47680 5 47691
spec 47672 1 47692
mp 1359 47693 5729
mp 123 47694 5729
mp 47565 47666 47695
intro 47696
intro 47697
intro 47698
gen 47699
gen 47700
gen 47701
gen 47702
mp 1692 47560 47703
intro 47704
= 51 800
imp 47706 89
all 47707
imp 47708 89
imp 47709 89
imp 798 47710
imp 47711 89
= 51 348
imp 47713 89
all 47714
imp 47715 89
imp 47716 89
imp 337 47717
imp 47718 89
s 26339
+ 47720 1
= 47721 817
imp 47722 89
all 47723
imp 47724 89
+ 822 26339
= 51 47726
imp 47727 89
all 47728
imp 47729 89
imp 47730 89
imp 47725 47731
imp 47732 89
imp 47719 47733
imp 811 47734
all 47735
all 47736
imp 47712 89
imp 47737 47738
imp 47739 89
imp 47740 89
imp 47712 47741
imp 47742 89
imp 47743 89
all 47744
imp 47745 89
spec 1676 51 5729
s 24729
= 773 47748
imp 47749 89
all 47750
imp 47751 89
* 1 47748
+ 47753 51
= 51 47754
imp 47755 89
all 47756
imp 47757 89
imp 47758 89
imp 47752 47759
imp 47760 89
* 183 51
s 47762
= 7 47763
imp 47764 89
all 47765
imp 47766 89
* 1 47763
+ 47768 5
= 51 47769
imp 47770 89
all 47771
imp 47772 89
imp 47773 89
imp 47767 47774
imp 47775 89
+ 20060 1
* 815 51
s 47778
= 47777 47779
imp 47780 89
all 47781
imp 47782 89
* 1 47779
+ 47784 5146
= 51 47785
imp 47786 89
all 47787
imp 47788 89
imp 47789 89
imp 47783 47790
imp 47791 89
imp 47776 47792
imp 811 47793
all 47794
all 47795
imp 47761 89
imp 47796 47797
imp 47798 89
imp 47799 89
imp 47761 47800
imp 47801 89
spec 47744 51 5729
+ 772 0
= 47804 47748
spec 47750 0 5729
= 47804 1
+ 51 51
= 1 47748
= 47748 1
= 1 47808
= 47808 1
+ 51 0
s 47813
= 47814 208
refl 47814
law 47816
subst 47815 47813 51 39388 47817
addS 51 0
law 47819
subst 47812 47814 772 47818 47820
refl 47808
law 47822
subst 47811 47808 772 47821 47823
= 47748 208
refl 47748
law 47826
subst 47825 24729 51 24741 47827
subst 47810 772 47808 47824 47828
subst 47809 47748 47808 47829 47827
+ 47808 0
add0 47808
law 47832
= 47804 18293
refl 47804
law 47835
subst 47834 772 47808 47824 47836
subst 47807 47831 47808 47833 47837
subst 47807 47808 47748 47830 47838
mp 47805 47806 47839
intro 47840
mp 47752 5729 47841
* 0 47748
+ 47843 51
= 51 47844
spec 47756 0 5729
= 1 47844
= 47844 1
+ 0 51
spec 3 51 5729
= 47844 4774
= 47843 1
* 0 47808
spec 49 47808 5729
= 47843 48
refl 47843
law 47856
subst 47855 47748 47808 47829 47857
subst 47852 47853 0 47854 47858
refl 47844
law 47860
subst 47851 47843 0 47859 47861
subst 47848 47849 51 47850 47862
subst 47847 47844 51 47863 47861
mp 47845 47846 47864
intro 47865
mp 47758 47842 47866
intro 47867
mp 47761 5729 47868
= 2 17
imp 47870 89
all 47871
imp 47872 89
imp 112 20263
imp 5743 47874
spec 42488 0 42489
spec 47875 5 47876
mp 811 47877 5729
spec 112 5 5729
mp 47873 47878 47879
mp 42484 42485 47880
intro 47881
dne 47882
intro 47883
intro 47884
gen 47885
gen 47886
mp 47796 5729 47887
mp 47761 47888 47868
intro 47889
mp 47799 47869 47890
intro 47891
mp 47802 47803 47892
intro 47893
mp 47746 47747 47894
intro 47895
gen 47896
mp 1679 47705 47897
intro 47898
spec 947 1 5729
imp 42484 1504
= 1231 394
imp 1303 1571
imp 47903 89
imp 47904 89
imp 2515 47905
imp 47906 89
imp 47907 89
imp 47902 47908
imp 47909 89
imp 47910 89
all 47911
imp 47912 89
imp 47913 89
all 47914
imp 47915 89
imp 47916 89
all 47917
imp 47918 89
imp 47919 89
all 47920
imp 47921 89
imp 35133 47922
imp 47923 89
imp 47901 47924
imp 47925 89
* 52 51
= 47927 1
= 18295 5
= 19176 17
= 1566 5
imp 47931 6066
imp 972 47932
imp 1070 47933
imp 1070 47934
imp 47930 47935
= 15863 127
imp 1173 4648
imp 47938 89
imp 47939 89
imp 807 47940
imp 47941 89
imp 47942 89
all 47943
imp 47944 89
imp 47945 89
all 47946
imp 47947 89
imp 6092 1504
imp 2620 1571
imp 47950 89
imp 47951 89
imp 1402 47952
imp 47953 89
imp 47954 89
imp 6098 47955
imp 47956 89
imp 47957 89
all 47958
imp 47959 89
imp 47960 89
all 47961
imp 47962 89
imp 47963 89
all 47964
imp 47965 89
imp 47966 89
all 47967
imp 47968 89
imp 6097 47969
imp 47970 89
imp 47949 47971
imp 47972 89
imp 1567 47973
imp 972 47974
imp 28969 47975
imp 47948 47976
imp 47937 47977
all 47978
= 15649 142
imp 6150 1504
imp 3898 1571
imp 47982 89
imp 47983 89
imp 2596 47984
imp 47985 89
imp 47986 89
imp 6156 47987
imp 47988 89
imp 47989 89
all 47990
imp 47991 89
imp 47992 89
all 47993
imp 47994 89
imp 47995 89
all 47996
imp 47997 89
imp 47998 89
all 47999
imp 48000 89
imp 6155 48001
imp 48002 89
imp 47981 48003
imp 48004 89
imp 1567 48005
imp 972 48006
imp 1623 48007
imp 1541 48008
imp 47980 48009
all 48010
all 48011
= 5575 542
imp 48013 89
all 48014
imp 48015 89
imp 48016 1504
= 1089 853
imp 1166 1571
imp 48019 89
imp 48020 89
imp 5943 48021
imp 48022 89
imp 48023 89
imp 48018 48024
imp 48025 89
imp 48026 89
all 48027
imp 48028 89
imp 48029 89
all 48030
imp 48031 89
imp 48032 89
all 48033
imp 48034 89
imp 48035 89
all 48036
imp 48037 89
imp 15694 48038
imp 48039 89
imp 48017 48040
imp 48041 89
imp 1567 48042
imp 1200 48043
imp 1303 48044
imp 2515 48045
imp 47902 48046
all 48047
all 48048
all 48049
= 1077 549
imp 48051 89
all 48052
imp 48053 89
imp 48054 1082
= 6998 1090
imp 1129 40255
imp 48057 89
imp 48058 89
imp 48056 48059
imp 48060 89
imp 48061 89
all 48062
imp 48063 89
imp 48064 89
all 48065
imp 48066 89
imp 48067 89
all 48068
imp 48069 89
imp 48070 89
all 48071
imp 48072 89
imp 15705 48073
imp 48074 89
imp 48055 48075
imp 48076 89
imp 1305 48077
imp 1200 48078
imp 1426 48079
imp 1268 48080
imp 6042 48081
all 48082
all 48083
all 48084
all 48085
= 6677 542
imp 48087 89
all 48088
imp 48089 89
imp 48090 1082
= 1084 720
imp 48092 89
all 48093
imp 48094 89
= 1089 1233
imp 7034 1209
imp 48097 89
imp 48098 89
imp 48096 48099
imp 48100 89
imp 48101 89
all 48102
imp 48103 89
imp 48104 89
all 48105
imp 48106 89
imp 48107 89
all 48108
imp 48109 89
imp 48110 89
all 48111
imp 48112 89
imp 48095 48113
imp 48114 89
imp 48091 48115
imp 48116 89
imp 1305 48117
imp 1200 48118
imp 1303 48119
imp 1402 48120
imp 7893 48121
all 48122
all 48123
all 48124
all 48125
all 48126
spec 1498 5 5729
spec 48127 5 48128
spec 48086 51 48129
spec 48050 0 48130
spec 48012 1 48131
spec 47979 1 48132
spec 47936 51 48133
mp 47929 48134 19180
mp 902 48135 5729
mp 902 48136 5729
mp 846 48137 5729
* 5 51
* 48139 51
= 48140 1
= 48140 52
refl 47927
law 48143
subst 48142 52 1 30131 48144
subst 48141 52 1 30131 48145
mp 47928 48138 48146
mp 47926 5729 48147
intro 48148
gen 48149
mp 946 47900 48150
intro 48151
dne 48152
gen 48153
mp 1648 47899 48154
intro 48155
imp 811 1504
= 1506 394
imp 2515 1574
imp 48159 89
imp 48160 89
imp 48158 48161
imp 48162 89
imp 48163 89
all 48164
imp 48165 89
imp 48166 89
all 48167
imp 48168 89
imp 48169 89
all 48170
imp 48171 89
imp 48172 89
all 48173
imp 48174 89
imp 47873 48175
imp 48176 89
imp 48157 48177
imp 48178 89
* 55 51
= 48180 1
= 11148 5
+ 0 17
= 48183 17
= 48180 5
imp 48185 5770
imp 1032 48186
imp 846 48187
imp 1070 48188
imp 48184 48189
= 1506 127
imp 5799 1504
imp 1402 1574
imp 48193 89
imp 48194 89
imp 5805 48195
imp 48196 89
imp 48197 89
all 48198
imp 48199 89
imp 48200 89
all 48201
imp 48202 89
imp 48203 89
all 48204
imp 48205 89
imp 48206 89
all 48207
imp 48208 89
imp 5804 48209
imp 48210 89
imp 48192 48211
imp 48212 89
imp 1567 48213
imp 1200 48214
imp 1565 48215
imp 47948 48216
imp 48191 48217
all 48218
= 37478 142
imp 5857 1504
imp 2596 1574
imp 48222 89
imp 48223 89
imp 5863 48224
imp 48225 89
imp 48226 89
all 48227
imp 48228 89
imp 48229 89
all 48230
imp 48231 89
imp 48232 89
all 48233
imp 48234 89
imp 48235 89
all 48236
imp 48237 89
imp 5862 48238
imp 48239 89
imp 48221 48240
imp 48241 89
imp 1567 48242
imp 4139 48243
imp 1565 48244
imp 1541 48245
imp 48220 48246
all 48247
all 48248
= 5575 0
imp 48250 89
all 48251
imp 48252 89
imp 48253 1504
= 1506 853
imp 5943 1574
imp 48256 89
imp 48257 89
imp 48255 48258
imp 48259 89
imp 48260 89
all 48261
imp 48262 89
imp 48263 89
all 48264
imp 48265 89
imp 48266 89
all 48267
imp 48268 89
imp 48269 89
all 48270
imp 48271 89
imp 26146 48272
imp 48273 89
imp 48254 48274
imp 48275 89
imp 1567 48276
imp 1200 48277
imp 1565 48278
imp 2515 48279
imp 48158 48280
all 48281
all 48282
all 48283
= 1077 0
imp 48285 89
all 48286
imp 48287 89
imp 48288 1082
= 1506 1090
imp 1565 1206
imp 48291 89
imp 48292 89
imp 1129 48293
imp 48294 89
imp 48295 89
imp 48290 48296
imp 48297 89
imp 48298 89
all 48299
imp 48300 89
imp 48301 89
all 48302
imp 48303 89
imp 48304 89
all 48305
imp 48306 89
imp 48307 89
all 48308
imp 48309 89
imp 33917 48310
imp 48311 89
imp 48289 48312
imp 48313 89
imp 1305 48314
imp 1200 48315
imp 1565 48316
imp 1268 48317
imp 5749 48318
all 48319
all 48320
all 48321
all 48322
spec 48127 0 48128
spec 48323 51 48324
spec 48284 5 48325
spec 48249 1 48326
spec 48219 51 48327
spec 48190 1 48328
spec 3 5 5729
mp 48182 48329 48330
mp 902 48331 5729
mp 846 48332 5729
mp 902 48333 5729
* 793 51
= 48335 1
= 48335 52
refl 48180
law 48338
subst 48337 55 1 25321 48339
subst 48336 52 1 30131 48340
mp 48181 48334 48341
mp 48179 5729 48342
intro 48343
gen 48344
mp 946 47900 48345
intro 48346
dne 48347
gen 48348
mp 1596 48156 48349
intro 48350
spec 196 542 5729
= 6677 5
imp 48353 89
all 48354
imp 48355 89
imp 15620 48356
imp 6992 48357
= 5250 17
imp 48359 89
all 48360
imp 48361 89
= 5250 5
imp 48363 89
all 48364
imp 48365 89
imp 123 48366
imp 48362 48367
all 48368
spec 140 903 5729
spec 48369 394 48370
spec 48358 542 48371
mp 1081 48372 5729
spec 1086 127 5729
mp 1232 48374 5729
intro 48375
mp 1088 48373 48376
mp 48054 48352 48377
intro 48378
dne 48379
intro 48380
mp 1083 5729 48381
imp 5299 3901
imp 48383 89
imp 48384 89
imp 3898 48385
imp 48386 89
imp 48387 89
imp 5943 48388
imp 48389 89
imp 48390 89
imp 32550 48391
imp 48392 89
imp 48393 89
all 48394
imp 48395 89
imp 48396 89
all 48397
imp 48398 89
imp 48399 89
all 48400
imp 48401 89
spec 1224 127 5729
imp 32543 89
imp 4228 48404
imp 48405 89
imp 48406 89
imp 2620 48407
imp 48408 89
imp 48409 89
imp 32542 48410
imp 48411 89
imp 48412 89
imp 32518 48413
imp 48414 89
imp 48415 89
all 48416
imp 48417 89
imp 48418 89
all 48419
imp 48420 89
spec 48400 17 5729
imp 32512 89
imp 4139 48423
imp 48424 89
imp 48425 89
imp 1268 48426
imp 48427 89
imp 48428 89
imp 32510 48429
imp 48430 89
imp 48431 89
imp 32486 48432
imp 48433 89
imp 48434 89
all 48435
imp 48436 89
spec 48419 5 5729
spec 48435 1 5729
mp 1232 5729 5729
mp 1268 5729 5729
mp 1303 5729 5729
mp 1200 5729 5729
mp 1305 48443 5729
intro 48444
mp 1325 48442 48445
intro 48446
mp 1328 48441 48447
intro 48448
mp 1331 48440 48449
intro 48450
mp 1334 48439 48451
intro 48452
mp 48437 48438 48453
intro 48454
mp 48421 48422 48455
intro 48456
mp 48402 48403 48457
intro 48458
intro 48459
mp 1227 48382 48460
intro 48461
intro 48462
intro 48463
intro 48464
intro 48465
intro 48466
gen 48467
gen 48468
gen 48469
gen 48470
gen 48471
gen 48472
gen 48473
mp 1499 48351 48474
intro 48475
= 394 142
= 542 394
* 394 208
= 5215 48479
* 549 208
= 48481 5215
= 549 542
imp 48482 48483
* 720 208
= 48485 236
= 720 5
imp 48486 48487
all 48488
spec 244 542 5729
spec 48489 394 48490
spec 48484 1 48491
= 3446 2347
* 378 542
= 48494 1
* 542 378
= 1 48496
= 48496 1
= 48496 2347
refl 45872
law 48500
subst 48499 69 20598 20604 48501
subst 48498 30258 30246 30418 48502
subst 48497 45872 30246 48503 48501
= 48494 18254
refl 32462
law 48506
subst 48505 69 20598 20604 48507
subst 48495 30504 30246 30548 48508
subst 48495 30246 45872 48504 48509
= 1 48494
* 268 542
= 48512 142
imp 4228 48513
imp 31514 48514
imp 31671 48515
imp 31647 48516
imp 40333 48517
= 3899 394
imp 5299 48519
imp 1166 48520
imp 12531 48521
imp 31714 48522
imp 40366 48523
all 48524
imp 7058 31135
imp 7034 48526
imp 13672 48527
imp 40397 48528
all 48529
all 48530
imp 11921 7948
imp 10351 10869
imp 48533 89
imp 48534 89
imp 11958 48535
imp 48536 89
imp 48537 89
imp 11923 48538
imp 48539 89
imp 48540 89
all 48541
imp 48542 89
imp 48543 89
all 48544
imp 48545 89
imp 48546 89
all 48547
imp 48548 89
imp 48549 89
all 48550
imp 48551 89
imp 11917 48552
imp 48553 89
imp 48532 48554
imp 48555 89
imp 7213 31229
imp 8619 48557
imp 31594 48558
imp 48556 48559
all 48560
all 48561
all 48562
spec 31799 394 31865
spec 48563 142 48564
spec 48531 127 48565
spec 48525 17 48566
spec 48518 5 48567
mp 40301 48568 5729
mp 31584 48569 5729
mp 31514 48570 5729
mp 1402 48571 5729
mp 1623 48572 5729
subst 48511 32462 127 48573 48507
subst 6388 32462 45872 48510 48574
subst 31995 127 45872 48575 31875
subst 36832 30234 31880 32002 32000
subst 36855 31880 30234 48577 36860
subst 36855 30234 45872 48576 48578
subst 48493 69 208 5729 48579
mp 48480 48492 48580
mp 48478 5729 48581
intro 48582
gen 48583
mp 30188 30206 48584
intro 48585
dne 48586
mp 48477 5729 48587
intro 48588
gen 48589
mp 10995 10996 48590
intro 48591
dne 48592
mp 28804 5729 48593
intro 48594
gen 48595
mp 10992 10993 48596
intro 48597
dne 48598
mp 26887 5729 48599
intro 48600
gen 48601
mp 10992 10993 48602
intro 48603
dne 48604
mp 37 5729 48605
intro 48606
gen 48607
mp 1364 30175 48608
intro 48609
dne 48610
mp 119 5729 48611
intro 48612
spec 32286 1 32317
mp 1359 48614 5729
mp 1481 48615 5729
subst 779 1 0 48616 6270
subst 3201 0 1 48617 32320
mp 119 5729 48618
intro 48619
mp 30167 48613 48620
intro 48621
dne 48622
intro 48623
intro 48624
gen 48625
gen 48626
gen 48627
gen 48628
mp 1487 48476 48629
intro 48630
mp 1322 5729 5729
intro 48632
intro 48633
mp 1349 5729 48634
intro 48635
dne 48636
mp 1321 48637 5729
intro 48638
intro 48639
gen 48640
gen 48641
gen 48642
mp 1355 48631 48643
intro 48644
mp 1227 5729 5729
intro 48646
intro 48647
mp 1229 5729 48648
intro 48649
dne 48650
mp 1088 48651 48376
= 32462 127
= 48494 142
* 3186 549
= 48655 394
* 3502 720
= 48657 542
* 3543 853
= 48659 1
= 5250 1104
imp 48661 89
all 48662
imp 48663 89
+ 1109 853
= 17 48665
imp 48666 89
all 48667
imp 48668 89
imp 48669 89
imp 48664 48670
imp 48671 89
imp 48672 89
imp 1099 48673
imp 48674 89
imp 48675 89
imp 807 48676
imp 48677 89
imp 48678 89
all 48679
imp 48680 89
imp 48681 89
all 48682
imp 48683 89
= 6964 7009
imp 48685 89
all 48686
imp 48687 89
+ 7014 1090
= 17 48689
imp 48690 89
all 48691
imp 48692 89
imp 48693 89
imp 48688 48694
imp 48695 89
imp 48696 89
imp 7006 48697
imp 48698 89
imp 48699 89
imp 807 48700
imp 48701 89
imp 48702 89
all 48703
imp 48704 89
imp 48705 89
all 48706
imp 48707 89
imp 12542 36080
imp 48708 48709
imp 13665 119
imp 13009 48711
all 48712
spec 1074 1090 5729
spec 48713 542 48714
spec 48710 17 48715
mp 48684 48716 5729
mp 1129 48717 5729
refl 542
law 48719
subst 3393 542 17 48718 48720
* 36134 853
= 48722 127
= 6677 1141
imp 48724 89
all 48725
imp 48726 89
+ 1146 720
= 17 48728
imp 48729 89
all 48730
imp 48731 89
imp 48732 89
imp 48727 48733
imp 48734 89
imp 48735 89
imp 1137 48736
imp 48737 89
imp 48738 89
imp 807 48739
imp 48740 89
imp 48741 89
all 48742
imp 48743 89
imp 48744 89
all 48745
imp 48746 89
imp 14000 6702
imp 48684 48748
imp 12542 119
imp 7213 48750
all 48751
spec 1074 853 5729
spec 48752 394 48753
spec 48749 5 48754
mp 48747 48755 5729
mp 1166 48756 5729
subst 3673 394 5 48757 12549
* 70 853
= 48759 127
imp 12100 15653
imp 12794 48761
imp 13831 119
imp 1166 48763
all 48764
spec 1074 549 5729
spec 48765 142 48766
spec 48762 1 48767
mp 12089 48768 5729
imp 13516 42639
imp 48770 89
imp 48771 89
imp 807 48772
imp 48773 89
imp 48774 89
all 48775
imp 48776 89
imp 48777 89
all 48778
imp 48779 89
= 1089 4570
= 16578 30467
= 142 720
imp 48782 48783
spec 36075 549 36076
spec 48784 853 48785
= 26276 1
= 1 26037
refl 4570
law 48789
subst 48788 4570 1090 5729 48790
subst 48787 1090 4570 48791 5729
mp 48781 48786 48792
subst 48780 127 549 48793 5729
mp 16363 48769 48794
subst 4229 142 1 48795 12107
subst 48760 1 142 48796 5729
subst 48723 5 394 48758 48797
subst 48660 17 542 48721 48798
intro 48799
mp 1202 5729 5729
intro 48801
intro 48802
mp 1204 5729 48803
intro 48804
dne 48805
mp 1202 48800 48806
intro 48807
intro 48443
intro 48809
mp 1204 5729 48810
intro 48811
dne 48812
mp 1200 48808 48813
intro 48814
mp 1205 5729 5729
intro 48816
intro 48817
mp 1207 5729 48818
intro 48819
dne 48820
mp 1205 48815 48821
intro 48822
mp 1166 5729 5729
intro 48824
intro 48825
mp 1207 5729 48826
intro 48827
dne 48828
mp 1166 48823 48829
intro 48830
mp 1208 5729 5729
intro 48832
intro 48833
mp 1210 5729 48834
intro 48835
dne 48836
mp 1208 48831 48837
intro 48838
mp 1129 5729 5729
intro 48840
intro 48841
mp 1210 5729 48842
intro 48843
dne 48844
mp 1129 48839 48845
intro 48846
mp 1211 5729 5729
intro 48848
intro 48849
mp 1213 5729 48850
intro 48851
dne 48852
mp 1211 48847 48853
intro 48854
mp 1091 5729 5729
intro 48856
intro 48857
mp 1213 5729 48858
intro 48859
dne 48860
mp 1091 48855 48861
intro 48862
mp 1214 48863 5729
mp 48658 5729 48864
intro 48865
gen 48866
mp 1216 5729 48867
intro 48868
dne 48869
mp 48656 5729 48870
intro 48871
gen 48872
mp 1219 5729 48873
intro 48874
dne 48875
mp 48654 5729 48876
intro 48877
gen 48878
mp 1222 5729 48879
intro 48880
dne 48881
mp 48653 5729 48882
intro 48883
gen 48884
mp 1225 48652 48885
intro 48886
dne 48887
intro 48888
intro 48889
intro 48890
intro 48891
intro 48892
gen 48893
gen 48894
gen 48895
gen 48896
gen 48897
gen 48898
gen 48899
mp 1317 48645 48900
intro 48901
imp 5115 831
all 48903
all 48904
imp 48905 45127
imp 48906 89
imp 48907 89
imp 807 48908
imp 48909 89
imp 48910 89
all 48911
imp 48912 89
imp 48913 89
all 48914
imp 48915 89
imp 48905 5134
imp 48917 89
imp 48918 89
imp 807 48919
imp 48920 89
imp 48921 89
all 48922
imp 48923 89
imp 48924 89
all 48925
imp 48926 89
imp 48927 119
imp 48916 48928
all 48929
all 48930
imp 1074 48931
all 48932
all 29046
ind 1074
spec 973 1 5729
mp 972 48936 5729
subst 779 1 51 48937 6270
spec 973 5 5729
mp 1565 48939 5729
subst 3201 51 1 48938 48940
intro 48941
intro 48942
gen 48943
gen 48944
mp 48934 48935 48945
= 17 318
imp 48947 89
imp 1200 48948
imp 48949 89
imp 48950 89
all 48951
= 5 601
imp 48953 89
imp 4139 48954
imp 48955 89
imp 48956 89
all 48957
imp 48958 89
imp 22026 48959
spec 1042 17 5729
spec 48960 5 48961
mp 48916 48962 5729
= 17 601
imp 48964 89
imp 4139 48965
imp 48966 89
imp 48967 89
all 48968
imp 22015 19699
imp 48970 89
imp 48971 89
imp 807 48972
imp 48973 89
imp 48974 89
all 48975
imp 48976 89
imp 48977 89
all 48978
imp 48979 89
imp 19740 831
all 48981
all 48982
imp 48983 19783
imp 48984 89
imp 48985 89
imp 807 48986
imp 48987 89
imp 48988 89
all 48989
imp 48990 89
imp 48991 89
all 48992
imp 48993 89
= 5 39583
imp 48995 89
imp 4228 48996
imp 48997 89
imp 48998 89
all 48999
imp 49000 89
imp 48994 49001
spec 1042 127 5729
spec 49002 5 49003
mp 48980 49004 5729
= 40045 1
mp 48964 5729 5729
intro 49007
intro 49008
mp 48966 5729 49009
intro 49010
dne 49011
subst 2434 17 601 49012 9069
= 40045 39583
imp 4228 3201
imp 2515 49015
imp 5299 119
imp 1426 49017
all 49018
spec 49019 5 5729
spec 49016 1 49020
= 127 598
imp 49022 89
imp 1623 49023
mp 1623 5729 5729
intro 49025
intro 49026
mp 49024 5729 49027
intro 49028
dne 49029
mp 1623 49021 49030
mp 48966 5729 28544
intro 49032
dne 49033
mp 4139 49031 49034
refl 598
law 49036
subst 49014 5 1 49035 49037
subst 49006 601 17 49013 49038
mp 49022 5729 5729
intro 49040
intro 49041
mp 49024 5729 49042
intro 49043
dne 49044
subst 6388 598 17 49039 49045
mp 26887 5729 49046
intro 49047
gen 49048
mp 48969 49005 49049
intro 49050
dne 49051
mp 37 5729 49052
intro 49053
gen 49054
mp 48952 48963 49055
intro 49056
dne 49057
intro 49058
intro 49059
gen 49060
gen 49061
intro 49062
gen 49063
mp 48933 48946 49064
mp 1075 48902 49065
intro 49066
imp 998 259
all 49068
imp 1045 49069
all 49070
imp 972 259
all 49072
ind 1045
spec 250 0 5729
subst 259 51 1 48938 49075
intro 49076
gen 49077
mp 49073 49074 49078
= 5 318
imp 49080 89
imp 1200 49081
imp 49082 89
imp 49083 89
all 49084
imp 49085 89
imp 48927 49086
spec 1042 5 5729
spec 49087 1 49088
mp 998 49089 5729
subst 1835 5 1033 5729 8484
= 246 598
imp 49092 89
all 49093
imp 49094 89
imp 259 49095
imp 35924 49096
spec 266 183 5729
spec 49097 1 49098
spec 250 17 5729
mp 35920 49099 49100
imp 1200 259
spec 49102 1 5729
mp 1032 49103 5729
mp 259 49101 49104
subst 259 1033 5 49091 49105
intro 49106
mp 1034 5729 5729
intro 49108
intro 49109
mp 1036 5729 49110
intro 49111
dne 49112
mp 1034 49107 49113
intro 49114
mp 1032 5729 5729
intro 49116
intro 49117
mp 1036 5729 49118
intro 49119
dne 49120
mp 1032 49115 49121
intro 49122
mp 1037 49123 5729
mp 255 5729 49124
intro 49125
gen 49126
mp 1039 49090 49127
intro 49128
dne 49129
intro 49130
gen 49131
intro 49132
gen 49133
mp 49071 49079 49134
mp 1046 49067 49135
intro 49136
imp 48952 89
= 127 601
imp 49139 89
imp 4139 49140
imp 49141 89
imp 49142 89
all 49143
imp 49144 89
= 142 39583
imp 49146 89
imp 4228 49147
imp 49148 89
imp 49149 89
all 49150
imp 49151 89
spec 49150 1 5729
= 542 823
imp 49154 89
all 49155
imp 49156 89
imp 49157 89
imp 821 49158
imp 49159 89
imp 45365 49160
imp 1170 49161
all 49162
all 49163
imp 49164 45389
imp 49165 89
imp 49166 89
imp 45358 49167
imp 49168 89
imp 49169 89
all 49170
imp 49171 89
spec 4137 17 5729
= 814 45414
imp 49174 89
all 49175
imp 49176 89
+ 45419 812
= 394 49178
imp 49179 89
all 49180
imp 49181 89
imp 49182 89
imp 49177 49183
imp 49184 89
imp 877 49185
imp 1002 49186
all 49187
all 49188
imp 49189 45328
imp 49190 89
imp 49191 89
imp 45412 49192
imp 49193 89
spec 49170 5 5729
= 18229 45453
imp 49196 89
all 49197
imp 49198 89
+ 45458 3734
= 542 49200
imp 49201 89
all 49202
imp 49203 89
imp 49204 89
imp 49199 49205
imp 49206 89
imp 45451 49207
imp 38754 49208
= 814 45470
imp 49210 89
all 49211
imp 49212 89
+ 45475 812
= 549 49214
imp 49215 89
all 49216
imp 49217 89
imp 49218 89
imp 49213 49219
imp 49220 89
imp 558 49221
imp 19740 49222
all 49223
spec 49224 5 5729
spec 49209 1 49225
mp 5115 49226 45499
mp 877 49227 5729
intro 49228
intro 49229
gen 49230
gen 49231
mp 49189 5729 49232
mp 45327 49233 5729
intro 49234
mp 49191 45438 49235
intro 49236
mp 49194 49195 49237
intro 49238
mp 49172 49173 49239
intro 49240
mp 4139 5729 49241
+ 1007 1
= 49243 45517
imp 49244 89
all 49245
imp 49246 89
+ 45522 1006
= 127 49248
imp 49249 89
all 49250
imp 49251 89
imp 49252 89
imp 49247 49253
imp 49254 89
spec 45571 601 45640
mp 45542 49256 5729
+ 1175 1
= 49258 45544
imp 49259 89
all 49260
imp 49261 89
+ 45549 1174
= 142 49263
imp 49264 89
all 49265
imp 49266 89
imp 49267 89
imp 49262 49268
imp 49269 89
imp 45656 49270
imp 26997 49271
imp 5115 49186
all 49273
spec 49274 142 5729
spec 49272 1 49275
mp 26993 49276 27010
mp 45327 49277 5729
mp 49255 49257 49278
mp 49139 49242 49279
intro 49280
mp 49142 49153 49281
intro 49282
mp 49152 5729 49283
intro 49284
gen 49285
mp 45329 45343 49286
intro 49287
dne 49288
intro 49289
mp 988 5729 45691
intro 49291
dne 49292
mp 986 49290 49293
intro 49294
mp 910 5729 5729
intro 49296
intro 49297
mp 988 5729 49298
intro 49299
dne 49300
mp 910 49295 49301
intro 49302
mp 989 5729 5729
intro 49304
intro 49305
mp 991 5729 49306
intro 49307
dne 49308
mp 989 49303 49309
intro 49310
mp 991 5729 45715
intro 49312
dne 49313
mp 807 49311 49314
intro 49315
mp 992 49316 5729
mp 49145 5729 49317
intro 49318
gen 49319
mp 994 5729 49320
intro 49321
dne 49322
mp 49138 5729 49323
intro 49324
gen 49325
mp 997 5729 49326
intro 49327
dne 49328
intro 49329
gen 49330
gen 49331
mp 1043 49137 49332
intro 49333
mp 962 5729 45825
intro 49335
dne 49336
mp 960 45822 49337
intro 49338
mp 834 5729 5729
intro 49340
intro 49341
mp 962 5729 49342
intro 49343
dne 49344
mp 834 49339 49345
intro 49346
mp 963 5729 5729
intro 49348
intro 49349
mp 965 5729 49350
intro 49351
dne 49352
mp 963 49347 49353
intro 49354
mp 965 5729 45715
intro 49356
dne 49357
mp 807 49355 49358
intro 49359
mp 966 49360 5729
mp 30137 5729 49361
intro 49362
gen 49363
mp 968 5729 49364
intro 49365
dne 49366
mp 45740 5729 49367
intro 49368
gen 49369
mp 971 5729 49370
intro 49371
dne 49372
intro 49373
gen 49374
mp 974 49334 49375
intro 49376
imp 998 89
all 49378
imp 49379 89
imp 947 49380
all 49381
imp 972 89
all 49383
imp 49384 89
ind 947
spec 49383 51 5729
mp 846 49387 5729
intro 49388
mp 49385 49386 49389
imp 48927 89
all 49391
imp 49392 89
spec 49391 58 5729
s 10477
+ 49395 1
= 49396 5120
imp 49397 89
all 49398
imp 49399 89
+ 5125 10477
= 17 49401
imp 49402 89
all 49403
imp 49404 89
imp 49405 89
imp 49400 49406
imp 49407 89
imp 49408 89
imp 48905 49409
imp 49410 89
imp 49411 89
imp 807 49412
imp 49413 89
imp 49414 89
all 49415
imp 49416 89
imp 49417 89
all 49418
imp 49419 89
imp 1032 49420
spec 943 5 5729
spec 49421 1 49422
mp 902 49423 5729
mp 941 49394 49424
intro 49425
mp 49393 5729 49426
intro 49427
gen 49428
mp 946 5729 49429
intro 49430
dne 49431
intro 49432
gen 49433
mp 49382 49390 49434
mp 948 49377 49435
intro 49436
* 593 142
s 49438
+ 49439 1
= 49440 5120
imp 49441 89
all 49442
imp 49443 89
+ 5125 49438
= 17 49445
imp 49446 89
all 49447
imp 49448 89
imp 49449 89
imp 49444 49450
imp 49451 89
imp 49452 89
imp 48905 49453
imp 49454 89
imp 49455 89
imp 807 49456
imp 49457 89
imp 49458 89
all 49459
imp 49460 89
imp 49461 89
all 49462
imp 49463 89
* 903 394
s 49465
+ 49466 1
= 49467 19685
imp 49468 89
all 49469
imp 49470 89
+ 19690 49465
= 17 49472
imp 49473 89
all 49474
imp 49475 89
imp 49476 89
imp 49471 49477
imp 49478 89
imp 49479 89
imp 22015 49480
imp 49481 89
imp 49482 89
imp 807 49483
imp 49484 89
imp 49485 89
all 49486
imp 49487 89
imp 49488 89
all 49489
imp 49490 89
imp 49479 46780
imp 49492 89
imp 49493 89
all 49494
imp 49495 89
imp 49496 89
all 49497
* 313 17
spec 46800 49499 46825
* 1076 542
s 49501
+ 49502 1
= 49503 19745
imp 49504 89
all 49505
imp 49506 89
+ 19750 49501
= 17 49508
imp 49509 89
all 49510
imp 49511 89
imp 49512 89
imp 49507 49513
imp 49514 89
imp 49515 89
imp 48983 49516
imp 49517 89
imp 49518 89
imp 807 49519
imp 49520 89
imp 49521 89
all 49522
imp 49523 89
imp 49524 89
all 49525
imp 49526 89
* 1276 549
s 49528
+ 49529 1
= 49530 4292
imp 49531 89
all 49532
imp 49533 89
+ 4297 49528
= 17 49535
imp 49536 89
all 49537
imp 49538 89
imp 49539 89
imp 49534 49540
imp 49541 89
imp 49542 89
imp 4289 49543
imp 49544 89
imp 49545 89
imp 807 49546
imp 49547 89
imp 49548 89
all 49549
imp 49550 89
imp 49551 89
all 49552
imp 49553 89
= 394 823
imp 49555 89
all 49556
imp 49557 89
imp 49558 89
imp 821 49559
imp 49560 89
imp 45336 49561
imp 19740 49562
all 49563
all 49564
= 127 49508
imp 49566 89
all 49567
imp 49568 89
imp 49569 89
imp 49507 49570
imp 49571 89
imp 49572 89
imp 49565 49573
imp 49574 89
imp 49575 89
imp 46888 49576
imp 49577 89
imp 49578 89
all 49579
imp 49580 89
spec 49552 5 5729
spec 49579 1 5729
= 814 46960
imp 49584 89
all 49585
imp 49586 89
+ 46965 812
= 542 49588
imp 49589 89
all 49590
imp 49591 89
imp 49592 89
imp 49587 49593
imp 49594 89
spec 47013 58 47017
mp 46977 49596 47026
= 18229 46983
imp 49598 89
all 49599
imp 49600 89
+ 46988 3734
= 549 49602
imp 49603 89
all 49604
imp 49605 89
imp 49606 89
imp 49601 49607
imp 49608 89
imp 47042 49609
imp 35800 49610
= 814 47058
imp 49612 89
all 49613
imp 49614 89
+ 47063 812
= 720 49616
imp 49617 89
all 49618
imp 49619 89
imp 49620 89
imp 49615 49621
imp 49622 89
imp 729 49623
imp 1272 49624
all 49625
spec 49626 5 5729
spec 49611 1 49627
mp 1170 49628 5729
mp 46775 49629 47232
mp 49595 49597 49630
intro 49631
mp 1170 49632 47243
mp 830 5729 49633
intro 49634
* 6 17
s 49636
+ 49637 1
= 49638 47251
imp 49639 89
all 49640
imp 49641 89
+ 47256 49636
= 394 49643
imp 49644 89
all 49645
imp 49646 89
imp 49647 89
imp 49642 49648
imp 49649 89
+ 1243 1
= 49651 47267
imp 49652 89
all 49653
imp 49654 89
+ 47272 1242
= 394 49656
imp 49657 89
all 49658
imp 49659 89
imp 49660 89
imp 49655 49661
imp 49662 89
subst 49663 542 1 47461 5729
subst 49650 549 5 47265 49664
mp 830 5729 49665
intro 49666
mp 46958 49635 49667
intro 49668
dne 49669
intro 49670
intro 49671
gen 49672
gen 49673
mp 22015 5729 49674
mp 49479 49675 5729
intro 49676
mp 49482 46956 49677
intro 49678
mp 49485 49583 49679
intro 49680
mp 49581 49582 49681
intro 49682
intro 49683
mp 49492 5729 47485
intro 49685
dne 49686
mp 46779 49684 49687
intro 49688
mp 49479 5729 5729
intro 49690
intro 49691
mp 49492 5729 49692
intro 49693
dne 49694
mp 49479 49689 49695
intro 49696
mp 49493 49697 5729
mp 49554 5729 49698
intro 49699
gen 49700
mp 49495 5729 49701
intro 49702
dne 49703
mp 49527 5729 49704
intro 49705
gen 49706
mp 49498 49500 49707
intro 49708
dne 49709
intro 49710
mp 892 5729 47515
intro 49712
dne 49713
mp 709 49711 49714
intro 49715
mp 890 5729 5729
intro 49717
intro 49718
mp 892 5729 49719
intro 49720
dne 49721
mp 890 49716 49722
intro 49723
mp 893 5729 5729
intro 49725
intro 49726
mp 895 5729 49727
intro 49728
dne 49729
mp 893 49724 49730
intro 49731
mp 895 5729 45715
intro 49733
dne 49734
mp 807 49732 49735
intro 49736
mp 896 49737 5729
mp 49491 5729 49738
intro 49739
gen 49740
mp 898 5729 49741
intro 49742
dne 49743
mp 49464 5729 49744
intro 49745
gen 49746
mp 901 5729 49747
intro 49748
dne 49749
intro 49750
gen 49751
gen 49752
mp 944 49437 49753
intro 49754
s 24658
= 7 49756
imp 49757 89
all 49758
imp 49759 89
* 1 49756
+ 49761 5
= 720 49762
imp 49763 89
all 49764
imp 49765 89
imp 49766 89
imp 49760 49767
imp 49768 89
imp 49769 89
all 49770
imp 862 89
all 49772
imp 49773 89
= 1090 348
imp 49775 89
all 49776
imp 49777 89
imp 49778 89
imp 337 49779
imp 49780 89
imp 49781 89
all 49782
imp 49783 89
all 49784
spec 365 542 5729
spec 49785 394 49786
spec 49774 5 49787
= 184 49756
imp 49789 89
all 49790
imp 49791 89
+ 49761 17
= 720 49793
imp 49794 89
all 49795
imp 49796 89
imp 49797 89
imp 49792 49798
imp 49799 89
* 591 720
s 49801
= 7 49802
imp 49803 89
all 49804
imp 49805 89
* 1 49802
+ 49807 5
= 853 49808
imp 49809 89
all 49810
imp 49811 89
imp 49812 89
imp 49806 49813
imp 49814 89
* 591 542
s 49816
= 184 49817
imp 49818 89
all 49819
imp 49820 89
* 1 49817
+ 49822 17
= 549 49823
imp 49824 89
all 49825
imp 49826 89
imp 49827 89
imp 49821 49828
imp 49829 89
= 7 49817
imp 49831 89
all 49832
imp 49833 89
+ 49822 5
= 549 49835
imp 49836 89
all 49837
imp 49838 89
imp 49839 89
imp 49834 49840
imp 49841 89
imp 49842 119
imp 49830 49843
* 593 549
s 49845
= 184 49846
imp 49847 89
all 49848
imp 49849 89
* 1 49846
+ 49851 17
= 720 49852
imp 49853 89
all 49854
imp 49855 89
imp 49856 89
imp 49850 49857
imp 49858 89
= 7 49846
imp 49860 89
all 49861
imp 49862 89
+ 49851 5
= 720 49864
imp 49865 89
all 49866
imp 49867 89
imp 49868 89
imp 49863 49869
imp 49870 89
imp 49871 119
imp 49859 49872
all 49873
* 313 720
s 49875
= 184 49876
imp 49877 89
all 49878
imp 49879 89
* 1 49876
+ 49881 17
= 853 49882
imp 49883 89
all 49884
imp 49885 89
imp 49886 89
imp 49880 49887
imp 49888 89
= 7 49876
imp 49890 89
all 49891
imp 49892 89
+ 49881 5
= 853 49894
imp 49895 89
all 49896
imp 49897 89
imp 49898 89
imp 49893 49899
imp 49900 89
imp 49901 119
imp 49889 49902
all 49903
all 49904
= 1090 492
imp 49906 89
all 49907
imp 49908 89
imp 49909 89
imp 490 49910
imp 49911 89
= 1090 647
imp 49913 89
all 49914
imp 49915 89
imp 49916 89
imp 646 49917
imp 49918 89
imp 49919 119
imp 49912 49920
all 49921
all 49922
all 49923
spec 660 394 5729
spec 49924 142 49925
spec 49905 17 49926
spec 49874 1 49927
spec 49844 5 49928
imp 49815 49842
imp 2653 49930
imp 713 47100
all 49932
spec 49933 17 5729
spec 49931 1 49934
mp 2805 49935 5729
mp 49769 49936 5729
mp 45451 49929 49937
mp 45613 49938 5729
subst 49815 1 5 49939 5729
mp 49800 5729 49940
intro 49941
gen 49942
mp 49771 49788 49943
intro 49944
dne 49945
intro 49946
intro 49947
intro 49948
gen 49949
gen 49950
gen 49951
gen 49952
gen 49953
gen 49954
gen 49955
mp 887 49755 49956
intro 49957
= 51 823
imp 49959 89
all 49960
imp 49961 89
imp 49962 89
imp 821 49963
imp 49964 89
imp 47719 49965
imp 811 49966
all 49967
all 49968
imp 49969 47738
imp 49970 89
imp 49971 89
imp 47712 49972
imp 49973 89
imp 49974 89
all 49975
imp 49976 89
spec 844 51 5729
= 814 47779
imp 49979 89
all 49980
imp 49981 89
+ 47784 812
= 51 49983
imp 49984 89
all 49985
imp 49986 89
imp 49987 89
imp 49982 49988
imp 49989 89
imp 47776 49990
imp 811 49991
all 49992
all 49993
imp 49994 47797
imp 49995 89
imp 49996 89
imp 47761 49997
imp 49998 89
spec 49975 51 5729
mp 49994 5729 47887
mp 47761 50001 47868
intro 50002
mp 49996 47869 50003
intro 50004
mp 49999 50000 50005
intro 50006
mp 49977 49978 50007
intro 50008
mp 846 49958 50009
intro 50010
mp 201 5729 20538
intro 50012
dne 50013
intro 50014
gen 50015
gen 50016
mp 792 50011 50017
intro 50018
spec 30141 1 30142
mp 777 5729 5729
intro 50021
intro 50022
mp 784 5729 50023
intro 50024
dne 50025
mp 777 50020 50026
subst 779 1 51 5729 6270
mp 30139 50027 50028
intro 50029
mp 769 50030 29139
intro 50031
intro 50032
gen 50033
mp 788 50019 50034
intro 50035
spec 763 1 5729
spec 762 51 50037
mp 768 50038 5729
mp 97 50039 34758
intro 50040
gen 50041
mp 771 50036 50042
intro 50043
imp 294 3201
imp 136 50045
spec 229 5 5729
spec 50046 1 50047
imp 207 136
imp 1894 50049
spec 753 5 5729
spec 50050 1 50051
mp 750 50052 5729
mp 207 50053 5729
mp 123 50048 50054
spec 753 1 5729
spec 752 5 50056
mp 298 50057 5729
mp 3580 50058 5729
mp 219 50055 50059
mp 119 5729 50060
intro 50061
subst 119 0 5 28311 5729
intro 50063
= 48 17
imp 50065 89
all 50066
imp 50067 89
spec 759 5 5729
subst 446 1 0 5729 5729
mp 50068 50069 50070
mp 1360 50064 50071
subst 779 1 5 50072 6270
mp 119 5729 50073
intro 50074
mp 207 50062 50075
intro 50076
dne 50077
mp 119 5729 50078
intro 50079
subst 3201 0 1 27832 5729
intro 50081
spec 759 1 5729
subst 298 5 0 5729 5729
mp 758 50083 50084
mp 206 50082 50085
mp 119 5729 50086
intro 50087
mp 3580 50080 50088
intro 50089
dne 50090
intro 50091
intro 50092
gen 50093
gen 50094
mp 764 50044 50095
intro 50096
spec 49 1 5729
= 1 35696
refl 48
law 50100
subst 50099 48 5 5729 50101
subst 3201 48 0 50098 50102
mp 1360 5729 50103
intro 50104
gen 50105
mp 757 5729 50106
intro 50107
dne 50108
intro 50109
gen 50110
mp 760 50097 50111
intro 50112
all 5003
imp 50114 89
= 128 163
imp 50116 89
all 50117
imp 50118 89
= 143 161
imp 50120 89
all 50121
imp 50122 89
imp 20416 665
imp 50123 50124
imp 123 6387
imp 37495 50126
all 50127
spec 140 17 5729
spec 50128 70 50129
spec 50125 5 50130
= 143 3092
imp 50132 89
all 50133
imp 50134 89
imp 259 50135
spec 289 17 5729
spec 50136 1 50137
mp 259 50138 36177
mp 50119 50131 50139
imp 36631 20416
spec 125 70 5729
spec 50141 5 50142
mp 747 50143 5729
mp 50115 50140 50144
intro 50145
= 163 268
subst 50147 1 0 5729 34726
subst 36631 22140 0 22142 50148
subst 3201 70 0 50149 36644
mp 1360 5729 50150
intro 50151
mp 207 50146 50152
mp 132 5729 50153
intro 50154
gen 50155
mp 749 5729 50156
intro 50157
dne 50158
intro 50159
intro 50160
gen 50161
gen 50162
mp 754 50113 50163
intro 50164
imp 393 298
imp 259 50166
all 50167
+ 394 17
+ 50169 1
= 50170 5
imp 50171 89
all 50172
imp 50173 89
imp 50174 89
imp 50168 50175
imp 50176 89
imp 50177 89
imp 259 50178
imp 50179 89
imp 50180 89
all 50181
+ 1366 1
= 50183 5
imp 50184 89
all 50185
imp 50186 89
imp 50187 89
imp 301 50188
imp 50189 89
imp 50190 89
imp 259 50191
imp 50192 89
imp 50193 89
all 50194
imp 50195 89
spec 311 128 5729
spec 50196 5 50197
imp 862 355
imp 1002 50199
all 50200
all 50201
imp 50202 89
imp 1058 50203
imp 50204 89
imp 50205 89
all 50206
imp 50207 89
imp 50208 89
all 50209
imp 50210 89
imp 729 680
imp 713 50212
all 50213
all 50214
imp 50215 89
all 50216
imp 30171 298
imp 259 50218
all 50219
imp 862 680
imp 1002 50221
all 50222
all 50223
imp 50224 89
all 50225
imp 50226 89
imp 6361 50227
imp 50220 50228
imp 259 50229
imp 47099 680
imp 541 50231
all 50232
all 50233
imp 50234 89
all 50235
imp 50236 89
imp 15620 50237
imp 301 50238
imp 259 50239
all 50240
= 1233 551
imp 50242 89
all 50243
imp 50244 89
imp 50245 89
imp 548 50246
imp 50247 89
imp 50248 680
imp 541 50249
all 50250
all 50251
imp 50252 89
all 50253
imp 50254 89
imp 26105 50255
imp 301 50256
imp 259 50257
all 50258
all 50259
spec 693 142 5729
spec 50260 127 50261
spec 50241 17 50262
spec 50230 1 50263
mp 259 50264 5729
mp 50168 50265 5729
= 2199 50169
imp 50267 89
all 50268
imp 50269 89
= 1084 1366
imp 50271 89
all 50272
imp 50273 89
imp 50187 6361
imp 50274 50275
spec 15623 20673 15624
spec 50276 1 50277
= 20673 20673
spec 50268 5 5729
refl 20673
law 50281
mp 50279 50280 50282
intro 50283
mp 50270 50278 50284
mp 50174 50285 5729
mp 6387 50266 50286
imp 47099 355
imp 1170 50288
all 50289
all 50290
imp 50291 89
imp 4647 50292
imp 50293 89
imp 50294 89
all 50295
imp 50296 89
imp 50297 89
all 50298
imp 50299 89
= 592 49395
imp 50301 89
all 50302
imp 50303 89
* 1 49395
+ 50305 142
= 5 50306
imp 50307 89
all 50308
imp 50309 89
imp 50310 89
imp 50304 50311
imp 50312 89
= 142 46768
imp 50314 89
all 50315
imp 50316 89
imp 50317 89
imp 46766 50318
imp 50319 89
= 127 46768
imp 50321 89
all 50322
imp 50323 89
imp 50324 89
imp 46766 50325
imp 50326 89
imp 50320 50327
imp 1002 50328
all 50329
all 50330
imp 50331 89
imp 50313 50332
imp 50333 89
imp 50334 89
all 50335
imp 30171 446
imp 259 50337
all 50338
imp 35966 527
imp 259 50340
all 50341
s 10478
= 184 50343
imp 50344 89
all 50345
imp 50346 89
* 1 50343
+ 50348 17
= 5 50349
imp 50350 89
all 50351
imp 50352 89
imp 50353 89
imp 50347 50354
imp 50355 89
= 394 551
imp 50357 89
all 50358
imp 50359 89
imp 50360 89
imp 548 50361
imp 50362 89
imp 50363 565
imp 1170 50364
all 50365
all 50366
imp 50367 89
imp 50356 50368
imp 50369 89
imp 50370 89
all 50371
imp 50372 89
imp 294 50373
imp 50342 50374
imp 523 50375
imp 294 398
imp 259 50377
all 50378
= 5 45606
imp 50380 89
all 50381
imp 50382 89
imp 50383 89
imp 45605 50384
imp 50385 89
= 542 722
imp 50387 89
all 50388
imp 50389 89
imp 50390 89
imp 719 50391
imp 50392 89
= 127 722
imp 50394 89
all 50395
imp 50396 89
imp 50397 89
imp 719 50398
imp 50399 89
imp 50393 50400
imp 541 50401
all 50402
all 50403
imp 50404 89
imp 50386 50405
imp 50406 89
imp 50407 89
all 50408
imp 50409 89
imp 393 50410
imp 50379 50411
imp 389 50412
all 50413
spec 581 1 5729
spec 580 5 50415
spec 50414 127 50416
spec 50376 17 50417
mp 255 50418 5729
mp 50339 50419 5729
= 50183 17
imp 50421 89
all 50422
imp 50423 89
= 128 1366
imp 50425 89
all 50426
imp 50427 89
= 143 31417
imp 50429 89
all 50430
imp 50431 89
+ 31417 1
= 50433 5
imp 50434 89
all 50435
imp 50436 89
imp 50437 665
imp 50432 50438
spec 50128 50169 50129
spec 50439 5 50440
= 16244 50169
spec 50426 394 5729
spec 11253 394 11254
mp 50442 50443 50444
intro 50445
mp 50428 50441 50446
mp 50424 50447 5729
mp 132 50420 50448
imp 47122 355
imp 1511 50450
all 50451
all 50452
imp 50453 89
imp 25643 50454
imp 50455 89
imp 50456 89
all 50457
imp 50458 89
imp 50459 89
all 50460
imp 50461 89
spec 50460 1 5729
imp 862 50327
imp 1002 50464
all 50465
all 50466
imp 50467 89
imp 50313 50468
imp 50469 89
spec 50295 17 5729
mp 50313 5729 5729
= 394 47035
imp 50473 89
all 50474
imp 50475 89
imp 50476 89
imp 47033 50477
imp 50478 89
= 142 47035
imp 50480 89
all 50481
imp 50482 89
imp 50483 89
imp 47033 50484
imp 50485 89
imp 50479 50486
imp 23743 50487
= 394 722
imp 50489 89
all 50490
imp 50491 89
imp 50492 89
imp 719 50493
imp 50494 89
imp 50393 50495
imp 1511 50496
all 50497
spec 50498 5 5729
spec 50488 1 50499
mp 1002 50500 5729
* 313 853
s 50502
= 7 50503
imp 50504 89
all 50505
imp 50506 89
* 1 50503
+ 50508 5
= 1090 50509
imp 50510 89
all 50511
imp 50512 89
imp 50513 89
imp 50507 50514
imp 50515 89
imp 50516 50479
imp 23743 50517
imp 47122 50393
imp 1511 50519
all 50520
spec 50521 5 5729
spec 50518 1 50522
mp 1002 50523 5729
mp 862 50524 5729
mp 50320 50501 50525
intro 50526
intro 50527
gen 50528
gen 50529
mp 50467 50472 50530
intro 50531
mp 50470 50471 50532
intro 50533
mp 50297 50463 50534
intro 50535
intro 50536
mp 50331 5729 5729
intro 50538
intro 50539
mp 50333 5729 50540
intro 50541
dne 50542
mp 50331 50537 50543
intro 50544
intro 50472
intro 50546
mp 50333 5729 50547
intro 50548
dne 50549
mp 50313 50545 50550
intro 50551
mp 50334 50552 5729
mp 50462 5729 50553
intro 50554
gen 50555
mp 50336 50449 50556
intro 50557
dne 50558
mp 50300 5729 50559
intro 50560
gen 50561
mp 50217 50287 50562
intro 50563
dne 50564
intro 50565
mp 50174 5729 5729
intro 50567
intro 50568
mp 50176 5729 50569
intro 50570
dne 50571
mp 50174 50566 50572
intro 50573
mp 50168 5729 5729
intro 50575
intro 50576
mp 50176 5729 50577
intro 50578
dne 50579
mp 50168 50574 50580
intro 50581
mp 50177 5729 5729
intro 50583
intro 50584
mp 50179 5729 50585
intro 50586
dne 50587
mp 50177 50582 50588
intro 50589
mp 259 5729 5729
intro 50591
intro 50592
mp 50179 5729 50593
intro 50594
dne 50595
mp 259 50590 50596
intro 50597
mp 50180 50598 5729
mp 50211 5729 50599
intro 50600
gen 50601
mp 50182 50198 50602
intro 50603
dne 50604
gen 50605
gen 50606
gen 50607
gen 50608
mp 746 50165 50609
intro 50610
imp 729 50327
imp 3243 50612
all 50613
all 50614
imp 50615 89
all 50616
imp 50617 89
imp 294 50618
all 50619
spec 50619 5 5729
mp 35133 50621 35151
intro 50622
= 184 591
imp 50624 89
all 50625
imp 50626 89
imp 50627 50612
all 50628
all 50629
imp 50630 89
all 50631
imp 50632 89
imp 453 50633
imp 50619 50634
all 50635
imp 811 681
all 50637
all 50638
imp 50639 89
all 50640
imp 50641 89
imp 47873 50642
ind 50619
= 0 348
imp 50645 89
all 50646
imp 50647 89
imp 50648 89
imp 337 50649
imp 50650 89
imp 46775 50651
imp 811 50652
all 50653
all 50654
spec 50640 0 5729
mp 50655 50656 47887
intro 50657
intro 50658
mp 50643 50644 50659
mp 294 5729 5729
= 184 593
imp 50662 89
all 50663
imp 50664 89
imp 862 565
imp 50665 50666
all 50667
all 50668
imp 50669 89
all 50670
imp 50671 89
imp 47042 89
all 50673
imp 729 89
all 50675
imp 50676 89
= 853 348
imp 50678 89
all 50679
imp 50680 89
imp 50681 89
imp 337 50682
imp 50683 89
imp 50684 89
all 50685
imp 50686 89
all 50687
spec 365 394 5729
spec 50688 142 50689
spec 50677 5 50690
imp 47099 50400
imp 907 50692
all 50693
all 50694
imp 50695 89
all 50696
imp 50697 89
* 591 394
s 50699
= 184 50700
imp 50701 89
all 50702
imp 50703 89
* 1 50700
+ 50705 17
= 5 50706
imp 50707 89
all 50708
imp 50709 89
imp 50710 89
imp 50704 50711
imp 50712 89
imp 50495 50400
imp 713 50714
all 50715
all 50716
imp 50717 89
imp 50713 50718
imp 50719 89
imp 50720 89
all 50721
imp 30171 3294
imp 259 50723
all 50724
* 593 542
s 50726
= 184 50727
imp 50728 89
all 50729
imp 50730 89
* 1 50727
+ 50732 17
= 5 50733
imp 50734 89
all 50735
imp 50736 89
imp 50737 89
imp 50731 50738
imp 50739 89
= 542 855
imp 50741 89
all 50742
imp 50743 89
imp 50744 89
imp 852 50745
imp 50746 89
= 127 855
imp 50748 89
all 50749
imp 50750 89
imp 50751 89
imp 852 50752
imp 50753 89
imp 50747 50754
imp 1002 50755
all 50756
all 50757
imp 50758 89
imp 50740 50759
imp 50760 89
imp 50761 89
all 50762
imp 50763 89
imp 30171 50764
imp 50725 50765
imp 12064 50766
imp 294 3672
imp 259 50768
all 50769
= 5 49793
imp 50771 89
all 50772
imp 50773 89
imp 50774 89
imp 49792 50775
imp 50776 89
= 549 47092
imp 50778 89
all 50779
imp 50780 89
imp 50781 89
imp 47090 50782
imp 50783 89
= 127 47092
imp 50785 89
all 50786
imp 50787 89
imp 50788 89
imp 47090 50789
imp 50790 89
imp 50784 50791
imp 541 50792
all 50793
all 50794
imp 50795 89
imp 50777 50796
imp 50797 89
imp 50798 89
all 50799
imp 50800 89
imp 35966 50801
imp 50770 50802
imp 12506 50803
all 50804
= 720 551
imp 50806 89
all 50807
imp 50808 89
imp 50809 89
imp 548 50810
imp 50811 89
imp 50812 565
imp 541 50813
all 50814
all 50815
imp 50816 89
imp 537 50817
imp 50818 89
imp 50819 89
all 50820
imp 50821 89
imp 294 50822
imp 530 50823
imp 523 50824
all 50825
all 50826
spec 581 5 5729
spec 50827 127 50828
spec 50805 17 50829
spec 50767 1 50830
mp 389 50831 5729
imp 8582 3294
imp 259 50833
spec 50834 1 5729
mp 259 50835 5729
imp 6387 123
imp 6234 50837
spec 140 1 5729
spec 139 127 50839
spec 50838 394 50840
mp 393 50841 5729
mp 38498 50842 5729
mp 35966 50836 50843
intro 50844
intro 50845
gen 50846
mp 401 50832 50847
= 3402 142
imp 50849 89
all 50850
imp 50851 89
imp 26105 123
imp 9697 50853
spec 139 542 50839
spec 50854 127 50855
* 591 549
s 50857
= 7 50858
imp 50859 89
all 50860
imp 50861 89
* 1 50858
+ 50863 5
= 720 50864
imp 50865 89
all 50866
imp 50867 89
imp 50868 89
imp 50862 50869
imp 50870 89
imp 7145 89
all 50872
imp 50873 89
imp 50871 50874
imp 7365 89
all 50876
imp 50877 89
imp 862 50878
all 50879
imp 7561 89
all 50881
imp 50882 89
imp 49781 50883
all 50884
all 50885
spec 586 542 5729
spec 50886 394 50887
spec 50880 17 50888
spec 50875 1 50889
mp 47042 50890 5729
mp 8582 50856 50891
mp 50852 50892 5729
mp 393 50848 50893
imp 47122 50754
imp 5115 50895
all 50896
all 50897
imp 50898 89
all 50899
imp 50900 89
spec 50899 1 5729
imp 21832 89
= 695 549
imp 50904 89
all 50905
imp 50906 89
= 542 49894
imp 50908 89
all 50909
imp 50910 89
imp 50911 89
imp 49893 50912
imp 50913 89
= 142 49894
imp 50915 89
all 50916
imp 50917 89
imp 50918 89
imp 49893 50919
imp 50920 89
imp 50914 50921
imp 50907 50922
= 394 47092
imp 50924 89
all 50925
imp 50926 89
imp 50927 89
imp 47090 50928
imp 50929 89
imp 50784 50930
imp 1170 50931
all 50932
spec 50933 5 5729
spec 50923 1 50934
mp 713 50935 5729
* 313 1090
s 50937
= 7 50938
imp 50939 89
all 50940
imp 50941 89
* 1 50938
+ 50943 5
= 1233 50944
imp 50945 89
all 50946
imp 50947 89
imp 50948 89
imp 50942 50949
imp 50950 89
imp 50951 50914
imp 50907 50952
imp 47146 50784
imp 1170 50954
all 50955
spec 50956 5 5729
spec 50953 1 50957
mp 713 50958 5729
mp 47099 50959 5729
mp 50495 50936 50960
intro 50961
spec 47237 394 47238
spec 46719 394 46720
mp 907 50964 5729
mp 32290 50963 50965
mp 50903 50966 5729
mp 713 50962 50967
mp 50400 5729 50968
intro 50969
* 6 720
s 50971
= 184 50972
imp 50973 89
all 50974
imp 50975 89
* 1 50972
+ 50977 17
= 142 50978
imp 50979 89
all 50980
imp 50981 89
imp 50982 89
imp 50976 50983
imp 50984 89
subst 1835 5 394 5729 8484
* 903 853
s 50987
= 7 50988
imp 50989 89
all 50990
imp 50991 89
* 1 50988
+ 50993 5
= 1090 50994
imp 50995 89
all 50996
imp 50997 89
imp 50998 89
imp 50992 50999
imp 51000 89
* 1076 720
s 51002
= 7 51003
imp 51004 89
all 51005
imp 51006 89
* 1 51003
+ 51008 5
= 142 51009
imp 51010 89
all 51011
imp 51012 89
imp 51013 89
imp 51007 51014
imp 51015 89
= 592 50988
imp 51017 89
all 51018
imp 51019 89
+ 50993 142
= 1090 51021
imp 51022 89
all 51023
imp 51024 89
imp 51025 89
imp 51020 51026
imp 51027 89
* 1076 1090
s 51029
= 1100 51030
imp 51031 89
all 51032
imp 51033 89
* 1 51030
+ 51035 394
= 1233 51036
imp 51037 89
all 51038
imp 51039 89
imp 51040 89
imp 51034 51041
imp 51042 89
= 7 51030
imp 51044 89
all 51045
imp 51046 89
+ 51035 5
= 1233 51048
imp 51049 89
all 51050
imp 51051 89
imp 51052 89
imp 51047 51053
imp 51054 89
imp 51055 6388
imp 51043 51056
* 1276 1233
s 51058
= 184 51059
imp 51060 89
all 51061
imp 51062 89
* 1 51059
+ 51064 17
= 1138 51065
imp 51066 89
all 51067
imp 51068 89
imp 51069 89
imp 51063 51070
imp 51071 89
= 7 51059
imp 51073 89
all 51074
imp 51075 89
+ 51064 5
= 1138 51077
imp 51078 89
all 51079
imp 51080 89
imp 51081 89
imp 51076 51082
imp 51083 89
imp 51084 119
imp 51072 51085
all 51086
* 313 1138
s 51088
= 184 51089
imp 51090 89
all 51091
imp 51092 89
* 1 51089
+ 51094 17
= 1101 51095
imp 51096 89
all 51097
imp 51098 89
imp 51099 89
imp 51093 51100
imp 51101 89
= 7 51089
imp 51103 89
all 51104
imp 51105 89
+ 51094 5
= 1101 51107
imp 51108 89
all 51109
imp 51110 89
imp 51111 89
imp 51106 51112
imp 51113 89
imp 51114 119
imp 51102 51115
all 51116
all 51117
= 1130 492
imp 51119 89
all 51120
imp 51121 89
imp 51122 89
imp 490 51123
imp 51124 89
= 1130 647
imp 51126 89
all 51127
imp 51128 89
imp 51129 89
imp 646 51130
imp 51131 89
imp 51132 119
imp 51125 51133
all 51134
all 51135
all 51136
spec 660 853 5729
spec 51137 720 51138
spec 51118 394 51139
spec 51087 127 51140
spec 51057 1 51141
mp 51028 51142 5729
mp 51001 51143 5729
subst 51016 127 1 51144 5729
intro 51145
* 6 1090
s 51147
= 184 51148
imp 51149 89
all 51150
imp 51151 89
* 1 51148
+ 51153 17
= 1233 51154
imp 51155 89
all 51156
imp 51157 89
imp 51158 89
imp 51152 51159
imp 51160 89
subst 3673 394 5 50986 12549
subst 51161 5 394 51162 5729
mp 51001 51146 51163
subst 50985 394 5 50986 51164
mp 50400 5729 51165
intro 51166
mp 50903 50970 51167
intro 51168
dne 51169
intro 51170
intro 51171
gen 51172
gen 51173
mp 50695 50902 51174
intro 51175
intro 51176
mp 50717 5729 5729
intro 51178
intro 51179
mp 50719 5729 51180
intro 51181
dne 51182
mp 50717 51177 51183
intro 51184
mp 50713 5729 5729
intro 51186
intro 51187
mp 50719 5729 51188
intro 51189
dne 51190
mp 50713 51185 51191
intro 51192
mp 50720 51193 5729
mp 50901 5729 51194
intro 51195
gen 51196
mp 50722 50894 51197
intro 51198
dne 51199
mp 50698 5729 51200
intro 51201
gen 51202
mp 50674 50691 51203
intro 51204
dne 51205
mp 50672 5729 51206
intro 51207
gen 51208
mp 50617 50661 51209
intro 51210
dne 51211
intro 51212
= 25 183
imp 51214 89
all 51215
imp 51216 89
imp 201 123
imp 51217 51218
spec 139 208 50839
spec 51219 17 51220
spec 117 1 5729
mp 117 51221 51222
mp 453 51223 5729
mp 294 51213 51224
intro 51225
intro 51226
gen 51227
mp 50636 50660 51228
mp 50620 50623 51229
intro 51230
intro 51231
intro 51232
gen 51233
gen 51234
gen 51235
gen 51236
mp 694 50611 51237
intro 51238
+ 500 5
= 51240 394
imp 51241 89
all 51242
imp 51243 89
imp 51244 89
imp 646 51245
imp 51246 89
+ 500 17
= 51248 394
imp 51249 89
all 51250
imp 51251 89
imp 51252 89
imp 490 51253
imp 51254 89
= 695 50700
imp 51256 89
all 51257
imp 51258 89
* 50700 1
+ 51260 127
= 51261 542
imp 51262 89
all 51263
imp 51264 89
imp 51265 89
imp 51259 51266
imp 51267 89
= 7 50700
imp 51269 89
all 51270
imp 51271 89
+ 51260 5
= 51273 542
imp 51274 89
all 51275
imp 51276 89
imp 51277 89
imp 51272 51278
imp 51279 89
imp 51280 3201
imp 51268 51281
* 50727 1
+ 51283 17
= 51284 549
imp 51285 89
all 51286
imp 51287 89
imp 51288 89
imp 50731 51289
imp 51290 89
= 7 50727
imp 51292 89
all 51293
imp 51294 89
+ 51283 5
= 51296 549
imp 51297 89
all 51298
imp 51299 89
imp 51300 89
imp 51295 51301
imp 51302 89
imp 51303 119
imp 51291 51304
all 51305
= 617 720
imp 51307 89
all 51308
imp 51309 89
imp 51310 89
imp 616 51311
imp 51312 89
= 319 720
imp 51314 89
all 51315
imp 51316 89
imp 51317 89
imp 317 51318
imp 51319 89
imp 51320 119
imp 51313 51321
all 51322
all 51323
spec 636 142 5729
spec 51324 332 51325
spec 51306 5 51326
spec 51282 1 51327
+ 50705 5
= 542 51329
imp 51330 89
all 51331
imp 51332 89
imp 51333 89
imp 51272 51334
imp 51335 89
imp 51336 51280
* 544 1
+ 51338 5
= 51339 549
imp 51340 89
all 51341
imp 51342 89
imp 51343 89
imp 548 51344
imp 51345 89
imp 558 51346
all 51347
= 720 348
imp 51349 89
all 51350
imp 51351 89
imp 51352 89
imp 337 51353
imp 51354 89
= 339 720
imp 51356 89
all 51357
imp 51358 89
imp 51359 89
imp 337 51360
imp 51361 89
imp 51355 51362
all 51363
all 51364
spec 641 142 5729
spec 51365 127 51366
spec 51348 17 51367
spec 51337 5 51368
mp 499 51369 5729
mp 51255 51328 51370
spec 51337 1 51368
mp 654 51372 5729
mp 51247 51371 51373
intro 51374
intro 51375
gen 51376
gen 51377
gen 51378
gen 51379
gen 51380
mp 661 51239 51381
intro 51382
mp 337 5729 5729
intro 51384
intro 51385
mp 354 5729 51386
intro 51387
dne 51388
mp 337 5729 51389
mp 352 5729 5729
intro 51391
intro 51392
mp 354 5729 51393
intro 51394
dne 51395
spec 51250 1 5729
* 458 5
+ 51398 17
= 51399 1
subst 4229 142 348 5729 12107
= 51399 42
= 500 491
spec 66 333 5729
spec 51403 1 51404
refl 339
law 51406
subst 51402 338 347 51405 51407
subst 51400 348 142 51401 51408
mp 340 51397 51409
intro 51410
mp 51252 5729 51411
intro 51412
gen 51413
mp 351 51396 51414
intro 51415
dne 51416
mp 343 51390 51417
intro 51418
intro 51419
gen 51420
gen 51421
gen 51422
gen 51423
mp 642 51383 51424
intro 51425
imp 603 89
all 51427
+ 598 17
= 599 51429
= 16578 4702
imp 51431 28804
spec 36075 17 36076
spec 51432 598 51433
+ 40045 142
= 51435 1
+ 39583 127
+ 40045 127
= 51437 51438
= 695 593
imp 51440 89
all 51441
imp 51442 89
+ 1006 127
= 51444 542
+ 39583 142
= 51446 542
imp 51447 219
imp 51445 51448
imp 38560 51449
+ 1174 142
= 51451 549
+ 40502 394
= 51453 549
imp 51454 219
imp 51452 51455
imp 38663 51456
all 51457
= 5575 1276
imp 51459 89
all 51460
imp 51461 89
+ 1515 394
= 51463 720
+ 40246 17
= 51465 720
imp 51466 219
imp 51464 51467
imp 51462 51468
all 51469
all 51470
+ 1277 127
= 51472 853
* 1276 1
+ 51474 17
= 51475 853
imp 51476 219
imp 51473 51477
imp 39256 51478
all 51479
all 51480
all 51481
all 36006
spec 611 394 5729
spec 51483 142 51484
spec 51482 17 51485
spec 51471 127 51486
spec 51458 1 51487
spec 51450 5 51488
mp 51443 51489 5729
mp 603 51490 5729
mp 600 51491 5729
mp 123 50048 51492
= 51435 542
= 51437 542
imp 51495 294
imp 51494 51496
imp 9017 51497
+ 1174 394
= 51499 549
+ 40502 142
= 51501 549
imp 51502 219
imp 51500 51503
imp 10591 51504
all 51505
+ 1515 542
= 51507 720
imp 51508 51467
imp 10690 51509
all 51510
all 51511
spec 51482 127 51485
spec 51512 17 51513
spec 51506 5 51514
spec 51498 1 51515
mp 597 51516 5729
mp 600 51517 5729
mp 603 51518 5729
mp 219 51493 51519
subst 1835 5 1 51520 8484
subst 779 1 5 51521 6270
refl 51429
law 51523
subst 51439 5 1 51522 51524
= 1 51444
refl 602
law 51527
subst 51526 602 394 5729 51528
subst 6702 602 51429 51525 51529
subst 51436 394 51429 51530 5729
mp 51430 51434 51531
mp 26887 5729 51532
intro 51533
gen 51534
mp 51428 5729 51535
intro 51536
dne 51537
mp 37 5729 51538
intro 51539
gen 51540
mp 620 5729 51541
intro 51542
dne 51543
intro 51544
mp 628 5729 5729
intro 51546
intro 51547
mp 630 5729 51548
intro 51549
dne 51550
mp 628 51545 51551
intro 51552
mp 317 5729 5729
intro 51554
intro 51555
mp 630 5729 51556
intro 51557
dne 51558
mp 317 51553 51559
intro 51560
mp 631 51561 5729
intro 51562
mp 621 5729 5729
intro 51564
intro 51565
mp 623 5729 51566
intro 51567
dne 51568
mp 621 51563 51569
intro 51570
intro 37945
intro 51572
mp 623 5729 51573
intro 51574
dne 51575
mp 616 51571 51576
intro 51577
mp 624 51578 5729
intro 51579
intro 51580
gen 51581
gen 51582
gen 51583
gen 51584
mp 637 51426 51585
intro 51586
s 51435
+ 51588 1
= 51589 51435
imp 51590 89
all 51591
imp 51592 89
spec 196 599 5729
+ 51444 1
= 51595 51435
imp 51596 89
all 51597
imp 51598 89
= 51589 51444
imp 51600 89
all 51601
imp 51602 89
+ 40048 394
s 51604
+ 51605 1
+ 40044 142
= 51606 51607
imp 51608 89
all 51609
imp 51610 89
+ 51607 1
= 51612 5
imp 51613 89
all 51614
imp 51615 89
= 51606 5
imp 51617 89
all 51618
imp 51619 89
imp 51616 51620
imp 51611 51621
* 1076 142
+ 51623 542
s 51624
+ 51625 1
= 51626 17
imp 51627 89
all 51628
imp 51629 89
= 51626 5
imp 51631 89
all 51632
imp 51633 89
imp 123 51634
imp 51630 51635
all 51636
s 599
spec 140 51638 5729
spec 51637 602 51639
spec 51622 599 51640
+ 40045 593
+ 51642 1
= 51643 51444
imp 51644 89
all 51645
imp 51646 89
= 51589 51642
imp 51648 89
all 51649
imp 51650 89
+ 40048 903
= 51606 51652
imp 51653 89
all 51654
imp 51655 89
+ 51652 1
= 51657 5
imp 51658 89
all 51659
imp 51660 89
imp 51661 51620
imp 51656 51662
+ 598 591
spec 51637 51664 51639
spec 51663 602 51665
+ 40045 591
+ 51667 1
= 51668 51642
imp 51669 89
all 51670
imp 51671 89
= 51589 51667
imp 51673 89
all 51674
imp 51675 89
+ 40048 593
= 51606 51677
imp 51678 89
all 51679
imp 51680 89
+ 51677 1
= 51682 5
imp 51683 89
all 51684
imp 51685 89
imp 51686 51620
imp 51681 51687
+ 598 313
spec 51637 51689 51639
spec 51688 51664 51690
= 51638 51689
= 51588 1
imp 51693 51620
spec 125 51638 5729
spec 51694 51689 51695
= 1 51667
addS 598 127
law 51698
refl 51689
law 51700
subst 51697 51689 51638 51699 51701
mp 51692 51696 51702
mp 51676 51691 51703
+ 40045 1
= 51705 40045
imp 51706 89
all 51707
imp 51708 89
+ 40048 1
= 51710 40048
imp 51711 89
all 51712
imp 51713 89
+ 40048 5
= 51682 51715
imp 51716 89
all 51717
imp 51718 89
imp 6365 51719
imp 51714 51720
+ 51623 1
= 51722 51623
imp 51723 89
all 51724
imp 51725 89
+ 51623 17
+ 51727 1
+ 51623 5
= 51728 51729
imp 51730 89
all 51731
imp 51732 89
imp 123 51733
imp 51726 51734
all 51735
+ 47401 1
= 51737 127
imp 51738 89
all 51739
imp 51740 89
+ 47401 17
+ 51742 1
= 51743 150
imp 51744 89
all 51745
imp 51746 89
imp 123 51747
imp 51741 51748
all 51749
all 51750
spec 159 598 5729
spec 51751 598 51752
spec 51736 313 51753
spec 51721 591 51754
spec 107 598 5729
mp 51709 51755 51756
mp 597 51757 5729
mp 51672 51704 51758
mp 51651 51666 51759
+ 1006 1
= 51761 51444
imp 51762 89
all 51763
imp 51764 89
= 51643 1006
imp 51766 89
all 51767
imp 51768 89
= 51657 40044
imp 51770 89
all 51771
imp 51772 89
= 47673 5
imp 51774 89
all 51775
imp 51776 89
imp 51777 51661
imp 51773 51778
+ 51623 1076
+ 51780 1
= 51781 17
imp 51782 89
all 51783
imp 51784 89
= 51781 5
imp 51786 89
all 51787
imp 51788 89
imp 123 51789
imp 51785 51790
all 51791
spec 140 51664 5729
spec 51792 601 51793
spec 51779 602 51794
* 593 183
+ 51796 1
= 51797 1006
imp 51798 89
all 51799
imp 51800 89
= 51643 51796
imp 51802 89
all 51803
imp 51804 89
* 903 313
= 51657 51806
imp 51807 89
all 51808
imp 51809 89
+ 51806 1
= 51811 5
imp 51812 89
all 51813
imp 51814 89
imp 51815 51661
imp 51810 51816
* 591 6
spec 51792 51818 51793
spec 51817 601 51819
= 51664 51818
= 51642 1
imp 51822 51661
spec 125 51664 5729
spec 51823 51818 51824
= 1 51796
mulS 591 5
law 51827
refl 51818
law 51829
subst 51826 51818 51664 51828 51830
mp 51821 51825 51831
mp 51805 51820 51832
= 51811 1174
imp 51834 89
all 51835
imp 51836 89
imp 20263 51837
imp 26997 51838
= 1077 1076
imp 51840 89
all 51841
imp 51842 89
= 47681 1515
imp 51844 89
all 51845
imp 51846 89
imp 123 51847
imp 51843 51848
all 51849
* 1276 17
+ 51851 1
= 51852 163
imp 51853 89
all 51854
imp 51855 89
imp 123 51856
imp 18989 51857
all 51858
all 51859
spec 172 591 5729
spec 51860 591 51861
spec 51850 6 51862
spec 51839 1 51863
mp 26993 51864 27010
mp 201 51865 5729
mp 51801 51833 51866
mp 51769 51795 51867
= 602 602
spec 51763 17 5729
mp 51869 51870 51528
intro 51871
mp 51765 51868 51872
mp 51647 51760 51873
mp 51603 51641 51874
= 602 599
= 51444 1
imp 51877 51616
spec 125 602 5729
spec 51878 599 51879
= 1 51435
refl 599
law 51882
subst 51881 599 394 5729 51883
subst 51877 394 599 51884 5729
mp 51876 51880 51885
mp 51599 51875 51886
mp 51593 51594 51887
intro 51888
mp 201 51889 20538
intro 51890
dne 51891
intro 51892
intro 51893
intro 51894
gen 51895
gen 51896
gen 51897
gen 51898
gen 51899
gen 51900
mp 612 51587 51901
intro 51902
imp 779 89
spec 225 1 5729
spec 224 5 51905
mp 219 51906 37666
imp 3201 136
spec 125 5 5729
spec 51908 1 51909
subst 779 1 5 5729 6270
mp 119 51910 51911
mp 123 5729 51912
intro 51913
mp 51904 51907 51914
intro 51915
gen 51916
gen 51917
mp 590 51903 51918
intro 51919
+ 5 347
= 51921 142
spec 6232 347 5729
* 5 458
+ 17 51924
= 51925 1
spec 16703 347 16704
subst 51926 348 142 51401 51927
mp 51922 51923 51928
intro 51929
mp 6234 5729 51930
intro 51931
gen 51932
mp 351 51396 51933
intro 51934
dne 51935
intro 51936
gen 51937
gen 51938
gen 51939
gen 51940
mp 587 51920 51941
intro 51942
s 36030
* 51944 1
* 50700 17
s 51946
= 51945 51947
imp 51948 89
all 51949
imp 51950 89
imp 3154 51951
all 51952
imp 51953 89
all 51954
imp 219 398
imp 259 51956
all 51957
* 6 542
s 51959
* 51960 1
* 47029 17
s 51962
= 51961 51963
imp 51964 89
all 51965
imp 51966 89
imp 453 51967
all 51968
imp 51969 89
all 51970
imp 51971 89
imp 51958 51972
imp 389 51973
spec 472 17 5729
spec 51974 5 51975
mp 523 51976 5729
mp 530 51977 5729
+ 50705 127
= 5 51979
imp 51980 89
all 51981
imp 51982 89
imp 51983 89
imp 51259 51984
imp 51985 89
imp 729 50400
imp 713 51987
all 51988
all 51989
imp 51990 89
imp 51986 51991
imp 51992 89
imp 51993 89
all 51994
imp 51995 89
s 51398
* 457 394
+ 51998 17
* 51997 51999
+ 394 52000
= 52001 492
imp 52002 89
all 52003
imp 52004 89
imp 52005 89
imp 490 52006
imp 52007 89
* 50727 127
s 52009
* 50726 549
+ 52011 142
* 52010 52012
+ 549 52013
= 52014 551
imp 52015 89
all 52016
imp 52017 89
imp 52018 89
imp 548 52019
imp 52020 89
imp 558 52021
imp 541 52022
all 52023
all 52024
imp 52025 89
imp 52008 52026
imp 52027 89
s 338
* 332 142
+ 52030 5
* 52029 52031
+ 142 52032
spec 51994 52033 5729
= 25 457
imp 52035 89
all 52036
imp 52037 89
imp 136 46718
spec 190 5 5729
spec 52039 332 52040
= 143 457
imp 52042 89
all 52043
imp 52044 89
imp 6387 136
imp 35962 52046
imp 123 665
imp 2184 52048
all 52049
spec 140 5 5729
spec 52050 127 52051
spec 52047 332 52052
mp 7892 52053 5729
+ 46934 1
= 52055 457
imp 52056 89
all 52057
imp 52058 89
= 143 46934
imp 52060 89
all 52061
imp 52062 89
* 51 394
= 2199 52064
imp 52065 89
all 52066
imp 52067 89
+ 52064 1
= 52069 5
imp 52070 89
all 52071
imp 52072 89
imp 52073 6387
imp 52068 52074
spec 13580 30633 13581
spec 52075 332 52076
= 127 30633
spec 13585 30633 13586
= 1 46934
spec 56 127 5729
refl 30633
law 52082
subst 52080 30633 127 52081 52083
mp 52078 52079 52084
mp 52063 52077 52085
= 52069 598
imp 52087 89
all 52088
imp 52089 89
imp 6387 52090
imp 35924 52091
+ 30631 1
= 52093 1006
imp 52094 89
all 52095
imp 52096 89
imp 123 52097
imp 27068 52098
all 52099
= 52093 163
imp 52101 89
all 52102
imp 52103 89
imp 123 52104
imp 523 52105
all 52106
all 52107
spec 172 51 5729
spec 52108 183 52109
spec 52100 127 52110
spec 52092 127 52111
mp 35920 52112 49100
mp 6097 52113 15927
mp 52059 52086 52114
mp 52045 52054 52115
mp 52038 52041 52116
mp 490 5729 52117
* 1 52031
+ 52119 142
* 52120 333
+ 52121 5
= 52033 52122
spec 52003 52120 5729
s 500
* 52125 51999
+ 394 52126
* 1 51999
+ 52128 394
* 52129 458
+ 52130 17
= 52127 52131
s 51260
* 50699 542
+ 52134 5
* 52133 52135
+ 542 52136
* 1 52135
+ 52138 542
* 52139 50700
+ 52140 5
= 52137 52141
all 52142
s 51283
* 50726 17
+ 52145 5
* 52144 52146
+ 17 52147
* 1 52146
+ 52149 17
* 52150 50727
+ 52151 5
= 52148 52152
all 52153
all 52154
spec 485 332 5729
spec 52155 142 52156
spec 52143 5 52157
spec 52132 1 52158
mp 52123 52124 52159
intro 52160
mp 52005 52118 52161
intro 52162
mp 52008 5729 52163
= 51338 52013
imp 52165 89
all 52166
imp 52167 89
* 49756 1
= 52169 5
imp 52170 89
all 52171
imp 52172 89
= 11218 49793
imp 52174 89
all 52175
imp 52176 89
imp 52177 89
imp 49792 52178
imp 52179 89
imp 52173 52180
imp 49800 52181
+ 52134 127
* 51947 52183
= 184 49802
imp 52185 89
all 52186
imp 52187 89
+ 49807 17
= 853 52189
imp 52190 89
all 52191
imp 52192 89
imp 52193 89
imp 52188 52194
imp 52195 89
* 49802 1
= 52197 5
imp 52198 89
all 52199
imp 52200 89
+ 853 5
= 52202 52189
imp 52203 89
all 52204
imp 52205 89
imp 52206 89
imp 52188 52207
imp 52208 89
imp 52201 52209
imp 52196 52210
all 52211
= 184 50503
imp 52213 89
all 52214
imp 52215 89
+ 50508 17
= 1090 52217
imp 52218 89
all 52219
imp 52220 89
imp 52221 89
imp 52216 52222
imp 52223 89
* 50503 1
= 52225 5
imp 52226 89
all 52227
imp 52228 89
= 11146 52217
imp 52230 89
all 52231
imp 52232 89
imp 52233 89
imp 52216 52234
imp 52235 89
imp 52229 52236
imp 52224 52237
all 52238
all 52239
= 1233 492
imp 52241 89
all 52242
imp 52243 89
imp 52244 89
imp 490 52245
imp 52246 89
= 11158 492
imp 52248 89
all 52249
imp 52250 89
imp 52251 89
imp 490 52252
imp 52253 89
imp 504 52254
imp 52247 52255
all 52256
all 52257
all 52258
spec 518 542 5729
spec 52259 394 52260
spec 52240 5 52261
spec 52212 1 52262
spec 52182 52184 52263
mp 558 52264 5729
= 51338 52010
imp 52266 89
all 52267
imp 52268 89
* 903 549
s 52270
* 52271 142
s 52272
= 52169 52273
imp 52274 89
all 52275
imp 52276 89
* 52273 5
= 52169 52278
imp 52279 89
all 52280
imp 52281 89
imp 52277 52282
= 52197 17
imp 52284 89
all 52285
imp 52286 89
= 52197 69
imp 52288 89
all 52289
imp 52290 89
imp 52287 52291
all 52292
spec 279 51944 5729
spec 52293 51947 52294
spec 52283 52183 52295
* 18210 1
= 52297 52273
imp 52298 89
all 52299
imp 52300 89
imp 19904 52301
spec 52302 5 5729
mp 541 52303 5729
mp 52269 52296 52304
mp 52168 52265 52305
intro 52306
intro 52307
gen 52308
gen 52309
mp 52025 52164 52310
intro 52311
mp 52028 52034 52312
intro 52313
mp 51996 5729 52314
intro 52315
gen 52316
mp 51955 51978 52317
intro 52318
dne 52319
intro 52320
intro 52321
intro 52322
gen 52323
gen 52324
gen 52325
gen 52326
mp 582 51943 52327
intro 52328
mp 490 5729 5729
intro 52330
intro 52331
mp 498 5729 52332
intro 52333
dne 52334
mp 490 5729 52335
mp 496 5729 5729
intro 52337
intro 52338
mp 498 5729 52339
intro 52340
dne 52341
= 15902 51979
imp 52343 89
all 52344
imp 52345 89
= 51260 17
imp 52347 89
all 52348
+ 50732 142
= 2560 52350
imp 52351 89
all 52352
imp 52353 89
* 8 50700
+ 52355 127
= 15902 52356
spec 52352 8 5729
* 18 50727
+ 52359 142
= 4702 52360
* 5 50700
+ 52362 127
subst 3393 542 52363 5729 48720
* 17 50727
+ 52365 142
+ 52366 1
= 52367 52360
* 50727 5
= 1 52369
refl 51260
law 52371
subst 52370 51260 17 5729 52372
subst 2434 17 51260 52373 9069
+ 52366 52369
= 52375 1
* 1 34869
+ 1649 127
+ 40756 52378
+ 5 52379
+ 36134 52380
+ 52377 52381
+ 1 52382
= 1 52360
= 52360 1
+ 40756 1649
+ 5 52386
+ 36134 52387
+ 52377 52388
+ 1 52389
+ 52390 127
+ 40775 18367
+ 17 52392
+ 1931 52393
+ 41904 52394
+ 5 52395
+ 52396 142
= 52397 1
+ 52389 127
+ 1 52399
+ 52395 142
+ 5 52401
= 52402 8
= 52401 1
+ 52388 127
+ 52377 52405
+ 52394 142
+ 41904 52407
+ 41904 1
= 52408 52409
= 52407 1
+ 52387 127
+ 36134 52412
+ 52393 142
+ 1931 52414
+ 1931 1
= 52415 52416
= 52414 1
+ 52386 127
+ 5 52419
+ 52392 142
+ 17 52421
= 52422 25
+ 52392 1
+ 18367 1
+ 40775 52425
= 52424 52426
+ 40904 5
+ 52428 1
+ 40904 8
= 52429 52430
all 52431
spec 23 40756 5729
spec 52432 1649 52433
spec 52427 127 52434
refl 52420
law 52436
subst 52423 52419 52379 52435 52437
+ 52393 1
+ 17 52424
= 52439 52440
spec 11270 52386 11271
spec 52441 127 52442
subst 52418 52420 52380 52438 52443
refl 52413
law 52445
subst 52417 52412 52380 52444 52446
+ 52394 1
+ 1931 52439
= 52448 52449
+ 18383 5
+ 52451 1
+ 18383 8
= 52452 52453
all 52454
spec 23 36134 5729
spec 52455 52387 52456
spec 52450 127 52457
subst 52411 52413 52381 52447 52458
refl 52406
law 52460
subst 52410 52405 52381 52459 52461
+ 52395 1
+ 41904 52448
= 52463 52464
+ 41910 5
+ 52466 1
+ 41910 8
= 52467 52468
all 52469
spec 23 52377 5729
spec 52470 52388 52471
spec 52465 127 52472
subst 52404 52406 52382 52462 52473
refl 52400
law 52475
subst 52403 52399 52382 52474 52476
+ 52396 1
+ 5 52463
= 52478 52479
spec 22 52389 16692
spec 52480 127 52481
subst 52398 52400 52383 52477 52482
= 52360 16578
= 52359 1
+ 34869 394
+ 51 52486
* 13 52487
+ 27603 542
+ 51 52489
* 8077 52490
= 52491 1
+ 52377 36134
+ 1 52493
+ 52494 52387
+ 41904 1931
+ 5 52496
+ 52497 52393
= 52498 1
+ 52493 52387
+ 1 52500
+ 52496 52393
+ 5 52502
= 52503 8
+ 52496 1
+ 41904 52416
= 52505 52506
spec 52470 36134 52471
spec 52507 52387 52508
refl 52501
law 52510
subst 52504 52500 52389 52509 52511
+ 52497 1
+ 5 52505
= 52513 52514
spec 22 52493 16692
spec 52515 52387 52516
subst 52499 52501 52390 52512 52517
* 1 52487
* 5 52487
+ 52519 52520
* 5 52490
* 17 52490
+ 52522 52523
= 52524 1
+ 52494 52520
+ 52497 52523
= 52527 52513
= 52523 1
* 5 52486
+ 48139 52530
* 17 52489
+ 20709 52532
= 52533 1
+ 5 52530
+ 17 52532
= 52536 25
+ 27603 1
* 17 52538
+ 40775 70
= 52539 52540
spec 41854 34869 41855
spec 52541 394 52542
refl 52535
law 52544
subst 52537 52530 52386 52543 52545
+ 1 52532
= 52533 52547
refl 52531
law 52549
subst 52548 48139 5 44655 52550
subst 52534 52535 52387 52546 52551
* 17 246
+ 20709 70
= 52553 52554
spec 41854 51 41855
spec 52555 52486 52556
subst 52529 52531 52387 52552 52557
refl 52526
law 52559
subst 52528 52520 52387 52558 52560
+ 1 52523
= 52524 52562
= 52522 1
* 1 52486
+ 52 52565
* 5 52489
+ 48139 52567
= 52568 1
+ 1 52565
+ 5 52567
= 52571 8
* 5 52538
+ 41904 59
= 52573 52574
spec 74 1 5729
spec 73 34869 52576
spec 52575 394 52577
refl 52570
law 52579
subst 52572 52565 52493 52578 52580
+ 1 52567
= 52568 52582
refl 52566
law 52584
subst 52583 52 1 30131 52585
subst 52569 52570 52494 52581 52586
* 5 246
+ 48139 59
= 52588 52589
spec 73 51 52576
spec 52590 52486 52591
subst 52564 52566 52494 52587 52592
refl 52521
law 52594
subst 52563 52519 52494 52593 52595
subst 52525 52526 52495 52561 52596
* 8077 1
+ 59 70
= 52598 52599
spec 80 1 5729
spec 79 5 52601
spec 52600 52487 52602
subst 52492 52521 52495 52597 52603
subst 52492 52495 52390 52518 52604
* 13 50700
* 8077 50727
= 52607 52598
= 50727 1
+ 52486 51
+ 52489 51
= 52611 1
+ 34869 18737
+ 27603 246
+ 51 52538
= 52614 52615
+ 27609 8
+ 5 27621
= 52617 52618
all 52619
spec 34 34869 5729
spec 52620 51 52621
spec 52616 394 52622
+ 34869 18796
+ 27603 22890
= 52625 52538
refl 52624
law 52627
subst 52626 18796 18737 22889 52628
+ 52489 1
+ 27603 1084
= 52630 52631
+ 27609 5
+ 52633 1
= 52634 52617
all 52635
spec 23 34869 5729
spec 52636 394 52637
spec 52632 51 52638
subst 52612 52624 52613 52629 52639
subst 52612 52613 52487 52623 52640
s 52486
= 1 52611
+ 52486 0
s 52644
+ 52489 0
s 52646
= 52647 208
add0 52486
law 52649
refl 52645
law 52651
subst 52648 52644 52486 52650 52652
addS 52486 0
law 52654
subst 52612 52645 52642 52653 52655
refl 52610
law 52657
subst 52643 52610 52642 52656 52658
= 50727 208
= 50726 1
* 18734 394
* 18737 542
= 52663 1
+ 394 34869
spec 22887 34869 22888
+ 52064 34869
+ 18266 27603
+ 1 27603
= 52668 52669
spec 56 394 5729
refl 52667
law 52672
subst 52670 52064 394 52671 52673
= 41861 41863
spec 18279 142 18280
spec 52675 394 52676
subst 52664 52667 52665 52674 52677
subst 52664 52665 52486 52666 52678
= 50726 18254
refl 50699
law 52681
subst 52680 591 18734 18810 52682
subst 52661 52662 52486 52679 52683
refl 50700
law 52685
subst 52660 50699 52486 52684 52686
subst 52609 52642 52610 52659 52687
subst 52609 52610 52487 52641 52688
refl 52606
law 52690
subst 52608 50700 52487 52689 52691
= 52359 50732
refl 52355
law 52694
subst 52693 8 13 16705 52695
subst 52485 52606 52488 52692 52696
subst 52485 52488 52390 52605 52697
refl 52356
law 52699
subst 52484 52355 52390 52698 52700
subst 52385 52391 52383 52483 52701
subst 52384 52356 52383 52702 52700
+ 52380 52494
+ 18367 142
+ 40775 52705
+ 17 52706
+ 52707 52497
= 52708 1
+ 36134 52379
+ 52377 52710
+ 1 52711
+ 5 52712
+ 1931 52706
+ 41904 52714
+ 5 52715
+ 17 52716
= 52717 1
+ 5 52711
+ 1 52719
+ 17 52715
+ 5 52721
= 52722 8
= 52721 1
+ 5 52710
+ 52377 52725
+ 17 52714
+ 41904 52727
= 52728 52409
+ 17 52416
+ 1931 25
= 52730 52731
spec 16652 36134 16653
spec 52732 52379 52733
refl 52726
law 52735
subst 52729 52725 52381 52734 52736
+ 17 52409
+ 41904 25
= 52738 52739
spec 16652 52377 16653
spec 52740 52710 52741
subst 52724 52726 52382 52737 52742
refl 52720
law 52744
subst 52723 52719 52382 52743 52745
spec 32 52711 16654
subst 52718 52720 52383 52746 52747
+ 52379 52494
+ 5 52749
+ 52706 52497
+ 17 52751
= 52752 25
= 52751 1
+ 36134 52378
+ 52377 52755
+ 1 52756
+ 40756 52757
+ 1931 52705
+ 41904 52759
+ 5 52760
+ 40775 52761
= 52762 1
+ 40756 52756
+ 1 52764
+ 40775 52760
+ 5 52766
= 52767 8
= 52766 1
+ 40756 52755
+ 52377 52770
+ 40775 52759
+ 41904 52772
= 52773 52409
+ 40775 52416
+ 40775 1
+ 1931 52776
= 52775 52777
+ 40904 1
+ 5 52779
= 52430 52780
all 52781
spec 34 40756 5729
spec 52782 36134 52783
spec 52778 52378 52784
refl 52771
law 52786
subst 52774 52770 52710 52785 52787
+ 40775 52409
+ 41904 52776
= 52789 52790
spec 52782 52377 52783
spec 52791 52755 52792
subst 52769 52771 52711 52788 52793
refl 52765
law 52795
subst 52768 52764 52711 52794 52796
+ 40775 8
+ 5 52776
= 52798 52799
spec 52782 1 52783
spec 52800 52756 52801
subst 52763 52765 52712 52797 52802
+ 52378 52494
+ 40756 52804
+ 52705 52497
+ 40775 52806
= 52807 52776
= 52806 1
+ 36134 127
+ 52377 52810
+ 1 52811
+ 1649 52812
+ 1931 142
+ 41904 52814
+ 5 52815
+ 18367 52816
= 52817 1
+ 1649 52811
+ 1 52819
+ 18367 52815
+ 5 52821
= 52822 8
= 52821 1
+ 1649 52810
+ 52377 52825
+ 18367 52814
+ 41904 52827
= 52828 52409
+ 18367 52416
+ 1931 52425
= 52830 52831
+ 18384 8
+ 5 18395
= 52833 52834
all 52835
spec 34 1649 5729
spec 52836 36134 52837
spec 52832 127 52838
refl 52826
law 52840
subst 52829 52825 52755 52839 52841
+ 18367 52409
+ 41904 52425
= 52843 52844
spec 52836 52377 52837
spec 52845 52810 52846
subst 52824 52826 52756 52842 52847
refl 52820
law 52849
subst 52823 52819 52756 52848 52850
+ 18367 8
+ 5 52425
= 52852 52853
spec 52836 1 52837
spec 52854 52811 52855
subst 52818 52820 52757 52851 52856
+ 127 52494
+ 1649 52858
+ 142 52497
+ 18367 52860
= 52861 52425
= 52860 1
+ 127 52493
+ 1 52864
+ 142 52496
+ 5 52866
= 52867 8
= 52866 1
+ 127 36134
+ 52377 52870
+ 142 1931
+ 41904 52872
= 52873 52409
spec 18770 36134 18771
refl 52871
law 52876
subst 52874 52870 52810 52875 52877
+ 142 52409
+ 41904 143
= 52879 52880
spec 18831 52377 18832
spec 52881 36134 52882
subst 52869 52871 52811 52878 52883
refl 52865
law 52885
subst 52868 52864 52811 52884 52886
spec 18831 1 18832
spec 24811 52493 52888
subst 52863 52865 52812 52887 52889
refl 52859
law 52891
subst 52862 52858 52812 52890 52892
+ 52705 1
+ 18367 143
= 52894 52895
+ 18384 5
+ 52897 1
= 52898 52833
all 52899
spec 23 1649 5729
spec 52900 127 52901
spec 52896 52494 52902
subst 52809 52859 52813 52893 52903
subst 52809 52813 52757 52857 52904
refl 52805
law 52906
subst 52808 52804 52757 52905 52907
+ 52706 1
+ 40775 52894
= 52909 52910
spec 52432 52378 52433
spec 52911 52494 52912
subst 52754 52805 52758 52908 52913
subst 52754 52758 52712 52803 52914
refl 52750
law 52916
subst 52753 52749 52712 52915 52917
+ 52707 1
+ 17 52909
= 52919 52920
spec 11270 52379 11271
spec 52921 52494 52922
subst 52709 52750 52713 52918 52923
subst 52709 52713 52383 52748 52924
+ 52380 51260
+ 52707 52369
= 52927 52919
= 52369 1
* 52487 1
* 52490 5
= 52931 1
* 52486 1
+ 55 52933
* 52489 5
+ 793 52935
= 52936 1
+ 1 52933
+ 5 52935
= 52939 8
= 52935 1
+ 44250 2146
* 27603 5
+ 52943 18613
= 52944 1
+ 52377 2146
+ 41904 18613
= 52947 52409
refl 52946
law 52949
subst 52948 2146 36134 41274 52950
= 52944 37686
= 52943 1
* 142 36134
* 394 1931
= 52955 1
* 4567 394
* 1649 1
* 5 2146
= 52958 52959
spec 85 142 26351
spec 52960 394 52961
* 1806 394
* 3060 542
= 52964 18254
spec 44221 1 44222
refl 52963
law 52967
subst 52965 1806 4567 52966 52968
= 1 52964
spec 41600 1 41601
spec 34181 394 52971
subst 52970 52963 52954 52972 52968
subst 52956 52963 52957 52969 52973
subst 52956 52957 52377 52962 52974
* 394 18613
= 52976 2146
refl 44251
law 52978
subst 52977 2146 36134 41274 52979
spec 42070 1 42071
subst 52953 44251 52954 52980 52981
subst 52953 52954 52377 52975 52982
refl 52942
law 52984
subst 52952 44250 52377 52983 52985
subst 52945 52946 52493 52951 52986
* 52489 1
+ 42068 2347
= 52988 52989
* 52633 1
+ 42094 59
= 52991 52992
all 52993
spec 80 34869 5729
spec 52994 394 52995
spec 52990 1 52996
subst 52941 52942 52493 52987 52997
refl 52938
law 52999
subst 52940 52933 52493 52998 53000
+ 1 52935
= 52936 53002
refl 52934
law 53004
subst 53003 55 1 25321 53005
subst 52937 52938 52494 53001 53006
* 52490 1
+ 55 52988
= 53008 53009
spec 18279 52486 18280
spec 53010 1 53011
subst 52932 52934 52494 53007 53012
= 52369 64
subst 53014 50700 52487 52689 52372
subst 52929 52930 52494 53013 53015
refl 52926
law 53017
subst 52928 51260 52494 53016 53018
+ 1 52369
= 52375 53020
= 52366 1
= 52366 16578
= 52365 1
= 52365 70
refl 52362
law 53026
subst 53025 50700 52487 52689 53027
subst 53024 52520 52387 52558 53028
refl 52363
law 53030
subst 53023 52362 52387 53029 53031
subst 53022 52412 52380 52444 53032
+ 52363 51260
refl 53034
law 53035
subst 53021 52363 52380 53033 53036
subst 52376 52926 52704 53019 53037
subst 52376 52704 52383 52925 53038
subst 52376 52383 52356 52703 53039
subst 52368 51260 17 52374 53040
subst 52361 52363 542 52364 53041
mp 52357 52358 53042
intro 53043
mp 52354 5729 53044
intro 53045
gen 53046
mp 52349 5729 53047
intro 53048
dne 53049
mp 52346 5729 53050
intro 53051
gen 53052
mp 495 52342 53053
intro 53054
dne 53055
mp 509 52336 53056
intro 53057
intro 53058
intro 53059
gen 53060
gen 53061
gen 53062
gen 53063
gen 53064
mp 519 52329 53065
intro 53066
* 696 3187
+ 127 53068
= 53069 1
* 127 127
* 17 53071
* 1 53072
+ 17 3314
+ 5 53074
+ 53073 53075
+ 34135 53076
+ 26345 53077
+ 64 53078
* 5 3187
+ 53080 127
* 53081 591
+ 53082 17
= 1 53083
= 53083 1
+ 53073 53074
+ 34135 53086
+ 26345 53087
+ 64 53088
+ 53089 5
* 142 142
* 127 53091
* 5 53092
+ 127 25322
+ 53093 53094
+ 34137 53095
+ 40783 53096
+ 20598 53097
+ 53098 17
= 53099 1
+ 53088 5
+ 64 53101
+ 53097 17
+ 20598 53103
= 53104 20609
= 53103 1
+ 53087 5
+ 26345 53107
+ 53096 17
+ 40783 53109
= 53110 40811
= 53109 1
+ 53086 5
+ 34135 53113
+ 53095 17
+ 34137 53115
+ 34137 1
= 53116 53117
= 53115 1
+ 53074 5
+ 53073 53120
+ 53094 17
+ 53093 53122
+ 53093 1
= 53123 53124
= 53122 1
+ 5 3314
+ 17 53127
+ 127 25
= 53129 18518
spec 24812 5 24813
spec 53130 3314 53131
+ 17 41443
+ 25322 17
+ 127 53134
= 53135 128
+ 25322 1
+ 1 25322
= 53137 53138
spec 15 3314 5729
spec 53139 5 53140
refl 53133
law 53142
subst 53136 41443 53127 53141 53143
+ 53094 1
+ 127 53137
= 53145 53146
spec 24845 3314 24846
spec 53147 5 53148
subst 53126 53133 53128 53144 53149
subst 53126 53128 53075 53132 53150
refl 53121
law 53152
subst 53125 53120 53075 53151 53153
+ 53095 1
+ 53093 53145
= 53155 53156
* 394 394
* 142 53158
* 17 53159
+ 53160 5
+ 53161 1
+ 53160 8
= 53162 53163
all 53164
spec 23 53073 5729
spec 53165 53074 53166
spec 53157 5 53167
subst 53119 53121 53076 53154 53168
refl 53114
law 53170
subst 53118 53113 53076 53169 53171
+ 53096 1
+ 34137 53155
= 53173 53174
* 17 34869
+ 53176 5
+ 53177 1
+ 53176 8
= 53178 53179
all 53180
spec 23 34135 5729
spec 53181 53086 53182
spec 53175 5 53183
subst 53112 53114 53077 53172 53184
refl 53108
law 53186
subst 53111 53107 53077 53185 53187
+ 53097 1
+ 40783 53173
= 53189 53190
spec 41182 53087 41183
spec 53191 5 53192
subst 53106 53108 53078 53188 53193
refl 53102
law 53195
subst 53105 53101 53078 53194 53196
+ 53098 1
+ 20598 53189
= 53198 53199
spec 42319 53088 42320
spec 53200 5 53201
subst 53100 53102 53079 53197 53202
= 53083 42
= 53082 1
+ 34135 17
+ 64 53206
* 53207 18735
+ 34137 127
+ 20598 53209
* 53210 18734
= 53211 1
+ 64 26345
+ 53213 53087
+ 20598 40783
+ 53215 1
+ 20598 40811
= 53216 53217
spec 42319 26345 42320
spec 53218 53087 53219
* 64 18735
* 53206 18735
+ 53221 53222
* 20598 18734
* 53209 18734
+ 53224 53225
= 53226 1
+ 53213 53222
+ 53215 53225
= 53229 53216
= 53225 1
+ 34135 53073
+ 53232 53074
+ 34137 53093
+ 53234 1
+ 34137 53124
= 53235 53236
spec 53181 53073 53182
spec 53237 53074 53238
* 34135 18735
* 17 18735
+ 53240 53241
* 34137 18734
* 127 18734
+ 53243 53244
= 53245 1
+ 53232 53241
+ 53234 53244
= 53248 53235
= 53244 1
+ 20709 3314
+ 20199 25322
= 53252 53138
refl 53251
law 53254
subst 53253 20709 17 20719 53255
spec 20726 127 20732
subst 53250 53251 53074 53256 53257
refl 53247
law 53259
subst 53249 53241 53074 53258 53260
+ 1 53244
= 53245 53262
= 53243 1
* 34135 51
* 34135 127
+ 53265 53266
* 34137 51
* 34137 142
+ 53268 53269
= 53270 1
+ 34135 53266
+ 34137 53269
= 53273 53117
= 53269 1
* 3314 127
* 1 53276
* 25322 142
* 5 53278
= 53279 59
spec 29847 127 29848
refl 53277
law 53282
subst 53280 53276 53072 53281 53283
* 34137 1
* 5 29845
= 53285 53286
spec 85 3314 26351
spec 53287 127 53288
subst 53275 53277 53073 53284 53289
refl 53272
law 53291
subst 53274 53266 53073 53290 53292
+ 1 53269
= 53270 53294
spec 53 34135 5729
refl 53267
law 53297
subst 53295 53265 34135 53296 53298
subst 53271 53272 53232 53293 53299
* 34137 246
+ 53268 53285
= 53301 53302
* 53176 8
* 53176 5
* 53176 1
+ 53305 53306
= 53304 53307
all 53308
spec 74 34135 5729
spec 53309 51 53310
spec 53303 127 53311
subst 53264 53267 53232 53300 53312
refl 53242
law 53314
subst 53263 53240 53232 53313 53315
subst 53246 53247 53233 53261 53316
* 53209 1
+ 53285 268
= 53318 53319
* 53177 1
+ 53306 59
= 53321 53322
all 53323
spec 80 34135 5729
spec 53324 17 53325
spec 53320 18735 53326
subst 53231 53242 53233 53317 53327
subst 53231 53233 53087 53239 53328
refl 53228
law 53330
subst 53230 53222 53087 53329 53331
+ 1 53225
= 53226 53333
= 53224 1
* 64 51
+ 53336 26196
* 20598 51
+ 53338 26336
= 53339 1
+ 64 26196
+ 20598 26336
= 53342 20609
refl 53341
law 53344
subst 53343 26196 26345 26353 53345
+ 1 26336
= 53339 53347
spec 53 64 5729
refl 53337
law 53350
subst 53348 53336 64 53349 53351
subst 53340 53341 53213 53346 53352
* 20598 246
+ 53338 26348
= 53354 53355
spec 42283 51 42284
spec 53356 127 53357
subst 53335 53337 53213 53353 53358
refl 53223
law 53360
subst 53334 53221 53213 53359 53361
subst 53227 53228 53214 53332 53362
* 53210 1
+ 26348 53318
= 53364 53365
spec 41447 53206 41448
spec 53366 18735 53367
subst 53212 53223 53214 53363 53368
subst 53212 53214 53089 53220 53369
* 53207 313
* 53210 591
= 53372 53364
refl 53371
law 53374
subst 53373 313 18735 18788 53375
* 1 591
= 53082 53377
= 53081 1
+ 64 34135
+ 53380 17
+ 20598 34137
+ 53382 1
+ 20598 53117
= 53383 53384
spec 42319 34135 42320
spec 53385 17 53386
= 53081 4702
= 53080 1
* 1 53127
* 5 25
+ 20598 59
= 53391 53392
spec 73 5 52576
spec 53393 3314 53394
= 53080 59
= 3187 1
= 3187 42
refl 475
law 53399
subst 53398 378 3314 26711 53400
subst 53397 41443 53127 53141 53401
refl 478
law 53403
subst 53396 475 53127 53402 53404
subst 53389 53390 53380 53395 53405
refl 479
law 53407
subst 53388 478 53380 53406 53408
subst 53379 53381 53207 53387 53409
refl 480
law 53411
subst 53378 479 53207 53410 53412
subst 53205 53371 53208 53376 53413
subst 53205 53208 53089 53370 53414
refl 481
law 53416
subst 53204 480 53089 53415 53417
subst 53085 53090 53079 53203 53418
subst 53084 481 53079 53419 53417
+ 53073 53127
+ 34135 53421
+ 26345 53422
+ 64 53423
+ 17 53424
+ 17 25322
+ 53093 53426
+ 34137 53427
+ 40783 53428
+ 20598 53429
+ 127 53430
= 53431 1
+ 17 53423
+ 64 53433
+ 127 53429
+ 20598 53435
= 53436 20609
= 53435 1
+ 17 53422
+ 26345 53439
+ 127 53428
+ 40783 53441
= 53442 40811
= 53441 1
+ 17 53421
+ 34135 53445
+ 127 53427
+ 34137 53447
= 53448 53117
= 53447 1
+ 53073 53128
+ 127 53426
+ 53093 53452
= 53453 53124
refl 53451
law 53455
subst 53454 53128 53075 53132 53456
+ 127 53124
+ 53093 128
= 53458 53459
spec 24812 53073 24813
spec 53460 53127 53461
subst 53450 53451 53076 53457 53462
refl 53446
law 53464
subst 53449 53445 53076 53463 53465
+ 127 53117
+ 34137 128
= 53467 53468
spec 24812 34135 24813
spec 53469 53421 53470
subst 53444 53446 53077 53466 53471
refl 53440
law 53473
subst 53443 53439 53077 53472 53474
+ 127 40811
+ 40783 128
= 53476 53477
spec 24812 26345 24813
spec 53478 53422 53479
subst 53438 53440 53078 53475 53480
refl 53434
law 53482
subst 53437 53433 53078 53481 53483
+ 127 20609
+ 20598 128
= 53485 53486
spec 24812 64 24813
spec 53487 53423 53488
subst 53432 53434 53079 53484 53489
= 53069 128
= 53068 1
+ 1 1975
+ 51 53493
* 53494 53127
+ 5 26339
+ 51 53496
* 53497 53426
= 53498 1
+ 26345 53232
+ 64 53500
+ 53127 53501
+ 40783 53234
+ 20598 53503
+ 53426 53504
= 53505 1
+ 53073 3314
+ 34135 53507
+ 26345 53508
+ 64 53509
+ 5 53510
+ 53093 25322
+ 34137 53512
+ 40783 53513
+ 20598 53514
+ 17 53515
= 53516 1
+ 5 53509
+ 64 53518
+ 17 53514
+ 20598 53520
= 53521 20609
= 53520 1
+ 5 53508
+ 26345 53524
+ 17 53513
+ 40783 53526
= 53527 40811
= 53526 1
+ 5 53507
+ 34135 53530
+ 17 53512
+ 34137 53532
= 53533 53117
+ 17 53124
+ 53093 25
= 53535 53536
spec 16652 53073 16653
spec 53537 3314 53538
refl 53531
law 53540
subst 53534 53530 53421 53539 53541
+ 17 53117
+ 34137 25
= 53543 53544
spec 16652 34135 16653
spec 53545 53507 53546
subst 53529 53531 53422 53542 53547
refl 53525
law 53549
subst 53528 53524 53422 53548 53550
+ 17 40811
+ 40783 25
= 53552 53553
spec 16652 26345 16653
spec 53554 53508 53555
subst 53523 53525 53423 53551 53556
refl 53519
law 53558
subst 53522 53518 53423 53557 53559
+ 17 20609
+ 20598 25
= 53561 53562
spec 16652 64 16653
spec 53563 53509 53564
subst 53517 53519 53424 53560 53565
+ 3314 53501
+ 5 53567
+ 25322 53504
+ 17 53569
= 53570 25
= 53569 1
+ 3314 53500
+ 64 53573
+ 25322 53503
+ 20598 53575
= 53576 20609
= 53575 1
+ 3314 53232
+ 26345 53579
+ 25322 53234
+ 40783 53581
= 53582 40811
= 53581 1
+ 3314 53073
+ 34135 53585
+ 25322 53093
+ 34137 53587
= 53588 53117
spec 53139 53073 53140
refl 53586
law 53591
subst 53589 53585 53507 53590 53592
+ 25322 53117
+ 34137 53137
= 53594 53595
+ 34869 8
+ 34869 1
+ 5 53598
= 53597 53599
all 53600
spec 34 3314 5729
spec 53601 34135 53602
spec 53596 53073 53603
subst 53584 53586 53508 53593 53604
refl 53580
law 53606
subst 53583 53579 53508 53605 53607
+ 25322 40811
+ 40783 53137
= 53609 53610
spec 53601 26345 53602
spec 53611 53232 53612
subst 53578 53580 53509 53608 53613
refl 53574
law 53615
subst 53577 53573 53509 53614 53616
+ 25322 20609
+ 20598 53137
= 53618 53619
spec 53601 64 53602
spec 53620 53500 53621
subst 53572 53574 53510 53617 53622
refl 53568
law 53624
subst 53571 53567 53510 53623 53625
+ 53426 1
+ 17 53137
= 53627 53628
spec 11270 3314 11271
spec 53629 53501 53630
subst 53506 53568 53511 53626 53631
subst 53506 53511 53424 53566 53632
* 51 53127
* 53493 53127
+ 53634 53635
* 51 53426
* 53496 53426
+ 53637 53638
= 53639 1
+ 53127 53635
+ 53426 53638
= 53642 53627
= 53638 1
+ 26345 53073
+ 53380 53645
+ 40783 53093
+ 53382 53647
= 53648 1
+ 34135 53645
+ 64 53650
+ 34137 53647
+ 20598 53652
= 53653 20609
+ 34137 40811
+ 40783 53117
= 53655 53656
+ 53176 1
+ 5 53658
= 53179 53659
all 53660
spec 34 34135 5729
spec 53661 26345 53662
spec 53657 53073 53663
refl 53651
law 53665
subst 53654 53650 53500 53664 53666
spec 53385 53645 53386
subst 53649 53651 53501 53667 53668
* 1975 53127
+ 53390 53670
* 5 53426
* 26339 53426
+ 53672 53673
= 53674 1
+ 53380 53670
+ 53382 53673
= 53677 53383
= 53673 1
* 1975 5
* 1975 3314
+ 53680 53681
* 26339 17
* 26339 25322
+ 53683 53684
= 53685 1
+ 26345 53681
+ 40783 53684
= 53688 40811
= 53684 1
* 127 3314
* 1 53691
* 142 25322
* 5 53693
= 53694 59
= 53693 1
* 378 127
* 3186 142
= 53698 4567
refl 53697
law 53700
subst 53699 378 3314 26711 53701
= 1 53698
* 142 268
= 35060 53704
spec 34182 17 34183
spec 53705 127 53706
subst 53703 53697 53691 53707 53701
subst 53696 53697 53276 53702 53708
subst 53696 53276 53072 53281 53709
refl 53692
law 53711
subst 53695 53691 53072 53710 53712
spec 34168 3314 34169
subst 53690 53692 53073 53713 53714
refl 53687
law 53716
subst 53689 53681 53073 53715 53717
+ 1 53684
= 53685 53719
= 53683 1
* 5 161
= 53722 59
refl 33223
law 53724
subst 53723 163 5146 20054 53725
spec 34168 5 34169
subst 53721 33223 26345 53726 53727
refl 53682
law 53729
subst 53720 53680 26345 53728 53730
subst 53686 53687 53645 53718 53731
* 26339 25
+ 53683 34166
= 53733 53734
* 3304 8
* 3304 5
* 3304 1
+ 53737 53738
= 53736 53739
all 53740
spec 74 1975 5729
spec 53741 5 53742
spec 53735 3314 53743
subst 53679 53682 53645 53732 53744
refl 53676
law 53746
subst 53678 53670 53645 53745 53747
+ 1 53673
= 53674 53749
refl 53671
law 53751
subst 53750 53390 53380 53395 53752
subst 53675 53676 53646 53748 53753
* 53496 1
+ 59 34166
= 53755 53756
spec 79 1975 52601
spec 53757 53127 53758
subst 53644 53671 53646 53754 53759
subst 53644 53646 53501 53669 53760
refl 53641
law 53762
subst 53643 53635 53501 53761 53763
+ 1 53638
= 53639 53765
= 53637 1
* 51 3314
+ 793 53768
* 51 25322
+ 30631 53770
= 53771 1
+ 5 53768
+ 17 53770
= 53774 25
spec 56 3314 5729
refl 53773
law 53777
subst 53775 53768 3314 53776 53778
+ 1 53770
= 53771 53780
refl 53769
law 53782
subst 53781 793 5 41509 53783
subst 53772 53773 53127 53779 53784
* 51 25
+ 30631 55
= 53786 53787
spec 24752 5 24753
spec 53788 3314 53789
subst 53767 53769 53127 53785 53790
refl 53636
law 53792
subst 53766 53634 53127 53791 53793
subst 53640 53641 53502 53764 53794
* 53497 1
+ 55 53755
= 53796 53797
spec 18279 53493 18280
spec 53798 53127 53799
subst 53499 53636 53502 53795 53800
subst 53499 53502 53424 53633 53801
* 53494 475
* 53497 3187
= 53804 53796
refl 53803
law 53806
subst 53805 475 53127 53402 53807
* 1 3187
= 53068 53809
= 696 1
+ 53493 51
+ 53496 51
= 53813 1
+ 51 1975
+ 1 53815
spec 22868 1975 22870
+ 1975 51
+ 1 53818
+ 26339 51
+ 5 53820
= 53821 8
+ 26339 1
+ 1 26339
= 53823 53824
spec 15 1975 5729
spec 53825 51 53826
refl 53819
law 53828
subst 53822 53818 53815 53827 53829
+ 53496 1
+ 5 53823
= 53831 53832
spec 22 1975 16692
spec 53833 51 53834
subst 53814 53819 53816 53830 53835
subst 53814 53816 53494 53817 53836
s 53493
= 1 53813
+ 53493 0
s 53840
+ 53496 0
s 53842
= 53843 208
add0 53493
law 53845
refl 53841
law 53847
subst 53844 53840 53493 53846 53848
addS 53493 0
law 53850
subst 53814 53841 53838 53849 53851
refl 53812
law 53853
subst 53839 53812 53838 53852 53854
= 696 208
= 598 1
* 18734 5
= 53858 1
+ 793 3092
= 53860 1
+ 1 268
+ 5 3092
= 53863 8
refl 53862
law 53865
subst 53864 268 1975 34174 53866
+ 1 3092
= 53860 53868
refl 24762
law 53870
subst 53869 55 1 25321 53871
subst 53861 53862 53493 53867 53872
spec 47645 1 47646
subst 53859 24762 53493 53873 53874
= 598 64
refl 318
law 53877
subst 53876 313 18735 18788 53878
subst 53857 24761 53493 53875 53879
refl 474
law 53881
subst 53856 318 53493 53880 53882
subst 53811 53838 53812 53855 53883
subst 53811 53812 53494 53837 53884
refl 476
law 53886
subst 53810 474 53494 53885 53887
subst 53492 53803 53495 53808 53888
subst 53492 53495 53424 53802 53889
refl 477
law 53891
subst 53491 476 53424 53890 53892
subst 53070 53425 53079 53490 53893
subst 53070 53079 481 53420 53894
gen 53895
gen 53896
gen 53897
gen 53898
mp 486 53067 53899
intro 53900
imp 453 51951
all 53902
imp 53903 89
all 53904
imp 53905 89
imp 219 53906
all 53907
spec 53907 1 5729
mp 107 53909 19639
intro 53910
imp 317 51951
all 53912
imp 53913 89
all 53914
imp 53915 89
imp 409 53916
imp 53907 53917
all 53918
imp 1503 464
all 53920
imp 53921 89
all 53922
imp 53923 89
imp 112 53924
ind 53907
s 35975
* 53927 1
* 333 0
s 53929
= 53928 53930
imp 53931 89
all 53932
imp 53933 89
imp 1503 53934
all 53935
spec 53922 0 5729
mp 53936 53937 46154
intro 53938
intro 53939
mp 53925 53926 53940
spec 51219 5 51220
mp 117 53942 51222
mp 409 53943 5729
mp 219 5729 53944
* 50727 17
s 53946
= 51961 53947
imp 53948 89
all 53949
imp 53950 89
imp 35236 53951
all 53952
imp 53953 89
all 53954
imp 53955 89
* 414 5
= 53957 52133
imp 53958 89
all 53959
imp 53960 89
imp 53961 89
all 53962
* 544 5
= 53964 52144
imp 53965 89
all 53966
imp 53967 89
imp 53968 89
all 53969
imp 53970 89
imp 3154 53971
imp 6097 53972
imp 50725 53973
imp 12064 53974
imp 35966 3672
imp 259 53976
all 53977
* 715 5
s 52169
= 53979 53980
imp 53981 89
all 53982
imp 53983 89
imp 53984 89
all 53985
imp 53986 89
imp 409 53987
imp 6234 53988
imp 53978 53989
imp 12506 53990
all 53991
imp 393 3392
imp 259 53993
all 53994
* 848 5
* 49876 1
s 53997
= 53996 53998
imp 53999 89
all 54000
imp 54001 89
imp 54002 89
all 54003
imp 54004 89
imp 409 54005
imp 405 54006
imp 53995 54007
imp 5167 54008
all 54009
all 54010
spec 430 127 5729
spec 54011 17 54012
spec 53992 17 54013
spec 53975 5 54014
mp 389 54015 5729
mp 401 54016 5729
mp 6041 54017 20458
mp 870 54018 5729
* 52271 17
s 54020
= 52297 54021
imp 54022 89
all 54023
imp 54024 89
imp 37929 54025
all 54026
imp 54027 89
all 54028
imp 54029 89
* 50972 1
* 51003 17
s 54032
= 54031 54033
imp 54034 89
all 54035
imp 54036 89
imp 10861 54037
all 54038
imp 54039 89
all 54040
imp 54041 89
* 142 54021
+ 54043 17
* 52271 54044
s 54045
= 52297 54046
imp 54047 89
all 54048
imp 54049 89
imp 37929 54050
all 54051
* 17 52133
+ 54053 1
spec 54040 54054 5729
* 848 1
= 54056 5
imp 54057 89
all 54058
imp 54059 89
s 52369
* 52010 54061
* 127 54061
+ 54063 5
* 50727 54064
s 54065
= 1 54046
* 52271 1
s 54068
* 142 54069
+ 54070 1
* 52271 54071
s 54072
* 52273 54069
= 54073 54074
* 51003 1
s 54076
* 5 54077
+ 54078 1
* 51003 54079
s 54080
* 51003 5
s 54082
* 54083 54077
= 54081 54084
all 54085
spec 441 50727 5729
spec 54086 127 54087
spec 54075 5 54088
refl 54066
law 54090
subst 54067 54066 54062 54089 54091
imp 3804 89
* 52273 54021
= 52297 54094
imp 54095 89
all 54096
imp 54097 89
* 51003 394
s 54099
= 54056 54100
imp 54101 89
all 54102
imp 54103 89
* 54100 5
= 54056 54105
imp 54106 89
all 54107
imp 54108 89
imp 54104 54109
= 52225 17
imp 54111 89
all 54112
imp 54113 89
= 52225 69
imp 54115 89
all 54116
imp 54117 89
imp 54114 54118
all 54119
s 18251
spec 279 54121 5729
spec 54120 52010 54122
spec 54110 54061 54123
= 54031 54100
imp 54125 89
all 54126
imp 54127 89
imp 19904 54128
spec 54129 1 5729
spec 224 142 51905
spec 281 142 18191
mp 37929 54132 5729
mp 30171 54131 54133
mp 54093 54134 5729
mp 3195 54130 54135
mp 52301 54124 54136
mp 54098 5729 54137
intro 54138
* 51003 127
s 54140
* 54100 54141
= 54031 54142
imp 54143 89
all 54144
imp 54145 89
subst 779 1 142 5729 6270
* 903 720
s 54148
* 54149 1
= 54150 5
imp 54151 89
all 54152
imp 54153 89
* 54061 52010
= 1 54094
* 52273 1
* 1 52273
= 54157 54158
spec 66 52010 5729
spec 54159 54061 54160
refl 54062
law 54162
subst 54156 54062 54155 54161 54163
* 49846 1
= 54165 54021
imp 54166 89
all 54167
imp 54168 89
= 54150 54141
imp 54170 89
all 54171
imp 54172 89
* 54141 5
= 54150 54174
imp 54175 89
all 54176
imp 54177 89
imp 54173 54178
* 1076 853
s 54180
* 54181 1
= 54182 17
imp 54183 89
all 54184
imp 54185 89
= 54182 69
imp 54187 89
all 54188
imp 54189 89
imp 54186 54190
all 54191
spec 279 49817 5729
spec 54192 54061 54193
spec 54179 52010 54194
* 49817 17
= 54196 54061
spec 54167 17 5729
mp 54197 54198 5729
intro 54199
mp 54169 54195 54200
subst 54154 54155 54062 54164 54201
subst 54146 142 1 54147 54202
mp 54098 5729 54203
intro 54204
mp 54093 54139 54205
intro 54206
dne 54207
subst 54060 54062 54066 54092 54208
intro 54209
gen 54210
mp 54052 54055 54211
intro 54212
mp 54042 5729 54213
intro 54214
gen 54215
mp 53960 5729 54216
intro 54217
dne 54218
mp 54030 5729 54219
intro 54220
gen 54221
mp 53963 54019 54222
intro 54223
dne 54224
mp 53956 5729 54225
intro 54226
gen 54227
mp 53905 53945 54228
intro 54229
dne 54230
intro 54231
intro 54232
gen 54233
mp 53919 53941 54234
mp 53908 53911 54235
intro 54236
intro 54237
gen 54238
gen 54239
mp 473 53901 54240
intro 54241
* 17 5154
+ 54243 5
* 127 54244
s 54245
= 54246 1
* 17 17
* 5 54248
* 1 54249
+ 2220 20598
+ 54250 54251
+ 51 54252
s 378
* 54254 5154
= 1 54255
= 54255 1
+ 51 20598
+ 51 2220
* 54258 54259
+ 51 3314
* 54261 20042
= 54262 1
+ 54250 20598
+ 54259 54264
* 5 53072
+ 54266 3314
+ 20042 54267
= 54268 1
+ 2220 54264
+ 51 54270
+ 5146 54267
+ 51 54272
= 54273 246
+ 54266 1
+ 5146 54275
+ 5146 1
+ 54266 54277
= 54276 54278
+ 3309 8
+ 5 20046
= 54280 54281
all 54282
spec 34 2220 5729
spec 54283 54250 54284
spec 54279 20598 54285
refl 54271
law 54287
subst 54274 54270 54252 54286 54288
+ 20042 1
+ 51 54277
= 54290 54291
spec 18533 2220 18534
spec 54292 54264 54293
subst 54269 54271 54253 54289 54294
* 51 54259
* 20598 54259
+ 54296 54297
* 51 20042
* 3314 20042
+ 54299 54300
= 54301 1
+ 54259 54297
+ 20042 54300
= 54304 54290
= 54300 1
+ 20598 54250
spec 20612 54250 20613
* 20598 2220
+ 53338 54309
* 3314 51
* 3314 5146
+ 54311 54312
= 54313 1
+ 20598 54309
+ 3314 54312
= 54316 20610
= 54312 1
* 1 54248
* 5 54319
* 5 53071
* 17 54321
= 54322 1
* 64 54248
spec 26350 54248 26352
* 59 54248
* 69 53071
* 1 53071
= 54327 54328
refl 54326
law 54330
subst 54329 59 64 26359 54331
= 1 54327
spec 84 54248 26369
subst 54333 54326 54320 54334 54331
subst 54323 54326 54324 54332 54335
subst 54323 54324 54250 54325 54336
* 17 2220
* 5 54338
* 127 5146
* 17 54340
= 54341 70
= 54340 1
* 2220 17
spec 35086 17 35087
* 70 17
* 163 127
= 54347 1975
refl 54346
law 54349
subst 54348 70 2220 34724 54350
= 1 54347
spec 26366 17 35096
subst 54352 54346 54338 54353 54350
subst 54343 54346 54344 54351 54354
subst 54343 54344 54319 54345 54355
refl 54339
law 54357
subst 54342 54338 54319 54356 54358
spec 29806 2220 29807
subst 54318 54339 54320 54359 54360
subst 54318 54320 54250 54337 54361
refl 54315
law 54363
subst 54317 54309 54250 54362 54364
+ 1 54312
= 54313 54366
spec 53 20598 5729
refl 54310
law 54369
subst 54367 53338 20598 54368 54370
subst 54314 54315 54307 54365 54371
* 3314 246
+ 54311 29804
= 54373 54374
* 25322 8
+ 35078 29845
= 54376 54377
all 54378
spec 74 20598 5729
spec 54379 51 54380
spec 54375 2220 54381
subst 54306 54310 54307 54372 54382
subst 54306 54307 54264 54308 54383
refl 54303
law 54385
subst 54305 54297 54264 54384 54386
+ 1 54300
= 54301 54388
= 54299 1
* 51 2220
+ 24729 54391
* 51 5146
+ 24729 54393
= 54394 1
+ 51 54391
+ 51 54393
= 54397 246
spec 56 2220 5729
refl 54396
law 54400
subst 54398 54391 2220 54399 54401
+ 1 54393
= 54394 54403
refl 54392
law 54405
subst 54404 24729 51 24741 54406
subst 54395 54396 54259 54402 54407
spec 24748 2220 24754
subst 54390 54392 54259 54408 54409
refl 54298
law 54411
subst 54389 54296 54259 54410 54412
subst 54302 54303 54265 54387 54413
* 54261 1
+ 55 29804
= 54415 54416
spec 18279 20598 18280
spec 54417 54259 54418
subst 54263 54298 54265 54414 54419
subst 54263 54265 54253 54295 54420
* 54258 432
* 54261 5154
= 54423 54415
= 5154 1
+ 2220 51
+ 1 5146
= 54277 54427
spec 15 2220 5729
spec 54428 51 54429
s 2220
= 1 20045
= 20045 1
+ 2220 0
s 54434
= 20065 208
add0 2220
law 54437
refl 54435
law 54439
subst 54436 54434 2220 54438 54440
addS 2220 0
law 54442
subst 54433 54435 54431 54441 54443
refl 54426
law 54445
subst 54432 54426 54431 54444 54446
= 5154 208
refl 432
law 54449
subst 54448 70 2220 34724 54450
subst 54425 54431 54426 54447 54451
subst 54425 54426 54259 54430 54452
refl 54422
law 54454
subst 54424 432 54259 54453 54455
* 1 5154
= 54255 54457
= 54254 1
+ 20598 51
spec 20612 51 20613
s 20598
+ 3314 51
= 1 54463
= 54463 1
+ 20598 0
s 54466
s 26715
= 54468 208
add0 20598
law 54470
refl 54467
law 54472
subst 54469 54466 20598 54471 54473
addS 20598 0
law 54475
subst 54465 54467 54462 54474 54476
refl 54460
law 54478
subst 54464 54460 54462 54477 54479
= 54254 208
refl 437
law 54482
subst 54481 69 20598 20604 54483
subst 54459 54462 54460 54480 54484
subst 54459 54460 54258 54461 54485
refl 438
law 54487
subst 54458 437 54258 54486 54488
subst 54257 54422 54260 54456 54489
subst 54257 54260 54253 54421 54490
subst 54256 438 54253 54491 54488
+ 54252 51
+ 5146 3314
+ 54266 54494
+ 54495 51
= 54496 1
+ 51 54251
+ 54250 54498
+ 54266 246
+ 51 54275
= 54500 54501
* 17 53092
+ 54503 8
+ 54503 1
+ 5 54505
= 54504 54506
all 54507
spec 34 54250 5729
spec 54508 51 54509
spec 54502 54251 54510
+ 54251 51
+ 54250 54512
+ 54494 51
+ 54266 54514
= 54515 54275
= 54514 1
+ 2220 54258
+ 5146 246
= 54519 54291
spec 54283 51 54284
spec 54520 20598 54521
+ 2220 54460
+ 5146 54463
= 54524 54277
refl 54523
law 54526
subst 54525 54460 54258 54461 54527
+ 54494 1
+ 5146 20610
= 54529 54530
+ 3309 5
+ 54532 1
= 54533 54280
all 54534
spec 23 2220 5729
spec 54535 20598 54536
spec 54531 51 54537
subst 54517 54523 54518 54528 54538
subst 54517 54518 54498 54522 54539
refl 54513
law 54541
subst 54516 54512 54498 54540 54542
+ 54495 1
+ 54266 54529
= 54544 54545
+ 54503 5
+ 54547 1
= 54548 54504
all 54549
spec 23 54250 5729
spec 54550 54251 54551
spec 54546 51 54552
subst 54497 54513 54499 54543 54553
subst 54497 54499 54253 54511 54554
s 54252
= 1 54496
+ 54252 0
s 54558
+ 54495 0
s 54560
= 54561 208
add0 54252
law 54563
refl 54559
law 54565
subst 54562 54558 54252 54564 54566
addS 54252 0
law 54568
subst 54497 54559 54556 54567 54569
refl 54493
law 54571
subst 54557 54493 54556 54570 54572
= 54246 208
= 54245 1
* 1 20598
+ 54576 5
+ 1 54577
* 17 54578
+ 29801 17
+ 5 54580
* 127 54581
= 54582 1
* 17 54577
+ 70 54584
* 127 54580
+ 163 54586
= 54587 1
+ 2220 54584
+ 5146 54586
= 54590 54277
= 54586 1
* 17 54576
+ 54593 69
* 127 29801
+ 54595 378
= 54596 1
+ 54250 69
+ 54266 378
= 54599 54275
refl 54598
law 54601
subst 54600 69 20598 20604 54602
= 54596 20717
= 54595 1
* 17 20598
* 1 54606
* 5 53691
= 54608 59
= 53691 1
* 20598 17
spec 29806 17 29807
* 69 17
= 53697 1975
refl 54613
law 54615
subst 54614 69 20598 20604 54616
= 1 53697
spec 29828 17 29834
subst 54618 54613 54606 54619 54616
subst 54610 54613 54611 54617 54620
subst 54610 54611 54249 54612 54621
refl 54607
law 54623
subst 54609 54606 54249 54622 54624
* 2220 20598
spec 35086 20598 35087
* 70 20598
* 163 3314
= 54629 34135
refl 54628
law 54631
subst 54630 70 2220 34724 54632
= 1 54629
spec 26366 20598 35096
subst 54634 54628 54593 54635 54632
subst 54605 54628 54626 54633 54636
subst 54605 54626 54607 54627 54637
subst 54605 54607 54250 54625 54638
refl 54594
law 54640
subst 54604 54593 54250 54639 54641
subst 54597 54598 54264 54603 54642
+ 29801 1
* 127 54644
+ 54595 268
= 54645 54646
spec 20730 54576 20731
spec 54647 5 54648
subst 54592 54594 54264 54643 54649
refl 54589
law 54651
subst 54591 54584 54264 54650 54652
+ 1 54586
= 54587 54654
refl 54585
law 54656
subst 54655 70 2220 34724 54657
subst 54588 54589 54270 54653 54658
spec 20730 1 20731
spec 41853 54577 54660
subst 54583 54585 54270 54659 54661
subst 54583 54270 54252 54286 54662
= 54245 268
= 54244 1
+ 54577 1
+ 54580 5
= 54667 1
+ 54576 13
+ 29801 8
+ 5 54644
= 54670 54671
* 17 25322
+ 54673 8
+ 54673 1
+ 5 54675
= 54674 54676
all 54677
spec 34 54576 5729
spec 54678 1 54679
spec 54672 5 54680
+ 54576 8
+ 29801 18
= 54683 54644
refl 54682
law 54685
subst 54684 8 13 16705 54686
+ 54580 1
+ 29801 25
= 54688 54689
+ 54673 5
+ 54691 1
= 54692 54674
all 54693
spec 23 54576 5729
spec 54694 5 54695
spec 54690 1 54696
subst 54668 54682 54669 54687 54697
subst 54668 54669 54578 54681 54698
= 54244 13
= 54243 1
* 5 54259
* 17 20042
= 54703 1
+ 5 54576
spec 16703 54576 16704
* 5 2220
+ 48139 54707
+ 20709 29824
= 54709 1
+ 5 54707
+ 17 29824
= 54712 25
= 29824 1
* 64 17
spec 26350 17 26352
* 59 17
= 29184 1975
refl 54717
law 54719
subst 54718 59 64 26359 54720
= 1 29184
spec 84 17 26369
subst 54722 54717 54707 54723 54720
subst 54714 54717 54715 54721 54724
subst 54714 54715 54576 54716 54725
refl 54711
law 54727
subst 54713 54707 54576 54726 54728
+ 1 29824
= 54709 54730
refl 54708
law 54732
subst 54731 48139 5 44655 54733
subst 54710 54711 54705 54729 54734
spec 52555 2220 52556
subst 54704 54708 54705 54735 54736
subst 54704 54705 54577 54706 54737
= 54243 70
refl 433
law 54740
subst 54739 432 54259 54453 54741
subst 54701 54702 54577 54738 54742
refl 434
law 54744
subst 54700 433 54577 54743 54745
subst 54665 54666 54578 54699 54746
refl 435
law 54748
subst 54664 434 54578 54747 54749
subst 54575 54579 54252 54663 54750
refl 436
law 54752
subst 54574 435 54252 54751 54753
subst 54247 54556 54493 54573 54754
subst 54247 54493 54253 54555 54755
subst 54247 54253 438 54492 54756
gen 54757
gen 54758
gen 54759
mp 442 54242 54760
intro 54761
* 47029 5
* 49817 1
s 54764
= 54763 54765
imp 54766 89
all 54767
imp 54768 89
imp 54769 89
all 54770
imp 54771 89
= 58 394
imp 54773 89
all 54774
spec 50724 208 5729
spec 250 1 5729
mp 250 54776 54777
spec 27784 127 27789
+ 208 5
= 54780 17
spec 451 5 5729
+ 6 17
= 54783 1
+ 51 13
+ 183 5
= 1 54786
= 54786 1
+ 18501 5
= 54789 1
+ 51 18
= 54791 246
refl 18531
law 54793
subst 54792 8 13 16705 54794
+ 18501 1
= 54796 18504
spec 18533 5 18534
spec 54797 1 54798
subst 54790 18531 54785 54795 54799
= 54786 13
refl 7
law 54802
subst 54801 6 18259 19190 54803
subst 54788 18530 54785 54800 54804
subst 54787 7 54785 54805 54803
+ 246 5
spec 18533 1 18534
spec 18532 5 54808
= 54783 42
refl 54780
law 54811
subst 54810 208 246 18309 54812
subst 54784 54807 54785 54809 54813
subst 54784 54785 7 54806 54814
subst 54784 7 17 5729 54815
mp 54781 54782 54816
intro 54817
mp 453 54779 54818
mp 1365 54819 5729
mp 3154 54778 54820
* 50858 5
s 54165
= 54822 54823
imp 54824 89
all 54825
imp 54826 89
imp 54827 89
all 54828
imp 54829 89
* 47029 1
* 47028 47028
* 47028 54832
s 54833
= 54831 54834
imp 54835 89
all 54836
= 246 47028
imp 54838 89
all 54839
imp 54840 89
spec 376 410 5729
spec 49097 394 49098
mp 35920 54843 49100
mp 12506 54844 5729
mp 54841 54842 54845
* 593 720
s 54847
* 54848 5
s 54150
= 54849 54850
imp 54851 89
all 54852
imp 54853 89
imp 54854 89
all 54855
imp 54856 89
* 591 50857
* 30176 54858
+ 54859 5
* 50858 54860
= 54861 54823
imp 54862 89
all 54863
imp 54864 89
* 313 47028
* 3734 54866
+ 54867 1
spec 54855 54868 5729
* 47029 54868
* 49817 54867
s 54871
= 54870 54872
spec 54863 54867 5729
= 54861 1
* 47029 54867
+ 54876 54831
* 50858 54859
+ 54878 54822
= 54879 1
+ 54876 54834
* 50857 50857
* 50857 54882
s 54883
+ 54878 54884
= 54885 1
* 543 54867
s 54887
+ 54876 54888
* 24658 54859
s 54890
+ 54878 54891
= 54892 1
+ 47029 543
* 54894 54867
s 54895
+ 50858 24658
* 54897 54859
s 54898
* 1 54859
s 54900
= 54899 54901
= 1 49846
= 49846 1
+ 313 183
* 54905 542
s 54906
* 18721 549
s 54908
= 54909 1
+ 47028 543
s 54911
= 1 54897
+ 50858 1
+ 50857 1
s 54915
= 54914 54916
spec 11 47028 5729
spec 54917 543 54918
refl 54894
law 54920
subst 54913 54894 54912 54919 54921
= 54909 208
* 18721 1
+ 601 318
= 54924 54925
+ 593 5
* 54927 1
+ 39583 59
= 54928 54929
all 54930
spec 80 313 5729
spec 54931 183 54932
spec 54926 542 54933
refl 54907
law 54935
subst 54923 54906 54911 54934 54936
subst 54910 54912 54894 54922 54937
s 18285
= 49846 54939
s 2549
= 1 18721
addS 313 17
law 54943
refl 54905
law 54945
subst 54942 54905 54941 54944 54946
= 593 208
+ 591 127
= 1 54949
refl 2549
law 54951
subst 54950 2549 142 5729 54952
refl 591
law 54954
subst 54948 142 2549 54953 54955
subst 18794 54941 54905 54947 54956
refl 49817
law 54958
subst 54940 591 54905 54957 54959
subst 54904 54907 54894 54938 54960
subst 54903 49817 54894 54961 54959
refl 54896
law 54963
subst 54902 54894 49817 54962 54964
+ 54876 54887
s 54966
+ 54878 54890
s 54968
= 54969 208
= 1 54898
* 54897 1
* 50858 1
* 24658 1
+ 54973 54974
= 54972 54975
+ 54848 5
* 54977 1
* 54848 1
+ 54979 59
= 54978 54980
all 54981
spec 80 47029 5729
spec 54982 543 54983
spec 54976 54867 54984
refl 54895
law 54986
subst 54971 54895 54966 54985 54987
refl 54967
law 54989
subst 54970 54966 54895 54988 54990
addS 54876 54887
law 54992
subst 54893 54967 54896 54991 54993
subst 54893 54896 54872 54965 54994
+ 54878 208
= 54885 54996
= 1 54890
= 54890 1
* 183 3734
* 542 54866
* 55000 55001
* 549 54858
* 1 55003
= 55004 54883
* 313 30176
= 1 55006
= 55006 1
* 313 812
* 591 49499
= 55010 601
refl 55009
law 55012
subst 55011 812 542 5729 55013
+ 29801 5146
+ 20598 55015
+ 5 55016
= 1 55010
= 55010 1
+ 5 20598
* 18735 55020
* 18734 53074
= 55022 1
+ 55020 55015
+ 53074 1
+ 17 20610
= 55025 55026
spec 11270 20598 11271
spec 55027 55015 55028
* 51 55020
* 127 55020
+ 55030 55031
* 51 53074
* 142 53074
+ 55033 55034
= 55035 1
+ 55020 55031
+ 53074 55034
= 55038 55025
= 55034 1
+ 5146 29801
spec 20048 29801 20049
* 127 20598
+ 163 55043
* 142 3314
+ 161 55045
= 55046 1
+ 5146 55043
+ 3309 55045
= 55049 20046
= 55045 1
* 5 378
* 17 3186
= 55053 70
refl 55052
law 55055
subst 55054 378 3314 26711 55056
* 5146 17
spec 34195 17 34196
* 163 17
* 161 127
= 55061 1975
refl 55060
law 55063
subst 55062 163 5146 20054 55064
= 1 55061
spec 44238 17 44239
subst 55066 55060 55043 55067 55064
subst 55051 55060 55058 55065 55068
subst 55051 55058 55052 55059 55069
subst 55051 55052 29801 55057 55070
refl 55048
law 55072
subst 55050 55043 29801 55071 55073
+ 1 55045
= 55046 55075
refl 55044
law 55077
subst 55076 163 5146 20054 55078
subst 55047 55048 55041 55074 55079
* 142 25
+ 161 1806
= 55081 55082
spec 20223 5 20224
spec 55083 20598 55084
subst 55040 55044 55041 55080 55085
subst 55040 55041 55015 55042 55086
refl 55037
law 55088
subst 55039 55031 55015 55087 55089
+ 1 55034
= 55035 55091
= 55033 1
* 51 20598
+ 793 55094
+ 30631 53768
= 55096 1
+ 5 55094
+ 17 53768
= 55099 25
spec 56 20598 5729
refl 55098
law 55102
subst 55100 55094 20598 55101 55103
+ 1 53768
= 55096 55105
refl 55095
law 55107
subst 55106 793 5 41509 55108
subst 55097 55098 55020 55104 55109
spec 53788 20598 53789
subst 55093 55095 55020 55110 55111
refl 55032
law 55113
subst 55092 55030 55020 55112 55114
subst 55036 55037 55024 55090 55115
spec 47645 55020 47646
subst 55023 55032 55024 55116 55117
subst 55023 55024 55017 55029 55118
* 18735 812
* 18734 49499
= 55121 47643
= 49499 1
* 18501 5
* 18735 17
= 55125 1
+ 793 69
+ 30631 378
= 55128 1
+ 5 69
+ 17 378
= 55131 25
refl 55130
law 55133
subst 55132 69 20598 20604 55134
= 55128 20717
refl 55127
law 55137
subst 55136 793 5 41509 55138
subst 55129 55130 55020 55135 55139
spec 24763 5 24764
subst 55126 55127 55020 55140 55141
= 49499 2220
refl 812
law 55144
subst 55143 183 18501 19237 55145
subst 55123 55124 55020 55142 55146
refl 55120
law 55148
subst 55122 812 55020 55147 55149
* 1 49499
= 55010 55151
subst 55152 313 18735 18788 55013
subst 55019 55120 55021 55150 55153
subst 55019 55021 55017 55119 55154
subst 55018 55009 55017 55155 55013
* 18501 47623
+ 17 3309
* 18735 55158
= 55159 1
+ 20598 29801
+ 47623 55161
+ 3314 54673
+ 55158 55163
= 55164 1
+ 5146 55161
+ 5 55166
+ 3309 55163
+ 17 55168
= 55169 25
= 55168 1
+ 20598 55041
+ 3309 54673
+ 3314 55173
= 55174 20610
refl 55172
law 55176
subst 55175 55041 55015 55042 55177
+ 3309 20610
+ 3314 20046
= 55179 55180
+ 1726 8
+ 1726 1
+ 5 55183
= 55182 55184
all 55185
spec 34 5146 5729
spec 55186 20598 55187
spec 55181 29801 55188
subst 55171 55172 55016 55178 55189
refl 55167
law 55191
subst 55170 55166 55016 55190 55192
+ 55158 1
+ 17 20046
= 55194 55195
spec 11270 5146 11271
spec 55196 55161 55197
subst 55165 55167 55017 55193 55198
* 51 47623
* 17 47623
+ 55200 55201
* 51 55158
* 127 55158
+ 55203 55204
= 55205 1
+ 47623 55201
+ 55158 55204
= 55208 55194
= 55204 1
+ 69 29824
+ 378 29825
= 55212 1
+ 20598 29824
+ 3314 29825
= 55215 20610
refl 55214
law 55217
subst 55216 29824 29801 29838 55218
+ 1 29825
= 55212 55220
refl 55211
law 55222
subst 55221 69 20598 20604 55223
subst 55213 55214 55161 55219 55224
* 127 25
+ 378 268
= 55226 55227
spec 20730 5 20731
spec 55228 5146 55229
subst 55210 55211 55161 55225 55230
refl 55207
law 55232
subst 55209 55201 55161 55231 55233
+ 1 55204
= 55205 55235
= 55203 1
+ 793 54393
* 51 3309
+ 30631 55239
= 55240 1
+ 5 54393
+ 17 55239
= 55243 25
spec 56 5146 5729
refl 55242
law 55246
subst 55244 54393 5146 55245 55247
+ 1 55239
= 55240 55249
refl 55238
law 55251
subst 55250 793 5 41509 55252
subst 55241 55242 47623 55248 55253
spec 53788 5146 53789
subst 55237 55238 47623 55254 55255
refl 55202
law 55257
subst 55236 55200 47623 55256 55258
subst 55206 55207 55162 55234 55259
spec 24763 47623 24764
subst 55160 55202 55162 55260 55261
subst 55160 55162 55017 55199 55262
* 18501 3734
* 18735 30176
= 55265 24761
refl 55264
law 55267
subst 55266 3734 47623 47653 55268
* 1 30176
= 55006 55270
refl 55000
law 55272
subst 55271 183 18501 19237 55273
subst 55008 55264 55157 55269 55274
subst 55008 55157 55017 55263 55275
subst 55008 55017 55009 55156 55276
subst 55008 55009 47028 55014 55277
subst 55007 55000 47028 55278 55273
* 50857 1
= 55280 54883
= 1 55003
= 55003 1
* 542 313
* 55284 47028
* 549 591
* 55286 50857
* 1 50857
= 55287 55288
spec 18326 313 18327
refl 55285
law 55291
subst 55289 55284 47028 55290 55292
= 1 55287
* 55286 1
* 549 601
= 55295 55296
spec 32077 313 32078
spec 55297 47028 55298
subst 55294 55285 55001 55299 55292
subst 55283 55285 54832 55293 55300
refl 55001
law 55302
subst 55282 55001 54832 55301 55303
refl 54833
law 55305
subst 55281 54832 55001 55304 55306
subst 55005 47028 55000 55279 55307
* 30176 1
* 24658 55309
* 55006 3446
= 55310 55311
* 49801 59
* 598 5534
= 55313 55314
all 55315
* 40045 59
* 1006 70
= 55317 55318
all 55319
all 55320
spec 384 183 5729
spec 55321 542 55322
spec 55316 3734 55323
spec 55312 54866 55324
subst 54999 55002 54833 55308 55325
refl 54887
law 55327
subst 54998 54887 54833 55326 55328
refl 54881
law 55330
subst 54997 54833 54887 55329 55331
subst 54886 54889 54872 54995 55332
+ 54878 1
= 54879 55334
refl 54877
law 55336
subst 55335 54831 54834 5729 55337
subst 54880 54881 54872 55333 55338
+ 54859 1
* 50858 55340
+ 54878 54973
= 55341 55342
* 54848 8
+ 54849 54979
= 55344 55345
all 55346
spec 74 47029 5729
spec 55347 54867 55348
spec 55343 1 55349
subst 54875 54877 54872 55339 55350
mp 54873 54874 55351
intro 55352
mp 54865 54869 55353
intro 55354
mp 54857 5729 55355
intro 55356
gen 55357
mp 54837 54846 55358
intro 55359
dne 55360
mp 54830 5729 55361
intro 55362
gen 55363
mp 54775 54821 55364
intro 55365
dne 55366
mp 54772 5729 55367
intro 55368
gen 55369
mp 408 5729 55370
intro 55371
dne 55372
intro 55373
intro 55374
intro 55375
intro 55376
gen 55377
gen 55378
gen 55379
gen 55380
mp 431 54762 55381
intro 55382
* 3186 69
= 55384 1
* 127 83
* 127 69
* 142 55387
= 55388 1
* 127 26349
* 161 163
= 1 55391
spec 44238 70 44239
refl 380
law 55394
subst 55392 380 55390 55393 55395
= 55388 1806
= 55387 1
= 1 29839
= 29839 1
= 29839 70
refl 26349
law 55402
subst 55401 70 2220 34724 55403
subst 55400 54707 54576 54726 55404
subst 55399 26349 54576 55405 55403
* 17 64
= 55043 1
= 55052 59
refl 3542
law 55410
subst 55409 69 20598 20604 55411
* 2220 5
spec 35086 5 35087
* 70 5
= 55060 2220
refl 55415
law 55417
subst 55416 70 2220 34724 55418
= 1 55060
spec 26366 5 35096
subst 55420 55415 55407 55421 55418
subst 55408 55415 55413 55419 55422
subst 55408 55413 3542 55414 55423
subst 55408 3542 54576 55412 55424
= 55387 268
refl 83
law 55427
subst 55426 59 64 26359 55428
subst 55398 55407 54576 55425 55429
subst 55398 54576 26349 55406 55430
refl 55386
law 55432
subst 55397 83 26349 55431 55433
subst 55389 55390 380 55396 55434
spec 53705 59 53706
subst 55385 55386 380 55435 55436
gen 55437
gen 55438
gen 55439
gen 55440
mp 385 55383 55441
intro 55442
* 17 54248
s 55444
= 1033 55445
imp 55446 89
all 55447
imp 55448 89
s 59
* 6 55450
= 55451 371
spec 55447 55450 5729
s 64
* 208 55454
* 1 1
* 1 55456
s 55457
= 55455 55458
* 6 5
s 55460
* 18193 55461
= 55462 1
+ 55456 55457
+ 55456 55464
+ 55456 55465
+ 1 55466
+ 1 55467
+ 1 55468
+ 51 55469
+ 51 55470
* 208 208
* 208 55472
s 55473
* 6 6
* 6 55475
s 55476
= 1 55477
= 55477 1
+ 55470 51
+ 369 370
+ 369 55481
+ 369 55482
+ 5 55483
+ 5 55484
+ 5 55485
+ 51 55486
+ 55487 51
= 55488 1
+ 55469 51
+ 51 55490
+ 55486 51
+ 51 55492
= 55493 246
= 55492 1
+ 51 55468
+ 1 55496
spec 22868 55468 22870
+ 55468 51
+ 1 55499
+ 55485 51
+ 5 55501
= 55502 8
= 55501 1
+ 51 55467
+ 1 55505
spec 22868 55467 22870
+ 55467 51
+ 1 55508
+ 55484 51
+ 5 55510
= 55511 8
= 55510 1
+ 51 55466
+ 1 55514
spec 22868 55466 22870
+ 55466 51
+ 1 55517
+ 55483 51
+ 5 55519
= 55520 8
= 55519 1
+ 51 55465
+ 55456 55523
+ 369 246
+ 369 1
+ 51 55526
= 55525 55527
+ 54248 8
+ 54248 1
+ 5 55530
= 55529 55531
all 55532
spec 34 55456 5729
spec 55533 51 55534
spec 55528 55465 55535
+ 55465 51
+ 55456 55537
+ 55482 51
+ 369 55539
= 55540 55526
= 55539 1
+ 51 55464
+ 55456 55543
spec 55528 55464 55535
+ 55464 51
+ 55456 55546
+ 55481 51
+ 369 55548
= 55549 55526
= 55548 1
+ 51 55457
+ 55456 55552
spec 55528 55457 55535
+ 55457 51
+ 55456 55555
+ 370 51
+ 369 55557
= 55558 55526
+ 370 1
+ 1 370
= 55560 55561
spec 15 55457 5729
spec 55562 51 55563
refl 55556
law 55565
subst 55559 55555 55552 55564 55566
+ 55481 1
+ 369 55560
= 55568 55569
+ 54248 5
+ 55571 1
= 55572 55529
all 55573
spec 23 55456 5729
spec 55574 55457 55575
spec 55570 51 55576
subst 55551 55556 55553 55567 55577
subst 55551 55553 55543 55554 55578
refl 55547
law 55580
subst 55550 55546 55543 55579 55581
+ 55482 1
+ 369 55568
= 55583 55584
spec 55574 55464 55575
spec 55585 51 55586
subst 55542 55547 55544 55582 55587
subst 55542 55544 55523 55545 55588
refl 55538
law 55590
subst 55541 55537 55523 55589 55591
+ 55483 1
+ 369 55583
= 55593 55594
spec 55574 55465 55575
spec 55595 51 55596
subst 55522 55538 55524 55592 55597
subst 55522 55524 55514 55536 55598
refl 55518
law 55600
subst 55521 55517 55514 55599 55601
+ 55484 1
+ 5 55593
= 55603 55604
spec 22 55466 16692
spec 55605 51 55606
subst 55513 55518 55515 55602 55607
subst 55513 55515 55505 55516 55608
refl 55509
law 55610
subst 55512 55508 55505 55609 55611
+ 55485 1
+ 5 55603
= 55613 55614
spec 22 55467 16692
spec 55615 51 55616
subst 55504 55509 55506 55612 55617
subst 55504 55506 55496 55507 55618
refl 55500
law 55620
subst 55503 55499 55496 55619 55621
+ 55486 1
+ 5 55613
= 55623 55624
spec 22 55468 16692
spec 55625 51 55626
subst 55495 55500 55497 55622 55627
subst 55495 55497 55470 55498 55628
refl 55491
law 55630
subst 55494 55490 55470 55629 55631
+ 55487 1
+ 51 55623
= 55633 55634
spec 18533 55469 18534
spec 55635 51 55636
subst 55489 55491 55471 55632 55637
s 55470
= 1 55488
+ 55470 0
s 55641
+ 55487 0
s 55643
= 55644 208
add0 55470
law 55646
refl 55642
law 55648
subst 55645 55641 55470 55647 55649
addS 55470 0
law 55651
subst 55489 55642 55639 55650 55652
refl 55480
law 55654
subst 55640 55480 55639 55653 55655
= 55477 208
= 55476 1
+ 1 55456
+ 1 55659
+ 51 55660
* 246 55661
+ 5 369
+ 5 55663
+ 51 55664
* 18259 55665
= 55666 1
+ 1 55465
+ 55661 55668
+ 5 55482
+ 55665 55670
= 55671 1
+ 55660 55668
+ 51 55673
+ 55664 55670
+ 51 55675
= 55676 246
= 55675 1
+ 55659 55668
+ 1 55679
+ 55663 55670
+ 5 55681
= 55682 8
= 55681 1
+ 55456 55668
+ 1 55685
+ 369 55670
+ 5 55687
= 55688 8
+ 369 8
+ 5 55526
= 55690 55691
spec 55533 1 55534
spec 55692 55465 55693
refl 55686
law 55695
subst 55689 55685 55467 55694 55696
+ 55663 1
= 55698 55691
spec 22 55456 16692
spec 55699 55668 55700
subst 55684 55686 55468 55697 55701
refl 55680
law 55703
subst 55683 55679 55468 55702 55704
+ 55664 1
+ 5 55698
= 55706 55707
spec 22 55659 16692
spec 55708 55668 55709
subst 55678 55680 55469 55705 55710
refl 55674
law 55712
subst 55677 55673 55469 55711 55713
+ 55665 1
+ 51 55706
= 55715 55716
spec 18533 55660 18534
spec 55717 55668 55718
subst 55672 55674 55470 55714 55719
* 51 55661
* 1 55661
+ 55721 55722
* 51 55665
* 5 55665
+ 55724 55725
= 55726 1
+ 55661 55722
+ 55665 55725
= 55729 55715
= 55725 1
* 1 55660
+ 52 55732
* 5 55664
+ 48139 55734
= 55735 1
+ 1 55732
+ 5 55734
= 55738 8
= 55734 1
* 1 55659
+ 55456 55741
* 5 55663
+ 369 55743
= 55744 55526
* 5 8
+ 369 59
= 55746 55747
spec 73 1 52576
spec 55748 55456 55749
refl 55742
law 55751
subst 55745 55741 55464 55750 55752
spec 55748 55659 55749
subst 55740 55742 55465 55753 55754
refl 55737
law 55756
subst 55739 55732 55465 55755 55757
+ 1 55734
= 55735 55759
refl 55733
law 55761
subst 55760 52 1 30131 55762
subst 55736 55737 55668 55758 55763
spec 52590 55660 52591
subst 55731 55733 55668 55764 55765
refl 55728
law 55767
subst 55730 55722 55668 55766 55768
+ 1 55725
= 55726 55770
= 55724 1
* 51 55660
+ 24729 55773
* 51 55664
+ 24729 55775
= 55776 1
+ 51 55773
+ 51 55775
= 55779 246
= 55775 1
* 51 55659
+ 55 55782
* 51 55663
+ 793 55784
= 55785 1
+ 1 55782
+ 5 55784
= 55788 8
= 55784 1
* 51 55456
+ 55 55791
* 51 369
+ 793 55793
= 55794 1
+ 1 55791
+ 5 55793
= 55797 8
spec 56 55456 5729
refl 55796
law 55800
subst 55798 55791 55456 55799 55801
+ 1 55793
= 55794 55803
refl 55792
law 55805
subst 55804 55 1 25321 55806
subst 55795 55796 55659 55802 55807
spec 24752 1 24753
spec 24751 55456 55809
subst 55790 55792 55659 55808 55810
refl 55787
law 55812
subst 55789 55782 55659 55811 55813
+ 1 55784
= 55785 55815
refl 55783
law 55817
subst 55816 55 1 25321 55818
subst 55786 55787 55660 55814 55819
spec 24751 55659 55809
subst 55781 55783 55660 55820 55821
refl 55778
law 55823
subst 55780 55773 55660 55822 55824
+ 1 55775
= 55776 55826
refl 55774
law 55828
subst 55827 24729 51 24741 55829
subst 55777 55778 55661 55825 55830
spec 24748 55660 24754
subst 55772 55774 55661 55831 55832
refl 55723
law 55834
subst 55771 55721 55661 55833 55835
subst 55727 55728 55669 55769 55836
spec 18278 55661 18281
subst 55667 55723 55669 55837 55838
subst 55667 55669 55470 55720 55839
* 246 55472
* 18259 55475
= 55842 18276
= 55475 1
* 246 246
* 18259 18259
= 55846 1
+ 246 55659
spec 18532 55659 54808
* 1 246
+ 24746 55850
* 51 18259
* 5 18259
+ 55852 55853
= 55854 1
+ 246 55850
+ 18259 55853
= 55857 18530
= 55853 1
+ 52 55456
+ 48139 369
+ 1 369
= 55861 55862
refl 55860
law 55864
subst 55863 52 1 30131 55865
spec 52590 1 52591
subst 55859 55860 55659 55866 55867
refl 55856
law 55869
subst 55858 55850 55659 55868 55870
+ 1 55853
= 55854 55872
= 55852 1
+ 24729 793
= 55875 1
+ 51 55
+ 51 793
= 55878 246
refl 55877
law 55880
subst 55879 55 1 25321 55881
+ 1 793
= 55875 55883
refl 24747
law 55885
subst 55884 24729 51 24741 55886
subst 55876 55877 246 55882 55887
spec 24748 1 24754
subst 55874 24747 246 55888 55889
refl 55851
law 55891
subst 55873 24746 246 55890 55892
subst 55855 55856 55848 55871 55893
spec 18278 246 18281
subst 55847 55851 55848 55894 55895
subst 55847 55848 55661 55849 55896
* 246 208
* 18259 6
= 55899 18276
refl 55898
law 55901
subst 55900 208 246 18309 55902
* 1 6
= 55475 55904
refl 55472
law 55906
subst 55905 208 246 18309 55907
subst 55844 55898 55845 55903 55908
subst 55844 55845 55661 55897 55909
refl 55841
law 55911
subst 55843 55472 55661 55910 55912
* 1 55475
= 55476 55914
refl 55473
law 55916
subst 55915 208 246 18309 55917
subst 55658 55841 55662 55913 55918
subst 55658 55662 55470 55840 55919
refl 55474
law 55921
subst 55657 55473 55470 55920 55922
subst 55479 55639 55480 55656 55923
subst 55479 55480 55471 55638 55924
subst 55478 55474 55471 55925 55922
+ 51 246
+ 51 55659
* 55927 55928
+ 51 18259
+ 51 55663
* 55930 55931
= 55932 1
+ 1 55668
+ 51 55934
+ 55928 55935
+ 5 55670
+ 51 55937
+ 55931 55938
= 55939 1
+ 55659 55935
+ 51 55941
+ 55663 55938
+ 51 55943
= 55944 246
= 55943 1
+ 55456 55935
+ 1 55947
+ 369 55938
+ 5 55949
= 55950 8
= 55949 1
+ 55456 55934
+ 51 55953
+ 369 55937
+ 51 55955
= 55956 246
= 55955 1
spec 55692 55668 55693
subst 55958 55686 55468 55697 55959
refl 55954
law 55961
subst 55957 55953 55468 55960 55962
spec 55528 55934 55535
subst 55952 55954 55496 55963 55964
refl 55948
law 55966
subst 55951 55947 55496 55965 55967
spec 55699 55935 55700
subst 55946 55948 55497 55968 55969
subst 55946 55497 55470 55498 55970
refl 55942
law 55972
subst 55945 55941 55470 55971 55973
+ 55931 1
+ 51 55698
= 55975 55976
spec 18533 55659 18534
spec 55977 55935 55978
subst 55940 55942 55471 55974 55979
* 51 55928
* 246 55928
+ 55981 55982
* 51 55931
* 18259 55931
+ 55984 55985
= 55986 1
+ 55928 55982
+ 55931 55985
= 55989 55975
= 55985 1
+ 1 55464
+ 55928 55992
+ 5 55481
+ 55931 55994
= 55995 1
+ 55659 55992
+ 51 55997
+ 55663 55994
+ 51 55999
= 56000 246
= 55999 1
+ 55456 55992
+ 1 56003
+ 369 55994
+ 5 56005
= 56006 8
spec 55692 55464 55693
refl 56004
law 56009
subst 56007 56003 55668 56008 56010
spec 55699 55992 55700
subst 56002 56004 55934 56011 56012
refl 55998
law 56014
subst 56001 55997 55934 56013 56015
spec 55977 55992 55978
subst 55996 55998 55935 56016 56017
* 1 55928
+ 55981 56019
* 5 55931
+ 55984 56021
= 56022 1
+ 55928 56019
+ 55931 56021
= 56025 55975
= 56021 1
+ 52 55741
+ 48139 55743
= 56029 1
+ 1 55741
+ 5 55743
= 56032 8
refl 56031
law 56034
subst 56033 55741 55464 55750 56035
+ 1 55743
= 56029 56037
refl 56028
law 56039
subst 56038 52 1 30131 56040
subst 56030 56031 55992 56036 56041
spec 52590 55659 52591
subst 56027 56028 55992 56042 56043
refl 56024
law 56045
subst 56026 56019 55992 56044 56046
+ 1 56021
= 56022 56048
= 55984 1
+ 24729 55782
+ 24729 55784
= 56052 1
+ 51 55782
+ 51 55784
= 56055 246
refl 56054
law 56057
subst 56056 55782 55659 55811 56058
= 56052 55815
refl 56051
law 56061
subst 56060 24729 51 24741 56062
subst 56053 56054 55928 56059 56063
spec 24748 55659 24754
subst 56050 56051 55928 56064 56065
refl 56020
law 56067
subst 56049 55981 55928 56066 56068
subst 56023 56024 55993 56047 56069
spec 18278 55928 18281
subst 55991 56020 55993 56070 56071
subst 55991 55993 55935 56018 56072
refl 55988
law 56074
subst 55990 55982 55935 56073 56075
+ 1 55985
= 55986 56077
refl 55983
law 56079
subst 56078 55981 55928 56066 56080
subst 55987 55988 55936 56076 56081
* 55930 1
+ 55 18276
= 56083 56084
spec 18279 246 18280
spec 56085 55928 56086
subst 55933 55983 55936 56082 56087
subst 55933 55936 55471 55980 56088
* 208 1
s 56090
* 55927 56091
* 55930 55461
= 56093 56083
= 55461 1
+ 55659 51
+ 55663 51
= 56097 1
+ 51 55456
+ 1 56099
spec 22868 55456 22870
+ 55456 51
+ 1 56102
+ 369 51
+ 5 56104
= 56105 8
= 55526 55862
spec 15 55456 5729
spec 56107 51 56108
refl 56103
law 56110
subst 56106 56102 56099 56109 56111
spec 55699 51 55700
subst 56098 56103 56100 56112 56113
subst 56098 56100 55928 56101 56114
s 55659
= 1 56097
+ 55659 0
s 56118
+ 55663 0
s 56120
= 56121 208
add0 55659
law 56123
refl 56119
law 56125
subst 56122 56118 55659 56124 56126
addS 55659 0
law 56128
subst 56098 56119 56116 56127 56129
refl 56096
law 56131
subst 56117 56096 56116 56130 56132
= 55461 208
= 55460 1
* 246 1
* 18259 5
= 56137 1
+ 55 55456
+ 793 369
= 56140 55862
refl 56139
law 56142
subst 56141 55 1 25321 56143
spec 18278 1 18281
subst 56138 56139 55659 56144 56145
= 55460 64
refl 56090
law 56148
subst 56147 208 246 18309 56149
subst 56135 56136 55659 56146 56150
refl 56091
law 56152
subst 56134 56090 55659 56151 56153
subst 56095 56116 56096 56133 56154
subst 56095 56096 55928 56115 56155
refl 56092
law 56157
subst 56094 56091 55928 56156 56158
* 1 55461
= 55462 56160
s 208
= 18193 1
+ 246 51
+ 18259 51
= 56165 1
+ 51 4774
+ 51 18290
= 56168 246
refl 56167
law 56170
subst 56169 4774 246 18289 56171
spec 18532 51 54808
subst 56166 56167 55927 56172 56173
s 246
= 1 56165
+ 246 0
s 56177
+ 18259 0
s 56179
= 56180 208
add0 246
law 56182
refl 56178
law 56184
subst 56181 56177 246 56183 56185
addS 246 0
law 56187
subst 56166 56178 56175 56186 56188
refl 56164
law 56190
subst 56176 56164 56175 56189 56191
= 18193 208
refl 56162
law 56194
subst 56193 208 246 18309 56195
subst 56163 56175 56164 56192 56196
subst 56163 56164 55927 56174 56197
* 56162 56091
refl 56199
law 56200
subst 56161 56162 55927 56198 56201
subst 55463 56092 55929 56159 56202
subst 55463 55929 55471 56089 56203
subst 55463 55471 55474 55926 56204
subst 55459 208 5 37898 56205
mp 55452 55453 56206
intro 56207
mp 55449 5729 56208
intro 56209
gen 56210
mp 211 37891 56211
intro 56212
dne 56213
intro 56214
gen 56215
mp 377 55443 56216
intro 56217
mp 207 38262 27834
intro 56219
gen 56220
mp 368 56218 56221
intro 56222
imp 346 89
all 56224
= 51240 17
imp 56226 89
all 56227
imp 56228 89
imp 56229 89
imp 646 56230
imp 56231 89
imp 56232 89
all 56233
imp 56234 89
* 208 5
spec 330 56236 5729
spec 56235 17 56237
imp 654 89
all 56239
imp 56240 89
spec 56239 1 5729
imp 51247 654
* 411 1
+ 56244 5
= 56245 542
imp 56246 89
all 56247
imp 56248 89
imp 56249 89
imp 46766 56250
imp 56251 89
imp 56252 46775
all 56253
= 339 549
imp 56255 89
all 56256
imp 56257 89
imp 56258 89
imp 337 56259
imp 56260 89
= 549 348
imp 56262 89
all 56263
imp 56264 89
imp 56265 89
imp 337 56266
imp 56267 89
imp 56261 56268
all 56269
all 56270
spec 359 127 5729
spec 56271 17 56272
spec 56254 5 56273
spec 56243 1 56274
mp 346 56275 5729
mp 355 56242 56276
intro 56277
mp 56241 5729 56278
intro 56279
gen 56280
mp 56225 56238 56281
intro 56282
dne 56283
gen 56284
gen 56285
gen 56286
mp 366 56223 56287
intro 56288
mp 345 5729 51386
intro 56290
dne 56291
mp 337 5729 56292
mp 343 5729 5729
intro 56294
intro 56295
mp 345 5729 56296
intro 56297
dne 56298
spec 494 1 5729
= 1 51399
subst 56301 339 142 5729 51407
subst 15653 339 348 51408 56302
mp 349 56300 56303
intro 56304
mp 496 5729 56305
intro 56306
gen 56307
mp 342 56299 56308
intro 56309
dne 56310
mp 352 56293 56311
intro 56312
intro 56313
gen 56314
gen 56315
gen 56316
gen 56317
mp 360 56289 56318
intro 56319
= 319 183
imp 56321 89
all 56322
imp 56323 89
imp 56324 89
imp 317 56325
imp 56326 89
imp 56327 89
all 56328
imp 56329 89
imp 329 56330
all 56331
= 37903 0
imp 56333 89
all 56334
imp 56335 89
imp 56336 89
imp 37902 56337
imp 56338 89
imp 56339 89
all 56340
imp 56341 89
ind 329
+ 58 0
= 56344 0
imp 56345 89
all 56346
imp 56347 89
imp 56348 89
imp 250 56349
imp 56350 89
spec 56340 0 5729
mp 250 5729 54777
* 208 0
+ 56354 0
= 56355 0
spec 56346 0 5729
* 6 0
+ 56358 0
= 56359 1
mul0 208
law 56361
add0 56354
law 56363
subst 56360 56354 0 56362 56364
mp 56356 56357 56365
intro 56366
mp 56348 56353 56367
intro 56368
mp 56351 56352 56369
intro 56370
mp 56342 56343 56371
+ 601 5
= 56373 313
imp 56374 89
all 56375
imp 56376 89
imp 56377 89
imp 35236 56378
imp 56379 89
imp 56380 89
all 56381
imp 56382 89
mp 323 5729 5729
intro 56384
intro 56385
mp 325 5729 56386
intro 56387
dne 56388
+ 39583 5
= 56390 591
imp 56391 89
all 56392
imp 56393 89
imp 56394 89
imp 37929 56395
imp 56396 89
imp 56397 89
all 56398
imp 56399 89
= 6 313
imp 56401 89
= 18200 591
imp 56403 89
all 56404
imp 56405 89
+ 601 183
= 56407 313
imp 56408 89
all 56409
imp 56410 89
imp 56411 89
imp 56406 56412
imp 56413 89
spec 56398 6 5729
imp 19172 89
imp 56416 38869
imp 20263 56417
spec 225 6 5729
spec 56418 313 56419
mp 50627 56420 5729
mp 56402 56421 5729
mp 56406 5729 56422
+ 318 6
= 56424 183
spec 56409 1 5729
+ 598 183
= 56427 1
s 319
s 51429
= 56430 208
refl 56429
law 56432
subst 56431 319 17 5729 56433
addS 318 5
law 56435
subst 56428 56429 183 56434 56436
mp 56425 56426 56437
intro 56438
mp 56411 56423 56439
intro 56440
mp 56414 56415 56441
intro 56442
mp 56400 5729 56443
intro 56444
+ 601 0
= 56446 313
imp 56447 89
all 56448
imp 56449 89
imp 56450 89
imp 35924 56451
imp 56452 89
spec 56398 0 5729
spec 250 127 5729
mp 35924 5729 56455
* 313 208
+ 56457 0
= 56458 183
spec 56448 208 5729
+ 51818 0
= 56461 1
+ 318 313
= 51664 1
+ 64 1
+ 64 183
= 56465 56466
= 1 591
= 1 183
refl 6
law 56470
subst 56469 6 313 5729 56471
subst 56468 313 6 56472 20625
+ 58 6
refl 56474
law 56475
subst 56467 6 313 56473 56476
subst 56464 56424 183 56437 56477
mulS 313 1
law 56479
add0 56457
law 56481
subst 56462 56457 56463 56480 56482
subst 56462 56463 183 56478 56483
mp 56459 56460 56484
intro 56485
mp 56450 56456 56486
intro 56487
mp 56453 56454 56488
intro 56489
mp 56400 5729 56490
intro 56491
mp 56402 56445 56492
intro 56493
dne 56494
mp 56400 5729 56495
intro 56496
gen 56497
mp 322 56389 56498
intro 56499
dne 56500
intro 56501
mp 325 5729 51556
intro 56503
dne 56504
mp 317 56502 56505
mp 56383 5729 56506
intro 56507
gen 56508
mp 328 5729 56509
intro 56510
dne 56511
intro 56512
gen 56513
mp 56332 56372 56514
gen 56515
mp 331 56320 56516
intro 56517
imp 38874 298
imp 259 56519
all 56520
imp 56521 302
imp 56522 89
imp 56523 89
imp 259 56524
imp 56525 89
imp 56526 89
all 56527
imp 56528 89
imp 310 56529
all 56530
imp 2949 298
imp 259 56532
all 56533
imp 56534 215
imp 56535 89
imp 56536 89
imp 259 56537
imp 56538 89
imp 56539 89
all 56540
imp 56541 89
ind 310
= 59 183
imp 56544 89
all 56545
imp 56546 89
imp 2949 56547
imp 259 56548
all 56549
imp 117 89
imp 56550 56551
imp 56552 89
imp 56553 89
imp 250 56554
imp 56555 89
spec 56540 208 5729
= 246 0
imp 56558 89
all 56559
imp 56560 89
spec 196 0 5729
spec 7859 1 7860
spec 7858 0 56563
mp 259 56564 5729
mp 2949 56565 5729
mp 56561 56562 56566
intro 56567
dne 56568
intro 56569
intro 56570
gen 56571
mp 56550 5729 56572
mp 117 56573 51222
intro 56574
mp 56553 56353 56575
intro 56576
mp 56556 56557 56577
intro 56578
mp 56542 56543 56579
= 8 591
imp 56581 89
all 56582
imp 56583 89
imp 56584 298
imp 259 56585
all 56586
imp 665 89
imp 56587 56588
imp 56589 89
imp 56590 89
imp 259 56591
imp 56592 89
imp 56593 89
all 56594
imp 56595 89
* 5 183
= 246 56597
imp 56598 89
all 56599
imp 56600 89
* 17 313
= 59 56602
imp 56603 89
all 56604
imp 56605 89
imp 38874 56606
imp 259 56607
all 56608
= 128 56597
imp 56610 89
all 56611
imp 56612 89
imp 56613 89
imp 56609 56614
imp 56615 89
imp 56616 89
imp 56601 56617
imp 56618 89
spec 56594 55904 5729
spec 265 6 42578
mp 259 56621 5729
spec 250 5 5729
mp 36246 56622 56623
mp 56601 5729 56624
imp 56469 89
spec 34625 183 34627
imp 393 446
imp 259 56628
spec 56629 1 5729
mp 259 56630 5729
spec 281 17 18191
spec 224 183 51905
mp 38874 56633 5729
mp 56626 56634 5729
mp 317 56632 56635
mp 294 56631 56636
mp 298 56627 56637
mp 56606 5729 56638
intro 56639
= 64 56597
spec 56604 5 5729
= 2220 56602
subst 779 1 183 5729 6270
= 318 32323
spec 66 183 5729
spec 56645 5 56646
subst 56643 183 1 56644 56647
mp 56641 56642 56648
intro 56649
mp 56606 5729 56650
intro 56651
mp 56626 56640 56652
intro 56653
dne 56654
intro 56655
intro 56656
gen 56657
mp 56609 5729 56658
= 8 56597
imp 56660 89
all 56661
imp 56662 89
spec 50128 1 50129
spec 52049 55904 56664
mp 136 56665 5729
spec 289 1 5729
spec 288 6 56667
mp 36246 56668 56623
mp 56663 56666 56669
mp 56613 56659 56670
intro 56671
mp 56616 56625 56672
intro 56673
mp 56619 56620 56674
intro 56675
intro 56676
mp 136 5729 5729
intro 56678
intro 56679
mp 303 5729 56680
intro 56681
dne 56682
mp 136 56677 56683
intro 56684
mp 301 5729 5729
intro 56686
intro 56687
mp 303 5729 56688
intro 56689
dne 56690
mp 301 56685 56691
intro 56692
mp 304 5729 5729
intro 56694
intro 56695
mp 306 5729 56696
intro 56697
dne 56698
mp 304 56693 56699
intro 56700
mp 306 5729 50593
intro 56702
dne 56703
mp 259 56701 56704
intro 56705
mp 307 56706 5729
mp 56596 5729 56707
intro 56708
gen 56709
mp 309 5729 56710
intro 56711
dne 56712
intro 56713
gen 56714
mp 56531 56580 56715
gen 56716
mp 312 56518 56717
intro 56718
+ 20709 1
= 56720 69
imp 56721 89
all 56722
imp 56723 89
= 25 20709
imp 56725 89
all 56726
imp 56727 89
= 128 20199
imp 56729 89
all 56730
imp 56731 89
+ 20199 1
= 56733 5
imp 56734 89
all 56735
imp 56736 89
imp 56737 136
imp 56732 56738
spec 52050 48139 52051
spec 56739 59 56740
= 5 48139
spec 51908 48139 51909
= 1 20709
refl 48139
law 56745
subst 56744 48139 5 44655 56746
mp 56742 56743 56747
mp 56728 56741 56748
= 56733 163
imp 56750 89
all 56751
imp 56752 89
imp 259 56753
imp 6041 56754
all 20434
spec 19633 5 19634
spec 56756 51 56757
spec 56755 1 56758
mp 35133 56759 35151
mp 259 56760 5729
mp 56724 56749 56761
intro 56762
gen 56763
gen 56764
mp 290 56719 56765
intro 56766
+ 18508 1
= 56768 18290
imp 56769 89
all 56770
imp 56771 89
= 24843 18
imp 56773 89
all 56774
imp 56775 89
imp 56776 2184
all 56777
spec 181 5 5729
spec 56778 1 56779
spec 179 51 56780
= 184 18290
imp 56782 89
all 56783
imp 56784 89
= 56768 183
imp 56786 89
all 56787
imp 56788 89
+ 18510 1
= 56790 313
imp 56791 89
all 56792
imp 56793 89
= 56790 5
imp 56795 89
all 56796
imp 56797 89
imp 20263 56798
imp 56794 56799
+ 18773 1
= 56801 17
imp 56802 89
all 56803
imp 56804 89
= 56801 5
imp 56806 89
all 56807
imp 56808 89
imp 123 56809
imp 56805 56810
all 56811
spec 140 18290 5729
spec 56812 6 56813
spec 56800 4774 56814
= 18290 6
imp 19175 56798
spec 125 18290 5729
spec 56817 6 56818
subst 56469 6 18259 19190 56471
subst 19175 18259 6 56820 19173
mp 56816 56819 56821
mp 56789 56815 56822
= 7 18290
imp 56824 89
all 56825
imp 56826 89
imp 201 20263
imp 35974 56828
spec 42488 208 42489
spec 56829 4774 56830
mp 188 56831 5729
= 208 4774
spec 46262 4774 46263
subst 18291 4774 246 18289 18307
subst 18287 246 4774 56835 18309
mp 56833 56834 56836
mp 56827 56832 56837
mp 56785 56823 56838
mp 56772 56781 56839
intro 56840
gen 56841
gen 56842
mp 283 56767 56843
intro 56844
= 1806 378
imp 56846 89
all 56847
imp 56848 89
* 127 64
= 56850 69
spec 56847 64 5729
* 142 20598
= 56853 1
* 268 5
* 3092 17
= 56856 2220
refl 56855
law 56858
subst 56857 268 17 5729 56859
= 1 56856
spec 29831 5 34184
subst 56861 56855 56850 56862 56859
subst 56854 56855 69 56860 56863
mp 56851 56852 56864
intro 56865
mp 56849 5729 56866
intro 56867
gen 56868
mp 271 5729 56869
intro 56870
dne 56871
intro 56872
gen 56873
gen 56874
gen 56875
mp 280 56845 56876
intro 56877
+ 24729 1
= 56879 69
imp 56880 89
all 56881
imp 56882 89
= 246 24729
imp 56884 89
all 56885
imp 56886 89
= 56879 5
imp 56888 89
all 56889
imp 56890 89
imp 56891 259
imp 56887 56892
spec 7859 24729 7860
spec 56893 59 56894
= 51 24729
imp 30139 259
spec 125 51 5729
spec 56897 24729 56898
= 1 24729
refl 24729
law 56901
subst 56900 24729 51 24741 56902
mp 56896 56899 56903
mp 56887 56895 56904
= 56879 163
imp 56906 89
all 56907
imp 56908 89
imp 259 56909
imp 523 56910
= 52093 3092
imp 56912 89
all 56913
imp 56914 89
imp 123 56915
imp 389 56916
all 56917
spec 52108 5 52109
spec 56918 51 56919
spec 56911 1 56920
mp 255 56921 5729
mp 259 56922 5729
mp 56883 56905 56923
intro 56924
intro 56925
gen 56926
gen 56927
mp 267 56878 56928
intro 56929
gen 36252
mp 251 56930 56931
intro 56932
imp 132 89
= 236 235
= 235 44204
imp 56936 35277
imp 1365 56937
= 44204 236
imp 56939 2403
imp 2184 56940
all 56941
spec 241 5 5729
spec 56942 17 56943
spec 56938 1 56944
imp 56588 393
spec 221 17 5729
spec 56946 5 56947
mp 56934 56948 5729
mp 405 56945 56949
= 1 5104
refl 235
law 56952
subst 56951 235 236 5729 56953
mp 56935 56950 56954
subst 1835 5 17 56955 8484
mp 37 5729 56956
intro 56957
= 44204 235
imp 56959 26887
imp 147 56960
* 142 208
= 56962 236
imp 56963 35759
imp 37495 56964
all 56965
spec 241 17 5729
spec 56966 5 56967
spec 56961 1 56968
mp 132 56969 5729
mp 237 56970 5729
mp 37 5729 56971
intro 56972
mp 56934 56958 56973
intro 56974
dne 56975
intro 56976
gen 56977
gen 56978
gen 56979
mp 245 56933 56980
intro 56981
= 55904 0
= 142 143
subst 56984 0 1 27832 15873
subst 6388 128 17 5729 56985
intro 56986
= 56465 0
= 20609 0
imp 56989 206
spec 233 64 5729
spec 56990 1 56991
+ 20598 5
= 56993 1
= 1 56597
mulS 1 5
law 56996
refl 55904
law 56998
subst 56995 55904 56465 56997 56999
subst 56994 55904 0 5729 57000
mp 56988 56992 57001
mp 206 56987 57002
intro 57003
+ 5104 55904
+ 5104 0
= 57005 57006
+ 1 56597
= 57008 18293
= 56597 0
imp 57009 57010
+ 1 56602
= 57012 13
= 56602 5
imp 57013 57014
all 57015
spec 46 55904 5729
spec 57016 0 57017
spec 57011 5104 57018
+ 5079 56597
= 57020 1
* 128 6
* 20673 183
= 57023 1
+ 5079 0
= 1 57025
add0 5104
law 57027
refl 57006
law 57029
subst 57026 57006 5104 57028 57030
subst 20192 5104 5050 5729 20231
subst 20703 5104 57006 57031 57032
= 57023 3735
refl 57022
law 57035
subst 57034 128 17 5729 57036
subst 57024 5050 57006 57033 57037
+ 64 20191
+ 1 57039
= 1 57023
* 4702 18259
* 16250 18501
= 57043 1
+ 1 64
+ 57045 20191
+ 55020 1
+ 5 20609
= 57047 57048
spec 22 64 16692
spec 57049 20191 57050
* 1 18259
+ 57052 20194
* 5 18501
+ 57054 20195
= 57055 1
+ 57045 20194
+ 55020 20195
= 57058 57047
refl 57057
law 57060
subst 57059 20194 20191 20228 57061
+ 1 20195
= 57055 57063
= 57054 1
+ 52 64
+ 48139 20598
= 57067 20599
refl 57066
law 57069
subst 57068 52 1 30131 57070
spec 52590 5 52591
subst 57065 57066 57045 57071 57072
refl 57053
law 57074
subst 57064 57052 57045 57073 57075
subst 57056 57057 57046 57062 57076
* 16250 1
+ 59 1806
= 57078 57079
spec 79 127 52601
spec 57080 18259 57081
subst 57044 57053 57046 57077 57082
subst 57044 57046 57040 57051 57083
* 4702 6
* 16250 183
= 57086 57078
refl 57085
law 57088
subst 57087 6 18259 19190 57089
spec 18770 1 18771
subst 57034 128 4702 57091 57036
subst 57024 57085 57042 57090 57092
subst 57024 57042 57040 57084 57093
subst 57041 57022 57040 57094 57036
+ 20191 57045
+ 3309 142
+ 57097 55020
= 57098 1
+ 64 127
+ 1 57100
+ 5146 57101
+ 20598 142
+ 5 57103
+ 3309 57104
= 57105 1
+ 5146 57100
+ 1 57107
+ 3309 57103
+ 5 57109
= 57110 8
+ 3309 20609
+ 20598 20046
= 57112 57113
spec 55186 64 55187
spec 57114 127 57115
refl 57108
law 57117
subst 57111 57107 57039 57116 57118
spec 55186 1 55187
spec 54282 57100 57120
subst 57106 57108 57040 57119 57121
+ 127 57045
+ 5146 57123
+ 142 55020
+ 3309 57125
= 57126 20046
= 57125 1
+ 127 64
+ 1 57129
+ 142 20598
+ 5 57131
= 57132 8
spec 18770 64 18771
refl 57130
law 57135
subst 57133 57129 57100 57134 57136
spec 24811 64 52888
subst 57128 57130 57101 57137 57138
refl 57124
law 57140
subst 57127 57123 57101 57139 57141
+ 57097 1
+ 3309 143
= 57143 57144
+ 1726 5
+ 57146 1
= 57147 55182
all 57148
spec 23 5146 5729
spec 57149 127 57150
spec 57145 57045 57151
subst 57099 57124 57102 57142 57152
subst 57099 57102 57040 57122 57153
+ 20191 55904
+ 57097 56597
= 57156 57143
= 56597 1
= 56597 59
subst 57159 6 18259 19190 56999
subst 57158 57052 57045 57073 57160
refl 57155
law 57162
subst 57157 55904 57045 57161 57163
= 57020 57008
refl 57005
law 57166
subst 57165 5104 20191 20233 57167
subst 57021 57155 57096 57164 57168
subst 57021 57096 57040 57154 57169
subst 57021 57040 57022 57095 57170
subst 57021 57022 57006 57038 57171
mp 57007 57019 57172
mp 56983 57004 57173
mp 26887 5729 57174
intro 57175
gen 57176
mp 131 5729 57177
intro 57178
dne 57179
intro 57180
intro 57181
gen 57182
gen 57183
gen 57184
mp 242 56982 57185
intro 57186
+ 5 208
= 57188 0
= 208 0
imp 57189 57190
imp 232 57191
all 57192
= 18293 0
imp 57194 2269
ind 232
mp 57195 57196 36226
= 9 0
nz 8
law 57199
= 18206 1
+ 17 6
= 1 57202
addS 5 1
law 57204
refl 57188
law 57206
subst 57203 57188 9 57205 57207
subst 57201 57188 0 5729 57208
mp 57198 57200 57209
intro 57210
dne 57211
intro 57212
intro 57213
gen 57214
mp 57193 57197 57215
gen 57216
mp 234 57187 57217
intro 57218
spec 47237 1 47238
mp 123 57220 5729
mp 202 57221 5729
mp 201 42491 57222
mp 219 57223 5729
mp 42484 42485 57224
intro 57225
dne 57226
intro 57227
intro 57228
gen 57229
gen 57230
mp 230 57219 57231
intro 57232
spec 1357 1 5729
= 38973 1
= 1 148
refl 150
law 57237
subst 57236 150 17 5729 57238
subst 2434 17 150 57239 9069
= 38973 143
+ 51 4702
+ 127 208
+ 142 6
= 1 57244
= 57244 1
+ 142 18259
= 57247 1
+ 51 20673
= 57249 246
refl 24807
law 57251
subst 57250 128 4702 57091 57252
spec 18830 1 18833
subst 57248 24807 57242 57253 57254
= 57244 143
refl 57243
law 57257
subst 57256 208 246 18309 57258
subst 57246 24806 57242 57255 57259
subst 57245 57243 57242 57260 57258
+ 18735 1
+ 18734 5
= 57263 1
+ 18734 1
= 57265 18829
spec 18533 127 18534
spec 57266 1 57267
subst 57264 24807 57242 57253 57268
= 38973 13
refl 695
law 57271
subst 57270 313 18735 18788 57272
subst 57235 57262 57242 57269 57273
subst 57235 57242 57243 57261 57274
subst 57241 208 5 37898 57275
subst 57235 150 17 57240 57276
mp 1318 57234 57277
intro 57278
mp 1359 5729 57279
intro 57280
gen 57281
mp 211 38263 57282
intro 57283
dne 57284
mp 1321 5729 57285
intro 57286
= 127 128
subst 57288 0 1 27832 44688
subst 15568 25 5 5729 57289
mp 37 5729 57290
intro 57291
dne 57292
mp 1321 5729 57293
intro 57294
mp 207 57287 57295
intro 57296
dne 57297
mp 1321 5729 57298
intro 57299
gen 57300
mp 122 5729 57301
intro 57302
dne 57303
intro 57304
intro 57305
gen 57306
gen 57307
mp 226 57233 57308
intro 57309
imp 789 38818
all 57311
imp 221 57312
all 57313
imp 112 89
imp 57315 2949
all 57316
ind 221
mp 112 5729 36172
intro 57319
dne 57320
intro 57321
gen 57322
mp 57317 57318 57323
spec 190 1 5729
spec 189 17 57325
spec 56946 1 5729
imp 665 35946
spec 190 17 5729
spec 57328 1 57329
mp 136 57330 5729
subst 5998 208 5 37898 57331
mp 1321 5729 57332
intro 57333
mp 302 57327 57334
mp 294 57326 57335
subst 56584 208 5 37898 57336
mp 35160 5729 57337
intro 57338
gen 57339
mp 211 38263 57340
intro 57341
dne 57342
mp 38818 5729 57343
intro 57344
spec 112 6 5729
subst 38874 0 1 27832 57346
mp 38818 5729 57347
intro 57348
mp 207 57345 57349
intro 57350
dne 57351
intro 57352
gen 57353
intro 57354
gen 57355
mp 57314 57324 57356
mp 222 57310 57357
intro 57358
imp 57190 89
= 6 208
imp 57361 89
all 57362
imp 57363 89
imp 57360 57364
imp 213 57365
all 57366
= 0 208
imp 57368 89
all 57369
imp 57370 89
imp 2278 57371
ind 213
dne 43455
intro 57374
mp 57372 57373 57375
= 208 208
spec 57362 1 5729
refl 208
law 57379
mp 57377 57378 57380
intro 57381
intro 57382
intro 57383
gen 57384
mp 57367 57376 57385
mp 214 57359 57386
intro 57387
spec 124 5 29136
subst 1835 5 1 5729 8484
mp 779 57389 57390
mp 219 42492 57391
mp 42484 42485 57392
intro 57393
intro 57394
gen 57395
gen 57396
mp 205 57388 57397
intro 57398
nz 1
law 57400
= 57188 18295
+ 1 6
= 57403 18293
= 6 0
imp 57404 57405
= 22032 13
= 183 5
imp 57407 57408
all 57409
spec 46 208 5729
spec 57410 0 57411
spec 57406 5 57412
= 57202 1
= 1 19176
refl 18295
law 57416
subst 57415 18295 5 19180 57417
subst 54788 5 18295 57418 5729
+ 17 18259
= 57420 1
spec 18505 1 18506
subst 57421 18531 54785 54795 57422
= 57202 25
subst 57424 208 246 18309 57207
subst 57414 22867 54785 57423 57425
subst 57414 54785 7 54806 57426
subst 57414 7 18295 57419 57427
mp 57402 57413 57428
mp 57190 57401 57429
mp 89 5729 57430
intro 57431
gen 57432
mp 194 5729 57433
intro 57434
dne 57435
intro 57436
gen 57437
mp 197 57399 57438
intro 57439
spec 35972 1 5729
= 20818 208
= 1 150
refl 25
law 57444
subst 57443 25 5 5729 57445
subst 1835 5 25 57446 8484
= 20818 1
+ 51 42
s 25
= 1 20819
= 20819 1
+ 42 51
+ 11216 51
= 57454 1
+ 1 18501
spec 22868 17 22870
+ 1 18508
+ 5 18510
= 57459 8
refl 57458
law 57461
subst 57460 18508 18501 18513 57462
+ 11216 1
= 57464 16650
spec 22 17 16692
spec 57465 51 57466
subst 57455 57458 57456 57463 57467
subst 57455 57456 57449 57457 57468
s 42
= 1 57454
+ 42 0
s 57472
+ 11216 0
s 57474
= 57475 208
add0 42
law 57477
refl 57473
law 57479
subst 57476 57472 42 57478 57480
addS 42 0
law 57482
subst 57455 57473 57470 57481 57483
refl 57453
law 57485
subst 57471 57453 57470 57484 57486
= 20819 208
refl 57450
law 57489
subst 57488 25 42 37045 57490
subst 57452 57470 57453 57487 57491
subst 57452 57453 57449 57469 57492
subst 57451 57450 57449 57493 57490
+ 18735 5
= 57495 1
+ 51 150
= 57497 246
refl 18504
law 57499
subst 57498 25 42 37045 57500
= 57262 24807
spec 18533 17 18534
spec 57502 1 57503
subst 57496 18504 57449 57501 57504
= 20818 13
refl 184
law 57507
subst 57506 183 18501 19237 57508
subst 57448 54796 57449 57505 57509
subst 57448 57449 57450 57494 57510
subst 57442 25 5 57447 57511
mp 185 57441 57512
intro 57513
mp 35974 5729 57514
intro 57515
gen 57516
mp 122 5729 57517
intro 57518
dne 57519
intro 57520
gen 57521
gen 57522
mp 191 57440 57523
intro 57524
spec 145 1 5729
+ 128 5
= 57527 18
= 24843 128
= 20673 127
imp 57529 57530
= 50170 8
= 50169 5
imp 57532 57533
all 57534
spec 40 128 5729
spec 57535 17 57536
spec 57531 5 57537
+ 20673 17
= 57539 1
+ 1 11216
+ 148 5
= 1 57542
= 57542 1
+ 21147 5
= 57545 1
+ 5 4702
spec 32 127 16654
+ 17 20673
= 57549 25
refl 16650
law 57551
subst 57550 128 4702 57091 57552
+ 21147 1
+ 17 143
= 57554 57555
spec 11270 127 11271
spec 57556 1 57557
subst 57546 16650 57547 57553 57558
subst 57546 57547 57541 57548 57559
= 57542 13
refl 174
law 57562
subst 57561 150 11216 37314 57563
subst 57544 57464 57541 57560 57564
subst 57543 174 57541 57565 57563
+ 4702 5
+ 16250 17
= 57568 1
+ 1 150
+ 5 148
= 57571 8
refl 57570
law 57573
subst 57572 150 11216 37314 57574
+ 16250 1
= 57576 24810
spec 22 127 16692
spec 57577 5 57578
subst 57569 57570 57541 57575 57579
= 57539 42
refl 57527
law 57582
subst 57581 128 4702 57091 57583
subst 57540 57567 57541 57580 57584
subst 57540 57541 174 57566 57585
subst 57540 174 18 5729 57586
mp 57528 57538 57587
mp 129 57526 57588
intro 57589
mp 147 5729 57590
intro 57591
gen 57592
mp 177 5729 57593
intro 57594
dne 57595
intro 57596
gen 57597
gen 57598
gen 57599
mp 182 57525 57600
intro 57601
= 19890 161
imp 57603 89
all 57604
imp 57605 89
= 20143 2026
imp 57607 89
all 57608
imp 57609 89
+ 5146 1806
+ 2026 57611
= 57612 161
spec 57608 57611 5729
+ 3309 64
+ 20019 57615
= 57616 1975
= 1 15902
refl 505
law 57619
subst 57618 505 142 5729 57620
subst 4229 142 505 57621 12107
* 15902 5
+ 3309 57623
+ 20019 57624
* 15902 1
= 57625 57626
= 1 20673
refl 128
law 57629
subst 57628 128 17 5729 57630
subst 2434 17 128 57631 9069
= 57625 1
+ 5146 1726
+ 36134 57634
+ 64 57635
* 505 128
* 15902 20673
= 1 57638
= 57638 1
* 22311 4702
* 22518 16250
= 57642 1
+ 64 5146
+ 36134 1726
+ 57644 57645
+ 20598 3309
+ 1931 4662
+ 57647 57648
= 57649 1
+ 5146 57645
+ 64 57651
+ 3309 57648
+ 20598 57653
= 57654 20609
+ 3309 52416
+ 1931 20046
= 57656 57657
spec 55186 36134 55187
spec 57658 1726 57659
refl 57652
law 57661
subst 57655 57651 57635 57660 57662
+ 57647 1
= 57664 57113
spec 42319 5146 42320
spec 57665 57645 57666
subst 57650 57652 57636 57663 57667
* 5 4702
* 394 4702
+ 57669 57670
* 17 16250
* 542 16250
+ 57672 57673
= 57674 1
+ 57644 57670
+ 57647 57673
= 57677 57664
= 57673 1
+ 2146 2026
+ 18613 20019
= 57681 1
+ 36134 2026
+ 1931 20019
= 57684 52416
refl 57683
law 57686
subst 57685 2026 1726 41230 57687
+ 1 20019
= 57681 57689
refl 57680
law 57691
subst 57690 2146 36134 41274 57692
subst 57682 57683 57645 57688 57693
* 542 8
+ 18613 2347
= 57695 57696
spec 30460 1 30461
spec 57697 127 57698
subst 57679 57680 57645 57694 57699
refl 57676
law 57701
subst 57678 57670 57645 57700 57702
+ 1 57673
= 57674 57704
= 57672 1
+ 59 5146
+ 69 3309
= 57708 20047
refl 57707
law 57710
subst 57709 59 64 26359 57711
spec 72 127 41856
subst 57706 57707 57644 57712 57713
refl 57671
law 57715
subst 57705 57669 57644 57714 57716
subst 57675 57676 57646 57703 57717
* 22518 1
+ 70 2347
= 57719 57720
spec 18454 394 18455
spec 57721 4702 57722
subst 57643 57671 57646 57718 57723
subst 57643 57646 57636 57668 57724
* 22311 128
* 22518 20673
= 57727 57719
refl 57726
law 57729
subst 57728 128 4702 57091 57730
* 1 20673
= 57638 57732
spec 22887 5 22888
refl 57637
law 57735
subst 57733 505 22311 57734 57736
subst 57640 57726 57641 57731 57737
subst 57640 57641 57636 57725 57738
subst 57639 57637 57636 57739 57736
+ 36134 5146
+ 64 57741
+ 1726 57742
+ 1931 3309
+ 20598 57744
+ 4662 57745
= 57746 1
+ 1726 57741
+ 64 57748
+ 4662 57744
+ 20598 57750
= 57751 20609
= 57750 1
+ 1726 5146
+ 36134 57754
+ 4662 3309
+ 1931 57756
= 57757 52416
+ 4662 1
+ 1 4662
= 57759 57760
spec 15 1726 5729
spec 57761 5146 57762
refl 57755
law 57764
subst 57758 57754 57634 57763 57765
+ 4662 52416
+ 1931 57759
= 57767 57768
+ 25377 8
+ 25377 1
+ 5 57771
= 57770 57772
all 57773
spec 34 1726 5729
spec 57774 36134 57775
spec 57769 5146 57776
subst 57753 57755 57635 57766 57777
refl 57749
law 57779
subst 57752 57748 57635 57778 57780
+ 4662 20609
+ 20598 57759
= 57782 57783
spec 57774 64 57775
spec 57784 57741 57785
subst 57747 57749 57636 57781 57786
* 505 1
+ 5146 57788
+ 1726 57789
+ 4662 57624
= 57791 57759
= 57624 1
+ 64 36134
+ 5146 57794
+ 20598 1931
+ 3309 57796
= 57797 1
+ 5146 36134
+ 64 57799
+ 3309 1931
+ 20598 57801
= 57802 20609
spec 20048 36134 20049
refl 57800
law 57805
subst 57803 57799 57741 57804 57806
spec 57114 36134 57115
subst 57798 57800 57742 57807 57808
= 57624 20046
= 57623 1
* 22311 1
* 22518 5
= 57813 1
+ 59 2146
+ 69 18613
= 57816 1
+ 64 2146
+ 20598 18613
= 57819 20609
refl 57818
law 57821
subst 57820 2146 36134 41274 57822
= 57816 37686
refl 57815
law 57825
subst 57824 59 64 26359 57826
subst 57817 57818 57794 57823 57827
spec 57721 1 57722
subst 57814 57815 57794 57828 57829
= 57623 64
refl 57788
law 57832
subst 57831 505 22311 57734 57833
subst 57811 57812 57794 57830 57834
refl 57789
law 57836
subst 57810 57788 57794 57835 57837
subst 57793 57795 57742 57809 57838
refl 57790
law 57840
subst 57792 57789 57742 57839 57841
+ 1 57624
= 57625 57843
+ 2026 57789
refl 57845
law 57846
subst 57844 2026 1726 41230 57847
subst 57633 57790 57743 57842 57848
subst 57633 57743 57636 57787 57849
subst 57633 57636 57637 57740 57850
subst 57627 128 17 57632 57851
subst 57617 505 142 57622 57852
mp 57613 57614 57853
intro 57854
mp 57610 5729 57855
intro 57856
gen 57857
mp 131 5729 57858
intro 57859
dne 57860
mp 57606 5729 57861
intro 57862
gen 57863
mp 146 5729 57864
intro 57865
dne 57866
intro 57867
intro 57868
gen 57869
gen 57870
gen 57871
gen 57872
mp 173 57602 57873
intro 57874
+ 1231 1
= 57876 148
imp 57877 89
all 57878
imp 57879 89
+ 2029 1
= 57881 1231
imp 57882 89
all 57883
imp 57884 89
+ 1231 8
= 57886 148
spec 57883 8 5729
+ 2029 18
= 57889 4702
= 57889 15903
= 57889 1
+ 5 44895
+ 1 57893
+ 505 128
+ 15902 20673
= 1 57896
= 57896 1
+ 22311 4702
+ 22518 16250
= 57900 1
+ 1 44895
+ 5 57902
spec 32 44895 16654
+ 394 4702
+ 5 57905
+ 542 16250
+ 17 57907
= 57908 25
= 57907 1
+ 1 1231
+ 5 2029
= 57912 8
spec 22887 127 22888
refl 57911
law 57915
subst 57913 1231 44895 57914 57916
spec 39889 1 39890
spec 16673 127 57918
subst 57910 57911 57902 57917 57919
refl 57906
law 57921
subst 57909 57905 57902 57920 57922
spec 22935 4702 22936
subst 57901 57906 57903 57923 57924
subst 57901 57903 57894 57904 57925
+ 22311 128
+ 22518 20673
= 57928 22933
refl 57927
law 57930
subst 57929 128 4702 57091 57931
+ 1 20673
= 57896 57933
refl 57895
law 57935
subst 57934 505 22311 57734 57936
subst 57898 57927 57899 57932 57937
subst 57898 57899 57894 57926 57938
subst 57897 57895 57894 57939 57936
+ 44895 13
+ 142 542
+ 57942 8077
= 57943 1
+ 127 22855
+ 142 22918
= 57946 1
+ 127 22311
+ 1 57948
+ 142 22518
+ 5 57950
= 57951 8
+ 142 25
= 57953 57555
spec 18831 5 18832
spec 57954 394 57955
refl 57949
law 57957
subst 57952 57948 57893 57956 57958
spec 24811 22311 52888
subst 57947 57949 57894 57959 57960
+ 394 13
+ 127 57962
+ 542 8077
+ 142 57964
= 57965 143
= 57964 1
+ 1 505
+ 5 15902
= 57969 8
refl 57968
law 57971
subst 57970 505 22311 57734 57972
spec 16673 5 57918
subst 57967 57968 22855 57973 57974
refl 57963
law 57976
subst 57966 57962 22855 57975 57977
+ 57942 1
+ 142 1084
= 57979 57980
spec 18845 394 18846
spec 57981 13 57982
subst 57944 57963 57945 57978 57983
subst 57944 57945 57894 57961 57984
+ 44895 8
+ 57942 18
= 57987 57979
refl 57986
law 57989
subst 57988 8 13 16705 57990
+ 1 18
= 57889 57992
refl 57886
law 57994
subst 57993 1231 44895 57914 57995
subst 57892 57986 57941 57991 57996
subst 57892 57941 57894 57985 57997
subst 57892 57894 57895 57940 57998
subst 57891 128 17 57632 57999
subst 57890 505 142 57622 58000
mp 57887 57888 58001
intro 58002
mp 57885 5729 58003
intro 58004
gen 58005
mp 131 5729 58006
intro 58007
dne 58008
mp 57880 5729 58009
intro 58010
gen 58011
mp 146 5729 58012
intro 58013
dne 58014
intro 58015
intro 58016
gen 58017
gen 58018
gen 58019
gen 58020
mp 160 57875 58021
intro 58022
= 24809 17
spec 19621 8 5729
+ 394 18
= 58026 1
= 58026 13
= 1 50169
subst 58029 20673 127 5729 50282
subst 3804 127 20673 58030 9735
+ 1 16250
+ 50169 5
= 1 58033
= 58033 1
+ 16244 5
= 58036 1
+ 5 16578
spec 32 142 16654
+ 17 505
= 58040 25
spec 15947 1 15948
refl 24810
law 58043
subst 58041 143 16578 58042 58044
spec 16683 1 16684
subst 58037 24810 58038 58045 58046
subst 58037 58038 58032 58039 58047
= 58033 13
spec 15947 5 15948
refl 24843
law 58051
subst 58049 20673 16250 58050 58052
subst 58035 57576 58032 58048 58053
subst 58034 24843 58032 58054 58052
+ 142 13
+ 394 8077
= 58057 1
+ 5 50169
= 58059 8
refl 57933
law 58061
subst 58060 20673 16250 58050 58062
spec 16670 5 16676
subst 58058 57933 58032 58063 58064
= 58026 2199
refl 24809
law 58067
subst 58066 8 13 16705 58068
subst 58027 58056 58032 58065 58069
subst 58027 58032 24843 58055 58070
subst 58028 20673 127 58031 58071
subst 58027 128 17 57632 58072
mp 58024 58025 58073
intro 58074
mp 19623 5729 58075
intro 58076
gen 58077
mp 131 5729 58078
intro 58079
dne 58080
mp 2184 5729 58081
intro 58082
gen 58083
mp 131 5729 58084
intro 58085
dne 58086
intro 58087
intro 58088
gen 58089
gen 58090
gen 58091
mp 141 58023 58092
intro 58093
= 18295 1
spec 121 0 5729
= 19176 1
subst 58097 5 1 5729 19180
mp 58095 58096 58098
intro 58099
intro 58100
gen 58101
gen 58102
mp 126 58094 58103
intro 58104
= 4774 208
spec 115 51 5729
= 1 6
subst 58108 208 246 18309 57380
subst 18292 246 208 58109 18289
mp 58106 58107 58110
intro 58111
gen 58112
mp 118 58105 58113
intro 58114
spec 110 1 5729
mp 3 58116 6704
intro 58117
gen 58118
mp 113 58115 58119
intro 58120
= 18293 1
spec 105 0 5729
mp 58122 58123 18299
intro 58124
gen 58125
mp 108 58121 58126
intro 58127
= 32413 0
spec 100 0 5729
mul0 1
law 58131
mp 58129 58130 58132
intro 58133
gen 58134
mp 103 58128 58135
intro 58136
spec 95 1 5729
mp 56 58138 25321
intro 58139
gen 58140
mp 98 58137 58141
intro 58142
spec 90 51 5729
mp 53 58144 30131
intro 58145
gen 58146
mp 93 58143 58147
intro 58148
* 69 208
* 17 236
= 58150 58151
imp 84 58152
all 58153
* 5 32413
= 2516 58155
ind 84
= 22140 70
= 1 36212
refl 32413
law 58160
subst 58159 32413 0 58132 58161
refl 36212
law 58163
subst 58158 0 32413 58162 58164
= 1 22140
mul0 5
law 58167
subst 58166 36212 0 58168 58164
subst 9620 36212 58155 58165 58169
mul0 59
law 58171
subst 32452 0 58155 58170 58172
mp 58156 58157 58173
* 378 6
= 58175 1
+ 82 69
+ 3966 378
= 58178 1
+ 83 69
+ 55387 378
= 58181 1
+ 59 5
* 17 58183
+ 69 17
* 127 58185
= 58186 268
= 1 5050
mulS 5 1
law 58189
refl 236
law 58191
subst 58188 236 58183 58190 58192
refl 58184
law 58194
subst 58187 58183 236 58193 58195
= 1 58186
* 127 2962
+ 55387 268
= 58198 58199
spec 20730 59 20731
spec 58200 5 58201
subst 58197 58184 58180 58202 58195
subst 58182 58184 58151 58196 58203
= 58178 20717
refl 58177
law 58206
subst 58205 82 83 5729 58207
subst 58179 58180 58151 58204 58208
mulS 69 1
law 58210
subst 58176 58177 58151 58209 58211
intro 58212
gen 58213
mp 58154 58174 58214
gen 58215
gen 58216
mp 87 58149 58217
intro 58218
* 3499 5
= 58220 1
* 1 18
* 5 3499
= 58223 1
+ 2220 64
+ 5146 20598
= 58226 1
+ 70 64
+ 163 20598
= 58229 5001
spec 66 1 5729
spec 65 5 58231
refl 58228
law 58233
subst 58230 64 59 58232 58234
= 58226 20599
spec 65 17 58231
refl 58225
law 58238
subst 58236 2220 70 58237 58239
subst 58227 58228 77 58235 58240
* 5 128
+ 5146 59
= 58242 58243
spec 73 17 52576
spec 58244 5 58245
subst 58224 58225 77 58241 58246
* 3499 1
* 1 3499
= 58248 58249
spec 66 18 5729
spec 58250 1 58251
subst 58221 58222 77 58247 58252
gen 58253
gen 58254
gen 58255
mp 81 58219 58256
intro 58257
* 17 57188
+ 69 235
= 58259 58260
imp 72 58261
all 58262
* 5 18293
+ 59 36212
= 58264 58265
ind 72
* 17 18295
= 58268 1
= 69 1
+ 59 0
+ 69 0
= 58272 2962
refl 58271
law 58274
subst 58273 0 36212 58169 58275
= 1 58272
add0 59
law 58278
subst 58277 58271 59 58279 58275
subst 58270 58271 58265 58276 58280
= 58268 70
refl 58264
law 58283
subst 58282 18293 1 18299 58284
subst 58269 59 58265 58281 58285
mp 58266 58267 58286
* 127 57202
= 58288 1
* 17 9
* 127 18206
= 58291 1
+ 68 17
* 127 18
+ 58294 127
= 58295 1
+ 71 17
+ 378 163
+ 58298 127
= 58299 1
+ 70 17
+ 69 58301
+ 378 20124
= 58303 3155
mulS 17 1
law 58305
subst 56951 235 58301 58306 56953
refl 58302
law 58308
subst 58304 58301 235 58307 58309
+ 58298 1
+ 378 5001
= 58311 58312
+ 27804 1
+ 3186 8
= 58314 58315
all 58316
spec 23 69 5729
spec 58317 70 58318
spec 58313 17 58319
subst 58300 58302 58260 58310 58320
= 58295 4702
refl 58293
law 58323
subst 58322 68 71 5729 58324
subst 58296 58297 58260 58321 58325
mulS 17 8
law 58327
subst 58292 58293 58260 58326 58328
= 58288 268
refl 58259
law 58331
subst 58330 57188 9 57205 58332
subst 58289 58290 58260 58329 58333
intro 58334
gen 58335
mp 58263 58287 58336
gen 58337
gen 58338
mp 75 58258 58339
intro 58340
= 236 56236
imp 65 58342
all 58343
= 32413 48
ind 65
= 36212 1
subst 50099 48 0 50098 50101
subst 58347 0 48 58348 58132
mp 58345 58346 58349
= 5050 1
= 58185 1
+ 64 5
= 1 49636
spec 62 1 5729
spec 61 5 58355
refl 56236
law 58357
subst 58354 56236 58353 58356 58358
= 58185 42
refl 58183
law 58361
subst 58360 59 64 5729 58362
subst 58352 58353 56236 58359 58363
subst 58351 58183 56236 58364 58190
intro 58365
gen 58366
mp 58344 58350 58367
gen 58368
mp 67 58341 58369
intro 58370
* 6 208
+ 236 208
= 58372 58373
imp 61 58374
all 58375
+ 32413 0
= 56354 58377
ind 61
= 56358 1
+ 36212 0
= 1 58381
add0 32413
law 58383
refl 58377
law 58385
subst 58382 58377 32413 58384 58386
subst 9620 32413 58377 58387 58162
subst 58380 0 58377 58388 56362
mp 58378 58379 58389
* 183 6
= 58391 1
+ 812 183
= 58393 1
+ 60 6
+ 69 5
+ 58396 183
= 58397 1
+ 60 5
s 58399
+ 58396 17
s 58401
= 58402 1
+ 58183 1
s 58404
+ 58185 5
s 58406
= 58407 1
+ 58183 208
+ 58185 6
= 58410 57403
refl 58409
law 58412
subst 58411 58183 236 58193 58413
= 1 58410
addS 58183 1
law 58416
subst 58415 58409 58405 58417 58413
subst 58408 58409 58373 58414 58418
= 58402 208
+ 58396 1
+ 2962 5
= 58421 58422
+ 475 1
+ 3155 5
= 58424 58425
all 58426
spec 29 59 5729
spec 58427 1 58428
spec 58423 5 58429
refl 58400
law 58431
subst 58420 58399 58404 58430 58432
subst 58403 58405 58373 58419 58433
addS 60 5
law 58435
subst 58398 58400 58373 58434 58436
= 58393 22032
subst 58438 58 60 5729 56476
subst 58394 58395 58373 58437 58439
mulS 6 1
law 58441
subst 58392 56474 58373 58440 58442
intro 58443
gen 58444
mp 58376 58390 58445
gen 58446
mp 63 58371 58447
intro 58448
* 51 208
= 58450 208
imp 56 58451
all 58452
* 51 0
= 58454 0
ind 56
mul0 51
law 58457
mp 58455 58456 58458
* 51 6
= 58460 1
+ 55 51
+ 793 51
= 58463 1
+ 55 0
s 58465
+ 793 0
s 58467
= 58468 1
subst 46267 55 1 5729 46269
= 58468 208
add0 55
law 58472
refl 58466
law 58474
subst 58471 58465 55 58473 58475
subst 58469 46258 208 58470 58476
addS 55 0
law 58478
subst 58464 58466 208 58477 58479
mulS 51 1
law 58481
subst 58461 58462 208 58480 58482
intro 58483
gen 58484
mp 58453 58459 58485
mp 57 58449 58486
intro 58487
= 48139 1
+ 32413 1
+ 36212 5
= 58491 1
= 58491 13
refl 58490
law 58494
subst 58493 32413 0 58132 58495
subst 58492 2 1 6704 58496
mulS 1 0
law 58498
subst 58489 58490 1 58497 58499
gen 58500
mp 54 58488 58501
intro 58502
* 0 208
= 58504 0
imp 49 58505
all 58506
* 0 0
= 58508 0
ind 49
mul0 0
law 58511
mp 58509 58510 58512
* 0 6
= 58514 1
+ 48 0
+ 35696 0
= 58517 1
add0 48
law 58519
subst 58518 48 0 5729 58520
mulS 0 1
law 58522
subst 58515 58516 0 58521 58523
intro 58524
gen 58525
mp 58507 58513 58526
mp 50 58503 58527
intro 58528
= 128 25
imp 58530 26887
= 143 8
imp 58532 35759
all 58533
spec 40 17 5729
spec 58534 5 58535
spec 58531 1 58536
= 150 1
spec 14 5 18288
subst 11217 13 8 58539 5729
subst 58538 42 8 58540 37045
mp 36 58537 58541
intro 58542
gen 58543
gen 58544
gen 58545
mp 47 58529 58546
intro 58547
+ 17 208
= 58549 57188
imp 58550 37
imp 38 58551
all 58552
= 18295 18293
imp 58554 119
ind 38
subst 58097 18293 1 18299 5729
subst 3201 18295 1 58557 57418
intro 58558
mp 58555 58556 58559
= 57450 9
inj 25 8
law 58562
+ 127 6
= 58564 1
subst 58565 57188 9 57205 5729
= 1 58564
addS 17 1
law 58568
refl 58549
law 58570
subst 58567 58549 57450 58569 58571
subst 57452 58549 9 58566 58572
mp 58561 58563 58573
mp 36 5729 58574
intro 58575
intro 58576
gen 58577
mp 58553 58560 58578
gen 58579
gen 58580
mp 41 58548 58581
intro 58582
+ 127 18
= 58584 1
+ 3499 5
= 58586 1
spec 18519 1 18520
= 58586 13
refl 19
law 58590
subst 58589 18 8077 11255 58591
subst 58587 16690 31 58588 58592
= 1 58586
= 13554 53129
spec 24845 5 24846
spec 58595 1 58596
subst 58594 19 20 58597 58591
subst 58585 19 31 58593 58598
gen 58599
gen 58600
gen 58601
mp 35 58583 58602
intro 58603
+ 17 13
+ 150 17
= 1 58606
spec 24845 1 24846
spec 11269 5 58608
refl 26
law 58610
subst 58607 26 58605 58609 58611
= 58584 128
refl 20
law 58614
subst 58613 8 13 16705 58615
subst 58585 58605 26 58612 58616
subst 58587 20 26 58617 58597
gen 58618
gen 58619
gen 58620
mp 30 58604 58621
intro 58622
+ 18 208
+ 17 57188
= 58624 58625
imp 21 58626
all 58627
+ 8 0
+ 5 18293
= 58629 58630
ind 21
+ 18 0
= 58633 1
= 18 25
subst 58635 1 18293 22096 6707
add0 8
law 58637
subst 58634 8 58630 58636 58638
mp 58631 58632 58639
+ 3499 6
= 58641 1
s 19
s 58586
= 58644 1
s 20
s 58584
= 58647 1
+ 17 9
+ 127 18206
= 58650 128
refl 58649
law 58652
subst 58651 9 57188 57208 58653
= 1 58650
addS 17 8
law 58656
subst 58655 58649 58646 58657 58653
subst 58648 58649 58625 58654 58658
= 58644 208
refl 58643
law 58661
subst 58660 19 20 5729 58662
subst 58645 58646 58625 58659 58663
addS 18 1
law 58665
subst 58642 58643 58625 58664 58666
intro 58667
gen 58668
mp 58628 58640 58669
gen 58670
gen 58671
mp 24 58623 58672
intro 58673
= 57188 54780
imp 14 58675
all 58676
= 18293 2
ind 14
= 1 11148
refl 2
law 58681
subst 58680 2 1 6704 58682
subst 58095 1 2 58683 18299
mp 58678 58679 58684
s 13
= 1 54783
spec 11 1 5729
spec 10 5 58688
subst 58687 54780 58686 58689 54812
= 18206 208
refl 9
law 58692
subst 58691 8 13 5729 58693
subst 57201 58686 54780 58690 58694
subst 57414 9 54780 58695 57205
intro 58696
gen 58697
mp 58677 58685 58698
gen 58699
mp 16 58674 58700
intro 58701
+ 6 208
s 57188
= 58703 58704
imp 10 58705
all 58706
+ 208 0
= 58708 18294
ind 10
+ 6 0
= 58711 1
subst 57361 1 18293 22096 57380
add0 208
law 58714
subst 58712 208 18294 58713 58715
mp 58709 58710 58716
+ 183 6
= 58718 1
s 7
s 54786
= 58721 1
s 9
= 18242 208
refl 58723
law 58725
subst 58724 9 57188 57208 58726
= 58721 208
refl 58720
law 58729
subst 58728 7 9 5729 58730
subst 58722 58723 58704 58727 58731
addS 6 1
law 58733
subst 58719 58720 58704 58732 58734
intro 58735
gen 58736
mp 58707 58717 58737
gen 58738
mp 12 58702 58739
intro 58740
+ 0 208
= 58742 208
imp 3 58743
all 58744
= 15958 0
ind 3
mp 58746 58747 15961
+ 0 6
= 58749 1
s 2
s 11148
= 58752 208
refl 58751
law 58754
subst 58753 2 1 5729 58755
addS 0 1
law 58757
subst 58750 58751 208 58756 58758
intro 58759
gen 58760
mp 58745 58748 58761
mp 4 58741 58762"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 11
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 12
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 11
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 7
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 9
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 7
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 3
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 1
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 14
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 6
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 2
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 9
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 1
theorem result26 : part26.passed := by decide +kernel
noncomputable def part27 := take Peanis.Theory.pa part26.rest 1
theorem result27 : part27.passed := by decide +kernel
noncomputable def part28 := take Peanis.Theory.pa part27.rest 2
theorem result28 : part28.passed := by decide +kernel
noncomputable def part29 := take Peanis.Theory.pa part28.rest 1
theorem result29 : part29.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part29.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 11 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 12 result13
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 11 result16
    (link Peanis.Theory.pa target part16.rest 7 result17
    (link Peanis.Theory.pa target part17.rest 9 result18
    (link Peanis.Theory.pa target part18.rest 7 result19
    (link Peanis.Theory.pa target part19.rest 3 result20
    (link Peanis.Theory.pa target part20.rest 1 result21
    (link Peanis.Theory.pa target part21.rest 14 result22
    (link Peanis.Theory.pa target part22.rest 6 result23
    (link Peanis.Theory.pa target part23.rest 2 result24
    (link Peanis.Theory.pa target part24.rest 9 result25
    (link Peanis.Theory.pa target part25.rest 1 result26
    (link Peanis.Theory.pa target part26.rest 1 result27
    (link Peanis.Theory.pa target part27.rest 2 result28
    (link Peanis.Theory.pa target part28.rest 1 result29 bodyOk))))))))))))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n3) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n3 + n5) = n2) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → ((((n3 = 0) → False) → (((n3 = n2) → False) → False)) → False)) → ((((((n3 = 0) → False) → (((n3 = n2) → False) → False)) → False) → ((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False)) → False)) → False))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = n3)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n3 + n5) = n2)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n3 + n5) = n2) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (((∃ n5 : Nat, ((n0 * n5) = n4)) → (((n3 = 0) → False) ∧ ((n3 = n2) → False))) ∧ ((((n3 = 0) → False) ∧ ((n3 = n2) → False)) → (∃ n5 : Nat, ((n0 * n5) = n4))))))))))))) :=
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
