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
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
s 1
+ 48 2
= 49 12
imp 50 8
all 51
imp 52 8
* 4 2
= 54 31
imp 55 8
all 56
imp 57 8
= 2 1
imp 59 8
= 2 12
imp 60 61
imp 58 62
all 63
imp 64 8
imp 53 65
imp 66 8
s 29
+ 68 2
s 22
* 70 31
s 71
= 69 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 29
= 38 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
imp 67 85
imp 67 8
= 30 72
imp 88 8
all 89
imp 90 8
+ 77 4
= 38 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 91 97
imp 98 8
imp 87 99
imp 100 8
imp 86 101
imp 102 8
imp 47 103
imp 28 104
all 105
all 106
s 31
+ 108 2
s 38
* 110 4
s 111
= 109 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 31
= 12 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
imp 125 8
imp 107 126
imp 127 8
imp 128 8
imp 21 129
imp 130 8
imp 131 8
all 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 61
all 138
imp 139 8
all 140
imp 141 8
all 142"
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
+ 51 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 184 0
imp 247 89
all 248
imp 249 89
* 183 127
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 142 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
s 51
+ 266 1
= 267 17
imp 268 89
all 269
imp 270 89
= 59 127
imp 272 89
all 273
imp 274 89
= 1 51
imp 276 89
= 1 17
imp 277 278
imp 275 279
all 280
imp 281 89
imp 271 282
imp 283 89
s 6
+ 285 1
s 183
* 287 127
s 288
= 286 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 6
= 142 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
imp 284 302
imp 284 89
= 7 289
imp 305 89
all 306
imp 307 89
+ 294 5
= 142 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 304 316
imp 317 89
imp 303 318
imp 319 89
imp 265 320
imp 250 321
all 322
all 323
imp 246 89
imp 324 325
imp 326 89
imp 327 89
imp 246 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
= 267 233
imp 337 89
all 338
imp 339 89
+ 238 51
= 17 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
* 183 5
s 349
+ 350 1
= 351 289
imp 352 89
all 353
imp 354 89
+ 294 349
= 142 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 265 363
imp 250 364
all 365
all 366
imp 348 89
imp 367 368
imp 369 89
imp 370 89
imp 348 371
imp 372 89
imp 373 89
all 374
imp 375 89
imp 376 89
all 377
imp 378 89
= 231 6
imp 380 89
all 381
imp 382 89
all 383
= 231 17
imp 385 89
all 386
imp 387 89
= 231 5
imp 389 89
all 390
imp 391 89
= 231 69
imp 393 89
all 394
imp 395 89
imp 392 396
imp 388 397
all 398
all 399
* 127 1
= 401 17
imp 402 89
all 403
imp 404 89
= 401 69
imp 406 89
all 407
imp 408 89
imp 405 409
all 410
all 411
all 412
imp 188 123
all 414
all 415
= 25 69
imp 417 89
all 418
imp 419 89
imp 392 420
all 421
all 422
= 8 127
imp 424 89
all 425
imp 426 89
= 59 17
imp 428 89
all 429
imp 430 89
imp 427 431
imp 392 432
all 433
imp 136 89
imp 434 435
imp 436 89
imp 437 89
imp 392 438
imp 439 89
imp 440 89
all 441
imp 442 89
all 443
all 444
s 127
= 7 446
imp 447 89
all 448
imp 449 89
* 446 1
+ 451 5
= 452 17
imp 453 89
all 454
imp 455 89
imp 456 89
imp 450 457
imp 458 89
imp 459 89
all 460
imp 461 89
all 462
all 463
* 252 1
+ 465 5
= 466 142
imp 467 89
all 468
imp 469 89
imp 470 89
imp 256 471
imp 472 89
imp 473 265
all 474
all 475
all 476
all 477
imp 265 89
all 479
imp 480 89
all 481
all 482
all 483
imp 392 212
all 485
* 5 5
* 5 487
s 488
= 58 489
imp 490 89
all 491
imp 492 89
imp 392 493
all 494
* 127 17
* 496 59
* 163 70
= 497 498
all 499
all 500
all 501
all 502
= 231 142
imp 504 89
all 505
imp 506 89
= 8 142
imp 508 89
all 509
imp 510 89
v n5
= 59 512
imp 513 89
all 514
imp 515 89
imp 511 516
imp 392 517
all 518
= 25 127
imp 520 89
all 521
imp 522 89
= 7 17
imp 524 89
all 525
imp 526 89
* 183 512
s 528
* 529 5
* 446 512
s 531
* 532 1
s 533
= 530 534
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 527 541
imp 523 542
imp 519 543
imp 507 544
all 545
all 546
all 547
all 548
s 70
* 5 550
+ 551 1
* 17 552
s 553
s 69
* 555 550
= 554 556
all 557
all 558
all 559
imp 219 275
imp 392 561
all 562
= 7 127
imp 564 89
all 565
imp 566 89
* 6 142
s 568
* 569 1
* 446 142
s 571
* 572 17
s 573
= 570 574
imp 575 89
all 576
imp 577 89
imp 567 578
all 579
imp 580 89
all 581
imp 582 89
imp 563 583
imp 388 584
all 585
all 586
s 451
+ 496 5
* 588 589
+ 17 590
* 1 589
+ 592 17
* 593 446
+ 594 5
= 591 595
all 596
all 597
all 598
all 599
= 184 572
imp 601 89
all 602
imp 603 89
* 1 572
+ 605 17
= 512 606
imp 607 89
all 608
imp 609 89
imp 610 89
imp 604 611
imp 612 89
* 572 1
= 614 5
imp 615 89
all 616
imp 617 89
+ 512 5
= 619 606
imp 620 89
all 621
imp 622 89
imp 623 89
imp 604 624
imp 625 89
imp 618 626
imp 613 627
all 628
all 629
all 630
all 631
all 632
= 231 127
imp 634 89
all 635
imp 636 89
= 59 142
imp 638 89
all 639
imp 640 89
imp 427 641
imp 392 642
all 643
= 5 606
imp 645 89
all 646
imp 647 89
imp 648 89
imp 604 649
imp 650 89
= 184 512
imp 652 89
all 653
imp 654 89
v n6
* 183 656
s 657
= 7 658
imp 659 89
all 660
imp 661 89
v n7
* 1 658
+ 664 5
= 663 665
imp 666 89
all 667
imp 668 89
imp 669 89
imp 662 670
imp 671 89
= 127 665
imp 673 89
all 674
imp 675 89
imp 676 89
imp 662 677
imp 678 89
imp 672 679
imp 655 680
all 681
all 682
imp 683 89
imp 651 684
imp 685 89
imp 686 89
all 687
imp 688 89
imp 427 689
imp 644 690
imp 637 691
all 692
all 693
all 694
all 695
imp 265 511
all 697
all 698
all 699
all 700
imp 215 527
all 702
all 703
s 142
+ 705 1
s 512
= 706 707
imp 708 89
all 709
imp 710 89
* 705 5
+ 712 127
= 713 512
* 705 1
+ 715 17
= 716 512
imp 717 219
imp 714 718
imp 711 719
all 720
all 721
all 722
all 723
all 724
all 725
= 184 446
imp 727 89
all 728
imp 729 89
+ 451 17
= 731 142
imp 732 89
all 733
imp 734 89
imp 735 89
imp 730 736
imp 737 89
= 452 142
imp 739 89
all 740
imp 741 89
imp 742 89
imp 450 743
imp 744 89
imp 745 119
imp 738 746
all 747
all 748
all 749
all 750
imp 265 473
all 752
all 753
all 754
all 755
= 7 572
imp 757 89
all 758
imp 759 89
+ 605 5
= 512 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 760 766
imp 767 89
imp 768 119
imp 613 769
all 770
all 771
all 772
all 773
all 774
= 143 5
imp 776 89
all 777
imp 778 89
* 183 142
s 780
= 7 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 5
= 127 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
imp 672 794
imp 655 795
all 796
all 797
imp 798 89
all 799
imp 800 89
imp 779 801
imp 434 802
imp 392 803
all 804
all 805
all 806
all 807
+ 446 1
s 712
= 809 810
imp 811 89
all 812
imp 813 89
* 1 810
+ 815 127
= 17 816
imp 817 89
all 818
imp 819 89
imp 820 89
imp 814 821
imp 822 89
= 184 656
imp 824 89
all 825
imp 826 89
* 183 663
s 828
= 7 829
imp 830 89
all 831
imp 832 89
v n8
* 1 829
+ 835 5
= 834 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 833 841
imp 842 89
imp 843 265
imp 827 844
all 845
all 846
imp 847 89
imp 823 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 853 89
all 854
imp 855 89
all 856
all 857
all 858
all 859
* 183 834
s 861
= 7 862
imp 863 89
all 864
imp 865 89
v n9
* 1 862
+ 868 5
= 867 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 866 874
imp 875 89
imp 876 672
imp 655 877
all 878
all 879
= 184 127
imp 881 89
all 882
imp 883 89
= 512 787
imp 885 89
all 886
imp 887 89
imp 888 89
imp 785 889
imp 890 89
imp 891 672
imp 884 892
imp 880 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900
imp 827 364
all 902
all 903
imp 823 89
imp 904 905
imp 906 89
imp 907 89
imp 348 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
s 656
= 184 917
imp 918 89
all 919
imp 920 89
imp 921 364
all 922
all 923
* 705 127
s 925
+ 926 1
s 705
* 928 5
s 929
= 927 930
imp 931 89
all 932
imp 933 89
* 1 930
+ 935 925
= 17 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 934 941
imp 942 89
imp 943 89
imp 924 944
imp 945 89
imp 946 89
imp 348 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 916 955
all 956
all 957
imp 916 89
all 959
imp 960 89
all 961
= 267 5
imp 963 89
all 964
imp 965 89
= 1 5
imp 277 967
imp 431 968
all 969
imp 970 89
imp 966 971
imp 972 89
imp 973 89
imp 967 89
imp 975 89
imp 277 976
imp 977 89
imp 978 89
imp 431 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 974 984
imp 966 985
all 986
= 48 5
imp 988 89
all 989
imp 990 89
imp 991 206
all 992
= 70 5
imp 994 89
all 995
imp 996 89
= 5 0
imp 998 89
imp 207 999
imp 997 1000
all 1001
all 1002
imp 207 123
imp 997 1004
all 1005
all 1006
imp 527 89
imp 966 1008
imp 1009 89
imp 1010 89
imp 431 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 974 1016
imp 966 1017
all 1018
= 401 5
imp 1020 89
all 1021
imp 1022 89
imp 997 1023
imp 405 1024
all 1025
all 1026
all 1027
* 0 0
+ 1029 1
= 1030 0
imp 1031 89
all 1032
imp 1033 89
* 51 51
= 231 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1034 1040
imp 1041 89
imp 201 89
imp 1043 219
all 1044
all 1045
s 487
+ 1047 1
* 6 6
= 1048 1049
imp 1050 89
all 1051
imp 1052 89
all 1053
+ 487 1
= 1055 487
imp 1056 89
all 1057
imp 1058 89
imp 1053 89
imp 1059 1060
imp 1061 89
all 1062
= 1055 17
imp 1064 89
all 1065
imp 1066 89
= 184 1049
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1067 1072
imp 1073 89
= 1055 446
imp 1075 89
all 1076
imp 1077 89
s 446
+ 1079 1
= 1080 1049
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1074 1090
all 1091
all 1092
imp 1074 89
all 1094
imp 1095 89
all 1096
= 5 51
imp 1098 89
imp 202 974
imp 1099 1100
imp 997 1101
all 1102
all 1103
imp 201 974
imp 271 1105
imp 997 1106
all 1107
all 1108
= 706 127
imp 1110 89
all 1111
imp 1112 89
s 161
+ 1114 1
= 1115 163
imp 1116 89
all 1117
imp 1118 89
imp 123 1119
imp 388 1120
imp 1113 1121
all 1122
all 1123
all 1124
all 1125
= 7 487
imp 1127 89
all 1128
imp 1129 89
imp 966 1130
all 1131
imp 1074 527
imp 271 1133
all 1134
all 1135
all 1133
imp 966 1137
all 1138
* 17 17
+ 1140 1
= 1141 127
imp 1142 89
all 1143
imp 1144 89
= 1055 127
imp 1146 89
all 1147
imp 1148 89
= 809 1049
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1149 1154
imp 1155 89
imp 1156 123
imp 1145 1157
all 1158
all 1159
all 1160
all 1157
imp 431 89
imp 1162 1163
imp 966 1164
all 1165
imp 1166 89
imp 966 1167
imp 1168 89
imp 973 1169
imp 1169 973
imp 1171 89
imp 1170 1172
imp 1173 89
all 1174
imp 275 89
imp 219 1176
imp 966 1177
all 1178
imp 1179 284
imp 1071 1180
imp 271 1181
all 1182
all 1183
= 267 266
imp 1185 89
all 1186
imp 1187 89
= 59 266
imp 1189 89
all 1190
imp 1191 89
= 1 266
imp 277 1193
imp 1192 1194
all 1195
imp 1196 89
imp 1188 1197
imp 1198 89
imp 973 1163
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 277 1204
all 1205
= 809 233
imp 1207 89
all 1208
imp 1209 89
+ 238 127
= 17 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1210 1216
imp 1217 89
imp 1218 89
imp 367 1219
imp 1220 89
imp 1221 89
imp 348 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 276
all 1231
= 809 930
imp 1233 89
all 1234
imp 1235 89
+ 935 127
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1236 1242
imp 1243 89
imp 1244 89
imp 924 1245
imp 1246 89
imp 1247 89
imp 348 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
= 184 663
imp 1257 89
all 1258
imp 1259 89
imp 1260 364
all 1261
all 1262
* 707 5
s 1264
= 809 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 127
= 17 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
imp 1278 89
imp 1263 1279
imp 1280 89
imp 1281 89
imp 348 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
* 183 1
= 5 1291
imp 1292 89
imp 1290 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1256 1298
all 1299
all 1300
imp 916 392
all 1302
all 1303
imp 431 119
imp 997 1305
all 1306
all 1307
= 59 51
imp 1309 89
all 1310
imp 1311 89
imp 1312 276
all 1313
imp 1312 89
imp 973 1315
all 1316
= 8 0
imp 1318 89
all 1319
imp 1320 89
imp 1321 206
all 1322
= 401 18
imp 1324 89
all 1325
imp 1326 89
imp 1327 1023
imp 405 1328
all 1329
all 1330
all 1331
imp 916 997
imp 388 1333
all 1334
all 1335
imp 119 997
all 1337
all 1338
= 706 1265
imp 1340 89
all 1341
imp 1342 89
+ 1270 142
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1263 1352
imp 1353 89
imp 1354 89
imp 348 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1290 119
imp 1363 1364
all 1365
all 1366
all 1367
+ 834 656
= 184 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 364
all 1374
all 1375
+ 656 142
s 1377
* 1378 5
s 1379
= 809 1380
imp 1381 89
all 1382
imp 1383 89
* 1 1380
+ 1385 127
= 17 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1384 1391
imp 1392 89
imp 1393 89
imp 1376 1394
imp 1395 89
imp 1396 89
imp 348 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 1023
all 1406
all 1407
imp 916 1408
all 1409
all 1410
= 184 834
imp 1412 89
all 1413
imp 1414 89
imp 1415 364
all 1416
all 1417
* 917 5
s 1419
= 706 1420
imp 1421 89
all 1422
imp 1423 89
* 1 1420
+ 1425 142
= 17 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1424 1431
imp 1432 89
imp 1433 89
imp 1418 1434
imp 1435 89
imp 1436 89
imp 348 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1290 997
imp 1445 1446
all 1447
all 1448
imp 123 1449
all 1450
all 1451
imp 916 1023
all 1453
imp 123 1454
imp 388 1455
all 1456
all 1457
imp 123 974
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
all 1463
imp 827 321
all 1465
all 1466
imp 1467 905
imp 1468 89
imp 1469 89
imp 246 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 921 321
all 1479
all 1480
imp 1481 1245
imp 1482 89
imp 1483 89
imp 246 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 304 1492
imp 1478 1493
all 1494
all 1495
= 1080 930
imp 1497 89
all 1498
imp 1499 89
+ 935 446
= 17 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1500 1506
imp 1507 89
imp 1508 89
imp 1481 1509
imp 1510 89
imp 1511 89
imp 246 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 284 1520
imp 1478 1521
all 1522
all 1523
imp 1478 89
all 1525
imp 1526 89
all 1527
imp 324 1219
imp 1529 89
imp 1530 89
imp 246 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 206
all 1540
imp 1260 321
all 1542
all 1543
imp 1544 1279
imp 1545 89
imp 1546 89
imp 246 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
= 267 127
imp 1556 89
all 1557
imp 1558 89
= 1 127
imp 277 1560
imp 641 1561
all 1562
imp 1563 89
imp 1559 1564
imp 1565 89
imp 1566 209
imp 1566 89
imp 1568 119
imp 1569 89
imp 1567 1570
imp 1571 89
imp 1572 89
imp 1555 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1492 1578
all 1579
all 1580
imp 1544 1352
imp 1582 89
imp 1583 89
imp 246 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1555 119
imp 1592 1593
all 1594
all 1595
all 1596
s 663
= 184 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 321
all 1603
all 1604
s 707
* 1606 5
s 1607
= 809 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 127
= 17 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
imp 1621 89
imp 1605 1622
imp 1623 89
imp 1624 89
imp 246 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
= 1 6
imp 1566 1634
imp 1568 967
imp 1636 89
imp 1635 1637
imp 1638 89
imp 1633 1639
imp 1592 1640
all 1641
all 1642
all 1643
imp 655 321
all 1645
all 1646
* 446 5
s 1648
= 706 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 142
= 17 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
imp 1662 89
imp 1647 1663
imp 1664 89
imp 1665 89
imp 246 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 511 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 219 1680
imp 1592 1681
all 1682
all 1683
all 1684
imp 1633 123
imp 1592 1686
all 1687
all 1688
all 1689
imp 1415 321
all 1691
all 1692
imp 1693 1434
imp 1694 89
imp 1695 89
imp 246 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
+ 834 663
= 184 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 321
all 1710
all 1711
+ 656 512
s 1713
* 1714 5
s 1715
= 809 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 127
= 17 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
imp 1729 89
imp 1712 1730
imp 1731 89
imp 1732 89
imp 246 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 123
imp 1704 1742
all 1743
all 1744
all 1745
all 1746
imp 1555 123
imp 1704 1748
all 1749
all 1750
imp 123 1751
all 1752
all 1753
all 1675
imp 1755 89
all 1756
hyp
spec 1756 1 1758
imp 1478 1560
all 1760
imp 1761 89
all 1762
imp 1763 89
imp 1478 278
all 1765
spec 1762 1 1758
+ 707 1
= 1768 810
imp 1769 89
all 1770
imp 1771 89
+ 815 512
= 17 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1772 1778
imp 1779 89
imp 1780 89
imp 1467 1781
imp 1782 89
imp 1783 89
imp 246 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
= 809 1420
imp 1793 89
all 1794
imp 1795 89
+ 1425 127
= 17 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1796 1802
imp 1803 89
imp 1804 89
imp 1693 1805
imp 1806 89
imp 1807 89
imp 246 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 119
imp 1704 1817
all 1818
spec 1596 5 1758
spec 1819 1 1820
spec 1594 17 1821
mp 1478 1822 1758
mp 1792 1823 1758
intro 1824
gen 1825
mp 1766 1767 1826
intro 1827
mp 1764 1758 1828
intro 1829
gen 1830
mp 1755 1759 1831
intro 1832
dne 1833
gen 1834
intro 1835
+ 928 1
= 1837 1649
imp 1838 89
all 1839
imp 1840 89
+ 1654 705
= 17 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 1849 89
imp 1647 1850
imp 1851 89
imp 1852 89
imp 246 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1756 1864
all 1865
= 231 1649
imp 1867 89
all 1868
imp 1869 89
+ 1654 0
= 17 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1870 1876
imp 1877 89
imp 1878 89
imp 1647 1879
imp 1880 89
imp 1881 89
imp 246 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
ind 1756
spec 1891 0 1758
mp 336 1895 1758
intro 1896
mp 1893 1894 1897
+ 1606 1
= 1899 1649
imp 1900 89
all 1901
imp 1902 89
+ 1654 707
= 17 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1903 1909
imp 1910 89
imp 1911 89
imp 1647 1912
imp 1913 89
imp 1914 89
imp 246 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
spec 1463 1 1758
s 917
+ 1928 1
= 1929 1649
imp 1930 89
all 1931
imp 1932 89
+ 1654 917
= 17 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1933 1939
imp 1940 89
imp 1941 89
imp 1647 1942
imp 1943 89
imp 1944 89
imp 246 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
spec 1527 1 1758
s 1598
+ 1958 1
= 1959 1649
imp 1960 89
all 1961
imp 1962 89
+ 1654 1598
= 17 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1963 1969
imp 1970 89
imp 1971 89
imp 1647 1972
imp 1973 89
imp 1974 89
imp 246 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
= 8 446
imp 1987 89
all 1988
imp 1989 89
imp 1990 1984
imp 1991 89
imp 1992 89
all 1993
= 706 6
imp 1995 89
all 1996
imp 1997 89
= 1837 1608
imp 1999 89
all 2000
imp 2001 89
+ 1613 705
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 2010 89
imp 1605 2011
imp 2012 89
imp 2013 89
imp 246 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
= 8 183
imp 2023 89
all 2024
imp 2025 89
= 8 705
imp 2027 89
all 2028
imp 2029 89
imp 2030 1675
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2026 2035
imp 2022 2036
s 834
= 184 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 321
all 2043
all 2044
* 1928 5
s 2046
= 706 2047
imp 2048 89
all 2049
imp 2050 89
* 1 2047
+ 2052 142
= 17 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2051 2058
imp 2059 89
imp 2060 89
imp 2045 2061
imp 2062 89
imp 2063 89
imp 246 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
= 8 707
imp 2073 89
all 2074
imp 2075 89
imp 2076 1675
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 219 2081
imp 2072 2082
all 2083
spec 1684 6 1758
spec 2084 208 2085
spec 2037 446 2086
= 1080 1608
imp 2088 89
all 2089
imp 2090 89
+ 1613 446
= 17 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
imp 2099 89
imp 1605 2100
imp 2101 89
imp 2102 89
imp 246 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 1566 2111
imp 1555 2112
spec 1523 5 1758
spec 2113 1 2114
mp 1478 2115 1758
mp 284 2116 1758
mp 1520 2087 2117
+ 512 1
= 2119 5
imp 2120 89
all 2121
imp 2122 89
= 1768 6
imp 2124 89
all 2125
imp 2126 89
imp 2123 2127
spec 190 127 1758
spec 2128 1 2129
+ 917 1
= 2131 1265
imp 2132 89
all 2133
imp 2134 89
+ 1270 656
= 17 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2142 89
imp 2143 89
imp 1544 2144
imp 2145 89
imp 2146 89
imp 246 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
+ 1598 1
= 2156 1420
imp 2157 89
all 2158
imp 2159 89
+ 1425 663
= 17 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
imp 2168 89
imp 1693 2169
imp 2170 89
imp 2171 89
imp 246 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 1555 2123
imp 2180 2181
= 184 867
imp 2183 89
all 2184
imp 2185 89
imp 2186 321
all 2187
all 2188
* 1598 5
s 2190
= 706 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 142
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
imp 2204 89
imp 2189 2205
imp 2206 89
imp 2207 89
imp 246 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 1816 123
imp 2216 2217
all 2218
v n10
= 184 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 321
all 2225
all 2226
* 2038 5
s 2228
= 706 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 142
= 17 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
imp 2242 89
imp 2227 2243
imp 2244 89
imp 2245 89
imp 246 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 1748
all 2255
all 2256
imp 779 2257
spec 1753 17 1758
spec 2258 5 2259
mp 132 2260 1758
spec 2219 127 2261
spec 2182 1 2262
mp 2155 2263 1758
mp 1478 2264 1758
mp 779 2130 2265
mp 1998 2118 2266
s 2038
+ 2268 1
= 2269 1649
imp 2270 89
all 2271
imp 2272 89
+ 1654 2038
= 17 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2273 2279
imp 2280 89
imp 2281 89
imp 1647 2282
imp 2283 89
imp 2284 89
imp 246 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
spec 2294 1 1758
mp 1983 1758 1758
intro 2298
intro 2299
mp 1991 1758 2300
intro 2301
dne 2302
mp 1983 2297 2303
intro 2304
mp 2296 1758 2305
intro 2306
gen 2307
mp 1994 2267 2308
intro 2309
dne 2310
mp 1986 1758 2311
intro 2312
gen 2313
mp 1526 1957 2314
intro 2315
dne 2316
intro 2317
mp 973 1758 1758
intro 2319
intro 2320
mp 1459 1758 2321
intro 2322
dne 2323
mp 973 2318 2324
intro 2325
mp 123 1758 1758
intro 2327
intro 2328
mp 1459 1758 2329
intro 2330
dne 2331
mp 123 2326 2332
intro 2333
mp 1460 2334 1758
mp 1956 1758 2335
intro 2336
gen 2337
mp 1462 1927 2338
intro 2339
dne 2340
mp 1926 1758 2341
intro 2342
gen 2343
mp 1755 1758 2344
intro 2345
dne 2346
intro 2347
gen 2348
mp 1866 1898 2349
mp 1757 1836 2350
intro 2351
+ 867 512
= 184 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 321
all 2358
all 2359
+ 663 127
s 2361
* 2362 5
s 2363
= 706 2364
imp 2365 89
all 2366
imp 2367 89
* 1 2364
+ 2369 142
= 17 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2368 2375
imp 2376 89
imp 2377 89
imp 2360 2378
imp 2379 89
imp 2380 89
imp 246 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
= 1768 2191
imp 2390 89
all 2391
imp 2392 89
+ 2196 512
= 17 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
imp 2401 89
imp 2189 2402
imp 2403 89
imp 2404 89
imp 246 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
= 2131 2229
imp 2414 89
all 2415
imp 2416 89
+ 2234 656
= 17 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2417 2423
imp 2424 89
imp 2425 89
imp 2227 2426
imp 2427 89
imp 2428 89
imp 246 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
+ 2220 656
= 184 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 321
all 2443
all 2444
+ 834 142
s 2446
* 2447 5
s 2448
= 809 2449
imp 2450 89
all 2451
imp 2452 89
* 1 2449
+ 2454 127
= 17 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2453 2460
imp 2461 89
imp 2462 89
imp 2445 2463
imp 2464 89
imp 2465 89
imp 246 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 779
imp 2437 2475
v n11
= 184 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 321
all 2482
all 2483
s 867
* 2485 5
s 2486
= 706 2487
imp 2488 89
all 2489
imp 2490 89
* 1 2487
+ 2492 142
= 17 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2491 2498
imp 2499 89
imp 2500 89
imp 2484 2501
imp 2502 89
imp 2503 89
imp 246 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
+ 2477 663
= 184 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 321
all 2518
all 2519
s 2353
* 2521 5
s 2522
= 809 2523
imp 2524 89
all 2525
imp 2526 89
* 1 2523
+ 2528 127
= 17 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 2527 2534
imp 2535 89
imp 2536 89
imp 2520 2537
imp 2538 89
imp 2539 89
imp 246 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 123
imp 2512 2549
all 2550
v n12
= 184 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 321
all 2557
all 2558
s 2220
* 2560 5
s 2561
= 706 2562
imp 2563 89
all 2564
imp 2565 89
* 1 2562
+ 2567 142
= 17 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2566 2573
imp 2574 89
imp 2575 89
imp 2559 2576
imp 2577 89
imp 2578 89
imp 246 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
+ 2552 663
= 184 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 321
all 2593
all 2594
+ 2220 512
s 2596
* 2597 5
s 2598
= 809 2599
imp 2600 89
all 2601
imp 2602 89
* 1 2599
+ 2604 127
= 17 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2603 2610
imp 2611 89
imp 2612 89
imp 2595 2613
imp 2614 89
imp 2615 89
imp 246 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 123
imp 2587 2625
all 2626
all 2627
spec 1746 142 1758
spec 2628 1 2629
spec 2551 17 2630
spec 2476 5 2631
mp 2413 2632 1758
= 1768 1649
imp 2634 89
all 2635
imp 2636 89
+ 1654 512
= 17 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2637 2643
imp 2644 89
imp 2645 89
imp 1647 2646
imp 2647 89
imp 2648 89
imp 246 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
= 1 619
refl 143
law 2659
subst 2658 143 127 1758 2660
subst 2657 127 143 2661 1758
mp 2389 2633 2662
mp 132 1758 2663
intro 2664
gen 2665
mp 146 1758 2666
intro 2667
dne 2668
intro 2669
intro 2670
gen 2671
gen 2672
intro 2673
gen 2674
gen 2675
mp 1754 2352 2676
intro 2677
+ 834 1598
= 184 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 321
all 2684
all 2685
+ 656 707
s 2687
* 2688 5
s 2689
= 809 2690
imp 2691 89
all 2692
imp 2693 89
* 1 2690
+ 2695 127
= 17 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2694 2701
imp 2702 89
imp 2703 89
imp 2686 2704
imp 2705 89
imp 2706 89
imp 246 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 123
imp 1704 2716
all 2717
all 2718
imp 1745 2719
all 2720
+ 663 0
= 184 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 321
all 2727
all 2728
+ 512 0
s 2730
* 2731 5
s 2732
= 809 2733
imp 2734 89
all 2735
imp 2736 89
* 1 2733
+ 2738 127
= 17 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2737 2744
imp 2745 89
imp 2746 89
imp 2729 2747
imp 2748 89
imp 2749 89
imp 246 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 123
imp 1592 2759
all 2760
all 2761
ind 1745
= 17 1
imp 2764 136
spec 125 5 1758
spec 2765 1 2766
= 1768 1420
imp 2768 89
all 2769
imp 2770 89
+ 1425 512
= 17 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2771 2777
imp 2778 89
imp 2779 89
imp 1693 2780
imp 2781 89
imp 2782 89
imp 246 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 1816 2764
imp 2791 2792
= 809 2191
imp 2794 89
all 2795
imp 2796 89
+ 2196 127
= 17 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2797 2803
imp 2804 89
imp 2805 89
imp 2189 2806
imp 2807 89
imp 2808 89
imp 246 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 119
imp 2216 2818
all 2819
spec 1596 17 1758
spec 2820 5 2821
spec 2793 1 2822
mp 1592 2823 1758
+ 17 0
add0 17
law 2826
subst 1674 2825 17 2827 1758
mp 1555 2824 2828
mp 119 2767 2829
intro 2830
intro 2831
gen 2832
gen 2833
mp 2762 2763 2834
+ 867 834
= 184 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 321
all 2841
all 2842
+ 663 656
s 2844
* 2845 5
s 2846
= 809 2847
imp 2848 89
all 2849
imp 2850 89
* 1 2847
+ 2852 127
= 17 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2851 2858
imp 2859 89
imp 2860 89
imp 2843 2861
imp 2862 89
imp 2863 89
imp 246 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
+ 127 17
spec 1527 2875 1758
= 143 17
imp 2877 89
all 2878
imp 2879 89
imp 123 779
imp 2880 2881
= 2119 17
imp 2883 89
all 2884
imp 2885 89
imp 123 2123
imp 2886 2887
all 2888
spec 140 17 1758
spec 2889 1 2890
spec 2882 5 2891
+ 2220 867
= 184 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 321
all 2898
all 2899
s 1705
* 2901 5
s 2902
= 809 2903
imp 2904 89
all 2905
imp 2906 89
* 1 2903
+ 2908 127
= 17 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2907 2914
imp 2915 89
imp 2916 89
imp 2900 2917
imp 2918 89
imp 2919 89
imp 246 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 779
imp 2437 2929
+ 2477 2220
= 184 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 321
all 2936
all 2937
s 2836
* 2939 5
s 2940
= 809 2941
imp 2942 89
all 2943
imp 2944 89
* 1 2941
+ 2946 127
= 17 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2945 2952
imp 2953 89
imp 2954 89
imp 2938 2955
imp 2956 89
imp 2957 89
imp 246 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 123
imp 2512 2967
all 2968
spec 2969 17 1758
spec 2930 1 2970
mp 2413 2971 1758
mp 2872 2972 1758
mp 136 2892 2973
= 184 2939
imp 2975 89
all 2976
imp 2977 89
imp 2978 321
all 2979
all 2980
s 2845
* 2982 5
s 2983
= 706 2984
imp 2985 89
all 2986
imp 2987 89
* 1 2984
+ 2989 142
= 17 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2988 2995
imp 2996 89
imp 2997 89
imp 2981 2998
imp 2999 89
imp 3000 89
imp 246 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
= 706 2903
imp 3010 89
all 3011
imp 3012 89
+ 2908 142
= 17 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3013 3019
imp 3020 89
imp 3021 89
imp 2900 3022
imp 3023 89
imp 3024 89
imp 246 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
s 2893
= 184 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 321
all 3039
all 3040
s 2901
* 3042 5
s 3043
= 809 3044
imp 3045 89
all 3046
imp 3047 89
* 1 3044
+ 3049 127
= 17 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3048 3055
imp 3056 89
imp 3057 89
imp 3041 3058
imp 3059 89
imp 3060 89
imp 246 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 123
imp 3033 3070
= 706 2941
imp 3072 89
all 3073
imp 3074 89
+ 2946 142
= 17 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3075 3081
imp 3082 89
imp 3083 89
imp 2938 3084
imp 3085 89
imp 3086 89
imp 246 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
s 2931
= 184 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 321
all 3101
all 3102
s 2939
* 3104 5
s 3105
= 809 3106
imp 3107 89
all 3108
imp 3109 89
* 1 3106
+ 3111 127
= 17 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3110 3117
imp 3118 89
imp 3119 89
imp 3103 3120
imp 3121 89
imp 3122 89
imp 246 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 123
imp 3095 3132
all 3133
+ 142 127
spec 1689 3135 1758
spec 3134 1 3136
spec 3071 5 3137
mp 2872 3138 1758
+ 142 446
s 3135
+ 512 705
= 3142 1
+ 127 142
+ 51 3144
+ 512 142
s 3146
= 1 3147
= 3147 1
+ 3144 51
+ 142 512
+ 3151 51
= 3152 1
+ 51 142
+ 127 3154
+ 142 231
+ 51 143
= 3156 3157
+ 512 8
+ 5 2119
= 3159 3160
all 3161
spec 34 127 1758
spec 3162 51 3163
spec 3158 142 3164
+ 142 51
+ 127 3166
+ 512 51
+ 142 3168
= 3169 143
+ 1 512
= 2119 3171
spec 15 142 1758
spec 3172 51 3173
refl 3167
law 3175
subst 3170 3166 3154 3174 3176
+ 3151 1
+ 142 2119
= 3178 3179
+ 619 1
= 3181 3159
all 3182
spec 23 127 1758
spec 3183 142 3184
spec 3180 51 3185
subst 3153 3167 3155 3177 3186
subst 3153 3155 3145 3165 3187
s 3144
= 1 3152
+ 3144 0
s 3191
+ 3151 0
s 3193
= 3194 208
add0 3144
law 3196
refl 3192
law 3198
subst 3195 3191 3144 3197 3199
addS 3144 0
law 3201
subst 3153 3192 3189 3200 3202
refl 3150
law 3204
subst 3190 3150 3189 3203 3205
= 3147 208
spec 3172 127 3173
refl 3141
law 3209
subst 3207 3135 3144 3208 3210
subst 3149 3189 3150 3206 3211
subst 3149 3150 3145 3188 3212
subst 3148 3141 3145 3213 3210
+ 51 127
+ 142 3215
+ 512 3154
= 3217 1
+ 51 3135
+ 51 3146
= 3220 231
refl 3219
law 3222
subst 3221 3135 3144 3208 3223
+ 512 231
+ 51 2119
= 3225 3226
+ 656 8
+ 656 1
+ 5 3229
= 3228 3230
all 3231
spec 34 142 1758
spec 3232 51 3233
spec 3227 127 3234
subst 3218 3219 3145 3224 3235
= 3142 2119
= 705 1
+ 127 51
+ 1 142
= 143 3240
spec 15 127 1758
spec 3241 51 3242
= 1 3166
= 3166 1
+ 127 0
s 3246
+ 142 0
s 3248
= 3249 208
add0 127
law 3251
refl 3247
law 3253
subst 3250 3246 127 3252 3254
addS 127 0
law 3256
subst 3245 3247 446 3255 3257
refl 3239
law 3259
subst 3244 3239 446 3258 3260
subst 3238 3239 3215 3243 3261
refl 3140
law 3263
subst 3237 446 3215 3262 3264
subst 3143 3216 3145 3236 3265
subst 3143 3145 3141 3214 3266
subst 2657 3140 3141 3267 1758
mp 3009 3139 3268
mp 219 2974 3269
mp 132 1758 3270
intro 3271
gen 3272
mp 2874 2876 3273
intro 3274
dne 3275
intro 3276
intro 3277
gen 3278
gen 3279
intro 3280
gen 3281
mp 2721 2835 3282
gen 3283
mp 1747 2678 3284
intro 3285
= 809 2047
imp 3287 89
all 3288
imp 3289 89
+ 2052 127
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3290 3296
imp 3297 89
imp 3298 89
imp 2045 3299
imp 3300 89
imp 3301 89
imp 246 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
= 267 142
imp 3311 89
all 3312
imp 3313 89
= 1 142
imp 277 3315
imp 516 3316
all 3317
imp 3318 89
imp 3314 3319
imp 3320 89
= 1 183
imp 3321 3322
imp 3321 89
imp 3324 278
imp 3325 89
imp 3323 3326
imp 3327 89
imp 3310 3328
imp 2791 3329
= 184 2485
imp 3331 89
all 3332
imp 3333 89
imp 3334 321
all 3335
all 3336
* 1958 5
s 3338
= 809 3339
imp 3340 89
all 3341
imp 3342 89
* 1 3339
+ 3344 127
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3343 3350
imp 3351 89
imp 3352 89
imp 3337 3353
imp 3354 89
imp 3355 89
imp 246 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
= 267 512
imp 3365 89
all 3366
imp 3367 89
= 59 656
imp 3369 89
all 3370
imp 3371 89
= 1 512
imp 277 3373
imp 3372 3374
all 3375
imp 3376 89
imp 3368 3377
imp 3378 89
imp 3379 1634
imp 3379 89
imp 3381 967
imp 3382 89
imp 3380 3383
imp 3384 89
imp 3364 3385
imp 2216 3386
all 3387
spec 1643 17 1758
spec 3388 5 3389
spec 3330 1 3390
mp 1592 3391 1758
mp 1633 3392 1758
mp 1636 1758 1758
intro 3394
intro 3395
mp 1638 3393 3396
intro 3397
dne 3398
mp 1568 3399 1758
refl 1
law 3401
subst 967 1 5 3400 3402
mp 119 2767 3403
mp 123 1758 3404
intro 3405
= 25 183
imp 3407 89
all 3408
imp 3409 89
= 128 446
imp 3411 89
all 3412
imp 3413 89
= 809 5
imp 3415 89
all 3416
imp 3417 89
imp 3418 136
imp 3414 3419
all 2882
spec 140 5 1758
spec 3421 6 3422
spec 3420 1 3423
spec 117 5 1758
mp 3410 3424 3425
= 6 1
= 183 1
imp 3428 3418
spec 125 6 1758
spec 3429 1 3430
mp 1635 1758 1758
intro 3432
intro 3433
mp 1638 3393 3434
intro 3435
dne 3436
mp 1566 3437 1758
subst 967 1 6 3438 3402
mp 3427 3431 3439
mp 201 3426 3440
mp 123 1758 3441
intro 3442
mp 1568 3406 3443
intro 3444
dne 3445
intro 3446
intro 3447
gen 3448
gen 3449
gen 3450
mp 1690 3286 3451
intro 3452
= 706 1608
imp 3454 89
all 3455
imp 3456 89
+ 1613 142
= 17 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3457 3463
imp 3464 89
imp 3465 89
imp 1605 3466
imp 3467 89
imp 3468 89
imp 246 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 219 2035
imp 3477 3478
all 3479
all 3480
imp 1684 3481
all 3482
= 706 233
imp 3484 89
all 3485
imp 3486 89
+ 238 142
= 17 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3487 3493
imp 3494 89
imp 3495 89
imp 324 3496
imp 3497 89
imp 3498 89
imp 246 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 1321 1675
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 219 3512
imp 3507 3513
all 3514
all 3515
ind 1684
= 2 0
imp 3518 89
all 3519
imp 3520 89
imp 1539 89
imp 3521 3522
imp 3523 89
spec 3510 0 1758
spec 107 0 1758
mp 3521 1758 3526
spec 229 1 1758
spec 228 0 3528
spec 1540 5 1758
mp 3507 3530 1758
subst 123 5 0 3531 1758
mp 1321 3529 3532
spec 112 1 1758
mp 112 3533 3534
subst 967 1 0 3535 3402
subst 1539 0 1 3536 1758
mp 1539 3527 3537
intro 3538
mp 3524 3525 3539
intro 3540
intro 3541
intro 3542
gen 3543
gen 3544
mp 3516 3517 3545
imp 1816 89
all 3547
spec 1527 17 1758
imp 2657 89
imp 2076 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
= 17 208
imp 3321 3556
imp 3324 2764
imp 3558 89
imp 3557 3559
= 1768 2047
imp 3561 89
all 3562
imp 3563 89
+ 2052 512
= 17 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3564 3570
imp 3571 89
imp 3572 89
imp 2045 3573
imp 3574 89
imp 3575 89
imp 246 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
= 184 2560
imp 3585 89
all 3586
imp 3587 89
imp 3588 321
all 3589
all 3590
* 2268 5
s 3592
= 809 3593
imp 3594 89
all 3595
imp 3596 89
* 1 3593
+ 3598 127
= 17 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 3597 3604
imp 3605 89
imp 3606 89
imp 3591 3607
imp 3608 89
imp 3609 89
imp 246 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
= 267 656
imp 3619 89
all 3620
imp 3621 89
= 59 663
imp 3623 89
all 3624
imp 3625 89
= 1 656
imp 277 3627
imp 3626 3628
all 3629
imp 3630 89
imp 3622 3631
imp 3632 89
imp 3633 1634
imp 3633 89
imp 3635 967
imp 3636 89
imp 3634 3637
imp 3638 89
imp 3618 3639
imp 2254 3640
all 3641
spec 1643 127 1758
spec 3642 1 3643
spec 3387 17 3644
mp 1816 3645 1758
mp 3584 3646 1758
mp 3558 1758 1758
intro 3648
intro 3649
mp 3560 3647 3650
intro 3651
dne 3652
mp 3324 3653 1758
subst 136 17 1 3654 1758
mp 123 1758 3655
intro 3656
dne 3657
mp 3555 1758 3658
intro 3659
= 706 705
imp 3661 89
all 3662
imp 3663 89
imp 2072 89
imp 3664 3665
imp 3666 89
spec 3553 446 1758
spec 107 446 1758
mp 3664 1758 3669
= 127 1
= 25 6
imp 3672 89
all 3673
imp 3674 89
imp 427 2764
imp 136 3676
spec 229 5 1758
spec 3677 208 3678
mp 3557 1758 1758
intro 3680
intro 3681
mp 3560 3647 3682
intro 3683
dne 3684
mp 3321 3685 1758
subst 136 17 208 3686 1758
mp 3675 3679 3687
imp 435 567
spec 703 5 1758
spec 3689 1 3690
mp 215 3691 1758
mp 527 3688 3692
refl 5
law 3694
subst 278 5 208 3693 3695
subst 3671 208 5 3696 3686
subst 3364 17 5 3697 1758
mp 2072 3670 3698
intro 3699
mp 3667 3668 3700
intro 3701
mp 3555 1758 3702
intro 3703
mp 3324 3660 3704
intro 3705
dne 3706
mp 3555 1758 3707
intro 3708
= 8 512
imp 3710 89
all 3711
imp 3712 89
imp 3713 3550
imp 3714 89
imp 3715 89
all 3716
= 8 656
imp 3718 89
all 3719
imp 3720 89
imp 3721 1675
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 219 3726
imp 2216 3727
= 8 663
imp 3729 89
all 3730
imp 3731 89
imp 3732 1675
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 219 3737
imp 2254 3738
all 3739
spec 3740 1 1758
spec 3728 5 3741
mp 1816 3742 1758
mp 123 3743 1758
= 8 917
imp 3745 89
all 3746
imp 3747 89
= 2131 1649
imp 3749 89
all 3750
imp 3751 89
+ 1654 656
= 17 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3752 3758
imp 3759 89
imp 3760 89
imp 1647 3761
imp 3762 89
imp 3763 89
imp 246 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3748 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
spec 3776 1 1758
= 2119 707
imp 3780 89
all 3781
imp 3782 89
= 25 656
imp 3784 89
all 3785
imp 3786 89
= 3229 5
imp 3788 89
all 3789
imp 3790 89
imp 3791 123
imp 3787 3792
spec 140 1 1758
spec 139 142 3794
spec 3793 705 3795
mp 3713 3796 1758
spec 117 142 1758
mp 3783 3797 3798
mp 2076 1758 3799
mp 2657 3800 1758
intro 3801
mp 3552 3779 3802
intro 3803
intro 3804
mp 2657 1758 1758
intro 3806
intro 3807
mp 3714 1758 3808
intro 3809
dne 3810
mp 2657 3805 3811
intro 3812
mp 3713 1758 1758
intro 3814
intro 3815
mp 3714 1758 3816
intro 3817
dne 3818
mp 3713 3813 3819
intro 3820
mp 3715 3821 1758
mp 3778 1758 3822
intro 3823
gen 3824
mp 3717 3744 3825
intro 3826
dne 3827
mp 3555 1758 3828
intro 3829
mp 215 3709 3830
intro 3831
dne 3832
mp 3555 1758 3833
intro 3834
gen 3835
mp 3548 3549 3836
intro 3837
dne 3838
intro 3839
intro 3840
gen 3841
gen 3842
intro 3843
gen 3844
mp 3483 3546 3845
mp 1685 3453 3846
intro 3847
imp 3310 119
imp 2072 3849
= 706 3339
imp 3851 89
all 3852
imp 3853 89
+ 3344 142
= 17 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3854 3860
imp 3861 89
imp 3862 89
imp 3337 3863
imp 3864 89
imp 3865 89
imp 246 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3364 119
imp 3874 3875
all 3876
spec 1596 183 1758
spec 3877 1 3878
spec 3850 6 3879
mp 1633 3880 1758
= 1080 2047
imp 3882 89
all 3883
imp 3884 89
+ 2052 446
= 17 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3885 3891
imp 3892 89
imp 3893 89
imp 2045 3894
imp 3895 89
imp 3896 89
imp 246 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3321 3905
imp 1816 3906
spec 1523 17 1758
spec 3907 5 3908
mp 1592 3909 1758
mp 1566 3910 1758
mp 2022 3881 3911
intro 3912
mp 1635 1758 3913
spec 3850 5 3879
mp 1633 3915 1758
imp 3324 3310
imp 1816 3917
spec 1495 17 1758
spec 3918 5 3919
mp 1592 3920 1758
mp 1568 3921 1758
mp 3477 3916 3922
intro 3923
mp 1636 3914 3924
intro 3925
intro 3926
intro 3927
gen 3928
gen 3929
gen 3930
mp 1644 3848 3931
intro 3932
imp 1633 119
imp 3477 3934
all 3935
all 3936
imp 1596 3937
all 3938
imp 1539 119
imp 3507 3940
all 3941
all 3942
ind 1596
spec 1540 1 1758
mp 1539 3945 1758
subst 967 1 0 3946 3402
subst 2764 0 1 3947 3531
intro 3948
intro 3949
gen 3950
gen 3951
mp 3943 3944 3952
imp 3560 89
imp 3954 89
imp 1816 3955
imp 3956 89
imp 3957 89
all 3958
imp 3379 209
imp 3381 119
imp 3961 89
imp 3960 3962
imp 3963 89
imp 3964 89
imp 2817 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3310 3970
spec 1580 17 1758
spec 3971 5 3972
mp 3477 3973 1758
imp 3379 3556
imp 3381 2764
imp 3976 89
imp 3975 3977
imp 3978 89
imp 3979 89
imp 2817 3980
imp 3981 89
imp 3982 89
all 3983
= 809 2229
imp 3985 89
all 3986
imp 3987 89
+ 2234 127
= 17 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3988 3994
imp 3995 89
imp 3996 89
imp 2227 3997
imp 3998 89
imp 3999 89
imp 246 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 3633 209
imp 3635 119
imp 4010 89
imp 4009 4011
imp 4012 89
imp 4013 89
imp 4008 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 3364 4019
spec 1580 127 1758
spec 4020 5 4021
mp 2072 4022 1758
= 127 17
= 142 1
mp 3976 1758 1758
intro 4026
intro 4027
mp 3978 1758 4028
intro 4029
dne 4030
mp 3381 4031 1758
refl 17
law 4033
subst 1560 17 1 4032 4034
= 1768 2229
imp 4036 89
all 4037
imp 4038 89
+ 2234 512
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4039 4045
imp 4046 89
imp 4047 89
imp 2227 4048
imp 4049 89
imp 4050 89
imp 246 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4008 2764
imp 4059 4060
= 809 2487
imp 4062 89
all 4063
imp 4064 89
+ 2492 127
= 17 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4065 4071
imp 4072 89
imp 4073 89
imp 2484 4074
imp 4075 89
imp 4076 89
imp 246 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 119
imp 2512 4086
all 4087
spec 4088 5 1758
spec 4061 1 4089
mp 2216 4090 1758
mp 2817 4091 1758
subst 2764 1 17 4035 4092
= 127 6
imp 3379 4094
= 127 5
imp 3381 4096
imp 4097 89
imp 4095 4098
mp 4097 1758 1758
intro 4100
intro 4101
mp 4099 1758 4102
intro 4103
dne 4104
mp 3381 4105 1758
subst 4025 5 17 4093 4106
mp 4024 1758 4107
intro 4108
mp 3975 1758 1758
intro 4110
intro 4111
mp 3978 1758 4112
intro 4113
dne 4114
mp 3379 4115 1758
subst 1560 17 208 4116 4034
= 183 208
refl 6
law 4119
subst 4118 5 1 4092 4120
subst 3428 208 17 4117 4121
mp 4095 1758 1758
intro 4123
intro 4124
mp 4099 1758 4125
intro 4126
dne 4127
mp 3379 4128 1758
subst 4025 6 17 4122 4129
mp 4024 1758 4130
intro 4131
mp 3381 4109 4132
intro 4133
dne 4134
intro 4135
mp 3979 1758 1758
intro 4137
intro 4138
mp 3981 1758 4139
intro 4140
dne 4141
mp 3979 4136 4142
intro 4143
mp 2817 1758 1758
intro 4145
intro 4146
mp 3981 1758 4147
intro 4148
dne 4149
mp 2817 4144 4150
intro 4151
mp 3982 4152 1758
mp 4024 1758 4153
intro 4154
gen 4155
mp 3984 4023 4156
intro 4157
dne 4158
intro 4159
mp 3954 1758 1758
intro 4161
intro 4162
mp 3956 1758 4163
intro 4164
dne 4165
mp 3954 4160 4166
intro 4167
mp 1816 1758 1758
intro 4169
intro 4170
mp 3956 1758 4171
intro 4172
dne 4173
mp 1816 4168 4174
intro 4175
mp 3957 4176 1758
mp 37 1758 4177
intro 4178
gen 4179
mp 3959 3974 4180
intro 4181
dne 4182
intro 4183
intro 4184
gen 4185
gen 4186
intro 4187
gen 4188
mp 3939 3953 4189
mp 1597 3933 4190
intro 4191
imp 3959 89
= 127 208
imp 3379 4194
imp 3381 3671
imp 4196 89
imp 4195 4197
imp 4198 89
imp 4199 89
imp 2817 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
* 707 17
s 4206
= 7 4207
imp 4208 89
all 4209
imp 4210 89
* 1 4207
+ 4212 5
= 127 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4211 4218
imp 4219 89
imp 4220 89
all 4221
= 512 258
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 256 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
all 4232
spec 483 5 1758
spec 4233 1 4234
spec 481 127 4235
= 142 208
imp 3633 4237
imp 3635 4025
imp 4239 89
imp 4238 4240
imp 4241 89
imp 4242 89
imp 4008 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
spec 4246 1 1758
= 142 239
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 237 4254
imp 4255 89
= 656 258
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 256 4261
imp 4262 89
= 656 295
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 293 4268
imp 4269 89
imp 284 4270
= 656 309
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 308 4276
imp 4277 89
imp 304 4278
imp 4279 89
imp 4271 4280
imp 4281 89
imp 4263 4282
imp 1415 4283
all 4284
all 4285
= 184 1420
imp 4287 89
all 4288
imp 4289 89
+ 1425 17
= 142 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4290 4296
imp 4297 89
imp 4298 89
imp 4286 4299
imp 4300 89
imp 4301 89
imp 4256 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
spec 2815 17 1758
* 51 17
s 4309
= 231 4310
imp 4311 89
all 4312
imp 4313 89
* 1 4310
+ 4315 0
= 127 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4314 4321
imp 4322 89
* 287 142
s 4324
= 286 4325
imp 4326 89
all 4327
imp 4328 89
* 1 4325
+ 4330 6
= 512 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4329 4336
imp 4337 89
imp 284 4338
= 7 4325
imp 4340 89
all 4341
imp 4342 89
+ 4330 5
= 512 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 4343 4349
imp 4350 89
imp 304 4351
imp 4352 89
imp 4339 4353
imp 4354 89
imp 891 4355
imp 1260 4356
all 4357
all 4358
imp 4359 4221
imp 4360 89
imp 4361 89
imp 4323 4362
imp 4363 89
spec 4305 5 1758
mp 4323 1758 1758
= 809 2038
imp 4367 89
all 4368
imp 4369 89
= 7 532
imp 4371 89
all 4372
imp 4373 89
* 1 532
+ 4375 5
= 656 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4374 4381
imp 4382 89
* 1079 512
s 4384
= 286 4385
imp 4386 89
all 4387
imp 4388 89
* 1 4385
+ 4390 6
= 656 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4389 4396
imp 4397 89
imp 1566 4398
= 7 4385
imp 4400 89
all 4401
imp 4402 89
+ 4390 5
= 656 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4403 4409
imp 4410 89
imp 1568 4411
imp 4412 89
imp 4399 4413
imp 4414 89
imp 4383 4415
imp 4370 4416
* 287 656
s 4418
= 286 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 6
= 663 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
imp 284 4432
= 7 4419
imp 4434 89
all 4435
imp 4436 89
+ 4424 5
= 663 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4437 4443
imp 4444 89
imp 304 4445
imp 4446 89
imp 4433 4447
imp 4448 89
imp 672 4449
imp 3334 4450
all 4451
spec 4452 5 1758
spec 4417 1 4453
+ 663 1
= 4455 1598
imp 4456 89
all 4457
imp 4458 89
= 809 834
imp 4460 89
all 4461
imp 4462 89
+ 834 1
= 4464 5
imp 4465 89
all 4466
imp 4467 89
imp 4468 3418
imp 4463 4469
= 706 17
imp 4471 89
all 4472
imp 4473 89
= 706 5
imp 4475 89
all 4476
imp 4477 89
imp 123 4478
imp 4474 4479
all 4480
spec 140 6 1758
spec 4481 656 4482
spec 4470 917 4483
mp 1260 4484 1758
spec 117 656 1758
mp 4459 4485 4486
mp 1602 4454 4487
mp 891 4488 1758
intro 4489
intro 4490
gen 4491
gen 4492
mp 4359 1758 4493
mp 4220 4494 1758
intro 4495
mp 4361 4366 4496
intro 4497
mp 4364 4365 4498
intro 4499
mp 4307 4308 4500
intro 4501
mp 2817 1758 4502
* 1606 17
s 4504
= 286 4505
imp 4506 89
all 4507
imp 4508 89
* 1 4505
+ 4510 6
= 127 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4509 4516
imp 4517 89
= 706 4505
imp 4519 89
all 4520
imp 4521 89
+ 4510 142
= 127 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4522 4528
imp 4529 89
* 1928 127
s 4531
= 1768 4532
imp 4533 89
all 4534
imp 4535 89
* 1 4532
+ 4537 512
= 142 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4536 4543
imp 4544 89
= 7 4532
imp 4546 89
all 4547
imp 4548 89
+ 4537 5
= 142 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 4557 4025
imp 4545 4558
* 1958 142
s 4560
= 184 4561
imp 4562 89
all 4563
imp 4564 89
* 1 4561
+ 4566 17
= 512 4567
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 4565 4572
imp 4573 89
= 7 4561
imp 4575 89
all 4576
imp 4577 89
+ 4566 5
= 512 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4578 4584
imp 4585 89
imp 4586 119
imp 4574 4587
all 4588
= 184 532
imp 4590 89
all 4591
imp 4592 89
+ 4375 17
= 656 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4593 4599
imp 4600 89
imp 4383 119
imp 4601 4602
all 4603
all 4604
= 663 606
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 604 4610
imp 4611 89
= 663 761
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 760 4617
imp 4618 89
imp 4619 119
imp 4612 4620
all 4621
all 4622
all 4623
spec 774 17 1758
spec 4624 5 4625
spec 4605 705 4626
spec 4589 127 4627
spec 4559 208 4628
mp 4530 4629 1758
imp 3379 4518
= 7 4505
imp 4632 89
all 4633
imp 4634 89
+ 4510 5
= 127 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4635 4641
imp 4642 89
imp 3381 4643
imp 4644 89
imp 4631 4645
= 1768 707
imp 4647 89
all 4648
imp 4649 89
= 2131 917
imp 4651 89
all 4652
imp 4653 89
* 917 127
s 4655
= 7 4656
imp 4657 89
all 4658
imp 4659 89
* 1 4656
+ 4661 5
= 142 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4660 4667
imp 4668 89
= 286 4532
imp 4670 89
all 4671
imp 4672 89
+ 4537 6
= 142 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4673 4679
imp 4680 89
imp 3633 4681
imp 3635 4557
imp 4683 89
imp 4682 4684
imp 4685 89
imp 4669 4686
imp 4654 4687
imp 1602 4356
all 4689
spec 4690 142 1758
spec 4688 1 4691
spec 107 705 1758
mp 4650 4692 4693
mp 4220 4694 1758
mp 4631 1758 1758
intro 4696
intro 4697
mp 4646 4695 4698
intro 4699
dne 4700
mp 3379 4701 1758
mp 4518 4630 4702
intro 4703
mp 4195 1758 4704
spec 4559 1 4628
mp 4530 4706 1758
mp 4644 1758 1758
intro 4708
intro 4709
mp 4646 4695 4710
intro 4711
dne 4712
mp 3381 4713 1758
mp 4643 4707 4714
intro 4715
mp 4196 4705 4716
intro 4717
mp 4199 4503 4718
intro 4719
mp 4202 4249 4720
intro 4721
mp 4248 1758 4722
intro 4723
gen 4724
mp 4222 4236 4725
intro 4726
dne 4727
intro 4728
mp 1244 1758 1758
intro 4730
intro 4731
mp 1482 1758 4732
intro 4733
dne 4734
mp 1244 4729 4735
intro 4736
mp 1481 1758 1758
intro 4738
intro 4739
mp 1482 1758 4740
intro 4741
dne 4742
mp 1481 4737 4743
intro 4744
mp 1483 1758 1758
intro 4746
intro 4747
mp 1485 1758 4748
intro 4749
dne 4750
mp 1483 4745 4751
intro 4752
mp 246 1758 1758
intro 4754
intro 4755
mp 1485 1758 4756
intro 4757
dne 4758
mp 246 4753 4759
intro 4760
mp 1486 4761 1758
mp 4205 1758 4762
intro 4763
gen 4764
mp 1488 1758 4765
intro 4766
dne 4767
mp 4193 1758 4768
intro 4769
gen 4770
mp 1491 1758 4771
intro 4772
dne 4773
intro 4774
gen 4775
gen 4776
mp 1581 4192 4777
intro 4778
= 17 0
= 706 4310
imp 4781 89
all 4782
imp 4783 89
+ 4315 142
= 127 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4784 4790
imp 4791 89
= 7 4310
imp 4793 89
all 4794
imp 4795 89
+ 4315 5
= 127 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 4796 4802
imp 4803 89
imp 4804 3671
imp 4792 4805
* 51 127
s 4807
= 184 4808
imp 4809 89
all 4810
imp 4811 89
* 1 4808
+ 4813 17
= 142 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4812 4819
imp 4820 89
= 7 4808
imp 4822 89
all 4823
imp 4824 89
+ 4813 5
= 142 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4825 4831
imp 4832 89
imp 4833 119
imp 4821 4834
all 4835
= 656 606
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 604 4841
imp 4842 89
= 656 761
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 760 4848
imp 4849 89
imp 4850 119
imp 4843 4851
all 4852
all 4853
all 4854
spec 774 5 1758
spec 4855 1 4856
spec 772 0 4857
spec 4836 17 4858
spec 4806 0 4859
mp 1218 4860 1758
mp 246 4861 1758
intro 4862
mp 1218 1758 1758
intro 4864
intro 4865
mp 1529 1758 4866
intro 4867
dne 4868
mp 1218 4863 4869
intro 4870
mp 324 1758 1758
intro 4872
intro 4873
mp 1529 1758 4874
intro 4875
dne 4876
mp 324 4871 4877
intro 4878
mp 1530 1758 1758
intro 4880
intro 4881
mp 1532 1758 4882
intro 4883
dne 4884
mp 1530 4879 4885
intro 4886
mp 1532 1758 4756
intro 4888
dne 4889
mp 246 4887 4890
intro 4891
mp 1533 4892 1758
mp 4780 1758 4893
intro 4894
gen 4895
mp 1535 1758 4896
intro 4897
dne 4898
mp 998 1758 4899
intro 4900
gen 4901
mp 1538 1758 4902
intro 4903
dne 4904
intro 4905
gen 4906
mp 1541 4779 4907
intro 4908
imp 1492 89
all 4910
imp 4911 89
imp 1527 4912
all 4913
all 3522
imp 4915 89
ind 1527
spec 3522 0 1758
mp 336 4918 1758
intro 4919
mp 4916 4917 4920
imp 1633 89
all 4922
imp 4923 89
spec 4922 1 1758
imp 1568 1633
imp 1555 4926
spec 1495 5 1758
spec 4927 1 4928
mp 1478 4929 1758
mp 304 4930 1758
mp 1492 4925 4931
intro 4932
mp 4924 1758 4933
intro 4934
spec 4922 208 1758
mp 1520 4936 2117
intro 4937
mp 4924 1758 4938
intro 4939
mp 304 4935 4940
intro 4941
dne 4942
mp 4924 1758 4943
intro 4944
gen 4945
mp 1526 1758 4946
intro 4947
dne 4948
intro 4949
gen 4950
mp 4914 4921 4951
mp 1528 4909 4952
intro 4953
= 1899 2047
imp 4955 89
all 4956
imp 4957 89
+ 2052 707
= 17 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4958 4964
imp 4965 89
imp 4966 89
imp 2045 4967
imp 4968 89
imp 4969 89
imp 246 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
= 7 529
imp 4979 89
all 4980
imp 4981 89
* 1 529
+ 4983 5
= 656 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4982 4989
imp 4990 89
imp 4991 265
imp 2042 4992
all 4993
all 4994
imp 4995 89
imp 4966 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 672 265
imp 3334 5004
all 5005
all 5006
imp 5007 89
imp 3352 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
= 867 836
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 833 5021
imp 5022 89
imp 5023 265
imp 827 5024
all 5025
all 5026
imp 5027 89
imp 823 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
all 5036
all 5037
spec 859 5 1758
spec 5038 1 5039
spec 857 446 5040
spec 5016 183 5041
= 1929 3339
imp 5043 89
all 5044
imp 5045 89
+ 3344 917
= 17 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5046 5052
imp 5053 89
imp 5054 89
imp 3337 5055
imp 5056 89
imp 5057 89
imp 246 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
= 1959 3593
imp 5067 89
all 5068
imp 5069 89
+ 3598 1598
= 17 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5070 5076
imp 5077 89
imp 5078 89
imp 3591 5079
imp 5080 89
imp 5081 89
imp 246 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 3633 4966
imp 3635 3572
imp 5092 89
imp 5091 5093
imp 5094 89
= 127 239
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 237 5100
imp 5101 89
= 512 295
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 293 5107
imp 5108 89
imp 284 5109
= 512 309
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 308 5115
imp 5116 89
imp 304 5117
imp 5118 89
imp 5110 5119
imp 5120 89
imp 4229 5121
imp 3334 5122
all 5123
all 5124
= 127 5047
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5046 5130
imp 5131 89
imp 5132 89
imp 5125 5133
imp 5134 89
imp 5135 89
imp 5102 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
spec 5088 5 1758
spec 5139 1 1758
= 231 4808
imp 5144 89
all 5145
imp 5146 89
+ 4813 0
= 142 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5147 5153
imp 5154 89
= 231 917
imp 5156 89
all 5157
imp 5158 89
= 231 1598
imp 5160 89
all 5161
imp 5162 89
* 51 142
s 5164
= 7 5165
imp 5166 89
all 5167
imp 5168 89
* 1 5165
+ 5170 5
= 512 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5169 5176
imp 5177 89
imp 5178 4804
imp 5163 5179
spec 4994 0 1758
spec 5180 0 5181
spec 383 512 1758
mp 5159 5182 5183
mp 5155 5184 1758
mp 246 1758 5185
= 5 663
imp 5187 89
* 287 512
s 5189
= 286 5190
imp 5191 89
all 5192
imp 5193 89
* 1 5190
+ 5195 6
= 656 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5194 5201
imp 5202 89
+ 287 1
= 5204 2038
imp 5205 89
all 5206
imp 5207 89
= 1080 2485
imp 5209 89
all 5210
imp 5211 89
* 1079 656
s 5213
= 7 5214
imp 5215 89
all 5216
imp 5217 89
* 1 5214
+ 5219 5
= 663 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5218 5225
imp 5226 89
* 1079 142
s 5228
= 7 5229
imp 5230 89
all 5231
imp 5232 89
* 1 5229
+ 5234 5
= 512 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 5233 5240
imp 5241 89
imp 5227 5242
imp 5212 5243
imp 843 4991
imp 3588 5245
all 5246
spec 5247 6 1758
spec 5244 208 5248
= 1080 6
imp 5250 89
all 5251
imp 5252 89
imp 3418 5253
spec 190 6 1758
spec 5254 663 5255
mp 1415 5256 1758
mp 5208 5249 5257
imp 284 5203
= 7 5190
imp 5260 89
all 5261
imp 5262 89
+ 5195 5
= 656 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5263 5269
imp 5270 89
imp 304 5271
imp 5272 89
imp 5259 5273
= 809 867
imp 5275 89
all 5276
imp 5277 89
* 446 656
s 5279
= 7 5280
imp 5281 89
all 5282
imp 5283 89
* 1 5280
+ 5285 5
= 663 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5284 5291
imp 5292 89
= 286 5214
imp 5294 89
all 5295
imp 5296 89
+ 5219 6
= 663 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5297 5303
imp 5304 89
imp 1566 5305
imp 1568 5227
imp 5307 89
imp 5306 5308
imp 5309 89
imp 5293 5310
imp 5278 5311
* 287 663
s 5313
= 286 5314
imp 5315 89
all 5316
imp 5317 89
* 1 5314
+ 5319 6
= 834 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5318 5325
imp 5326 89
imp 284 5327
= 7 5314
imp 5329 89
all 5330
imp 5331 89
+ 5319 5
= 834 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5332 5338
imp 5339 89
imp 304 5340
imp 5341 89
imp 5328 5342
imp 5343 89
imp 843 5344
imp 2224 5345
all 5346
spec 5347 5 1758
spec 5312 1 5348
mp 1415 5349 1758
all 5247
s 2477
= 184 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 877
all 5357
all 5358
= 809 2485
imp 5360 89
all 5361
imp 5362 89
imp 768 5293
imp 5363 5364
imp 5359 5365
s 2552
= 184 5367
imp 5368 89
all 5369
imp 5370 89
* 183 867
s 5372
= 7 5373
imp 5374 89
all 5375
imp 5376 89
* 1 5373
+ 5378 5
= 2220 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5377 5384
imp 5385 89
imp 5386 843
imp 5371 5387
all 5388
all 5389
imp 4991 843
imp 3588 5391
imp 5390 5392
all 5393
* 183 2220
s 5395
= 7 5396
imp 5397 89
all 5398
imp 5399 89
* 1 5396
+ 5401 5
= 2477 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5400 5407
imp 5408 89
imp 5409 876
imp 655 5410
all 5411
all 5412
imp 672 876
imp 884 5414
imp 5413 5415
all 5416
all 5417
* 183 2477
s 5419
= 7 5420
imp 5421 89
all 5422
imp 5423 89
* 1 5420
+ 5425 5
= 2552 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5424 5431
imp 5432 89
= 2220 665
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 662 5438
imp 5439 89
imp 5433 5440
imp 655 5441
all 5442
all 5443
= 834 787
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 785 5449
imp 5450 89
imp 5451 5386
imp 884 5452
imp 5444 5453
all 5454
all 5455
all 5456
* 183 2552
s 5458
= 7 5459
imp 5460 89
all 5461
imp 5462 89
v n13
* 1 5459
+ 5465 5
= 5464 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5463 5471
imp 5472 89
imp 5473 672
imp 655 5474
all 5475
all 5476
imp 891 5409
imp 884 5478
imp 5477 5479
all 5480
all 5481
all 5482
all 5483
v n14
= 5485 869
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 866 5490
imp 5491 89
imp 5492 672
imp 655 5493
all 5494
all 5495
= 2552 665
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 662 5501
imp 5502 89
imp 891 5503
imp 884 5504
imp 5496 5505
all 5506
all 5507
all 5508
all 5509
all 5510
spec 900 512 1758
spec 5511 142 5512
spec 5484 127 5513
spec 5457 17 5514
spec 5418 1598 5515
spec 5394 5 5516
spec 5366 1 5517
mp 5351 5518 1758
mp 2042 5519 1758
mp 265 5520 1758
mp 4991 5350 5521
mp 5259 1758 1758
intro 5523
intro 5524
mp 5274 5522 5525
intro 5526
dne 5527
mp 284 5528 1758
mp 5203 5258 5529
intro 5530
mp 303 1758 5531
spec 5244 1 5248
mp 5208 5533 5257
mp 5272 1758 1758
intro 5535
intro 5536
mp 5274 5522 5537
intro 5538
dne 5539
mp 304 5540 1758
mp 5271 5534 5541
intro 5542
mp 317 5532 5543
intro 5544
intro 5545
= 25 834
imp 5547 89
all 5548
imp 5549 89
imp 2764 89
imp 5551 3418
imp 136 5552
spec 225 5 1758
spec 5553 663 5554
= 809 6
imp 5556 89
all 5557
imp 5558 89
imp 5559 136
spec 415 5 1758
spec 5560 663 5561
mp 2042 5562 1758
mp 5550 5555 5563
mp 5188 5564 1758
mp 1415 5546 5565
mp 320 1758 5566
intro 5567
* 285 142
s 5569
= 5204 5570
imp 5571 89
all 5572
imp 5573 89
* 1 5570
+ 5575 183
= 512 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5574 5581
imp 5582 89
imp 973 5583
= 184 5570
imp 5585 89
all 5586
imp 5587 89
+ 5575 17
= 512 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5588 5594
imp 5595 89
imp 974 5596
imp 5597 89
imp 5584 5598
imp 5599 89
subst 278 5 663 1758 3695
= 267 867
imp 5602 89
all 5603
imp 5604 89
= 59 2220
imp 5606 89
all 5607
imp 5608 89
= 1 867
imp 277 5610
imp 5609 5611
all 5612
imp 5613 89
imp 5605 5614
imp 5615 89
s 2485
* 5617 142
s 5618
= 286 5619
imp 5620 89
all 5621
imp 5622 89
* 1 5619
+ 5624 6
= 512 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5623 5630
imp 5631 89
imp 5616 5632
imp 5616 89
= 7 5619
imp 5635 89
all 5636
imp 5637 89
+ 5624 5
= 512 5639
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5638 5644
imp 5645 89
imp 5634 5646
imp 5647 89
imp 5633 5648
imp 5649 89
* 2038 127
s 5651
= 7 5652
imp 5653 89
all 5654
imp 5655 89
* 1 5652
+ 5657 5
= 142 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5656 5663
imp 5664 89
= 2156 5652
imp 5666 89
all 5667
imp 5668 89
+ 5657 663
= 142 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 5669 5675
imp 5676 89
+ 2038 1
* 2485 142
s 5679
= 5678 5680
imp 5681 89
all 5682
imp 5683 89
* 1 5680
+ 5685 834
= 512 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5684 5691
imp 5692 89
= 7 5680
imp 5694 89
all 5695
imp 5696 89
+ 5685 5
= 512 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5697 5703
imp 5704 89
= 663 1
imp 5705 5706
imp 5693 5707
* 2560 512
s 5709
= 184 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 17
= 656 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
= 7 5710
imp 5724 89
all 5725
imp 5726 89
+ 5715 5
= 656 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5727 5733
imp 5734 89
imp 5735 119
imp 5723 5736
all 5737
= 184 5280
imp 5739 89
all 5740
imp 5741 89
+ 5285 17
= 663 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 5742 5748
imp 5749 89
imp 5293 119
imp 5750 5751
all 5752
all 5753
= 834 606
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 604 5759
imp 5760 89
= 834 761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 760 5766
imp 5767 89
imp 5768 119
imp 5761 5769
all 5770
all 5771
all 5772
spec 774 127 1758
spec 5773 17 5774
spec 5754 663 5775
spec 5738 656 5776
spec 5708 1 5777
* 2038 512
s 5779
= 2156 5780
imp 5781 89
all 5782
imp 5783 89
* 1 5780
+ 5785 663
= 656 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5784 5791
imp 5792 89
= 5678 2038
imp 5794 89
all 5795
imp 5796 89
+ 2485 1
= 5798 2485
imp 5799 89
all 5800
imp 5801 89
* 2485 656
s 5803
= 7 5804
imp 5805 89
all 5806
imp 5807 89
* 1 5804
+ 5809 5
= 663 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5808 5815
imp 5816 89
imp 5817 5705
imp 5802 5818
spec 5247 663 1758
spec 5819 656 5820
spec 107 1598 1758
mp 5797 5821 5822
mp 5793 5823 1758
mp 5677 5778 5824
= 184 569
imp 5826 89
all 5827
imp 5828 89
* 1 569
+ 5830 17
= 512 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 5829 5836
imp 5837 89
subst 5838 5 663 1758 1758
mp 5665 5825 5839
subst 5650 656 1 5840 1758
subst 5600 663 5 5601 5841
mp 320 1758 5842
intro 5843
mp 5188 5568 5844
intro 5845
dne 5846
intro 5847
intro 5848
gen 5849
gen 5850
mp 2045 1758 5851
mp 4966 5852 1758
intro 5853
mp 4969 5186 5854
intro 5855
mp 4972 5143 5856
intro 5857
mp 5141 5142 5858
intro 5859
intro 5860
intro 1758
mp 5091 1758 5862
mp 3633 1758 1758
intro 5864
dne 5865
intro 5866
mp 5092 5863 5867
intro 5868
mp 5095 5861 5869
intro 5870
mp 4995 1758 1758
intro 5872
intro 5873
mp 4997 1758 5874
intro 5875
dne 5876
mp 4995 5871 5877
intro 5878
mp 4966 1758 1758
intro 5880
intro 5881
mp 4997 1758 5882
intro 5883
dne 5884
mp 4966 5879 5885
intro 5886
mp 4998 5887 1758
mp 5090 1758 5888
intro 5889
gen 5890
mp 5000 1758 5891
intro 5892
dne 5893
mp 5066 1758 5894
intro 5895
gen 5896
mp 5003 5042 5897
intro 5898
dne 5899
intro 5900
mp 823 1758 1758
intro 5902
intro 5903
mp 1468 1758 5904
intro 5905
dne 5906
mp 823 5901 5907
intro 5908
mp 1467 1758 1758
intro 5910
intro 5911
mp 1468 1758 5912
intro 5913
dne 5914
mp 1467 5909 5915
intro 5916
mp 1469 1758 1758
intro 5918
intro 5919
mp 1471 1758 5920
intro 5921
dne 5922
mp 1469 5917 5923
intro 5924
mp 1471 1758 4756
intro 5926
dne 5927
mp 246 5925 5928
intro 5929
mp 1472 5930 1758
mp 4978 1758 5931
intro 5932
gen 5933
mp 1474 1758 5934
intro 5935
dne 5936
mp 2022 1758 5937
intro 5938
gen 5939
mp 1477 1758 5940
intro 5941
dne 5942
intro 5943
intro 5944
gen 5945
gen 5946
mp 1524 4954 5947
intro 5948
imp 3572 4996
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
spec 5016 17 5041
= 2131 3339
imp 5958 89
all 5959
imp 5960 89
+ 3344 656
= 17 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5961 5967
imp 5968 89
imp 5969 89
imp 3337 5970
imp 5971 89
imp 5972 89
imp 246 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
= 2156 3593
imp 5982 89
all 5983
imp 5984 89
+ 3598 663
= 17 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5985 5991
imp 5992 89
imp 5993 89
imp 3591 5994
imp 5995 89
imp 5996 89
imp 246 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
= 127 5962
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 5961 6010
imp 6011 89
imp 6012 89
imp 5125 6013
imp 6014 89
imp 6015 89
imp 5102 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
spec 6003 5 1758
spec 6019 1 1758
mp 3572 5852 1758
intro 6024
mp 3575 5186 6025
intro 6026
mp 3578 6023 6027
intro 6028
mp 6021 6022 6029
intro 6030
intro 6031
mp 5091 1758 5867
mp 5092 6033 5862
intro 6034
mp 5095 6032 6035
intro 6036
mp 5950 1758 5874
intro 6038
dne 6039
mp 4995 6037 6040
intro 6041
mp 3572 1758 1758
intro 6043
intro 6044
mp 5950 1758 6045
intro 6046
dne 6047
mp 3572 6042 6048
intro 6049
mp 5951 6050 1758
mp 6005 1758 6051
intro 6052
gen 6053
mp 5953 1758 6054
intro 6055
dne 6056
mp 5981 1758 6057
intro 6058
gen 6059
mp 5956 5957 6060
intro 6061
dne 6062
intro 6063
mp 823 6064 5907
intro 6065
mp 1467 6066 5915
intro 6067
mp 1469 6068 5923
intro 6069
mp 246 6070 5928
intro 6071
mp 1472 6072 1758
mp 3584 1758 6073
intro 6074
gen 6075
mp 1474 1758 6076
intro 6077
dne 6078
mp 3477 1758 6079
intro 6080
gen 6081
mp 1477 1758 6082
intro 6083
dne 6084
intro 6085
intro 6086
gen 6087
gen 6088
mp 1496 5949 6089
intro 6090
spec 961 1 1758
imp 136 974
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
+ 17 51
= 59 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 973 6103
imp 6104 89
imp 6105 89
all 6106
+ 1 51
= 6108 51
imp 6109 89
spec 1205 6108 1758
= 0 1
imp 6112 89
imp 392 6113
spec 204 0 1758
spec 6114 1 6115
imp 1290 392
spec 1303 5 1758
spec 6117 1 6118
mp 916 6119 1758
mp 392 6116 6120
subst 967 1 0 1758 3402
mp 6112 6121 6122
intro 6123
+ 0 51
= 6108 6125
= 8 2
imp 6127 998
spec 40 1 1758
spec 39 0 6129
spec 6128 51 6130
+ 5 51
= 6132 1
= 1 6125
spec 3 51 1758
refl 6125
law 6136
subst 6134 6125 51 6135 6137
subst 6133 51 6125 6138 1758
mp 6126 6131 6139
mp 206 6124 6140
intro 6141
mp 6110 6111 6142
imp 779 974
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
spec 6146 1 1758
imp 427 89
spec 221 1 1758
spec 220 17 6151
spec 1316 1 1758
mp 973 6153 1758
= 70 127
imp 6155 89
all 6156
imp 6157 89
= 70 150
imp 6159 89
all 6160
imp 6161 89
imp 6162 997
imp 6158 6163
spec 1331 1 1758
spec 1330 5 6165
spec 6164 51 6166
imp 1418 1805
imp 6168 89
imp 6169 89
imp 348 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 997
spec 1457 1 1758
spec 1456 17 6180
= 231 266
imp 6182 89
all 6183
imp 6184 89
imp 966 392
imp 6185 6186
imp 123 392
imp 388 6188
all 6189
spec 140 51 1758
spec 6190 266 6191
spec 6187 1 6192
spec 117 51 1758
mp 6185 6193 6194
mp 966 1758 1758
intro 6196
intro 6197
mp 972 1758 6198
intro 6199
dne 6200
mp 966 6195 6201
mp 392 6181 6202
mp 427 6203 1758
spec 6179 5 6204
mp 1363 6205 1758
mp 431 6167 6206
mp 6102 6207 1758
mp 1312 6154 6208
intro 6209
mp 6150 6152 6210
mp 136 1758 6211
mp 973 6212 1758
intro 6213
mp 6094 6149 6214
intro 6215
intro 6216
mp 6102 1758 1758
intro 6218
intro 6219
mp 6104 1758 6220
intro 6221
dne 6222
mp 6102 6217 6223
intro 6224
mp 6104 1758 2321
intro 6226
dne 6227
mp 973 6225 6228
intro 6229
mp 6105 6230 1758
mp 6148 1758 6231
intro 6232
gen 6233
mp 6107 6143 6234
intro 6235
dne 6236
mp 6097 1758 6237
intro 6238
gen 6239
mp 960 6092 6240
intro 6241
dne 6242
gen 6243
mp 1464 6091 6244
intro 6245
imp 6178 89
all 6247
spec 961 17 1758
* 142 1
= 6250 17
imp 6251 89
all 6252
imp 6253 89
= 6250 5
imp 6255 89
all 6256
imp 6257 89
* 512 1
= 6259 17
imp 6260 89
all 6261
imp 6262 89
= 6259 5
imp 6264 89
all 6265
imp 6266 89
imp 997 6267
imp 6263 6268
* 656 1
= 6270 17
imp 6271 89
all 6272
imp 6273 89
= 6270 5
imp 6275 89
all 6276
imp 6277 89
imp 997 6278
imp 6274 6279
all 6280
spec 1027 127 1758
spec 6281 1 6282
spec 6269 5 6283
= 231 512
imp 6285 89
all 6286
imp 6287 89
imp 2186 364
all 6289
all 6290
imp 6291 2806
imp 6292 89
imp 6293 89
imp 348 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 6267
imp 6288 6303
spec 1335 127 1758
spec 6304 1 6305
mp 507 6306 1758
mp 6178 6307 1758
mp 6258 6284 6308
imp 6291 2205
imp 6310 89
imp 6311 89
imp 348 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 6179
imp 2224 364
all 6322
all 6323
imp 6324 2243
imp 6325 89
imp 6326 89
imp 348 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6302 997
imp 6335 6336
all 6337
imp 2481 364
all 6339
all 6340
imp 6341 2501
imp 6342 89
imp 6343 89
imp 348 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 1446
all 6353
all 6354
imp 2123 6355
spec 1451 127 1758
spec 6356 17 6357
mp 147 6358 1758
spec 6338 1 6359
spec 6321 5 6360
mp 6178 6361 1758
mp 1363 6362 1758
mp 431 6309 6363
mp 6254 1758 6364
intro 6365
gen 6366
mp 6248 6249 6367
intro 6368
dne 6369
intro 6370
gen 6371
intro 6372
intro 6373
gen 6374
gen 6375
mp 1458 6246 6376
intro 6377
imp 2357 364
all 6379
all 6380
imp 6381 2378
imp 6382 89
imp 6383 89
imp 348 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 2442 364
all 6393
all 6394
imp 6395 2463
imp 6396 89
imp 6397 89
imp 348 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 6258
+ 2477 656
= 184 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 364
all 6413
all 6414
+ 867 142
s 6416
* 6417 5
s 6418
= 809 6419
imp 6420 89
all 6421
imp 6422 89
* 1 6419
+ 6424 127
= 17 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6423 6430
imp 6431 89
imp 6432 89
imp 6415 6433
imp 6434 89
imp 6435 89
imp 348 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 6267
all 6445
imp 6291 2402
imp 6447 89
imp 6448 89
imp 348 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6324 3997
imp 6458 89
imp 6459 89
imp 348 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
+ 2552 656
= 184 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 364
all 6474
all 6475
+ 2220 142
s 6477
* 6478 5
s 6479
= 809 6480
imp 6481 89
all 6482
imp 6483 89
* 1 6480
+ 6485 127
= 17 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6484 6491
imp 6492 89
imp 6493 89
imp 6476 6494
imp 6495 89
imp 6496 89
imp 348 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 1023
all 6506
all 6507
imp 6468 6508
spec 1410 142 1758
spec 6509 17 6510
mp 6457 6511 1758
spec 6446 1 6512
spec 6407 5 6513
imp 655 364
all 6515
all 6516
imp 6517 2646
imp 6518 89
imp 6519 89
imp 348 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
subst 6528 127 143 2661 1758
mp 6392 6514 6529
mp 405 1758 6530
intro 6531
gen 6532
mp 146 1758 6533
intro 6534
dne 6535
intro 6536
intro 6537
gen 6538
gen 6539
intro 6540
gen 6541
gen 6542
mp 1452 6378 6543
intro 6544
+ 834 917
= 184 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 364
all 6551
all 6552
+ 656 705
s 6554
* 6555 5
s 6556
= 809 6557
imp 6558 89
all 6559
imp 6560 89
* 1 6557
+ 6562 127
= 17 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6561 6568
imp 6569 89
imp 6570 89
imp 6553 6571
imp 6572 89
imp 6573 89
imp 348 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 1023
all 6583
imp 1407 6584
all 6585
imp 2726 364
all 6587
all 6588
imp 6589 2747
imp 6590 89
imp 6591 89
imp 348 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 997
all 6601
ind 1407
imp 2764 1023
spec 1338 5 1758
spec 6604 1 6605
imp 1418 2780
imp 6607 89
imp 6608 89
imp 348 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6178 2764
imp 6617 6618
imp 6302 119
imp 6320 6620
all 6621
spec 1367 17 1758
spec 6622 5 6623
spec 6619 1 6624
mp 1363 6625 1758
imp 6517 1663
imp 6627 89
imp 6628 89
imp 348 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
subst 6637 2825 17 2827 1758
mp 1290 6626 6638
mp 119 6606 6639
intro 6640
gen 6641
mp 6602 6603 6642
+ 867 663
= 184 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 364
all 6649
all 6650
+ 663 512
s 6652
* 6653 5
s 6654
= 809 6655
imp 6656 89
all 6657
imp 6658 89
* 1 6655
+ 6660 127
= 17 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6659 6666
imp 6667 89
imp 6668 89
imp 6651 6669
imp 6670 89
imp 6671 89
imp 348 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
s 148
* 6681 1
= 5 6682
imp 6683 89
imp 6680 6684
imp 6685 89
imp 6686 89
all 6687
s 1369
= 184 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 364
all 6694
all 6695
s 1378
* 6697 5
s 6698
= 809 6699
imp 6700 89
all 6701
imp 6702 89
* 1 6699
+ 6704 127
= 17 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6703 6710
imp 6711 89
imp 6712 89
imp 6696 6713
imp 6714 89
imp 6715 89
imp 348 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
s 6644
= 184 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 364
all 6730
all 6731
s 6653
* 6733 5
s 6734
= 809 6735
imp 6736 89
all 6737
imp 6738 89
* 1 6735
+ 6740 127
= 17 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 6739 6746
imp 6747 89
imp 6748 89
imp 6732 6749
imp 6750 89
imp 6751 89
imp 348 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
+ 2220 834
= 184 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 364
all 6766
all 6767
* 6689 5
s 6769
= 809 6770
imp 6771 89
all 6772
imp 6773 89
* 1 6770
+ 6775 127
= 17 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6774 6781
imp 6782 89
imp 6783 89
imp 6768 6784
imp 6785 89
imp 6786 89
imp 348 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
+ 512 127
s 6796
* 6797 1
= 5 6798
imp 6799 89
imp 6795 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6760 6805
spec 1300 150 1758
spec 6806 1 6807
+ 127 6
s 150
+ 142 183
= 6811 1
+ 5 127
+ 51 6813
= 1 6681
= 6681 1
+ 6813 51
+ 17 142
+ 6818 51
= 6819 1
+ 5 3215
+ 17 231
+ 51 25
= 6822 6823
+ 127 8
+ 5 128
= 6825 6826
all 6827
spec 34 5 1758
spec 6828 51 6829
spec 6824 127 6830
+ 5 3239
+ 17 3166
= 6833 25
refl 6832
law 6835
subst 6834 3239 3215 3243 6836
+ 6818 1
+ 17 143
= 6838 6839
= 174 6825
all 6841
spec 23 5 1758
spec 6842 127 6843
spec 6840 51 6844
subst 6820 6832 6821 6837 6845
subst 6820 6821 6814 6831 6846
s 6813
= 1 6819
+ 6813 0
s 6850
+ 6818 0
s 6852
= 6853 208
add0 6813
law 6855
refl 6851
law 6857
subst 6854 6850 6813 6856 6858
addS 6813 0
law 6860
subst 6820 6851 6848 6859 6861
refl 6817
law 6863
subst 6849 6817 6848 6862 6864
= 6681 208
spec 3241 5 3242
refl 6810
law 6868
subst 6866 150 6813 6867 6869
subst 6816 6848 6817 6865 6870
subst 6816 6817 6814 6847 6871
subst 6815 6810 6814 6872 6869
+ 51 5
+ 127 6874
+ 51 17
+ 142 6876
= 6877 1
+ 51 150
+ 51 148
= 6880 231
refl 6879
law 6882
subst 6881 150 6813 6867 6883
spec 3158 5 3164
subst 6878 6879 6814 6884 6885
= 6811 143
= 25 42
spec 15 5 1758
spec 6888 51 6889
= 1 6098
= 6098 1
+ 5 0
s 6893
s 2825
= 6895 208
add0 5
law 6897
refl 6894
law 6899
subst 6896 6893 5 6898 6900
addS 5 0
law 6902
subst 6892 6894 6 6901 6903
refl 6132
law 6905
subst 6891 6132 6 6904 6906
subst 3428 6132 6874 6890 6907
refl 6809
law 6909
subst 6887 6 6874 6908 6910
subst 6812 6875 6814 6886 6911
subst 6812 6814 6810 6873 6912
subst 6637 6809 6810 6913 1758
mp 6724 6808 6914
subst 278 5 6682 1758 3695
* 1 6681
* 5 6797
= 6918 1
* 1 17
* 1 142
+ 6920 6921
+ 1 6922
* 6797 5
= 1 6924
= 6924 1
+ 51 6818
* 6927 1
+ 127 512
+ 51 6929
* 6930 5
= 6931 1
* 6818 1
+ 55 6933
* 6929 5
+ 232 6935
= 6936 1
+ 1 6933
+ 5 6935
= 6939 8
= 6935 1
+ 70 6250
* 512 5
+ 163 6943
= 6944 1
+ 6920 6250
* 5 127
+ 6947 6943
+ 6947 1
= 6948 6949
* 1 512
= 6259 6951
spec 66 142 1758
spec 6952 1 6953
refl 6946
law 6955
subst 6950 6250 6921 6954 6956
+ 1 6943
= 6944 6958
* 1 127
= 401 6960
spec 66 17 1758
spec 6961 1 6962
refl 6942
law 6964
subst 6959 70 6920 6963 6965
subst 6945 6946 6922 6957 6966
* 6929 1
+ 401 6259
= 6968 6969
+ 142 5
* 6971 1
+ 6250 59
= 6972 6973
all 6974
spec 80 17 1758
spec 6975 142 6976
spec 6970 1 6977
subst 6941 6942 6922 6967 6978
refl 6938
law 6980
subst 6940 6933 6922 6979 6981
+ 1 6935
= 6936 6983
spec 56 1 1758
refl 6934
law 6986
subst 6984 55 1 6985 6987
subst 6937 6938 6923 6982 6988
* 6930 1
+ 55 6968
= 6990 6991
* 6874 1
+ 55 59
= 6993 6994
all 6995
spec 80 51 1758
spec 6996 6818 6997
spec 6992 1 6998
subst 6932 6934 6923 6989 6999
= 6924 64
= 6797 1
+ 6929 51
= 7003 1
+ 17 3154
+ 127 231
+ 51 128
= 7006 7007
+ 142 8
+ 5 143
= 7009 7010
all 7011
spec 34 17 1758
spec 7012 51 7013
spec 7008 142 7014
+ 127 3168
= 7016 128
refl 6833
law 7018
subst 7017 3166 3154 3174 7019
+ 6929 1
+ 127 2119
= 7021 7022
+ 6971 1
= 7024 7009
all 7025
spec 23 17 1758
spec 7026 142 7027
spec 7023 51 7028
subst 7004 6833 7005 7020 7029
subst 7004 7005 6927 7015 7030
s 6818
= 1 7003
+ 6929 0
s 7034
= 7035 208
add0 6818
law 7037
refl 6853
law 7039
subst 7036 6852 6818 7038 7040
addS 6818 0
law 7042
subst 7004 6853 7032 7041 7043
refl 6819
law 7045
subst 7033 6819 7032 7044 7046
= 6797 208
spec 3172 17 3173
refl 6681
law 7050
subst 7048 148 6818 7049 7051
subst 7002 7032 6819 7047 7052
subst 7002 6819 6927 7031 7053
refl 6682
law 7055
subst 7001 6681 6927 7054 7056
subst 6926 6928 6923 7000 7057
subst 6925 6682 6923 7058 7056
* 1 6927
* 5 6930
= 7061 1
* 1 6818
+ 52 7063
* 5 51
* 5 6929
+ 7065 7066
= 7067 1
+ 1 7063
+ 5 7066
= 7070 8
* 5 128
+ 6947 59
= 7072 7073
spec 74 1 1758
spec 73 17 7075
spec 7074 142 7076
refl 7069
law 7078
subst 7071 7063 6922 7077 7079
+ 1 7066
= 7067 7081
spec 53 1 1758
refl 7064
law 7084
subst 7082 52 1 7083 7085
subst 7068 7069 6923 7080 7086
* 5 231
+ 7065 59
= 7088 7089
spec 73 51 7075
spec 7090 6818 7091
subst 7062 7064 6923 7087 7092
= 6918 59
refl 6917
law 7095
subst 7094 6681 6927 7054 7096
subst 6919 7060 6923 7093 7097
subst 6919 6923 6682 7059 7098
= 6259 69
imp 7100 89
all 7101
imp 7102 89
imp 6263 7103
= 6270 69
imp 7105 89
all 7106
imp 7107 89
imp 6274 7108
all 7109
spec 412 127 1758
spec 7110 1 7111
spec 7104 6681 7112
imp 6795 6267
spec 7114 1 1758
mp 6680 7115 1758
mp 6258 7113 7116
subst 6267 6917 6682 7099 7117
subst 6267 6682 5 6916 7118
intro 7119
mp 6683 1758 1758
intro 7121
intro 7122
mp 6685 1758 7123
intro 7124
dne 7125
mp 6683 7120 7126
intro 7127
mp 6680 1758 1758
intro 7129
intro 7130
mp 6685 1758 7131
intro 7132
dne 7133
mp 6680 7128 7134
intro 7135
mp 6686 7136 1758
mp 6254 1758 7137
intro 7138
gen 7139
mp 6688 6915 7140
intro 7141
dne 7142
intro 7143
gen 7144
intro 7145
gen 7146
mp 6586 6643 7147
intro 7148
gen 7149
gen 7150
mp 1411 6545 7151
intro 7152
imp 1602 364
all 7154
all 7155
imp 7156 3466
imp 7157 89
imp 7158 89
imp 348 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7156 1622
imp 7168 89
imp 7169 89
imp 348 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 119
imp 7167 7179
all 7180
all 7181
imp 1367 7182
all 7183
imp 367 3496
imp 7185 89
imp 7186 89
imp 348 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 1230 119
imp 7195 7196
all 7197
all 7198
ind 1367
spec 1231 1 1758
mp 1230 7201 1758
subst 967 1 51 7202 3402
spec 1231 5 1758
mp 7195 7204 1758
subst 2764 51 1 7203 7205
intro 7206
intro 7207
gen 7208
gen 7209
mp 7199 7200 7210
= 17 451
imp 7212 89
imp 6178 7213
imp 7214 89
imp 7215 89
all 7216
imp 2042 364
all 7218
all 7219
imp 7220 3299
imp 7221 89
imp 7222 89
imp 348 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
= 5 715
imp 7232 89
imp 6302 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7231 7238
spec 1300 17 1758
spec 7239 5 7240
mp 7167 7241 1758
= 17 715
imp 7243 89
imp 6302 7244
imp 7245 89
imp 7246 89
all 7247
imp 7220 2061
imp 7249 89
imp 7250 89
imp 348 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 3334 364
all 7260
all 7261
imp 7262 3353
imp 7263 89
imp 7264 89
imp 348 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
* 707 1
= 5 7274
imp 7275 89
imp 6468 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7273 7281
spec 1300 127 1758
spec 7282 5 7283
mp 7259 7284 1758
= 4206 1
mp 7243 1758 1758
intro 7287
intro 7288
mp 7245 1758 7289
intro 7290
dne 7291
subst 1560 17 715 7292 4034
= 4206 7274
imp 6324 4048
imp 7295 89
imp 7296 89
imp 348 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 6468 2764
imp 7305 7306
imp 6341 4074
imp 7308 89
imp 7309 89
imp 348 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 119
imp 6352 7319
all 7320
spec 7321 5 1758
spec 7307 1 7322
= 127 712
imp 7324 89
imp 6320 7325
mp 6320 1758 1758
intro 7327
intro 7328
mp 7326 1758 7329
intro 7330
dne 7331
mp 6320 7323 7332
mp 6302 1758 1758
intro 7334
intro 7335
mp 7245 1758 7336
intro 7337
dne 7338
mp 6302 7333 7339
refl 712
law 7341
subst 7294 5 1 7340 7342
subst 7286 715 17 7293 7343
mp 7324 1758 1758
intro 7345
intro 7346
mp 7326 1758 7347
intro 7348
dne 7349
subst 4025 712 17 7344 7350
mp 4024 1758 7351
intro 7352
gen 7353
mp 7248 7285 7354
intro 7355
dne 7356
mp 37 1758 7357
intro 7358
gen 7359
mp 7217 7242 7360
intro 7361
dne 7362
intro 7363
intro 7364
gen 7365
gen 7366
intro 7367
gen 7368
mp 7184 7211 7369
mp 1368 7153 7370
intro 7371
spec 92 5 1758
subst 1023 5 1 1758 7373
intro 7374
gen 7375
gen 7376
mp 1339 7372 7377
intro 7378
imp 3556 89
all 7380
spec 485 5 1758
mp 388 7382 1758
= 17 58
imp 7384 89
imp 916 7385
imp 7386 89
imp 7387 89
all 7388
= 184 707
imp 7390 89
all 7391
imp 7392 89
imp 7393 364
all 7394
all 7395
* 1079 5
s 7397
= 706 7398
imp 7399 89
all 7400
imp 7401 89
* 1 7398
+ 7403 142
= 17 7404
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 7402 7409
imp 7410 89
imp 7411 89
imp 7396 7412
imp 7413 89
imp 7414 89
imp 348 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
spec 1300 1 1758
spec 1299 5 7424
subst 6528 17 208 1758 1758
mp 7423 7425 7426
= 6250 127
imp 7428 89
all 7429
imp 7430 89
spec 7429 1 1758
* 142 5
= 7433 1
subst 1560 17 58 1758 4034
= 7433 64
refl 401
law 7437
subst 7436 127 6 1758 7438
subst 7434 58 17 7435 7439
mp 402 7432 7440
intro 7441
intro 7442
mp 7384 1758 1758
intro 7444
intro 7445
mp 7386 1758 7446
intro 7447
dne 7448
mp 7384 7443 7449
intro 7450
mp 916 1758 1758
intro 7452
intro 7453
mp 7386 1758 7454
intro 7455
dne 7456
mp 916 7451 7457
intro 7458
mp 7387 7459 1758
mp 7431 1758 7460
intro 7461
gen 7462
mp 7389 7427 7463
intro 7464
dne 7465
mp 405 1758 7466
intro 7467
gen 7468
mp 7381 7383 7469
intro 7470
dne 7471
intro 7472
intro 7473
gen 7474
gen 7475
mp 1336 7379 7476
intro 7477
= 6250 2875
imp 7479 89
all 7480
= 6259 127
imp 7482 89
all 7483
imp 7484 89
+ 3135 1
= 7486 142
imp 7487 89
all 7488
imp 7489 89
subst 1560 17 0 1758 4034
spec 102 142 1758
subst 6278 0 17 7491 7492
intro 7493
= 128 0
imp 7495 89
all 7496
imp 7497 89
spec 1322 17 1758
+ 3144 1
+ 0 142
= 7500 7501
imp 7502 89
all 7503
imp 7504 89
+ 0 5
= 7024 7506
imp 7507 89
all 7508
imp 7509 89
= 143 0
imp 7511 89
all 7512
imp 7513 89
imp 7510 7514
= 3181 18
imp 7516 89
all 7517
imp 7518 89
imp 7519 2886
all 7520
spec 181 17 1758
spec 7521 0 7522
spec 7515 127 7523
= 7486 7501
imp 7525 89
all 7526
imp 7527 89
= 7500 3135
imp 7529 89
all 7530
imp 7531 89
= 3178 3146
imp 7533 89
all 7534
imp 7535 89
+ 3146 1
= 7537 5
imp 7538 89
all 7539
imp 7540 89
= 3178 5
imp 7542 89
all 7543
imp 7544 89
imp 7541 7545
imp 7536 7546
+ 0 127
+ 512 656
+ 7549 1
= 7550 17
imp 7551 89
all 7552
imp 7553 89
= 7550 5
imp 7555 89
all 7556
imp 7557 89
imp 123 7558
imp 7554 7559
all 7560
+ 17 127
spec 140 7562 1758
spec 7561 2875 7563
spec 7547 7548 7564
= 7562 2875
= 3144 1
imp 7567 7545
spec 125 7562 1758
spec 7568 2875 7569
= 1 3135
spec 3241 17 3242
refl 2875
law 7573
subst 7571 2875 7562 7572 7574
mp 7566 7570 7575
mp 7532 7565 7576
= 143 7501
imp 7578 89
all 7579
imp 7580 89
= 7537 512
imp 7582 89
all 7583
imp 7584 89
imp 2123 7541
imp 7585 7586
+ 1713 1
= 7588 17
imp 7589 89
all 7590
imp 7591 89
= 7588 5
imp 7593 89
all 7594
imp 7595 89
imp 123 7596
imp 7592 7597
all 7598
spec 140 2875 1758
spec 7599 127 7600
spec 7587 7548 7601
mp 7490 7602 1758
= 127 7548
imp 4025 2123
spec 125 127 1758
spec 7605 7548 7606
= 1 7501
spec 3 127 1758
refl 7548
law 7610
subst 7608 7548 127 7609 7611
mp 7604 7607 7612
mp 7581 7603 7613
mp 7528 7577 7614
mp 7505 7524 7615
mp 7498 7499 7616
mp 4780 7494 7617
intro 7618
+ 6943 1
= 7620 142
imp 7621 89
all 7622
imp 7623 89
= 7486 6943
imp 7625 89
all 7626
imp 7627 89
* 656 17
= 7537 7629
imp 7630 89
all 7631
imp 7632 89
+ 7629 1
= 7634 5
imp 7635 89
all 7636
imp 7637 89
imp 7638 7541
imp 7633 7639
spec 7599 6250 7600
spec 7640 127 7641
= 2875 6250
= 3135 1
imp 7644 7541
spec 125 2875 1758
spec 7645 6250 7646
= 1 6943
refl 6250
law 7649
subst 7648 6250 2875 1758 7650
mp 7643 7647 7651
mp 7628 7642 7652
* 512 17
+ 7654 1
= 7655 142
imp 7656 89
all 7657
imp 7658 89
= 7620 7654
imp 7660 89
all 7661
imp 7662 89
* 656 127
= 7634 7664
imp 7665 89
all 7666
imp 7667 89
+ 7664 1
= 7669 5
imp 7670 89
all 7671
imp 7672 89
imp 7673 7638
imp 7668 7674
* 663 127
+ 7676 1
= 7677 17
imp 7678 89
all 7679
imp 7680 89
= 7677 5
imp 7682 89
all 7683
imp 7684 89
imp 123 7685
imp 7681 7686
all 7687
spec 140 6250 1758
spec 7688 7433 7689
spec 7675 127 7690
= 2119 512
imp 7692 89
all 7693
imp 7694 89
= 3229 656
imp 7696 89
all 7697
imp 7698 89
* 656 5
= 7634 7700
imp 7701 89
all 7702
imp 7703 89
imp 123 7704
imp 7699 7705
= 4455 663
imp 7707 89
all 7708
imp 7709 89
* 663 17
+ 7711 1
* 663 5
= 7712 7713
imp 7714 89
all 7715
imp 7716 89
imp 123 7717
imp 7710 7718
all 7719
= 4464 127
imp 7721 89
all 7722
imp 7723 89
* 834 17
+ 7725 1
= 7726 163
imp 7727 89
all 7728
imp 7729 89
imp 123 7730
imp 7724 7731
all 7732
all 7733
spec 172 142 1758
spec 7734 142 7735
spec 7720 1 7736
spec 7706 5 7737
spec 107 142 1758
mp 7695 7738 7739
imp 435 427
spec 221 5 1758
spec 7741 1 7742
mp 215 7743 1758
mp 219 7740 7744
mp 7663 7691 7745
= 7433 127
= 7654 1
imp 7748 7673
spec 125 7433 1758
spec 7749 127 7750
mp 7747 7751 1758
mp 7659 7746 7752
mp 7624 7653 7753
mp 7490 7619 7754
mp 7485 1758 7755
intro 7756
= 6270 142
imp 7758 89
all 7759
imp 7760 89
spec 7759 1 1758
+ 142 6259
= 7763 3135
+ 1 7700
= 7765 3240
= 7700 142
imp 7766 7767
+ 1 7711
= 7769 13
= 7711 5
imp 7770 7771
all 7772
spec 46 6259 1758
spec 7773 127 7774
spec 7768 142 7775
+ 512 7700
= 7777 1
+ 7654 6259
+ 7664 7700
= 7780 1
* 512 25
* 656 150
= 7783 1
= 7783 6270
refl 7782
law 7786
subst 7785 25 5 1758 7787
subst 7784 6943 3135 1758 7788
= 1 7783
* 656 128
+ 7664 6270
= 7791 7792
* 663 8
* 663 1
+ 7713 7795
= 7794 7796
all 7797
spec 74 512 1758
spec 7798 17 7799
spec 7793 1 7800
subst 7790 7782 7779 7801 7787
subst 7781 7782 3135 7789 7802
= 7777 7765
= 1 7664
refl 7654
law 7806
subst 7805 7654 142 1758 7807
refl 7763
law 7809
subst 7804 142 7654 7808 7810
subst 7778 7779 3135 7803 7811
mp 7764 7776 7812
mp 7482 7762 7813
intro 7814
mp 7761 1758 7815
intro 7816
gen 7817
mp 122 1758 7818
intro 7819
dne 7820
mp 7485 1758 7821
intro 7822
mp 215 7757 7823
intro 7824
dne 7825
mp 7485 1758 7826
intro 7827
gen 7828
mp 7481 1758 7829
intro 7830
dne 7831
mp 6254 1758 7832
intro 7833
gen 7834
mp 404 1758 7835
intro 7836
dne 7837
intro 7838
intro 7839
gen 7840
gen 7841
gen 7842
mp 1332 7478 7843
intro 7844
mp 1321 3529 1758
mp 112 7846 3534
intro 7847
gen 7848
mp 1323 7845 7849
intro 7850
= 51 1
imp 7852 89
imp 966 7853
spec 204 51 1758
spec 7854 1 7855
mp 966 7856 6201
subst 967 1 51 1758 3402
mp 7852 7857 7858
intro 7859
spec 1313 1 1758
mp 1312 7861 1758
mp 276 7860 7862
intro 7863
intro 7864
gen 7865
mp 1317 7851 7866
intro 7867
spec 1307 1 1758
spec 1306 51 7869
mp 1312 7870 1758
spec 97 1 1758
mp 97 7871 7872
intro 7873
gen 7874
mp 1314 7868 7875
intro 7876
spec 3677 1 3678
imp 207 136
imp 1023 7879
spec 1006 5 1758
spec 7880 1 7881
mp 997 7882 1758
mp 207 7883 1758
mp 123 7878 7884
spec 1006 1 1758
spec 1005 5 7886
mp 431 7887 1758
mp 999 7888 1758
mp 219 7885 7889
mp 119 1758 7890
intro 7891
subst 278 5 0 1758 3695
subst 119 0 5 7893 1758
intro 7894
= 48 17
imp 7896 89
all 7897
imp 7898 89
spec 992 5 1758
subst 275 1 0 1758 1758
mp 7899 7900 7901
mp 998 7895 7902
subst 967 1 5 7903 3402
mp 119 1758 7904
intro 7905
mp 207 7892 7906
intro 7907
dne 7908
mp 119 1758 7909
intro 7910
subst 2764 0 1 6122 1758
intro 7912
spec 992 1 1758
subst 431 5 0 1758 1758
mp 991 7914 7915
mp 206 7913 7916
mp 119 1758 7917
intro 7918
mp 999 7911 7919
intro 7920
dne 7921
intro 7922
intro 7923
gen 7924
gen 7925
mp 1308 7877 7926
intro 7927
imp 1256 392
all 7929
imp 1303 7930
all 7931
imp 1230 392
all 7933
ind 1303
spec 383 0 1758
subst 392 51 1 7203 7936
intro 7937
gen 7938
mp 7934 7935 7939
= 5 451
imp 7941 89
imp 6178 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7178 7947
spec 1300 5 1758
spec 7948 1 7949
mp 1256 7950 1758
subst 278 5 1291 1758 3695
= 231 446
imp 7953 89
all 7954
imp 7955 89
= 231 705
imp 7957 89
all 7958
imp 7959 89
= 231 712
imp 7961 89
all 7962
imp 7963 89
imp 392 7964
imp 7960 7965
spec 399 183 1758
spec 7966 1 7967
spec 383 17 1758
mp 7956 7968 7969
imp 6178 392
spec 7971 1 1758
mp 1290 7972 1758
mp 392 7970 7973
subst 392 1291 5 7952 7974
intro 7975
mp 1292 1758 1758
intro 7977
intro 7978
mp 1294 1758 7979
intro 7980
dne 7981
mp 1292 7976 7982
intro 7983
mp 1290 1758 1758
intro 7985
intro 7986
mp 1294 1758 7987
intro 7988
dne 7989
mp 1290 7984 7990
intro 7991
mp 1295 7992 1758
mp 388 1758 7993
intro 7994
gen 7995
mp 1297 7951 7996
intro 7997
dne 7998
intro 7999
gen 8000
intro 8001
gen 8002
mp 7932 7940 8003
mp 1304 7928 8004
intro 8005
imp 7217 89
= 127 715
imp 8008 89
imp 6302 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
= 142 7274
imp 8015 89
imp 6468 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
spec 8019 1 1758
= 142 341
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
imp 340 8027
imp 8028 89
= 656 356
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 355 8034
imp 8035 89
imp 4263 8036
imp 1415 8037
all 8038
all 8039
imp 8040 4299
imp 8041 89
imp 8042 89
imp 8029 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
spec 6300 17 1758
= 267 4310
imp 8050 89
all 8051
imp 8052 89
+ 4315 51
= 127 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8053 8059
imp 8060 89
= 351 4325
imp 8062 89
all 8063
imp 8064 89
+ 4330 349
= 512 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 8065 8071
imp 8072 89
imp 891 8073
imp 1260 8074
all 8075
all 8076
imp 8077 4221
imp 8078 89
imp 8079 89
imp 8061 8080
imp 8081 89
spec 8046 5 1758
mp 8061 1758 1758
+ 1649 1
= 8085 4385
imp 8086 89
all 8087
imp 8088 89
+ 4390 1648
= 656 8090
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 8089 8095
imp 8096 89
imp 4383 8097
imp 4370 8098
= 351 4419
imp 8100 89
all 8101
imp 8102 89
+ 4424 349
= 663 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8103 8109
imp 8110 89
imp 672 8111
imp 3334 8112
all 8113
spec 8114 5 1758
spec 8099 1 8115
mp 1602 8116 4487
mp 891 8117 1758
intro 8118
intro 8119
gen 8120
gen 8121
mp 8077 1758 8122
mp 4220 8123 1758
intro 8124
mp 8079 8084 8125
intro 8126
mp 8082 8083 8127
intro 8128
mp 8048 8049 8129
intro 8130
mp 6302 1758 8131
+ 1265 1
= 8133 4505
imp 8134 89
all 8135
imp 8136 89
+ 4510 1264
= 127 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8137 8143
imp 8144 89
spec 4559 715 4628
mp 4530 8146 1758
+ 1420 1
= 8148 4532
imp 8149 89
all 8150
imp 8151 89
+ 4537 1419
= 142 8153
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 8152 8158
imp 8159 89
imp 4669 8160
imp 4654 8161
imp 1602 8074
all 8163
spec 8164 142 1758
spec 8162 1 8165
mp 4650 8166 4693
mp 4220 8167 1758
mp 8145 8147 8168
mp 8008 8132 8169
intro 8170
mp 8011 8022 8171
intro 8172
mp 8021 1758 8173
intro 8174
gen 8175
mp 4222 4236 8176
intro 8177
dne 8178
intro 8179
mp 1246 1758 4732
intro 8181
dne 8182
mp 1244 8180 8183
intro 8184
mp 924 1758 1758
intro 8186
intro 8187
mp 1246 1758 8188
intro 8189
dne 8190
mp 924 8185 8191
intro 8192
mp 1247 1758 1758
intro 8194
intro 8195
mp 1249 1758 8196
intro 8197
dne 8198
mp 1247 8193 8199
intro 8200
mp 348 1758 1758
intro 8202
intro 8203
mp 1249 1758 8204
intro 8205
dne 8206
mp 348 8201 8207
intro 8208
mp 1250 8209 1758
mp 8014 1758 8210
intro 8211
gen 8212
mp 1252 1758 8213
intro 8214
dne 8215
mp 8007 1758 8216
intro 8217
gen 8218
mp 1255 1758 8219
intro 8220
dne 8221
intro 8222
gen 8223
gen 8224
mp 1301 8006 8225
intro 8226
= 17 51
spec 4806 51 4859
mp 1218 8229 1758
mp 348 8230 1758
intro 8231
mp 1220 1758 4866
intro 8233
dne 8234
mp 1218 8232 8235
intro 8236
mp 367 1758 1758
intro 8238
intro 8239
mp 1220 1758 8240
intro 8241
dne 8242
mp 367 8237 8243
intro 8244
mp 1221 1758 1758
intro 8246
intro 8247
mp 1223 1758 8248
intro 8249
dne 8250
mp 1221 8245 8251
intro 8252
mp 1223 1758 8204
intro 8254
dne 8255
mp 348 8253 8256
intro 8257
mp 1224 8258 1758
mp 8228 1758 8259
intro 8260
gen 8261
mp 1226 1758 8262
intro 8263
dne 8264
mp 1098 1758 8265
intro 8266
gen 8267
mp 1229 1758 8268
intro 8269
dne 8270
intro 8271
gen 8272
mp 1232 8227 8273
intro 8274
imp 527 1205
all 8276
all 8277
= 7 6
imp 8279 89
all 8280
imp 8281 89
= 7 183
imp 8283 89
all 8284
imp 8285 89
imp 8286 1205
spec 8277 208 1758
spec 8287 1 8288
spec 107 208 1758
mp 8282 8289 8290
gen 8291
intro 8292
all 8287
imp 8277 8294
all 8295
= 7 0
imp 8297 89
all 8298
imp 8299 89
imp 8300 1205
all 8301
ind 8277
spec 196 1 1758
imp 112 201
imp 250 8305
= 809 17
imp 8307 89
all 8308
imp 8309 89
imp 123 3418
imp 8310 8311
all 8312
spec 140 208 1758
spec 8313 0 8314
spec 8306 1 8315
mp 8300 8316 1758
mp 112 8317 3534
mp 195 8304 8318
intro 8319
dne 8320
intro 8321
gen 8322
mp 8302 8303 8323
spec 1018 1 1758
imp 7853 966
imp 392 8326
spec 225 51 1758
spec 8327 1 8328
imp 6113 392
imp 112 8330
spec 225 0 1758
spec 8331 1 8332
mp 112 8333 3534
refl 0
law 8335
subst 206 0 1 1758 8336
mp 206 1758 8337
intro 8338
mp 6113 8334 8339
mp 392 8329 8340
refl 51
law 8342
subst 276 51 1 1758 8343
mp 276 1758 8344
intro 8345
mp 7853 8341 8346
mp 966 8325 8347
mp 974 8348 1758
imp 973 1176
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 567 1205
spec 8355 1 1758
mp 527 8356 1758
mp 966 7856 1758
mp 7852 8358 7858
intro 8359
mp 277 8357 8360
imp 641 89
imp 973 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
spec 8365 1 1758
imp 1023 997
imp 6158 8369
spec 1027 1 1758
spec 1026 5 8371
spec 8370 17 8372
mp 431 8373 1758
mp 6158 8374 1758
mp 275 2319 8375
intro 8376
mp 8351 8368 8377
intro 8378
intro 8379
mp 431 1758 1758
intro 8381
intro 8382
mp 1200 1758 8383
intro 8384
dne 8385
mp 431 8380 8386
intro 8387
mp 1200 1758 2321
intro 8389
dne 8390
mp 973 8388 8391
intro 8392
mp 1201 8393 1758
mp 8367 1758 8394
intro 8395
gen 8396
mp 1203 8361 8397
intro 8398
dne 8399
intro 8400
mp 527 1758 1758
intro 8402
intro 8403
mp 1009 1758 8404
intro 8405
dne 8406
mp 527 8401 8407
intro 8408
mp 1009 1758 6198
intro 8410
dne 8411
mp 966 8409 8412
intro 8413
mp 1010 1758 1758
intro 8415
intro 8416
mp 1012 1758 8417
intro 8418
dne 8419
mp 1010 8414 8420
intro 8421
mp 1012 1758 8383
intro 8423
dne 8424
mp 431 8422 8425
intro 8426
mp 1013 8427 1758
mp 8354 1758 8428
intro 8429
gen 8430
mp 1015 8349 8431
intro 8432
dne 8433
mp 1204 1758 8434
intro 8435
imp 92 89
imp 973 8437
imp 8438 89
spec 1202 1 1758
spec 92 1 1758
mp 92 2319 8441
intro 8442
mp 8439 8440 8443
intro 8444
mp 1204 1758 8445
intro 8446
mp 974 8436 8447
intro 8448
dne 8449
mp 1204 1758 8450
intro 8451
* 266 1
= 8453 5
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 1199 8458
imp 8459 89
spec 1202 266 1758
mp 1199 1758 1758
spec 102 266 1758
subst 8457 0 1 6122 8463
mp 8457 8462 8464
intro 8465
mp 8460 8461 8466
intro 8467
mp 1204 1758 8468
intro 8469
mp 207 8452 8470
intro 8471
dne 8472
intro 8473
intro 8474
= 7 142
imp 8476 89
all 8477
imp 8478 89
imp 8479 1205
spec 8480 1 1758
imp 136 201
imp 884 8482
spec 8313 5 8314
spec 8483 17 8484
mp 527 8485 1758
spec 5560 17 5561
mp 730 8487 1758
mp 523 8486 8488
mp 567 8481 8489
intro 8490
gen 8491
mp 8277 8475 8492
intro 8493
gen 8494
intro 8495
gen 8496
mp 8296 8324 8497
mp 8278 8293 8498
mp 1206 8275 8499
intro 8500
= 8 51
imp 8502 89
all 8503
imp 8504 89
imp 1192 89
imp 8505 8506
imp 966 8507
all 8508
s 266
+ 8510 1
* 266 266
= 8511 8512
imp 8513 89
all 8514
imp 8515 89
= 8511 1049
imp 8517 89
all 8518
imp 8519 89
imp 219 8506
imp 966 8521
all 8522
imp 8523 1199
imp 8520 8524
imp 1188 8525
spec 1183 266 1758
spec 8526 51 8527
+ 266 0
= 8529 266
spec 1186 0 1758
= 8529 1
+ 51 51
= 1 8533
= 8533 1
+ 51 0
s 8536
= 8537 208
add0 51
law 8539
refl 8537
law 8541
subst 8538 8536 51 8540 8542
addS 51 0
law 8544
subst 8535 8537 266 8543 8545
refl 8533
law 8547
subst 8534 8533 266 8546 8548
refl 266
law 8550
subst 1193 266 8533 8549 8551
+ 8533 0
add0 8533
law 8554
+ 1 0
= 8529 8556
refl 8529
law 8558
subst 8557 266 8533 8549 8559
subst 8532 8553 8533 8555 8560
subst 8532 8533 266 8552 8561
mp 8530 8531 8562
intro 8563
mp 1188 8528 8564
+ 8510 51
= 8566 8512
spec 8514 51 1758
= 8566 1
+ 51 8533
+ 51 8570
= 1 8512
= 8512 1
* 8533 8533
= 8574 1
+ 8533 8533
+ 8533 1
+ 51 231
= 8577 8578
+ 6874 1
+ 51 8
= 8580 8581
all 8582
spec 23 51 1758
spec 8583 51 8584
spec 8579 8533 8585
* 51 8533
+ 8587 8587
= 8588 1
+ 8533 8587
= 8590 8577
= 8587 1
+ 1035 1035
= 8593 1
+ 51 1035
= 8595 231
spec 56 51 1758
refl 8595
law 8598
subst 8596 1035 51 8597 8599
+ 1 1035
= 8593 8601
refl 8593
law 8603
subst 8602 1035 51 8597 8604
subst 8594 8595 8533 8600 8605
* 51 231
+ 1035 55
= 8607 8608
* 51 8
+ 232 55
= 8610 8611
all 8612
spec 74 51 1758
spec 8613 51 8614
spec 8609 51 8615
subst 8592 8593 8533 8606 8616
refl 8590
law 8618
subst 8591 8587 8533 8617 8619
+ 1 8587
= 8588 8621
refl 8588
law 8623
subst 8622 8587 8533 8617 8624
subst 8589 8590 8576 8620 8625
* 8533 1
+ 55 55
= 8627 8628
spec 6996 51 6997
spec 8629 8533 8630
subst 8575 8588 8576 8626 8631
subst 8575 8576 8571 8586 8632
* 8533 266
= 8634 8627
refl 8634
law 8636
subst 8635 266 8533 8549 8637
* 1 266
= 8512 8639
refl 8512
law 8641
subst 8640 266 8533 8549 8642
subst 8573 8634 8574 8638 8643
subst 8573 8574 8571 8633 8644
subst 8572 8512 8571 8645 8642
+ 8570 51
= 8647 1
+ 8533 51
+ 51 8649
= 8650 231
spec 8579 51 8585
refl 8650
law 8653
subst 8651 8649 8570 8652 8654
+ 8570 1
+ 51 8577
= 8656 8657
spec 8583 8533 8584
spec 8658 51 8659
subst 8648 8650 8571 8655 8660
= 8566 6108
= 8510 1
s 8533
= 1 8649
= 8649 1
s 8553
= 8667 208
refl 8667
law 8669
subst 8668 8553 8533 8555 8670
addS 8533 0
law 8672
subst 8666 8667 8664 8671 8673
refl 8649
law 8675
subst 8665 8649 8664 8674 8676
= 8510 208
refl 8510
law 8679
subst 8678 266 8533 8549 8680
subst 8663 8664 8649 8677 8681
subst 8663 8649 8570 8652 8682
refl 8566
law 8684
subst 8662 8510 8570 8683 8685
subst 8569 8647 8571 8661 8686
subst 8569 8571 8512 8646 8687
mp 8567 8568 8688
intro 8689
mp 8516 8565 8690
= 267 51
imp 8692 89
all 8693
imp 8694 89
spec 196 51 1758
imp 123 966
imp 271 8697
all 8698
spec 140 266 1758
spec 8699 1 8700
spec 8698 51 8701
mp 966 8702 1758
mp 8505 8703 1758
mp 8695 8696 8704
intro 8705
intro 8706
intro 8707
gen 8708
mp 8509 8691 8709
mp 1199 8501 8710
intro 8711
= 1055 142
imp 8713 89
all 8714
imp 8715 89
= 706 1049
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 8716 8721
imp 8722 89
imp 8723 123
all 8724
imp 8725 1176
imp 966 8726
all 8727
imp 8728 89
imp 271 8729
imp 8730 89
imp 284 8731
imp 8731 284
imp 8733 89
imp 8732 8734
spec 1174 5 1758
mp 8733 1758 1758
intro 8737
intro 8738
mp 8735 8736 8739
intro 8740
dne 8741
mp 271 1758 1758
imp 427 8362
imp 966 8744
spec 8745 1 1758
mp 966 8746 1758
imp 3418 89
imp 8748 427
spec 1045 5 1758
spec 8749 1 8750
imp 8723 89
all 8752
spec 1096 17 1758
= 706 142
imp 8755 89
all 8756
imp 8757 89
spec 196 127 1758
* 446 446
+ 8760 1
= 8761 142
imp 8762 89
all 8763
imp 8764 89
= 706 8760
imp 8766 89
all 8767
imp 8768 89
* 705 705
= 1768 8770
imp 8771 89
all 8772
imp 8773 89
+ 8770 1
= 8775 5
imp 8776 89
all 8777
imp 8778 89
= 1768 5
imp 8780 89
all 8781
imp 8782 89
imp 8779 8783
imp 8774 8784
= 2131 17
imp 8786 89
all 8787
imp 8788 89
= 2131 5
imp 8790 89
all 8791
imp 8792 89
imp 123 8793
imp 8789 8794
all 8795
* 183 183
spec 140 446 1758
spec 8796 8797 8798
spec 8785 127 8799
mp 8769 8800 1758
= 8761 487
imp 8802 89
all 8803
imp 8804 89
= 8775 1140
imp 8806 89
all 8807
imp 8808 89
= 1141 5
imp 8810 89
all 8811
imp 8812 89
imp 8813 8779
imp 8809 8814
* 707 707
+ 8816 1
= 8817 17
imp 8818 89
all 8819
imp 8820 89
= 8817 5
imp 8822 89
all 8823
imp 8824 89
imp 123 8825
imp 8821 8826
all 8827
* 1 1
spec 140 8797 1758
spec 8828 8829 8830
spec 8815 127 8831
= 8775 69
imp 8833 89
all 8834
imp 8835 89
imp 4478 8836
imp 4474 8837
= 1768 127
imp 8839 89
all 8840
imp 8841 89
+ 4206 1
= 8843 163
imp 8844 89
all 8845
imp 8846 89
imp 123 8847
imp 8842 8848
all 8849
= 2131 127
imp 8851 89
all 8852
imp 8853 89
* 917 17
+ 8855 1
= 8856 163
imp 8857 89
all 8858
imp 8859 89
imp 123 8860
imp 8854 8861
all 8862
all 8863
spec 172 183 1758
spec 8864 1 8865
spec 8850 183 8866
spec 8838 1 8867
imp 136 4478
imp 1113 8869
= 1768 17
imp 8871 89
all 8872
imp 8873 89
imp 123 8783
imp 8874 8875
all 8876
spec 140 183 1758
spec 8877 5 8878
spec 8870 1 8879
mp 8310 8880 1758
= 1055 512
imp 8882 89
all 8883
imp 8884 89
= 1768 1049
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8885 8890
imp 8891 89
imp 8892 136
spec 8893 1 1758
mp 8723 8894 1758
mp 123 8881 8895
mp 3418 8868 8896
mp 3418 8897 8896
mp 8805 8832 8898
mp 8716 1758 1758
intro 8900
intro 8901
mp 8722 1758 8902
intro 8903
dne 8904
mp 8716 8899 8905
mp 8765 8801 8906
mp 8758 8759 8907
mp 89 1758 8908
intro 8909
gen 8910
mp 8753 8754 8911
intro 8912
dne 8913
intro 8914
mp 1043 8751 8915
mp 219 8747 8916
mp 275 8917 1758
intro 8918
intro 8919
intro 8920
gen 8921
mp 8728 8743 8922
intro 8923
mp 8731 8742 8924
intro 8925
intro 8926
intro 8927
gen 8928
gen 8929
mp 1184 8712 8930
intro 8931
mp 966 1758 6201
imp 1156 89
all 8934
spec 1096 5 1758
imp 3418 974
imp 1559 8937
imp 1023 8938
spec 1108 5 1758
spec 8939 17 8940
mp 6158 8941 1758
mp 271 8942 1758
= 809 183
imp 8944 89
all 8945
imp 8946 89
imp 201 3418
imp 8947 8948
spec 4481 208 4482
spec 8949 17 8950
imp 136 5559
spec 190 5 1758
spec 8952 1 8953
imp 8723 136
spec 8955 1 1758
mp 1156 8956 1758
mp 123 8954 8957
mp 188 8951 8958
imp 8723 8479
spec 1138 17 1758
mp 1559 1758 1758
intro 8962
intro 8963
mp 1565 1758 8964
intro 8965
dne 8966
mp 1559 8961 8967
spec 8960 1 8968
mp 1156 8969 1758
mp 567 8959 8970
mp 884 8943 8971
mp 1566 8972 1758
mp 89 1758 8973
intro 8974
gen 8975
mp 8935 8936 8976
intro 8977
dne 8978
intro 8979
intro 8980
intro 8981
gen 8982
mp 1166 8933 8983
intro 8984
intro 8985
mp 1170 1758 8986
mp 966 8325 1758
mp 974 8988 1758
imp 8892 123
all 8990
imp 8991 8362
imp 966 8992
spec 8993 1 1758
imp 4780 89
spec 1002 1 1758
spec 1001 17 8996
= 64 17
spec 273 5 1758
* 5 17
= 9000 1
= 1 69
= 70 6920
spec 66 5 1758
spec 9003 1 9004
refl 59
law 9006
subst 9002 59 64 9005 9007
subst 9001 59 17 1758 9008
mp 8998 8999 9009
intro 9010
mp 275 8997 9011
= 0 17
spec 6114 17 6115
spec 6187 17 6192
mp 6185 9015 6194
mp 1559 9016 1758
mp 637 9014 9017
mp 9013 9018 7491
intro 9019
mp 8995 9012 9020
mp 206 9021 8337
intro 9022
mp 6113 8334 9023
mp 392 8329 9024
= 5 17
imp 3418 5551
spec 204 5 1758
spec 9027 17 9028
mp 884 9029 1758
= 70 17
spec 53 5 1758
subst 9031 51 1 7858 9032
subst 9002 59 5 9033 9007
subst 2764 59 17 1758 9034
mp 9026 9030 9035
intro 9036
mp 276 9037 8344
intro 9038
mp 7853 9025 9039
mp 966 8994 9040
= 1141 142
imp 9042 89
all 9043
imp 9044 89
* 127 127
+ 9046 1
= 9047 512
imp 9048 89
all 9049
imp 9050 89
imp 9051 8893
= 1141 656
imp 9053 89
all 9054
imp 9055 89
= 1055 656
imp 9057 89
all 9058
imp 9059 89
= 2131 1049
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 9060 9065
imp 9066 89
imp 9067 123
imp 9056 9068
all 9069
spec 1160 127 1758
spec 9070 5 9071
spec 9052 1 9072
+ 496 1
= 9074 142
imp 9075 89
all 9076
imp 9077 89
= 1141 496
imp 9079 89
all 9080
imp 9081 89
* 142 127
= 9047 9083
imp 9084 89
all 9085
imp 9086 89
+ 9083 1
= 9088 5
imp 9089 89
all 9090
imp 9091 89
= 9047 5
imp 9093 89
all 9094
imp 9095 89
imp 9092 9096
imp 9087 9097
* 142 142
+ 9099 1
= 9100 17
imp 9101 89
all 9102
imp 9103 89
= 9100 5
imp 9105 89
all 9106
imp 9107 89
imp 123 9108
imp 9104 9109
all 9110
spec 140 487 1758
spec 9111 69 9112
spec 9098 127 9113
= 25 17
imp 9115 89
all 9116
imp 9117 89
= 128 142
imp 9119 89
all 9120
imp 9121 89
= 9047 7433
imp 9123 89
all 9124
imp 9125 89
imp 136 9126
imp 9122 9127
= 143 512
imp 9129 89
all 9130
imp 9131 89
= 162 6943
imp 9133 89
all 9134
imp 9135 89
imp 123 9136
imp 9132 9137
all 9138
= 2119 127
imp 9140 89
all 9141
imp 9142 89
= 7655 163
imp 9144 89
all 9145
imp 9146 89
imp 123 9147
imp 9143 9148
all 9149
all 9150
spec 172 5 1758
spec 9151 17 9152
spec 9139 5 9153
spec 9128 5 9154
imp 132 89
imp 779 89
imp 9157 511
spec 221 17 1758
spec 9158 5 9159
mp 9156 9160 1758
mp 523 9155 9161
spec 107 5 1758
mp 9118 9162 9163
mp 9082 9114 9164
= 69 127
= 496 1
imp 9167 9092
spec 125 69 1758
spec 9168 127 9169
mp 9166 9170 1758
mp 9078 9165 9171
mp 9045 9073 9172
mp 8723 9173 1758
intro 9174
gen 9175
mp 8725 9041 9176
mp 275 9177 9011
mp 89 1758 9178
intro 9179
all 8955
spec 8993 5 1758
mp 271 9182 1758
= 9047 142
imp 9184 89
all 9185
imp 9186 89
= 9100 512
imp 9188 89
all 9189
imp 9190 89
imp 8892 779
imp 9191 9192
spec 9070 17 9071
spec 9193 1 9194
= 9047 496
imp 9196 89
all 9197
imp 9198 89
= 9100 9083
imp 9200 89
all 9201
imp 9202 89
imp 9092 9108
imp 9203 9204
* 512 512
+ 9206 1
= 9207 17
imp 9208 89
all 9209
imp 9210 89
= 9207 5
imp 9212 89
all 9213
imp 9214 89
imp 123 9215
imp 9211 9216
all 9217
spec 140 1140 1758
spec 9218 69 9219
spec 9205 127 9220
= 128 127
imp 9222 89
all 9223
imp 9224 89
= 143 142
imp 9226 89
all 9227
imp 9228 89
= 9100 7433
imp 9230 89
all 9231
imp 9232 89
imp 779 9233
imp 9229 9234
= 7655 6943
imp 9236 89
all 9237
imp 9238 89
imp 123 9239
imp 7695 9240
all 9241
= 3229 127
imp 9243 89
all 9244
imp 9245 89
= 7634 163
imp 9247 89
all 9248
imp 9249 89
imp 123 9250
imp 9246 9251
all 9252
all 9253
spec 172 17 1758
spec 9254 17 9255
spec 9242 17 9256
spec 9235 5 9257
spec 107 17 1758
mp 9225 9258 9259
mp 132 9260 1758
mp 9199 9221 9261
mp 9078 9262 9171
mp 9187 9195 9263
mp 8723 9264 1758
intro 9265
gen 9266
mp 9181 9183 9267
mp 6158 9268 1758
mp 89 1758 9269
intro 9270
mp 215 9180 9271
intro 9272
dne 9273
mp 89 1758 9274
intro 9275
gen 9276
mp 430 1758 9277
intro 9278
dne 9279
intro 9280
mp 527 9281 8407
intro 9282
mp 966 9283 8412
intro 9284
mp 1010 9285 8420
intro 9286
mp 431 9287 8425
intro 9288
mp 1013 9289 1758
mp 89 1758 9290
intro 9291
gen 9292
mp 1015 8989 9293
intro 9294
dne 9295
intro 9296
dne 9297
intro 9298
mp 1166 1758 1758
intro 9300
intro 9301
mp 1168 1758 9302
intro 9303
dne 9304
mp 1166 9299 9305
intro 9306
mp 1168 1758 6198
intro 9308
dne 9309
mp 966 9307 9310
intro 9311
mp 1169 9312 1758
intro 9313
mp 1171 8987 9314
intro 9315
gen 9316
mp 1175 8932 9317
intro 9318
spec 1045 1 1758
spec 1044 5 9320
= 809 127
imp 9322 89
all 9323
imp 9324 89
spec 196 17 1758
+ 1049 1
= 9327 127
imp 9328 89
all 9329
imp 9330 89
= 706 8797
imp 9332 89
all 9333
imp 9334 89
+ 8797 1
= 9336 5
imp 9337 89
all 9338
imp 9339 89
imp 9340 4478
imp 9335 9341
* 208 208
spec 8877 9343 8878
spec 9342 17 9344
mp 1153 1758 1758
intro 9346
intro 9347
mp 1155 1758 9348
intro 9349
dne 9350
mp 1153 9345 9351
= 9327 1140
imp 9353 89
all 9354
imp 9355 89
= 9336 9046
imp 9357 89
all 9358
imp 9359 89
imp 9096 9340
imp 9360 9361
= 8761 17
imp 9363 89
all 9364
imp 9365 89
= 8761 5
imp 9367 89
all 9368
imp 9369 89
imp 123 9370
imp 9366 9371
all 9372
spec 140 9343 1758
spec 9373 487 9374
spec 9362 17 9375
= 9336 163
imp 9377 89
all 9378
imp 9379 89
imp 201 9380
imp 884 9381
= 809 142
imp 9383 89
all 9384
imp 9385 89
* 446 17
+ 9387 1
= 9388 7433
imp 9389 89
all 9390
imp 9391 89
imp 123 9392
imp 9386 9393
all 9394
* 705 17
+ 9396 1
= 9397 163
imp 9398 89
all 9399
imp 9400 89
imp 123 9401
imp 1113 9402
all 9403
all 9404
spec 172 208 1758
spec 9405 5 9406
spec 9395 208 9407
spec 9382 5 9408
mp 527 9409 1758
mp 527 9410 1758
mp 9356 9376 9411
mp 1145 9412 1758
mp 9331 9352 9413
mp 9325 9326 9414
intro 9415
mp 1008 9321 9416
intro 9417
intro 9418
gen 9419
gen 9420
gen 9421
mp 1161 9319 9422
intro 9423
imp 1156 567
imp 1559 9425
spec 1135 5 1758
spec 9426 1 9427
mp 271 9428 1758
mp 1074 9429 1758
intro 9430
gen 9431
intro 9432
gen 9433
mp 1139 9424 9434
intro 9435
= 184 17
imp 9437 89
all 9438
imp 9439 89
spec 196 5 1758
= 1141 17
imp 9442 89
all 9443
imp 9444 89
= 184 1140
imp 9446 89
all 9447
imp 9448 89
= 809 9046
imp 9450 89
all 9451
imp 9452 89
imp 9096 3418
imp 9453 9454
spec 4481 487 4482
spec 9455 5 9456
spec 1131 5 1758
mp 271 9458 1758
mp 9449 9457 9459
= 1141 487
imp 9461 89
all 9462
imp 9463 89
= 9047 1140
imp 9465 89
all 9466
imp 9467 89
imp 8813 9096
imp 9468 9469
spec 9111 8829 9112
spec 9470 5 9471
= 9047 69
imp 9473 89
all 9474
imp 9475 89
imp 136 9476
imp 132 9477
spec 9151 1 9152
spec 170 5 9479
spec 9478 1 9480
mp 123 9481 1758
mp 123 9482 1758
mp 9464 9472 9483
mp 1067 1758 1758
intro 9485
intro 9486
mp 1073 1758 9487
intro 9488
dne 9489
mp 1067 9484 9490
mp 9445 9460 9491
mp 9440 9441 9492
intro 9493
mp 215 3691 9494
intro 9495
intro 9496
gen 9497
gen 9498
mp 1136 9436 9499
intro 9500
+ 233 1
= 9502 487
imp 9503 89
all 9504
imp 9505 89
= 7 233
imp 9507 89
all 9508
imp 9509 89
= 184 4310
imp 9511 89
all 9512
imp 9513 89
+ 4310 1
= 9515 5
imp 9516 89
all 9517
imp 9518 89
imp 9519 201
imp 9514 9520
s 55
spec 8313 9522 8314
spec 9521 8829 9523
= 208 9522
imp 3427 201
spec 125 208 1758
spec 9526 9522 9527
= 1 233
= 233 1
spec 15 1 1758
spec 14 51 9531
= 1 6132
s 8556
= 6894 208
add0 1
law 9536
refl 9534
law 9538
subst 9535 8556 1 9537 9539
addS 1 0
law 9541
subst 6133 9534 208 9540 9542
refl 6108
law 9544
subst 9533 6108 208 9543 9545
= 233 208
refl 9522
law 9548
subst 9547 55 1 6985 9549
subst 9530 208 6108 9546 9550
subst 9530 6108 231 9532 9551
subst 9529 9522 231 9552 9549
subst 3427 6108 231 9532 9546
subst 3427 231 9522 9553 9554
mp 9525 9528 9555
mp 9510 9524 9556
= 9515 1140
imp 9558 89
all 9559
imp 9560 89
imp 8813 9519
imp 9561 9562
+ 4808 1
= 9564 17
imp 9565 89
all 9566
imp 9567 89
= 9564 5
imp 9569 89
all 9570
imp 9571 89
imp 123 9572
imp 9568 9573
all 9574
spec 140 9522 1758
spec 9575 8829 9576
spec 9563 8829 9577
= 9515 69
imp 9579 89
all 9580
imp 9581 89
imp 123 9582
imp 388 9583
imp 271 9584
= 9515 163
imp 9586 89
all 9587
imp 9588 89
imp 123 9589
imp 388 9590
imp 1559 9591
all 9592
all 9593
spec 1125 51 1758
spec 9594 1 9595
spec 9593 1 9596
spec 9585 1 9597
mp 966 9598 1758
mp 966 6195 1758
mp 392 9599 9600
spec 107 1 1758
mp 107 9601 9602
mp 9506 9578 9603
= 8829 8829
= 487 1
imp 9606 8813
spec 125 8829 1758
spec 9607 8829 9608
refl 8829
law 9610
mp 9605 9609 9611
mp 1059 9604 9612
mp 9506 9557 9613
intro 9614
gen 9615
mp 1132 9501 9616
intro 9617
= 1115 9396
imp 9619 89
all 9620
imp 9621 89
* 512 127
s 9623
+ 9624 1
* 707 127
= 9625 9626
imp 9627 89
all 9628
imp 9629 89
+ 9626 1
= 9631 5
imp 9632 89
all 9633
imp 9634 89
= 9625 5
imp 9636 89
all 9637
imp 9638 89
imp 9635 9639
imp 9630 9640
* 656 142
s 9642
+ 9643 1
= 9644 17
imp 9645 89
all 9646
imp 9647 89
= 9644 5
imp 9649 89
all 9650
imp 9651 89
imp 123 9652
imp 9648 9653
all 9654
s 163
spec 140 9656 1758
spec 9655 1648 9657
spec 9641 70 9658
+ 161 51
+ 9660 1
= 9661 9396
imp 9662 89
all 9663
imp 9664 89
= 1115 9660
imp 9666 89
all 9667
imp 9668 89
+ 9623 51
= 9625 9670
imp 9671 89
all 9672
imp 9673 89
+ 9670 1
= 9675 5
imp 9676 89
all 9677
imp 9678 89
imp 9679 9639
imp 9674 9680
+ 163 51
spec 9655 9682 9657
spec 9681 1648 9683
= 9656 9682
= 1114 1
imp 9686 9639
spec 125 9656 1758
spec 9687 9682 9688
+ 51 6947
= 1 9660
= 9660 1
+ 6947 51
* 17 142
+ 9694 1
+ 1 9694
= 9695 9696
spec 15 6947 1758
spec 9697 51 9698
= 9660 6108
= 6250 6921
spec 66 127 1758
spec 9701 5 9702
refl 9682
law 9704
subst 9700 163 6947 9703 9705
subst 9692 9693 9690 9699 9706
subst 9691 9682 9690 9707 9705
s 6947
+ 9694 51
= 1 9710
= 9710 1
+ 6947 0
s 9713
+ 9694 0
s 9715
= 9716 208
add0 6947
law 9718
refl 9714
law 9720
subst 9717 9713 6947 9719 9721
addS 6947 0
law 9723
subst 9712 9714 9709 9722 9724
refl 9693
law 9726
subst 9711 9693 9709 9725 9727
= 1114 208
refl 9656
law 9730
subst 9729 163 6947 9703 9731
subst 9686 9709 9693 9728 9732
subst 9686 9693 9690 9699 9733
subst 9686 9690 9682 9708 9734
mp 9685 9689 9735
mp 9669 9684 9736
+ 161 17
+ 9738 1
= 9739 9396
imp 9740 89
all 9741
imp 9742 89
= 9661 9738
imp 9744 89
all 9745
imp 9746 89
+ 9623 127
= 9675 9748
imp 9749 89
all 9750
imp 9751 89
+ 9748 1
= 9753 5
imp 9754 89
all 9755
imp 9756 89
imp 9757 9679
imp 9752 9758
+ 9642 51
+ 9760 1
= 9761 17
imp 9762 89
all 9763
imp 9764 89
= 9761 5
imp 9766 89
all 9767
imp 9768 89
imp 123 9769
imp 9765 9770
all 9771
+ 163 5
spec 140 9682 1758
spec 9772 9773 9774
spec 9759 1648 9775
= 162 161
imp 9777 89
all 9778
imp 9779 89
+ 9623 1
= 9781 9623
imp 9782 89
all 9783
imp 9784 89
+ 9623 5
= 9675 9786
imp 9787 89
all 9788
imp 9789 89
imp 392 9790
imp 9785 9791
+ 9642 1
= 9793 9642
imp 9794 89
all 9795
imp 9796 89
+ 9642 17
+ 9798 1
+ 9642 5
= 9799 9800
imp 9801 89
all 9802
imp 9803 89
imp 123 9804
imp 9797 9805
all 9806
* 663 512
+ 9808 1
= 9809 127
imp 9810 89
all 9811
imp 9812 89
+ 9808 17
+ 9814 1
= 9815 150
imp 9816 89
all 9817
imp 9818 89
imp 123 9819
imp 9813 9820
all 9821
all 9822
spec 159 163 1758
spec 9823 163 9824
spec 9807 51 9825
spec 9792 5 9826
spec 107 163 1758
mp 9780 9827 9828
mp 388 9829 1758
mp 9747 9776 9830
= 9773 1648
= 9738 1
imp 9833 9757
spec 125 9773 1758
spec 9834 1648 9835
+ 5 6947
= 1 9396
= 9396 1
* 3215 5
* 3154 17
= 9841 1
+ 232 163
+ 4309 161
= 9844 1
+ 5 163
+ 17 161
= 9847 25
refl 9846
law 9849
subst 9848 163 6947 9703 9850
+ 1 161
= 9844 9852
spec 56 5 1758
refl 9843
law 9855
subst 9853 232 5 9854 9856
subst 9845 9846 9837 9851 9857
* 3154 1
+ 55 6250
= 9859 9860
spec 6996 127 6997
spec 9861 5 9862
subst 9842 9843 9837 9858 9863
= 9396 6920
refl 1648
law 9866
subst 9865 446 3215 3262 9867
subst 9839 9840 9837 9864 9868
subst 9838 1648 9837 9869 9867
+ 6947 5
spec 9697 5 9698
= 9738 42
refl 9773
law 9874
subst 9873 163 6947 9703 9875
subst 9833 9871 9837 9872 9876
subst 9833 9837 1648 9870 9877
mp 9832 9836 9878
mp 9743 9831 9879
mp 9665 9737 9880
mp 9622 9659 9881
= 1768 142
imp 9883 89
all 9884
imp 9885 89
= 9631 7433
imp 9887 89
all 9888
imp 9889 89
imp 136 9890
imp 9886 9891
= 2131 512
imp 9893 89
all 9894
imp 9895 89
= 8856 6943
imp 9897 89
all 9898
imp 9899 89
imp 123 9900
imp 9896 9901
all 9902
= 2156 127
imp 9904 89
all 9905
imp 9906 89
* 1598 17
+ 9908 1
= 9909 163
imp 9910 89
all 9911
imp 9912 89
imp 123 9913
imp 9907 9914
all 9915
all 9916
spec 172 446 1758
spec 9917 17 9918
spec 9903 5 9919
spec 9892 1 9920
mp 1113 9921 1758
mp 123 9922 1758
mp 9401 9882 9923
intro 9924
intro 9925
intro 9926
gen 9927
gen 9928
gen 9929
gen 9930
mp 1126 9618 9931
intro 9932
imp 8228 89
imp 5551 974
imp 9934 9935
imp 1023 9936
spec 1103 5 1758
spec 9937 1 9938
mp 997 9939 1758
= 51 5
spec 7854 5 7855
mp 271 9942 1758
subst 278 5 51 1758 3695
mp 9941 9943 9944
intro 9945
mp 1099 9940 9946
spec 9027 1 9028
mp 201 9948 1758
mp 202 9947 9949
intro 9950
intro 9951
intro 9952
gen 9953
gen 9954
mp 1109 9933 9955
intro 9956
mp 970 1758 1758
intro 9958
intro 9959
mp 972 1758 9960
intro 9961
dne 9962
spec 969 5 9963
mp 997 9964 1758
mp 1099 9965 1758
mp 119 1758 9966
intro 9967
intro 9968
intro 9969
intro 9970
gen 9971
gen 9972
mp 1104 9957 9973
intro 9974
= 1055 183
imp 9976 89
all 9977
imp 9978 89
= 5204 1049
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9979 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 1096 9989
all 9990
= 1055 0
imp 9992 89
all 9993
imp 9994 89
= 231 1049
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 9995 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
ind 1096
spec 10003 0 1758
mp 1042 10007 1758
intro 10008
mp 10005 10006 10009
= 1055 705
imp 10011 89
all 10012
imp 10013 89
= 1837 1049
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
imp 10014 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 1156 10024
spec 1092 5 1758
spec 10025 1 10026
mp 1074 10027 1758
mp 1090 1758 10028
intro 10029
gen 10030
mp 1095 1758 10031
intro 10032
dne 10033
intro 10034
gen 10035
mp 9991 10010 10036
mp 1097 9975 10037
intro 10038
= 9327 183
imp 10040 89
all 10041
imp 10042 89
* 285 285
= 5204 10044
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
imp 10043 10049
imp 10050 89
spec 1088 208 1758
* 287 287
= 7 10053
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
imp 9340 10058
imp 10059 89
= 8 8797
imp 10061 89
all 10062
imp 10063 89
= 1049 1
imp 10064 10065
imp 9340 10066
spec 229 9343 1758
spec 10067 6 10068
= 1080 5
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
imp 10074 1990
spec 1045 6 1758
spec 10075 9343 10076
mp 9984 10077 1758
mp 10043 10069 10078
mp 1071 1758 1758
intro 10080
intro 10081
mp 1073 1758 10082
intro 10083
dne 10084
mp 1071 10079 10085
spec 1062 208 1758
subst 10060 9343 6 10086 10087
mp 10051 10052 10088
intro 10089
mp 1090 1758 10090
intro 10091
spec 1088 1 1758
imp 136 8813
imp 1145 10094
= 9047 17
imp 10096 89
all 10097
imp 10098 89
imp 123 9096
imp 10099 10100
all 10101
spec 140 8829 1758
spec 10102 5 10103
spec 10095 6 10104
mp 1067 10105 9490
mp 3410 10106 3425
mp 9979 1758 10107
mp 9983 10108 1758
intro 10109
mp 9986 10093 10110
intro 10111
mp 1090 1758 10112
intro 10113
mp 9984 10092 10114
intro 10115
dne 10116
intro 10117
gen 10118
gen 10119
mp 1093 10039 10120
intro 10121
spec 107 8829 1758
mp 1059 1758 10123
spec 1053 1 1758
mp 1053 10124 10125
intro 10126
gen 10127
mp 1063 10122 10128
intro 10129
s 8829
+ 1 1
+ 10131 10132
= 10133 9343
spec 1051 10132 1758
+ 5 5
+ 1047 10136
= 10137 1
+ 1 8829
+ 1 10139
+ 51 10140
= 1 1049
* 231 231
* 6874 6874
= 10144 1
+ 231 10139
spec 8583 1 8584
spec 8582 10139 10147
* 1 231
+ 8607 10149
* 51 6874
* 5 6874
+ 10151 10152
= 10153 1
+ 231 10149
+ 6874 10152
= 10156 8580
= 10152 1
+ 52 8829
+ 7065 487
+ 1 487
= 10160 10161
refl 10159
law 10163
subst 10162 52 1 7083 10164
spec 7090 1 7091
subst 10158 10159 10139 10165 10166
refl 10155
law 10168
subst 10157 10149 10139 10167 10169
+ 1 10152
= 10153 10171
= 10151 1
+ 1035 232
= 10174 1
+ 51 55
+ 51 232
= 10177 231
refl 10176
law 10179
subst 10178 55 1 6985 10180
+ 1 232
= 10174 10182
refl 8608
law 10184
subst 10183 1035 51 8597 10185
subst 10175 10176 231 10181 10186
spec 8609 1 8615
subst 10173 8608 231 10187 10188
refl 10150
law 10190
subst 10172 8607 231 10189 10191
subst 10154 10155 10146 10170 10192
spec 6996 1 6997
spec 6995 231 10194
subst 10145 10150 10146 10193 10195
subst 10145 10146 10141 10148 10196
* 231 208
* 6874 6
= 10199 6993
refl 10198
law 10201
subst 10200 208 231 9554 10202
* 1 6
= 1049 10204
refl 9343
law 10206
subst 10205 208 231 9554 10207
subst 10065 10198 10143 10203 10208
subst 10065 10143 10141 10197 10209
subst 10142 9343 10141 10210 10207
+ 51 8829
+ 10212 10132
+ 51 487
+ 10214 10136
= 10215 1
+ 8829 10132
+ 51 10217
+ 487 10136
+ 51 10219
= 10220 231
= 10219 1
+ 8829 1
+ 1 10223
+ 487 5
+ 5 10225
= 10226 8
= 1055 10161
spec 15 8829 1758
spec 10228 1 10229
refl 10224
law 10231
subst 10227 10223 10139 10230 10232
+ 487 8
+ 5 1055
= 10234 10235
+ 1140 8
+ 5 1141
= 10237 10238
all 10239
spec 34 8829 1758
spec 10240 1 10241
spec 10236 1 10242
subst 10222 10224 10140 10233 10243
refl 10218
law 10245
subst 10221 10217 10140 10244 10246
+ 10214 1
+ 51 1055
= 10248 10249
spec 8583 8829 8584
spec 10250 10132 10251
subst 10216 10218 10141 10247 10252
+ 1 10136
= 10137 10254
= 1047 1
+ 8829 51
spec 10228 51 10229
+ 487 51
= 1 10259
= 10259 1
+ 8829 0
s 10262
+ 487 0
s 10264
= 10265 208
add0 8829
law 10267
refl 10263
law 10269
subst 10266 10262 8829 10268 10270
addS 8829 0
law 10272
subst 10261 10263 10131 10271 10273
refl 10257
law 10275
subst 10260 10257 10131 10274 10276
subst 10256 10257 10212 10258 10277
refl 10133
law 10279
subst 10255 10131 10212 10278 10280
subst 10138 10213 10141 10253 10281
subst 10138 10141 9343 10211 10282
mp 10134 10135 10283
intro 10284
gen 10285
mp 1054 10130 10286
intro 10287
imp 219 89
spec 703 1 1758
spec 702 5 10290
mp 10289 10291 1758
mp 201 1758 10292
intro 10293
dne 10294
intro 10295
gen 10296
gen 10297
mp 1046 10288 10298
intro 10299
+ 1029 0
= 10301 0
spec 1032 0 1758
= 10301 1
+ 0 0
add0 0
law 10306
= 10301 8556
mul0 0
law 10309
refl 10301
law 10311
subst 10308 1029 0 10310 10312
subst 10304 10305 0 10307 10313
mp 10302 10303 10314
intro 10315
mp 1034 1758 10316
= 8536 1035
spec 1037 0 1758
= 8536 1
= 1 1035
refl 1035
law 10322
subst 10321 1035 51 8597 10323
subst 10320 51 1035 10324 8540
mp 10318 10319 10325
intro 10326
mp 1039 10317 10327
intro 10328
mp 1042 10300 10329
intro 10330
* 142 59
= 10332 17
spec 7483 59 1758
* 512 69
= 10335 1
* 7433 1
* 7654 5
= 10338 1
= 10338 64
refl 10337
law 10341
subst 10340 7433 127 1758 10342
subst 10339 401 17 1758 10343
= 1 10338
* 7654 1
* 512 70
= 10346 10347
* 7700 1
* 656 59
= 10349 10350
all 10351
spec 86 142 1758
spec 10352 5 10353
spec 10348 1 10354
subst 10345 10337 10332 10355 10342
subst 10336 10337 17 10344 10356
mp 10333 10334 10357
intro 10358
mp 7485 1758 10359
intro 10360
gen 10361
mp 404 1758 10362
intro 10363
dne 10364
mp 6254 1758 10365
intro 10366
gen 10367
mp 404 1758 10368
intro 10369
dne 10370
intro 10371
intro 10372
gen 10373
gen 10374
gen 10375
mp 1028 10331 10376
intro 10377
spec 986 1 1758
mp 966 10379 1758
mp 974 10380 1758
imp 567 89
imp 966 10382
imp 10383 89
imp 10384 89
imp 275 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
spec 10388 1 1758
spec 1001 5 8996
mp 431 10392 1758
= 0 5
spec 6114 5 6115
spec 6187 5 6192
mp 6185 10396 6194
mp 271 10397 1758
mp 388 10395 10398
mp 10394 10399 7893
intro 10400
mp 999 10393 10401
mp 206 10402 8337
intro 10403
mp 6113 8334 10404
mp 392 8329 10405
mp 7853 10406 8346
mp 966 1758 10407
spec 225 1 1758
spec 224 5 10409
mp 999 7888 10401
mp 219 10410 10411
mp 975 10412 1758
mp 527 10408 10413
intro 10414
mp 1010 8381 10415
intro 10416
mp 1013 10391 10417
intro 10418
intro 10419
mp 975 1758 1758
intro 10421
intro 10422
mp 977 1758 10423
intro 10424
dne 10425
mp 975 10420 10426
intro 10427
mp 277 1758 1758
intro 10429
intro 10430
mp 977 1758 10431
intro 10432
dne 10433
mp 277 10428 10434
intro 10435
mp 978 1758 1758
intro 10437
intro 10438
mp 980 1758 10439
intro 10440
dne 10441
mp 978 10436 10442
intro 10443
mp 980 1758 8383
intro 10445
dne 10446
mp 431 10444 10447
intro 10448
mp 981 10449 1758
mp 10390 1758 10450
intro 10451
gen 10452
mp 983 10381 10453
intro 10454
dne 10455
intro 10456
intro 10457
gen 10458
mp 1019 10378 10459
intro 10460
+ 163 1
= 10462 17
imp 10463 89
all 10464
imp 10465 89
= 128 163
imp 10467 89
all 10468
imp 10469 89
= 143 161
imp 10471 89
all 10472
imp 10473 89
= 162 5
imp 10475 89
all 10476
imp 10477 89
imp 10478 779
imp 10474 10479
spec 2889 70 2890
spec 10480 5 10481
= 143 7433
imp 10483 89
all 10484
imp 10485 89
imp 392 10486
spec 422 17 1758
spec 10487 1 10488
mp 392 10489 8340
mp 10470 10482 10490
= 163 1
imp 10492 10478
spec 125 70 1758
spec 10493 5 10494
mp 994 10495 1758
mp 10466 10491 10496
intro 10497
* 17 0
mul0 17
law 10500
= 163 401
refl 70
law 10503
subst 10502 1 0 1758 10504
subst 10492 10499 0 10501 10505
= 1 163
subst 10507 70 5 1758 10504
subst 2764 70 0 10506 10508
mp 998 1758 10509
intro 10510
mp 207 10498 10511
mp 132 1758 10512
intro 10513
gen 10514
mp 996 1758 10515
intro 10516
dne 10517
intro 10518
intro 10519
gen 10520
gen 10521
mp 1007 10461 10522
intro 10523
mp 206 1758 7916
intro 10525
intro 10526
intro 10527
gen 10528
gen 10529
mp 1003 10524 10530
intro 10531
spec 49 1 1758
* 0 5
= 1 10534
refl 48
law 10536
subst 10535 48 5 1758 10537
subst 2764 48 0 10533 10538
mp 998 1758 10539
intro 10540
gen 10541
mp 990 1758 10542
intro 10543
dne 10544
intro 10545
gen 10546
mp 993 10532 10547
intro 10548
imp 278 89
imp 10550 89
imp 277 10551
imp 10552 89
imp 10553 89
imp 275 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
spec 10557 1 1758
mp 975 10429 1758
intro 10561
mp 978 8381 10562
intro 10563
mp 981 10560 10564
intro 10565
mp 10559 1758 10566
intro 10567
dne 10568
intro 10569
intro 10570
gen 10571
mp 970 6196 10572
intro 10573
mp 973 1758 10574
intro 10575
dne 10576
intro 10577
intro 10578
gen 10579
mp 987 10549 10580
intro 10581
imp 1256 89
all 10583
imp 10584 89
imp 961 10585
all 10586
imp 1230 89
all 10588
imp 10589 89
ind 961
spec 10588 51 1758
mp 379 10592 1758
intro 10593
mp 10590 10591 10594
imp 7178 89
all 10596
imp 10597 89
spec 10596 58 1758
s 9626
+ 10600 1
= 10601 1608
imp 10602 89
all 10603
imp 10604 89
+ 1613 9626
= 17 10606
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
imp 10605 10611
imp 10612 89
imp 10613 89
imp 7156 10614
imp 10615 89
imp 10616 89
imp 348 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 1290 10625
spec 957 5 1758
spec 10626 1 10627
mp 916 10628 1758
mp 955 10599 10629
intro 10630
mp 10598 1758 10631
intro 10632
gen 10633
mp 960 1758 10634
intro 10635
dne 10636
intro 10637
gen 10638
mp 10587 10595 10639
mp 962 10582 10640
intro 10641
* 707 142
s 10643
+ 10644 1
= 10645 1608
imp 10646 89
all 10647
imp 10648 89
+ 1613 10643
= 17 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10649 10655
imp 10656 89
imp 10657 89
imp 7156 10658
imp 10659 89
imp 10660 89
imp 348 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
* 917 512
s 10670
+ 10671 1
= 10672 2047
imp 10673 89
all 10674
imp 10675 89
+ 2052 10670
= 17 10677
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
imp 10676 10682
imp 10683 89
imp 10684 89
imp 7220 10685
imp 10686 89
imp 10687 89
imp 348 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10684 4996
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
all 10702
spec 5016 9387 5041
* 1598 656
s 10705
+ 10706 1
= 10707 3339
imp 10708 89
all 10709
imp 10710 89
+ 3344 10705
= 17 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 10711 10717
imp 10718 89
imp 10719 89
imp 7262 10720
imp 10721 89
imp 10722 89
imp 348 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 3588 364
all 10732
all 10733
* 2038 663
s 10735
+ 10736 1
= 10737 3593
imp 10738 89
all 10739
imp 10740 89
+ 3598 10735
= 17 10742
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 10741 10747
imp 10748 89
imp 10749 89
imp 10734 10750
imp 10751 89
imp 10752 89
imp 348 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
= 127 341
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 340 10766
imp 10767 89
= 512 356
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 355 10773
imp 10774 89
imp 4229 10775
imp 3334 10776
all 10777
all 10778
= 127 10712
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 10711 10784
imp 10785 89
imp 10786 89
imp 10779 10787
imp 10788 89
imp 10789 89
imp 10768 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
spec 10759 5 1758
spec 10793 1 1758
= 267 4808
imp 10798 89
all 10799
imp 10800 89
+ 4813 51
= 142 10802
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
imp 10801 10807
imp 10808 89
spec 5180 51 5181
mp 5159 10810 5183
mp 10809 10811 1758
mp 348 1758 10812
= 351 5190
imp 10814 89
all 10815
imp 10816 89
+ 5195 349
= 656 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10817 10823
imp 10824 89
spec 5244 58 5248
mp 5208 10826 5257
= 8085 5214
imp 10828 89
all 10829
imp 10830 89
+ 5219 1648
= 663 10832
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 10831 10837
imp 10838 89
imp 5293 10839
imp 5278 10840
= 351 5314
imp 10842 89
all 10843
imp 10844 89
+ 5319 349
= 834 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10845 10851
imp 10852 89
imp 843 10853
imp 2224 10854
all 10855
spec 10856 5 1758
spec 10841 1 10857
mp 1415 10858 1758
mp 4991 10859 5521
mp 10825 10827 10860
intro 10861
mp 1415 10862 5565
mp 363 1758 10863
intro 10864
* 6 17
s 10866
+ 10867 1
= 10868 5570
imp 10869 89
all 10870
imp 10871 89
+ 5575 10866
= 512 10873
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
imp 10872 10878
imp 10879 89
+ 2487 1
= 10881 5619
imp 10882 89
all 10883
imp 10884 89
+ 5624 2486
= 512 10886
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
imp 10885 10891
imp 10892 89
subst 10893 656 1 5840 1758
subst 10880 663 5 5601 10894
mp 363 1758 10895
intro 10896
mp 5188 10865 10897
intro 10898
dne 10899
intro 10900
intro 10901
gen 10902
gen 10903
mp 7220 1758 10904
mp 10684 10905 1758
intro 10906
mp 10687 10813 10907
intro 10908
mp 10690 10797 10909
intro 10910
mp 10795 10796 10911
intro 10912
intro 10913
mp 10697 1758 5874
intro 10915
dne 10916
mp 4995 10914 10917
intro 10918
mp 10684 1758 1758
intro 10920
intro 10921
mp 10697 1758 10922
intro 10923
dne 10924
mp 10684 10919 10925
intro 10926
mp 10698 10927 1758
mp 10761 1758 10928
intro 10929
gen 10930
mp 10700 1758 10931
intro 10932
dne 10933
mp 10731 1758 10934
intro 10935
gen 10936
mp 10703 10704 10937
intro 10938
dne 10939
intro 10940
mp 906 1758 5904
intro 10942
dne 10943
mp 823 10941 10944
intro 10945
mp 904 1758 1758
intro 10947
intro 10948
mp 906 1758 10949
intro 10950
dne 10951
mp 904 10946 10952
intro 10953
mp 907 1758 1758
intro 10955
intro 10956
mp 909 1758 10957
intro 10958
dne 10959
mp 907 10954 10960
intro 10961
mp 909 1758 8204
intro 10963
dne 10964
mp 348 10962 10965
intro 10966
mp 910 10967 1758
mp 10696 1758 10968
intro 10969
gen 10970
mp 912 1758 10971
intro 10972
dne 10973
mp 10669 1758 10974
intro 10975
gen 10976
mp 915 1758 10977
intro 10978
dne 10979
intro 10980
gen 10981
gen 10982
mp 958 10642 10983
intro 10984
* 446 663
s 10986
= 7 10987
imp 10988 89
all 10989
imp 10990 89
* 1 10987
+ 10992 5
= 834 10993
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 10991 10998
imp 10999 89
imp 11000 89
all 11001
imp 876 89
all 11003
imp 11004 89
= 2220 258
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 256 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
all 11015
spec 483 656 1758
spec 11016 512 11017
spec 11005 5 11018
= 184 10987
imp 11020 89
all 11021
imp 11022 89
+ 10992 17
= 834 11024
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
imp 11023 11029
imp 11030 89
* 705 834
s 11032
= 7 11033
imp 11034 89
all 11035
imp 11036 89
* 1 11033
+ 11038 5
= 867 11039
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
imp 11037 11044
imp 11045 89
* 705 656
s 11047
= 184 11048
imp 11049 89
all 11050
imp 11051 89
* 1 11048
+ 11053 17
= 663 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 11052 11059
imp 11060 89
= 7 11048
imp 11062 89
all 11063
imp 11064 89
+ 11053 5
= 663 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 11065 11071
imp 11072 89
imp 11073 119
imp 11061 11074
* 707 663
s 11076
= 184 11077
imp 11078 89
all 11079
imp 11080 89
* 1 11077
+ 11082 17
= 834 11083
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
imp 11081 11088
imp 11089 89
= 7 11077
imp 11091 89
all 11092
imp 11093 89
+ 11082 5
= 834 11095
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 11094 11100
imp 11101 89
imp 11102 119
imp 11090 11103
all 11104
* 446 834
s 11106
= 184 11107
imp 11108 89
all 11109
imp 11110 89
* 1 11107
+ 11112 17
= 867 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11111 11118
imp 11119 89
= 7 11107
imp 11121 89
all 11122
imp 11123 89
+ 11112 5
= 867 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 11124 11130
imp 11131 89
imp 11132 119
imp 11120 11133
all 11134
all 11135
= 2220 606
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
imp 604 11141
imp 11142 89
= 2220 761
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 760 11148
imp 11149 89
imp 11150 119
imp 11143 11151
all 11152
all 11153
all 11154
spec 774 512 1758
spec 11155 142 11156
spec 11136 17 11157
spec 11105 1 11158
spec 11075 5 11159
= 706 512
imp 11161 89
all 11162
imp 11163 89
imp 11046 11073
imp 11164 11165
imp 827 5387
all 11167
spec 11168 17 1758
spec 11166 1 11169
mp 9386 11170 1758
mp 11000 11171 1758
mp 4383 11160 11172
mp 4601 11173 1758
subst 11046 1 5 11174 1758
mp 11031 1758 11175
intro 11176
gen 11177
mp 11002 11019 11178
intro 11179
dne 11180
intro 11181
intro 11182
intro 11183
gen 11184
gen 11185
gen 11186
gen 11187
gen 11188
gen 11189
gen 11190
mp 901 10985 11191
intro 11192
imp 511 431
imp 392 11194
all 11195
+ 512 17
+ 11197 1
= 11198 5
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
imp 11196 11203
imp 11204 89
imp 11205 89
imp 392 11206
imp 11207 89
imp 11208 89
all 11209
+ 656 127
+ 11211 1
= 11212 5
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 434 11217
imp 11218 89
imp 11219 89
imp 392 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
spec 444 128 1758
spec 11225 5 11226
imp 876 265
imp 1260 11228
all 11229
all 11230
imp 11231 89
imp 1351 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 843 794
imp 827 11241
all 11242
all 11243
imp 11244 89
all 11245
imp 3713 431
imp 392 11247
all 11248
imp 876 794
imp 1260 11250
all 11251
all 11252
imp 11253 89
all 11254
imp 11255 89
imp 3791 11256
imp 11249 11257
imp 392 11258
= 4455 5
imp 11260 89
all 11261
imp 11262 89
imp 5386 794
imp 655 11264
all 11265
all 11266
imp 11267 89
all 11268
imp 11269 89
imp 11263 11270
imp 434 11271
imp 392 11272
all 11273
= 2477 665
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 662 11279
imp 11280 89
imp 11281 794
imp 655 11282
all 11283
all 11284
imp 11285 89
all 11286
imp 11287 89
imp 4468 11288
imp 434 11289
imp 392 11290
all 11291
all 11292
spec 807 142 1758
spec 11293 127 11294
spec 11274 17 11295
spec 11259 1 11296
mp 392 11297 1758
mp 11196 11298 1758
= 2119 11197
imp 11300 89
all 11301
imp 11302 89
= 3229 11211
imp 11304 89
all 11305
imp 11306 89
imp 11216 3791
imp 11307 11308
= 4455 17
imp 11310 89
all 11311
imp 11312 89
imp 123 11263
imp 11313 11314
all 11315
spec 140 142 1758
spec 11316 6971 11317
spec 11309 1 11318
= 6971 6971
spec 11301 5 1758
refl 6971
law 11322
mp 11320 11321 11323
intro 11324
mp 11303 11319 11325
mp 11202 11326 1758
mp 2123 11299 11327
imp 5386 265
imp 1415 11329
all 11330
all 11331
imp 11332 89
imp 2779 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
= 706 10600
imp 11342 89
all 11343
imp 11344 89
* 1 10600
+ 11346 142
= 5 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 11345 11352
imp 11353 89
= 142 4984
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 4982 11359
imp 11360 89
= 127 4984
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 4982 11366
imp 11367 89
imp 11361 11368
imp 1260 11369
all 11370
all 11371
imp 11372 89
imp 11354 11373
imp 11374 89
imp 11375 89
all 11376
imp 3713 275
imp 392 11378
all 11379
imp 3721 641
imp 392 11381
all 11382
* 917 142
s 11384
= 184 11385
imp 11386 89
all 11387
imp 11388 89
* 1 11385
+ 11390 17
= 5 11391
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 11389 11396
imp 11397 89
= 512 665
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 662 11403
imp 11404 89
imp 11405 679
imp 1415 11406
all 11407
all 11408
imp 11409 89
imp 11398 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 427 11415
imp 11383 11416
imp 637 11417
imp 427 516
imp 392 11419
all 11420
= 5 4594
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 4593 11426
imp 11427 89
= 656 836
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 833 11433
imp 11434 89
= 127 836
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
imp 833 11440
imp 11441 89
imp 11435 11442
imp 655 11443
all 11444
all 11445
imp 11446 89
imp 11428 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 511 11452
imp 11421 11453
imp 507 11454
all 11455
spec 695 1 1758
spec 694 5 11457
spec 11456 127 11458
spec 11418 17 11459
mp 388 11460 1758
mp 11380 11461 1758
= 11212 17
imp 11463 89
all 11464
imp 11465 89
= 128 11211
imp 11467 89
all 11468
imp 11469 89
+ 663 142
= 143 11471
imp 11472 89
all 11473
imp 11474 89
+ 11471 1
= 11476 5
imp 11477 89
all 11478
imp 11479 89
imp 11480 779
imp 11475 11481
spec 2889 11197 2890
spec 11482 5 11483
+ 17 512
= 11485 11197
spec 11468 512 1758
+ 1 127
= 128 11488
spec 15 17 1758
spec 11489 512 11490
mp 11486 11487 11491
intro 11492
mp 11470 11484 11493
mp 11466 11494 1758
mp 132 11462 11495
= 2131 2191
imp 11497 89
all 11498
imp 11499 89
+ 2196 656
= 17 11501
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
imp 11500 11506
imp 11507 89
imp 5409 265
imp 2186 11509
all 11510
all 11511
imp 11512 89
imp 11508 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
spec 11519 1 1758
imp 876 11368
imp 1260 11523
all 11524
all 11525
imp 11526 89
imp 11354 11527
imp 11528 89
spec 11336 17 1758
mp 11354 1758 1758
= 512 5286
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 5284 11536
imp 11537 89
= 142 5286
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 5284 11543
imp 11544 89
imp 11538 11545
imp 4463 11546
= 512 836
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 833 11552
imp 11553 89
imp 11435 11554
imp 2186 11555
all 11556
spec 11557 5 1758
spec 11547 1 11558
mp 1260 11559 1758
* 446 867
s 11561
= 7 11562
imp 11563 89
all 11564
imp 11565 89
* 1 11562
+ 11567 5
= 2220 11568
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 11566 11573
imp 11574 89
imp 11575 11538
imp 4463 11576
imp 5409 11435
imp 2186 11578
all 11579
spec 11580 5 1758
spec 11577 1 11581
mp 1260 11582 1758
mp 876 11583 1758
mp 11361 11560 11584
intro 11585
intro 11586
gen 11587
gen 11588
mp 11526 11531 11589
intro 11590
mp 11529 11530 11591
intro 11592
mp 11338 11522 11593
intro 11594
intro 11595
mp 11372 1758 1758
intro 11597
intro 11598
mp 11374 1758 11599
intro 11600
dne 11601
mp 11372 11596 11602
intro 11603
intro 11531
intro 11605
mp 11374 1758 11606
intro 11607
dne 11608
mp 11354 11604 11609
intro 11610
mp 11375 11611 1758
mp 11521 1758 11612
intro 11613
gen 11614
mp 11377 11496 11615
intro 11616
dne 11617
mp 11341 1758 11618
intro 11619
gen 11620
mp 11246 11328 11621
intro 11622
dne 11623
intro 11624
mp 11202 1758 1758
intro 11626
intro 11627
mp 11204 1758 11628
intro 11629
dne 11630
mp 11202 11625 11631
intro 11632
mp 11196 1758 1758
intro 11634
intro 11635
mp 11204 1758 11636
intro 11637
dne 11638
mp 11196 11633 11639
intro 11640
mp 11205 1758 1758
intro 11642
intro 11643
mp 11207 1758 11644
intro 11645
dne 11646
mp 11205 11641 11647
intro 11648
mp 392 1758 1758
intro 11650
intro 11651
mp 11207 1758 11652
intro 11653
dne 11654
mp 392 11649 11655
intro 11656
mp 11208 11657 1758
mp 11240 1758 11658
intro 11659
gen 11660
mp 11210 11227 11661
intro 11662
dne 11663
gen 11664
gen 11665
gen 11666
gen 11667
mp 860 11193 11668
intro 11669
= 184 142
imp 11671 89
all 11672
imp 11673 89
imp 843 11368
imp 11674 11675
all 11676
all 11677
imp 11678 89
all 11679
imp 11680 89
imp 427 11681
all 11682
spec 11682 5 1758
mp 9118 11684 9163
intro 11685
= 184 705
imp 11687 89
all 11688
imp 11689 89
imp 11690 11675
all 11691
all 11692
imp 11693 89
all 11694
imp 11695 89
imp 567 11696
imp 11682 11697
all 11698
= 2 17
imp 11700 89
all 11701
imp 11702 89
imp 250 795
all 11704
all 11705
imp 11706 89
all 11707
imp 11708 89
imp 11703 11709
ind 11682
= 0 258
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
imp 256 11716
imp 11717 89
imp 4991 11718
imp 250 11719
all 11720
all 11721
spec 11707 0 1758
= 809 0
imp 11724 89
all 11725
imp 11726 89
imp 112 3418
imp 11727 11728
spec 4481 0 4482
spec 11729 5 11730
mp 250 11731 1758
spec 112 5 1758
mp 11703 11732 11733
mp 9440 9441 11734
intro 11735
dne 11736
intro 11737
intro 11738
gen 11739
gen 11740
mp 11722 11723 11741
intro 11742
intro 11743
mp 11710 11711 11744
mp 427 1758 1758
imp 876 679
imp 7393 11747
all 11748
all 11749
imp 11750 89
all 11751
imp 11752 89
imp 5293 89
all 11754
imp 843 89
all 11756
imp 11757 89
= 867 258
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 256 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
all 11768
spec 483 512 1758
spec 11769 142 11770
spec 11758 5 11771
imp 5386 11442
imp 921 11773
all 11774
all 11775
imp 11776 89
all 11777
imp 11778 89
* 705 512
s 11780
= 184 11781
imp 11782 89
all 11783
imp 11784 89
* 1 11781
+ 11786 17
= 5 11787
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
imp 11785 11792
imp 11793 89
imp 11554 11442
imp 827 11795
all 11796
all 11797
imp 11798 89
imp 11794 11799
imp 11800 89
imp 11801 89
all 11802
imp 3713 3372
imp 392 11804
all 11805
* 707 656
s 11807
= 184 11808
imp 11809 89
all 11810
imp 11811 89
* 1 11808
+ 11813 17
= 5 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11812 11819
imp 11820 89
= 656 869
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
imp 866 11826
imp 11827 89
= 127 869
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
imp 866 11833
imp 11834 89
imp 11828 11835
imp 1260 11836
all 11837
all 11838
imp 11839 89
imp 11821 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 3713 11845
imp 11806 11846
imp 6288 11847
= 231 656
imp 11849 89
all 11850
imp 11851 89
imp 427 3626
imp 392 11853
all 11854
= 5 11024
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 11023 11860
imp 11861 89
= 663 5379
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 5377 11867
imp 11868 89
= 127 5379
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 5377 11874
imp 11875 89
imp 11869 11876
imp 655 11877
all 11878
all 11879
imp 11880 89
imp 11862 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
imp 3721 11886
imp 11855 11887
imp 11852 11888
all 11889
= 834 665
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 662 11895
imp 11896 89
imp 11897 679
imp 655 11898
all 11899
all 11900
imp 11901 89
imp 651 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 427 11907
imp 644 11908
imp 637 11909
all 11910
all 11911
spec 695 5 1758
spec 11912 127 11913
spec 11890 17 11914
spec 11848 1 11915
mp 507 11916 1758
imp 3732 3372
imp 392 11918
spec 11919 1 1758
mp 392 11920 1758
= 143 656
imp 11922 89
all 11923
imp 11924 89
= 25 512
imp 11926 89
all 11927
imp 11928 89
imp 2123 123
imp 11929 11930
spec 139 127 3794
spec 11931 512 11932
mp 511 11933 1758
mp 11925 11934 1758
mp 3721 11921 11935
intro 11936
intro 11937
gen 11938
mp 519 11917 11939
= 4455 142
imp 11941 89
all 11942
imp 11943 89
imp 4468 123
imp 5550 11945
spec 139 656 3794
spec 11946 127 11947
* 705 663
s 11949
= 7 11950
imp 11951 89
all 11952
imp 11953 89
* 1 11950
+ 11955 5
= 834 11956
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
imp 11954 11961
imp 11962 89
= 8 834
imp 11964 89
all 11965
imp 11966 89
imp 11963 11967
= 8 867
imp 11969 89
all 11970
imp 11971 89
imp 876 11972
all 11973
= 8 2220
imp 11975 89
all 11976
imp 11977 89
imp 11012 11978
all 11979
all 11980
spec 700 656 1758
spec 11981 512 11982
spec 11974 17 11983
spec 11968 1 11984
mp 5293 11985 1758
mp 3732 11948 11986
mp 11944 11987 1758
mp 511 11940 11988
imp 5409 11835
imp 1602 11990
all 11991
all 11992
imp 11993 89
all 11994
imp 11995 89
spec 11994 1 1758
= 5 512
imp 11998 89
= 809 663
imp 12000 89
all 12001
imp 12002 89
= 656 11125
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 11124 12008
imp 12009 89
= 142 11125
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
imp 11124 12015
imp 12016 89
imp 12010 12017
imp 12003 12018
= 512 5379
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
imp 5377 12024
imp 12025 89
imp 11869 12026
imp 1415 12027
all 12028
spec 12029 5 1758
spec 12019 1 12030
mp 827 12031 1758
* 446 2220
s 12033
= 7 12034
imp 12035 89
all 12036
imp 12037 89
* 1 12034
+ 12039 5
= 2477 12040
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 12038 12045
imp 12046 89
imp 12047 12010
imp 12003 12048
imp 5433 11869
imp 1415 12050
all 12051
spec 12052 5 1758
spec 12049 1 12053
mp 827 12054 1758
mp 5386 12055 1758
mp 11554 12032 12056
intro 12057
spec 5553 512 5554
spec 5560 512 5561
mp 921 12060 1758
mp 3787 12059 12061
mp 11999 12062 1758
mp 827 12058 12063
mp 11442 1758 12064
intro 12065
* 6 834
s 12067
= 184 12068
imp 12069 89
all 12070
imp 12071 89
* 1 12068
+ 12073 17
= 142 12074
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
imp 12072 12079
imp 12080 89
subst 278 5 512 1758 3695
* 917 867
s 12083
= 7 12084
imp 12085 89
all 12086
imp 12087 89
* 1 12084
+ 12089 5
= 2220 12090
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
imp 12088 12095
imp 12096 89
* 1598 834
s 12098
= 7 12099
imp 12100 89
all 12101
imp 12102 89
* 1 12099
+ 12104 5
= 142 12105
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 12103 12110
imp 12111 89
= 706 12084
imp 12113 89
all 12114
imp 12115 89
+ 12089 142
= 2220 12117
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
imp 12116 12122
imp 12123 89
* 1598 2220
s 12125
= 1768 12126
imp 12127 89
all 12128
imp 12129 89
* 1 12126
+ 12131 512
= 2477 12132
imp 12133 89
all 12134
imp 12135 89
imp 12136 89
imp 12130 12137
imp 12138 89
= 7 12126
imp 12140 89
all 12141
imp 12142 89
+ 12131 5
= 2477 12144
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 12143 12149
imp 12150 89
imp 12151 4025
imp 12139 12152
* 2038 2477
s 12154
= 184 12155
imp 12156 89
all 12157
imp 12158 89
* 1 12155
+ 12160 17
= 2552 12161
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 12159 12166
imp 12167 89
= 7 12155
imp 12169 89
all 12170
imp 12171 89
+ 12160 5
= 2552 12173
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 12172 12178
imp 12179 89
imp 12180 119
imp 12168 12181
all 12182
* 446 2552
s 12184
= 184 12185
imp 12186 89
all 12187
imp 12188 89
* 1 12185
+ 12190 17
= 5464 12191
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 12189 12196
imp 12197 89
= 7 12185
imp 12199 89
all 12200
imp 12201 89
+ 12190 5
= 5464 12203
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 12202 12208
imp 12209 89
imp 12210 119
imp 12198 12211
all 12212
all 12213
= 5485 606
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
imp 604 12219
imp 12220 89
= 5485 761
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 760 12226
imp 12227 89
imp 12228 119
imp 12221 12229
all 12230
all 12231
all 12232
spec 774 867 1758
spec 12233 834 12234
spec 12214 512 12235
spec 12183 127 12236
spec 12153 1 12237
mp 12124 12238 1758
mp 12097 12239 1758
subst 12112 127 1 12240 1758
intro 12241
* 6 2220
s 12243
= 184 12244
imp 12245 89
all 12246
imp 12247 89
* 1 12244
+ 12249 17
= 2477 12250
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
imp 12248 12255
imp 12256 89
refl 512
law 12258
subst 3627 512 5 12082 12259
subst 12257 5 512 12260 1758
mp 12097 12242 12261
subst 12081 512 5 12082 12262
mp 11442 1758 12263
intro 12264
mp 11999 12066 12265
intro 12266
dne 12267
intro 12268
intro 12269
gen 12270
gen 12271
mp 11776 11997 12272
intro 12273
intro 12274
mp 11798 1758 1758
intro 12276
intro 12277
mp 11800 1758 12278
intro 12279
dne 12280
mp 11798 12275 12281
intro 12282
mp 11794 1758 1758
intro 12284
intro 12285
mp 11800 1758 12286
intro 12287
dne 12288
mp 11794 12283 12289
intro 12290
mp 11801 12291 1758
mp 11996 1758 12292
intro 12293
gen 12294
mp 11803 11989 12295
intro 12296
dne 12297
mp 11779 1758 12298
intro 12299
gen 12300
mp 11755 11772 12301
intro 12302
dne 12303
mp 11753 1758 12304
intro 12305
gen 12306
mp 11680 11746 12307
intro 12308
dne 12309
intro 12310
imp 201 123
imp 3410 12312
spec 139 208 3794
spec 12313 17 12314
spec 117 1 1758
mp 117 12315 12316
mp 567 12317 1758
mp 427 12311 12318
intro 12319
intro 12320
gen 12321
mp 11699 11745 12322
mp 11683 11686 12323
intro 12324
intro 12325
intro 12326
gen 12327
gen 12328
gen 12329
gen 12330
mp 808 11670 12331
intro 12332
+ 614 5
= 12334 512
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
imp 760 12339
imp 12340 89
+ 614 17
= 12342 512
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 604 12347
imp 12348 89
= 809 11781
imp 12350 89
all 12351
imp 12352 89
* 11781 1
+ 12354 127
= 12355 656
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
imp 12353 12360
imp 12361 89
= 7 11781
imp 12363 89
all 12364
imp 12365 89
+ 12354 5
= 12367 656
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
imp 12366 12372
imp 12373 89
imp 12374 2764
imp 12362 12375
* 11808 1
+ 12377 17
= 12378 663
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
imp 11812 12383
imp 12384 89
= 7 11808
imp 12386 89
all 12387
imp 12388 89
+ 12377 5
= 12390 663
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 12389 12395
imp 12396 89
imp 12397 119
imp 12385 12398
all 12399
= 731 834
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 730 12405
imp 12406 89
= 452 834
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 450 12412
imp 12413 89
imp 12414 119
imp 12407 12415
all 12416
all 12417
spec 750 142 1758
spec 12418 251 12419
spec 12400 5 12420
spec 12376 1 12421
+ 11786 5
= 656 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12366 12428
imp 12429 89
imp 12430 12374
* 658 1
+ 12432 5
= 12433 663
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
imp 662 12438
imp 12439 89
imp 672 12440
all 12441
= 834 258
imp 12443 89
all 12444
imp 12445 89
imp 12446 89
imp 256 12447
imp 12448 89
= 466 834
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 256 12454
imp 12455 89
imp 12449 12456
all 12457
all 12458
spec 755 142 1758
spec 12459 127 12460
spec 12442 17 12461
spec 12431 5 12462
mp 613 12463 1758
mp 12349 12422 12464
spec 12431 1 12462
mp 768 12466 1758
mp 12341 12465 12467
intro 12468
intro 12469
gen 12470
gen 12471
gen 12472
gen 12473
gen 12474
mp 775 12333 12475
intro 12476
mp 256 1758 1758
intro 12478
intro 12479
mp 264 1758 12480
intro 12481
dne 12482
mp 256 1758 12483
mp 262 1758 1758
intro 12485
intro 12486
mp 264 1758 12487
intro 12488
dne 12489
spec 12344 1 1758
* 572 5
+ 12492 17
= 12493 1
refl 142
law 12495
subst 3373 142 258 1758 12496
= 12493 42
= 614 605
spec 66 252 1758
spec 12499 1 12500
refl 466
law 12502
subst 12498 465 257 12501 12503
subst 12494 258 142 12497 12504
mp 467 12491 12505
intro 12506
mp 12346 1758 12507
intro 12508
gen 12509
mp 261 12490 12510
intro 12511
dne 12512
mp 470 12484 12513
intro 12514
intro 12515
gen 12516
gen 12517
gen 12518
gen 12519
mp 756 12477 12520
intro 12521
imp 717 89
all 12523
+ 712 17
= 713 12525
= 3240 11488
= 142 127
imp 12527 12528
= 3171 13
= 512 5
imp 12530 12531
all 12532
spec 46 127 1758
spec 12533 17 12534
spec 12529 712 12535
+ 4206 142
= 12537 1
= 656 1
+ 7274 127
+ 4206 127
= 12540 12541
= 809 707
imp 12543 89
all 12544
imp 12545 89
= 706 917
imp 12547 89
all 12548
imp 12549 89
+ 1264 127
= 12551 656
+ 7274 142
= 12553 656
imp 12554 219
imp 12552 12555
imp 12550 12556
= 1768 1598
imp 12558 89
all 12559
imp 12560 89
+ 1419 142
= 12562 663
* 917 1
+ 12564 512
= 12565 663
imp 12566 219
imp 12563 12567
imp 12561 12568
all 12569
= 2131 2038
imp 12571 89
all 12572
imp 12573 89
+ 2190 512
= 12575 834
* 1598 1
+ 12577 17
= 12578 834
imp 12579 219
imp 12576 12580
imp 12574 12581
all 12582
all 12583
= 706 2485
imp 12585 89
all 12586
imp 12587 89
+ 2228 127
= 12589 867
* 2038 1
+ 12591 17
= 12592 867
imp 12593 219
imp 12590 12594
imp 12588 12595
all 12596
all 12597
all 12598
= 713 2220
= 716 2220
imp 12601 219
imp 12600 12602
imp 711 12603
all 12604
all 12605
all 12606
all 12607
spec 725 512 1758
spec 12608 142 12609
spec 12599 17 12610
spec 12584 127 12611
spec 12570 1 12612
spec 12557 5 12613
mp 12546 12614 1758
mp 717 12615 1758
mp 714 12616 1758
mp 123 7878 12617
= 1768 917
imp 12619 89
all 12620
imp 12621 89
= 12537 656
= 12540 656
imp 12624 427
imp 12623 12625
imp 12622 12626
= 2131 1598
imp 12628 89
all 12629
imp 12630 89
+ 1419 512
= 12632 663
+ 12564 142
= 12634 663
imp 12635 219
imp 12633 12636
imp 12631 12637
all 12638
= 2156 2038
imp 12640 89
all 12641
imp 12642 89
+ 2190 656
= 12644 834
imp 12645 12580
imp 12643 12646
all 12647
all 12648
spec 12599 127 12610
spec 12649 17 12650
spec 12639 5 12651
spec 12627 1 12652
mp 711 12653 1758
mp 714 12654 1758
mp 717 12655 1758
mp 219 12618 12656
subst 278 5 1 12657 3695
subst 967 1 5 12658 3402
refl 12525
law 12660
subst 12542 5 1 12659 12661
= 1 12551
refl 716
law 12664
subst 12663 716 512 1758 12665
subst 12539 716 12525 12662 12666
subst 12538 512 12525 12667 1758
mp 12526 12536 12668
mp 4024 1758 12669
intro 12670
gen 12671
mp 12524 1758 12672
intro 12673
dne 12674
mp 37 1758 12675
intro 12676
gen 12677
mp 734 1758 12678
intro 12679
dne 12680
intro 12681
mp 742 1758 1758
intro 12683
intro 12684
mp 744 1758 12685
intro 12686
dne 12687
mp 742 12682 12688
intro 12689
mp 450 1758 1758
intro 12691
intro 12692
mp 744 1758 12693
intro 12694
dne 12695
mp 450 12690 12696
intro 12697
mp 745 12698 1758
intro 12699
mp 735 1758 1758
intro 12701
intro 12702
mp 737 1758 12703
intro 12704
dne 12705
mp 735 12700 12706
intro 12707
mp 730 1758 1758
intro 12709
intro 12710
mp 737 1758 12711
intro 12712
dne 12713
mp 730 12708 12714
intro 12715
mp 738 12716 1758
intro 12717
intro 12718
gen 12719
gen 12720
gen 12721
gen 12722
mp 751 12522 12723
intro 12724
s 12537
+ 12726 1
= 12727 12537
imp 12728 89
all 12729
imp 12730 89
spec 196 713 1758
+ 12551 1
= 12733 12537
imp 12734 89
all 12735
imp 12736 89
= 12727 12551
imp 12738 89
all 12739
imp 12740 89
+ 4655 512
s 12742
+ 12743 1
+ 8855 142
= 12744 12745
imp 12746 89
all 12747
imp 12748 89
+ 12745 1
= 12750 5
imp 12751 89
all 12752
imp 12753 89
= 12744 5
imp 12755 89
all 12756
imp 12757 89
imp 12754 12758
imp 12749 12759
* 1598 142
+ 12761 656
s 12762
+ 12763 1
= 12764 17
imp 12765 89
all 12766
imp 12767 89
= 12764 5
imp 12769 89
all 12770
imp 12771 89
imp 123 12772
imp 12768 12773
all 12774
s 713
spec 140 12776 1758
spec 12775 716 12777
spec 12760 713 12778
+ 4206 707
+ 12780 1
= 12781 12551
imp 12782 89
all 12783
imp 12784 89
= 12727 12780
imp 12786 89
all 12787
imp 12788 89
+ 4655 917
= 12744 12790
imp 12791 89
all 12792
imp 12793 89
+ 12790 1
= 12795 5
imp 12796 89
all 12797
imp 12798 89
imp 12799 12758
imp 12794 12800
+ 712 705
spec 12775 12802 12777
spec 12801 716 12803
+ 4206 705
+ 12805 1
= 12806 12780
imp 12807 89
all 12808
imp 12809 89
= 12727 12805
imp 12811 89
all 12812
imp 12813 89
+ 4655 707
= 12744 12815
imp 12816 89
all 12817
imp 12818 89
+ 12815 1
= 12820 5
imp 12821 89
all 12822
imp 12823 89
imp 12824 12758
imp 12819 12825
+ 712 446
spec 12775 12827 12777
spec 12826 12802 12828
= 12776 12827
= 12726 1
imp 12831 12758
spec 125 12776 1758
spec 12832 12827 12833
= 1 12805
addS 712 127
law 12836
refl 12827
law 12838
subst 12835 12827 12776 12837 12839
mp 12830 12834 12840
mp 12814 12829 12841
= 8843 4206
imp 12843 89
all 12844
imp 12845 89
+ 4655 1
= 12847 4655
imp 12848 89
all 12849
imp 12850 89
+ 4655 5
= 12820 12852
imp 12853 89
all 12854
imp 12855 89
imp 8783 12856
imp 12851 12857
+ 12761 1
= 12859 12761
imp 12860 89
all 12861
imp 12862 89
+ 12761 17
+ 12864 1
+ 12761 5
= 12865 12866
imp 12867 89
all 12868
imp 12869 89
imp 123 12870
imp 12863 12871
all 12872
+ 5779 1
= 12874 127
imp 12875 89
all 12876
imp 12877 89
+ 5779 17
+ 12879 1
= 12880 150
imp 12881 89
all 12882
imp 12883 89
imp 123 12884
imp 12878 12885
all 12886
all 12887
spec 159 712 1758
spec 12888 712 12889
spec 12873 446 12890
spec 12858 705 12891
spec 107 712 1758
mp 12846 12892 12893
mp 711 12894 1758
mp 12810 12842 12895
mp 12789 12804 12896
+ 1264 1
= 12898 12551
imp 12899 89
all 12900
imp 12901 89
= 12781 1264
imp 12903 89
all 12904
imp 12905 89
= 12795 8855
imp 12907 89
all 12908
imp 12909 89
= 8856 5
imp 12911 89
all 12912
imp 12913 89
imp 12914 12799
imp 12910 12915
+ 12761 1598
+ 12917 1
= 12918 17
imp 12919 89
all 12920
imp 12921 89
= 12918 5
imp 12923 89
all 12924
imp 12925 89
imp 123 12926
imp 12922 12927
all 12928
spec 140 12802 1758
spec 12929 715 12930
spec 12916 716 12931
* 707 183
+ 12933 1
= 12934 1264
imp 12935 89
all 12936
imp 12937 89
= 12781 12933
imp 12939 89
all 12940
imp 12941 89
* 917 446
= 12795 12943
imp 12944 89
all 12945
imp 12946 89
+ 12943 1
= 12948 5
imp 12949 89
all 12950
imp 12951 89
imp 12952 12799
imp 12947 12953
* 705 6
spec 12929 12955 12930
spec 12954 715 12956
= 12802 12955
= 12780 1
imp 12959 12799
spec 125 12802 1758
spec 12960 12955 12961
= 1 12933
mulS 705 5
law 12964
refl 12955
law 12966
subst 12963 12955 12802 12965 12967
mp 12958 12962 12968
mp 12942 12957 12969
= 12948 1419
imp 12971 89
all 12972
imp 12973 89
imp 3418 12974
imp 4654 12975
= 2156 1598
imp 12977 89
all 12978
imp 12979 89
= 9909 2190
imp 12981 89
all 12982
imp 12983 89
imp 123 12984
imp 12980 12985
all 12986
= 5678 127
imp 12988 89
all 12989
imp 12990 89
* 2038 17
+ 12992 1
= 12993 163
imp 12994 89
all 12995
imp 12996 89
imp 123 12997
imp 12991 12998
all 12999
all 13000
spec 172 705 1758
spec 13001 705 13002
spec 12987 6 13003
spec 12976 1 13004
mp 4650 13005 4693
mp 201 13006 1758
mp 12938 12970 13007
mp 12906 12932 13008
= 716 716
spec 12900 17 1758
mp 13010 13011 12665
intro 13012
mp 12902 13009 13013
mp 12785 12897 13014
mp 12741 12779 13015
= 716 713
= 12551 1
imp 13018 12754
spec 125 716 1758
spec 13019 713 13020
= 1 12537
refl 713
law 13023
subst 13022 713 512 1758 13024
subst 13018 512 713 13025 1758
mp 13017 13021 13026
mp 12737 13016 13027
mp 12731 12732 13028
intro 13029
mp 201 13030 10292
intro 13031
dne 13032
intro 13033
intro 13034
intro 13035
gen 13036
gen 13037
gen 13038
gen 13039
gen 13040
gen 13041
mp 726 12725 13042
intro 13043
mp 219 10410 7744
subst 967 1 5 1758 3402
mp 119 2767 13046
mp 123 1758 13047
intro 13048
mp 975 13045 13049
intro 13050
gen 13051
gen 13052
mp 704 13044 13053
intro 13054
+ 5 257
= 13056 142
spec 11927 257 1758
* 5 572
+ 17 13059
= 13060 1
spec 6888 257 6889
subst 13061 258 142 12497 13062
mp 13057 13058 13063
intro 13064
mp 11929 1758 13065
intro 13066
gen 13067
mp 261 12490 13068
intro 13069
dne 13070
intro 13071
gen 13072
gen 13073
gen 13074
gen 13075
mp 701 13055 13076
intro 13077
* 6 512
s 13079
* 13080 1
* 11781 17
s 13082
= 13081 13083
imp 13084 89
all 13085
imp 13086 89
imp 8479 13087
all 13088
imp 13089 89
all 13090
imp 219 516
imp 392 13092
all 13093
* 6 656
s 13095
* 13096 1
* 5280 17
s 13098
= 13097 13099
imp 13100 89
all 13101
imp 13102 89
imp 567 13103
all 13104
imp 13105 89
all 13106
imp 13107 89
imp 13094 13108
imp 507 13109
spec 586 17 1758
spec 13110 5 13111
mp 637 13112 1758
mp 644 13113 1758
+ 11786 127
= 5 13115
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
imp 12353 13120
imp 13121 89
imp 843 11442
imp 827 13123
all 13124
all 13125
imp 13126 89
imp 13122 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
s 12492
* 571 512
+ 13134 17
* 13133 13135
+ 512 13136
= 13137 606
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 604 13142
imp 13143 89
* 11808 127
s 13145
* 11807 663
+ 13147 142
* 13146 13148
+ 663 13149
= 13150 665
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 662 13155
imp 13156 89
imp 672 13157
imp 655 13158
all 13159
all 13160
imp 13161 89
imp 13144 13162
imp 13163 89
s 465
* 251 142
+ 13166 5
* 13165 13167
+ 142 13168
spec 13130 13169 1758
= 25 571
imp 13171 89
all 13172
imp 13173 89
spec 8952 251 8953
= 143 571
imp 13176 89
all 13177
imp 13178 89
= 25 142
imp 13180 89
all 13181
imp 13182 89
= 128 512
imp 13184 89
all 13185
imp 13186 89
imp 2123 136
imp 13187 13188
spec 3421 127 3422
spec 13189 251 13190
mp 13183 13191 1758
+ 5164 1
= 13193 571
imp 13194 89
all 13195
imp 13196 89
= 143 5164
imp 13198 89
all 13199
imp 13200 89
* 51 512
= 2119 13202
imp 13203 89
all 13204
imp 13205 89
+ 13202 1
= 13207 5
imp 13208 89
all 13209
imp 13210 89
imp 13211 2123
imp 13206 13212
= 3229 17
imp 13214 89
all 13215
imp 13216 89
imp 123 3791
imp 13217 13218
all 13219
spec 140 127 1758
spec 13220 4807 13221
spec 13213 251 13222
= 127 4807
spec 7605 4807 7606
= 1 5164
spec 56 127 1758
refl 4807
law 13228
subst 13226 4807 127 13227 13229
mp 13224 13225 13230
mp 13201 13223 13231
= 13207 712
imp 13233 89
all 13234
imp 13235 89
imp 2123 13236
imp 7960 13237
= 231 707
imp 13239 89
all 13240
imp 13241 89
+ 4309 1
= 13243 1264
imp 13244 89
all 13245
imp 13246 89
imp 123 13247
imp 13242 13248
all 13249
= 13243 163
imp 13251 89
all 13252
imp 13253 89
imp 123 13254
imp 637 13255
all 13256
all 13257
spec 172 51 1758
spec 13258 183 13259
spec 13250 127 13260
spec 13238 127 13261
mp 7956 13262 7969
spec 107 127 1758
mp 9229 13263 13264
mp 13197 13232 13265
mp 13179 13192 13266
mp 13174 13175 13267
mp 604 1758 13268
* 1 13167
+ 13270 142
* 13271 252
+ 13272 5
= 13169 13273
spec 13139 13271 1758
s 614
* 13276 13135
+ 512 13277
* 1 13135
+ 13279 512
* 13280 572
+ 13281 17
= 13278 13282
s 12354
* 11780 656
+ 13285 5
* 13284 13286
+ 656 13287
* 1 13286
+ 13289 656
* 13290 11781
+ 13291 5
= 13288 13292
all 13293
s 12377
* 11807 17
+ 13296 5
* 13295 13297
+ 17 13298
* 1 13297
+ 13300 17
* 13301 11808
+ 13302 5
= 13299 13303
all 13304
all 13305
spec 599 251 1758
spec 13306 142 13307
spec 13294 5 13308
spec 13283 1 13309
mp 13274 13275 13310
intro 13311
mp 13141 13269 13312
intro 13313
mp 13144 1758 13314
= 12432 13149
imp 13316 89
all 13317
imp 13318 89
* 10987 1
= 13320 5
imp 13321 89
all 13322
imp 13323 89
+ 834 5
= 13325 11024
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 11023 13330
imp 13331 89
imp 13324 13332
imp 11031 13333
+ 13285 127
* 13083 13335
= 184 11033
imp 13337 89
all 13338
imp 13339 89
+ 11038 17
= 867 13341
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 13340 13346
imp 13347 89
* 11033 1
= 13349 5
imp 13350 89
all 13351
imp 13352 89
+ 867 5
= 13354 13341
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 13340 13359
imp 13360 89
imp 13353 13361
imp 13348 13362
all 13363
= 184 11562
imp 13365 89
all 13366
imp 13367 89
+ 11567 17
= 2220 13369
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
imp 13368 13374
imp 13375 89
* 11562 1
= 13377 5
imp 13378 89
all 13379
imp 13380 89
+ 2220 5
= 13382 13369
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
imp 13368 13387
imp 13388 89
imp 13381 13389
imp 13376 13390
all 13391
all 13392
= 2477 606
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
imp 604 13398
imp 13399 89
+ 2477 5
= 13401 606
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 604 13406
imp 13407 89
imp 618 13408
imp 13400 13409
all 13410
all 13411
all 13412
spec 632 656 1758
spec 13413 512 13414
spec 13393 5 13415
spec 13364 1 13416
spec 13334 13336 13417
mp 672 13418 1758
= 12432 13146
imp 13420 89
all 13421
imp 13422 89
* 917 663
s 13424
* 13425 142
s 13426
= 13320 13427
imp 13428 89
all 13429
imp 13430 89
* 13427 5
= 13320 13432
imp 13433 89
all 13434
imp 13435 89
imp 13431 13436
= 13349 17
imp 13438 89
all 13439
imp 13440 89
= 13349 69
imp 13442 89
all 13443
imp 13444 89
imp 13441 13445
all 13446
spec 412 13080 1758
spec 13447 13083 13448
spec 13437 13335 13449
= 7 656
imp 13451 89
all 13452
imp 13453 89
* 6 663
s 13455
* 13456 1
= 13457 13427
imp 13458 89
all 13459
imp 13460 89
imp 13454 13461
spec 13462 5 1758
mp 655 13463 1758
mp 13423 13450 13464
mp 13319 13419 13465
intro 13466
intro 13467
gen 13468
gen 13469
mp 13161 13315 13470
intro 13471
mp 13164 13170 13472
intro 13473
mp 13132 1758 13474
intro 13475
gen 13476
mp 13091 13114 13477
intro 13478
dne 13479
intro 13480
intro 13481
intro 13482
gen 13483
gen 13484
gen 13485
gen 13486
mp 696 13078 13487
intro 13488
mp 604 1758 1758
intro 13490
intro 13491
mp 612 1758 13492
intro 13493
dne 13494
mp 604 1758 13495
mp 610 1758 1758
intro 13497
intro 13498
mp 612 1758 13499
intro 13500
dne 13501
+ 656 17
= 13503 13115
imp 13504 89
all 13505
imp 13506 89
= 12354 17
imp 13508 89
all 13509
+ 11813 142
= 2361 13511
imp 13512 89
all 13513
imp 13514 89
* 8 11781
+ 13516 127
= 13503 13517
spec 13513 8 1758
* 18 11808
+ 13520 142
= 11488 13521
* 5 11781
+ 13523 127
= 1 663
refl 656
law 13526
subst 13525 656 13524 1758 13527
* 17 11808
+ 13529 142
+ 13530 1
= 13531 13521
* 11808 5
= 1 13533
refl 12354
law 13535
subst 13534 12354 17 1758 13536
subst 1560 17 12354 13537 4034
+ 13530 13533
= 13539 1
* 142 512
* 1 13541
* 5 13541
* 5 512
+ 13544 127
+ 13543 13545
+ 5 13546
+ 6951 13547
+ 13542 13548
+ 1 13549
= 1 13521
= 13521 1
+ 13543 13544
+ 5 13553
+ 6951 13554
+ 13542 13555
+ 1 13556
+ 13557 127
* 512 656
* 5 13559
* 5 656
* 17 13559
* 17 656
+ 13562 13563
+ 17 13564
+ 13561 13565
+ 13560 13566
+ 5 13567
+ 13568 142
= 13569 1
+ 13556 127
+ 1 13571
+ 13567 142
+ 5 13573
= 13574 8
= 13573 1
+ 13555 127
+ 13542 13577
+ 13566 142
+ 13560 13579
+ 13560 1
= 13580 13581
= 13579 1
+ 13554 127
+ 6951 13584
+ 13565 142
+ 13561 13586
+ 13561 1
= 13587 13588
= 13586 1
+ 13553 127
+ 5 13591
+ 13564 142
+ 17 13593
= 13594 25
+ 13564 1
+ 13563 1
+ 13562 13597
= 13596 13598
* 656 663
* 127 13600
+ 13601 5
+ 13602 1
+ 13601 8
= 13603 13604
all 13605
spec 23 13543 1758
spec 13606 13544 13607
spec 13599 127 13608
refl 13592
law 13610
subst 13595 13591 13546 13609 13611
+ 13565 1
+ 17 13596
= 13613 13614
spec 6842 13553 6843
spec 13615 127 13616
subst 13590 13592 13547 13612 13617
refl 13585
law 13619
subst 13589 13584 13547 13618 13620
+ 13566 1
+ 13561 13613
= 13622 13623
* 17 663
+ 13625 5
+ 13626 1
+ 13625 8
= 13627 13628
all 13629
spec 23 6951 1758
spec 13630 13554 13631
spec 13624 127 13632
subst 13583 13585 13548 13621 13633
refl 13578
law 13635
subst 13582 13577 13548 13634 13636
+ 13567 1
+ 13560 13622
= 13638 13639
* 17 13600
+ 13641 5
+ 13642 1
+ 13641 8
= 13643 13644
all 13645
spec 23 13542 1758
spec 13646 13555 13647
spec 13640 127 13648
subst 13576 13578 13549 13637 13649
refl 13572
law 13651
subst 13575 13571 13549 13650 13652
+ 13568 1
+ 5 13638
= 13654 13655
spec 23 1 1758
spec 22 13556 13657
spec 13656 127 13658
subst 13570 13572 13550 13653 13659
= 13521 3240
= 13520 1
+ 13541 512
+ 51 13663
* 13 13664
+ 5 17
+ 13559 656
+ 51 13667
* 13666 13668
= 13669 1
+ 13542 6951
+ 1 13671
+ 13672 13554
+ 13560 13561
+ 5 13674
+ 13675 13565
= 13676 1
+ 13671 13554
+ 1 13678
+ 13674 13565
+ 5 13680
= 13681 8
+ 13674 1
+ 13560 13588
= 13683 13684
spec 13646 6951 13647
spec 13685 13554 13686
refl 13679
law 13688
subst 13682 13678 13556 13687 13689
+ 13675 1
+ 5 13683
= 13691 13692
spec 22 13671 13657
spec 13693 13554 13694
subst 13677 13679 13557 13690 13695
* 1 13664
* 5 13664
+ 13697 13698
* 5 13668
* 17 13668
+ 13700 13701
= 13702 1
+ 13672 13698
+ 13675 13701
= 13705 13691
= 13701 1
* 5 13663
+ 7065 13708
* 17 51
* 17 13667
+ 13710 13711
= 13712 1
+ 5 13708
+ 17 13711
= 13715 25
+ 13559 1
* 17 13717
+ 13562 70
= 13718 13719
* 127 8
+ 163 401
= 13721 13722
all 13723
spec 74 5 1758
spec 13724 13541 13725
spec 13720 512 13726
refl 13714
law 13728
subst 13716 13708 13553 13727 13729
+ 1 13711
= 13712 13731
refl 13709
law 13733
subst 13732 7065 5 9032 13734
subst 13713 13714 13554 13730 13735
* 17 231
+ 13710 70
= 13737 13738
spec 13724 51 13725
spec 13739 13663 13740
subst 13707 13709 13554 13736 13741
refl 13704
law 13743
subst 13706 13698 13554 13742 13744
+ 1 13701
= 13702 13746
= 13700 1
* 1 13663
+ 52 13749
* 5 13667
+ 7065 13751
= 13752 1
+ 1 13749
+ 5 13751
= 13755 8
* 5 13717
+ 13560 59
= 13757 13758
spec 73 13541 7075
spec 13759 512 13760
refl 13754
law 13762
subst 13756 13749 13671 13761 13763
+ 1 13751
= 13752 13765
refl 13750
law 13767
subst 13766 52 1 7083 13768
subst 13753 13754 13672 13764 13769
spec 7090 13663 7091
subst 13748 13750 13672 13770 13771
refl 13699
law 13773
subst 13747 13697 13672 13772 13774
subst 13703 13704 13673 13745 13775
* 13666 1
+ 59 70
= 13777 13778
spec 80 1 1758
spec 79 5 13780
spec 13779 13664 13781
subst 13670 13699 13673 13776 13782
subst 13670 13673 13557 13696 13783
* 13 11781
* 13666 11808
= 13786 13777
= 11808 1
+ 13663 51
+ 13667 51
= 13790 1
+ 51 512
+ 13541 13792
+ 13559 231
+ 51 13717
= 13794 13795
+ 13600 8
+ 13600 1
+ 5 13798
= 13797 13799
all 13800
spec 34 13541 1758
spec 13801 51 13802
spec 13796 512 13803
+ 13541 3168
+ 656 51
+ 13559 13806
= 13807 13717
+ 1 656
= 3229 13809
spec 15 512 1758
spec 13810 51 13811
refl 13805
law 13813
subst 13808 3168 13792 13812 13814
+ 13667 1
+ 13559 3229
= 13816 13817
+ 13600 5
+ 13819 1
= 13820 13797
all 13821
spec 23 13541 1758
spec 13822 512 13823
spec 13818 51 13824
subst 13791 13805 13793 13815 13825
subst 13791 13793 13664 13804 13826
s 13663
= 1 13790
+ 13663 0
s 13830
+ 13667 0
s 13832
= 13833 208
add0 13663
law 13835
refl 13831
law 13837
subst 13834 13830 13663 13836 13838
addS 13663 0
law 13840
subst 13791 13831 13828 13839 13841
refl 13789
law 13843
subst 13829 13789 13828 13842 13844
= 11808 208
= 11807 1
* 3154 512
* 13792 656
= 13849 1
+ 512 13541
spec 13810 13541 13811
+ 13202 13541
* 51 656
+ 13854 13559
+ 1 13559
= 13855 13856
spec 56 512 1758
refl 13853
law 13859
subst 13857 13202 512 13858 13860
* 13792 1
+ 55 6259
= 13862 13863
spec 6996 142 6997
spec 13864 512 13865
subst 13850 13853 13851 13861 13866
subst 13850 13851 13663 13852 13867
* 1 656
= 11807 13869
= 707 1
= 1 3168
= 3168 1
= 2731 208
add0 142
law 13875
refl 3249
law 13877
subst 13874 3248 142 13876 13878
addS 142 0
law 13880
subst 13873 3249 705 13879 13881
refl 3166
law 13883
subst 13872 3166 705 13882 13884
subst 13871 3166 3154 3174 13885
refl 11780
law 13887
subst 13870 705 3154 13886 13888
subst 13847 13848 13663 13868 13889
refl 11781
law 13891
subst 13846 11780 13663 13890 13892
subst 13788 13828 13789 13845 13893
subst 13788 13789 13664 13827 13894
refl 13785
law 13896
subst 13787 11781 13664 13895 13897
= 13520 11813
spec 6888 1 6889
refl 13516
law 13901
subst 13899 8 13 13900 13902
subst 13662 13785 13665 13898 13903
subst 13662 13665 13557 13784 13904
refl 13517
law 13906
subst 13661 13516 13557 13905 13907
subst 13552 13558 13550 13660 13908
subst 13551 13517 13550 13909 13907
+ 13547 13672
+ 13563 142
+ 13562 13912
+ 17 13913
+ 13914 13675
= 13915 1
+ 6951 13546
+ 13542 13917
+ 1 13918
+ 5 13919
+ 13561 13913
+ 13560 13921
+ 5 13922
+ 17 13923
= 13924 1
+ 5 13918
+ 1 13926
+ 17 13922
+ 5 13928
= 13929 8
= 13928 1
+ 5 13917
+ 13542 13932
+ 17 13921
+ 13560 13934
= 13935 13581
+ 17 13588
+ 13561 25
= 13937 13938
spec 6828 6951 6829
spec 13939 13546 13940
refl 13933
law 13942
subst 13936 13932 13548 13941 13943
+ 17 13581
+ 13560 25
= 13945 13946
spec 6828 13542 6829
spec 13947 13917 13948
subst 13931 13933 13549 13944 13949
refl 13927
law 13951
subst 13930 13926 13549 13950 13952
spec 6828 1 6829
spec 32 13918 13954
subst 13925 13927 13550 13953 13955
+ 13546 13672
+ 5 13957
+ 13913 13675
+ 17 13959
= 13960 25
= 13959 1
+ 6951 13545
+ 13542 13963
+ 1 13964
+ 13543 13965
+ 13561 13912
+ 13560 13967
+ 5 13968
+ 13562 13969
= 13970 1
+ 13543 13964
+ 1 13972
+ 13562 13968
+ 5 13974
= 13975 8
= 13974 1
+ 13543 13963
+ 13542 13978
+ 13562 13967
+ 13560 13980
= 13981 13581
+ 13562 13588
+ 13562 1
+ 13561 13984
= 13983 13985
+ 13601 1
+ 5 13987
= 13604 13988
all 13989
spec 34 13543 1758
spec 13990 6951 13991
spec 13986 13545 13992
refl 13979
law 13994
subst 13982 13978 13917 13993 13995
+ 13562 13581
+ 13560 13984
= 13997 13998
spec 13990 13542 13991
spec 13999 13963 14000
subst 13977 13979 13918 13996 14001
refl 13973
law 14003
subst 13976 13972 13918 14002 14004
+ 13562 8
+ 5 13984
= 14006 14007
spec 13990 1 13991
spec 14008 13964 14009
subst 13971 13973 13919 14005 14010
+ 13545 13672
+ 13543 14012
+ 13912 13675
+ 13562 14014
= 14015 13984
= 14014 1
+ 6951 127
+ 13542 14018
+ 1 14019
+ 13544 14020
+ 13561 142
+ 13560 14022
+ 5 14023
+ 13563 14024
= 14025 1
+ 13544 14019
+ 1 14027
+ 13563 14023
+ 5 14029
= 14030 8
= 14029 1
+ 13544 14018
+ 13542 14033
+ 13563 14022
+ 13560 14035
= 14036 13581
+ 13563 13588
+ 13561 13597
= 14038 14039
* 127 663
+ 14041 8
+ 14041 1
+ 5 14043
= 14042 14044
all 14045
spec 34 13544 1758
spec 14046 6951 14047
spec 14040 127 14048
refl 14034
law 14050
subst 14037 14033 13963 14049 14051
+ 13563 13581
+ 13560 13597
= 14053 14054
spec 14046 13542 14047
spec 14055 14018 14056
subst 14032 14034 13964 14052 14057
refl 14028
law 14059
subst 14031 14027 13964 14058 14060
+ 13563 8
+ 5 13597
= 14062 14063
spec 14046 1 14047
spec 14064 14019 14065
subst 14026 14028 13965 14061 14066
+ 127 13672
+ 13544 14068
+ 142 13675
+ 13563 14070
= 14071 13597
= 14070 1
+ 127 13671
+ 1 14074
+ 142 13674
+ 5 14076
= 14077 8
= 14076 1
+ 127 6951
+ 13542 14080
+ 142 13561
+ 13560 14082
= 14083 13581
spec 3241 6951 3242
refl 14081
law 14086
subst 14084 14080 14018 14085 14087
+ 142 13581
+ 13560 143
= 14089 14090
spec 3162 13542 3163
spec 14091 6951 14092
subst 14079 14081 14019 14088 14093
refl 14075
law 14095
subst 14078 14074 14019 14094 14096
spec 3162 1 3163
spec 7011 13671 14098
subst 14073 14075 14020 14097 14099
refl 14069
law 14101
subst 14072 14068 14020 14100 14102
+ 13912 1
+ 13563 143
= 14104 14105
+ 14041 5
+ 14107 1
= 14108 14042
all 14109
spec 23 13544 1758
spec 14110 127 14111
spec 14106 13672 14112
subst 14017 14069 14021 14103 14113
subst 14017 14021 13965 14067 14114
refl 14013
law 14116
subst 14016 14012 13965 14115 14117
+ 13913 1
+ 13562 14104
= 14119 14120
spec 13606 13545 13607
spec 14121 13672 14122
subst 13962 14013 13966 14118 14123
subst 13962 13966 13919 14011 14124
refl 13958
law 14126
subst 13961 13957 13919 14125 14127
+ 13914 1
+ 17 14119
= 14129 14130
spec 6842 13546 6843
spec 14131 13672 14132
subst 13916 13958 13920 14128 14133
subst 13916 13920 13550 13956 14134
+ 13547 12354
+ 13914 13533
= 14137 14129
= 13533 1
* 13664 1
* 13668 5
= 14141 1
* 13663 1
+ 55 14143
* 13667 5
+ 232 14145
= 14146 1
+ 1 14143
+ 5 14145
= 14149 8
= 14145 1
* 13541 1
+ 14152 6259
* 13559 5
+ 14154 7700
= 14155 1
+ 13542 6259
+ 13560 7700
= 14158 13581
= 6270 13869
spec 66 512 1758
spec 14160 1 14161
refl 14157
law 14163
subst 14159 6259 6951 14162 14164
= 14155 7765
= 14154 1
* 142 6951
* 512 13561
= 14169 1
* 6921 512
* 13544 1
* 5 6259
= 14172 14173
spec 86 1 1758
spec 85 142 14175
spec 14174 512 14176
* 6250 512
* 6943 656
= 14179 13869
refl 14178
law 14181
subst 14180 6250 6921 6954 14182
= 1 14179
* 6943 1
* 512 59
= 14185 14186
spec 10352 1 10353
spec 14187 512 14188
subst 14184 14178 14168 14189 14182
subst 14170 14178 14171 14183 14190
subst 14170 14171 13542 14177 14191
* 142 6259
* 512 7700
= 14194 6259
refl 14193
law 14196
subst 14195 6259 6951 14162 14197
* 13559 1
* 512 6270
= 14199 14200
spec 10352 512 10353
spec 14201 1 14202
subst 14167 14193 14168 14198 14203
subst 14167 14168 13542 14192 14204
refl 14153
law 14206
subst 14166 14152 13542 14205 14207
subst 14156 14157 13671 14165 14208
* 13667 1
+ 14199 6270
= 14210 14211
* 13819 1
* 13600 1
+ 14214 59
= 14213 14215
all 14216
spec 80 13541 1758
spec 14217 512 14218
spec 14212 1 14219
subst 14151 14153 13671 14209 14220
refl 14148
law 14222
subst 14150 14143 13671 14221 14223
+ 1 14145
= 14146 14225
refl 14144
law 14227
subst 14226 55 1 6985 14228
subst 14147 14148 13672 14224 14229
* 13668 1
+ 55 14210
= 14231 14232
spec 6996 13663 6997
spec 14233 1 14234
subst 14142 14144 13672 14230 14235
= 13533 64
subst 14237 11781 13664 13895 13536
subst 14139 14140 13672 14236 14238
refl 14136
law 14240
subst 14138 12354 13672 14239 14241
+ 1 13533
= 13539 14243
= 13530 1
= 13530 3240
= 13529 1
= 13529 70
refl 13523
law 14249
subst 14248 11781 13664 13895 14250
subst 14247 13698 13554 13742 14251
refl 13524
law 14253
subst 14246 13523 13554 14252 14254
subst 14245 13584 13547 13618 14255
+ 13524 12354
refl 14257
law 14258
subst 14244 13524 13547 14256 14259
subst 13540 14136 13911 14242 14260
subst 13540 13911 13550 14135 14261
subst 13540 13550 13517 13910 14262
subst 13532 12354 17 13538 14263
subst 13522 13524 656 13528 14264
mp 13518 13519 14265
intro 14266
mp 13515 1758 14267
intro 14268
gen 14269
mp 13510 1758 14270
intro 14271
dne 14272
mp 13507 1758 14273
intro 14274
gen 14275
mp 609 13502 14276
intro 14277
dne 14278
mp 623 13496 14279
intro 14280
intro 14281
intro 14282
gen 14283
gen 14284
gen 14285
gen 14286
gen 14287
mp 633 13489 14288
intro 14289
+ 9083 17
* 810 14291
+ 127 14292
= 14293 1
* 1 6947
* 17 127
* 1 14296
* 17 9046
* 1 14298
+ 17 14296
+ 5 14300
+ 14299 14301
+ 14297 14302
+ 14295 14303
+ 64 14304
* 5 14291
+ 14306 127
* 14307 705
+ 14308 17
= 1 14309
= 14309 1
+ 14299 14300
+ 14297 14312
+ 14295 14313
+ 64 14314
+ 14315 5
* 5 9694
* 127 142
* 5 14318
* 127 9099
* 5 14320
+ 127 14318
+ 14321 14322
+ 14319 14323
+ 14317 14324
+ 9000 14325
+ 14326 17
= 14327 1
+ 14314 5
+ 64 14329
+ 14325 17
+ 9000 14331
+ 9000 1
= 14332 14333
= 14331 1
+ 14313 5
+ 14295 14336
+ 14324 17
+ 14317 14338
+ 14317 1
= 14339 14340
= 14338 1
+ 14312 5
+ 14297 14343
+ 14323 17
+ 14319 14345
+ 14319 1
= 14346 14347
= 14345 1
+ 14300 5
+ 14299 14350
+ 14322 17
+ 14321 14352
+ 14321 1
= 14353 14354
= 14352 1
+ 5 14296
+ 17 14357
+ 127 25
+ 17 128
= 14359 14360
spec 7012 5 7013
spec 14361 14296 14362
+ 14296 5
+ 17 14364
+ 14318 17
+ 127 14366
= 14367 128
+ 14318 1
+ 1 14318
= 14369 14370
spec 15 14296 1758
spec 14371 5 14372
refl 14365
law 14374
subst 14368 14364 14357 14373 14375
+ 14322 1
+ 127 14369
= 14377 14378
spec 7026 14296 7027
spec 14379 5 14380
subst 14356 14365 14358 14376 14381
subst 14356 14358 14301 14363 14382
refl 14351
law 14384
subst 14355 14350 14301 14383 14385
+ 14323 1
+ 14321 14377
= 14387 14388
* 142 9206
* 17 14390
+ 14391 5
+ 14392 1
+ 14391 8
= 14393 14394
all 14395
spec 23 14299 1758
spec 14396 14300 14397
spec 14389 5 14398
subst 14349 14351 14302 14386 14399
refl 14344
law 14401
subst 14348 14343 14302 14400 14402
+ 14324 1
+ 14319 14387
= 14404 14405
* 17 13541
+ 14407 5
+ 14408 1
+ 14407 8
= 14409 14410
all 14411
spec 23 14297 1758
spec 14412 14312 14413
spec 14406 5 14414
subst 14342 14344 14303 14403 14415
refl 14337
law 14417
subst 14341 14336 14303 14416 14418
+ 14325 1
+ 14317 14404
= 14420 14421
* 127 512
* 17 14423
+ 14424 5
+ 14425 1
+ 14424 8
= 14426 14427
all 14428
spec 23 14295 1758
spec 14429 14313 14430
spec 14422 5 14431
subst 14335 14337 14304 14419 14432
refl 14330
law 14434
subst 14334 14329 14304 14433 14435
+ 14326 1
+ 9000 14420
= 14437 14438
+ 14364 1
+ 14296 8
= 14440 14441
all 14442
spec 23 64 1758
spec 14443 14314 14444
spec 14439 5 14445
subst 14328 14330 14305 14436 14446
= 14309 42
= 14308 1
+ 14297 17
+ 64 14450
* 14451 3215
+ 14319 127
+ 9000 14453
* 14454 3154
= 14455 1
+ 64 14295
+ 14457 14313
+ 9000 14317
+ 14459 1
+ 9000 14340
= 14460 14461
spec 14443 14295 14444
spec 14462 14313 14463
* 64 3215
* 14450 3215
+ 14465 14466
* 9000 3154
* 14453 3154
+ 14468 14469
= 14470 1
+ 14457 14466
+ 14459 14469
= 14473 14460
= 14469 1
+ 14297 14299
+ 14476 14300
+ 14319 14321
+ 14478 1
+ 14319 14354
= 14479 14480
spec 14412 14299 14413
spec 14481 14300 14482
* 14297 3215
* 17 3215
+ 14484 14485
* 14319 3154
* 127 3154
+ 14487 14488
= 14489 1
+ 14476 14485
+ 14478 14488
= 14492 14479
= 14488 1
+ 13710 14296
* 127 51
+ 14496 14318
= 14497 14370
spec 53 17 1758
refl 14495
law 14500
subst 14498 13710 17 14499 14501
* 127 231
+ 14496 401
= 14503 14504
* 142 8
+ 7433 6250
= 14506 14507
all 14508
spec 74 17 1758
spec 14509 51 14510
spec 14505 127 14511
subst 14494 14495 14300 14502 14512
refl 14491
law 14514
subst 14493 14485 14300 14513 14515
+ 1 14488
= 14489 14517
= 14487 1
* 14297 51
* 14297 127
+ 14520 14521
* 14319 51
* 14319 142
+ 14523 14524
= 14525 1
+ 14297 14521
+ 14319 14524
= 14528 14347
= 14524 1
* 14296 127
* 1 14531
* 14318 142
* 5 14533
= 14534 59
* 14318 1
* 127 6250
= 14536 14537
= 10337 10332
all 14539
spec 86 17 1758
spec 14540 127 14541
spec 14538 127 14542
refl 14532
law 14544
subst 14535 14531 14298 14543 14545
* 14319 1
* 5 14536
= 14547 14548
spec 85 14296 14175
spec 14549 127 14550
subst 14530 14532 14299 14546 14551
refl 14527
law 14553
subst 14529 14521 14299 14552 14554
+ 1 14524
= 14525 14556
spec 53 14297 1758
refl 14522
law 14559
subst 14557 14520 14297 14558 14560
subst 14526 14527 14476 14555 14561
* 14319 231
+ 14523 14547
= 14563 14564
* 14407 8
* 14407 5
* 14407 1
+ 14567 14568
= 14566 14569
all 14570
spec 74 14297 1758
spec 14571 51 14572
spec 14565 127 14573
subst 14519 14522 14476 14562 14574
refl 14486
law 14576
subst 14518 14484 14476 14575 14577
subst 14490 14491 14477 14516 14578
* 14453 1
+ 14547 401
= 14580 14581
* 14408 1
+ 14568 59
= 14583 14584
all 14585
spec 80 14297 1758
spec 14586 17 14587
spec 14582 3215 14588
subst 14475 14486 14477 14579 14589
subst 14475 14477 14313 14483 14590
refl 14472
law 14592
subst 14474 14466 14313 14591 14593
+ 1 14469
= 14470 14595
= 14468 1
* 64 51
* 64 127
+ 14598 14599
* 9000 51
* 9000 142
+ 14601 14602
= 14603 1
+ 64 14599
+ 9000 14602
= 14606 14333
* 9000 1
* 5 70
= 14608 14609
spec 85 5 14175
spec 14610 127 14611
refl 14605
law 14613
subst 14607 14599 14295 14612 14614
+ 1 14602
= 14603 14616
spec 53 64 1758
refl 14600
law 14619
subst 14617 14598 64 14618 14620
subst 14604 14605 14457 14615 14621
* 9000 231
+ 14601 14608
= 14623 14624
* 14296 8
* 14296 5
* 14296 1
+ 14627 14628
= 14626 14629
all 14630
spec 74 64 1758
spec 14631 51 14632
spec 14625 127 14633
subst 14597 14600 14457 14622 14634
refl 14467
law 14636
subst 14596 14465 14457 14635 14637
subst 14471 14472 14458 14594 14638
* 14454 1
+ 14608 14580
= 14640 14641
* 14364 1
+ 14628 59
= 14643 14644
all 14645
spec 80 64 1758
spec 14646 14450 14647
spec 14642 3215 14648
subst 14456 14467 14458 14639 14649
subst 14456 14458 14315 14464 14650
* 14451 446
* 14454 705
= 14653 14640
refl 14652
law 14655
subst 14654 446 3215 3262 14656
* 1 705
= 14308 14658
= 14307 1
+ 64 14297
+ 14661 17
+ 9000 14319
+ 14663 1
+ 9000 14347
= 14664 14665
spec 14443 14297 14444
spec 14666 17 14667
= 14307 11488
= 14306 1
* 1 14357
* 5 25
+ 9000 59
= 14672 14673
spec 73 5 7075
spec 14674 14296 14675
= 14306 59
= 14291 1
= 14291 42
spec 9701 17 9702
refl 589
law 14681
subst 14679 496 14296 14680 14682
subst 14678 14364 14357 14373 14683
refl 592
law 14685
subst 14677 589 14357 14684 14686
subst 14670 14671 14661 14676 14687
refl 593
law 14689
subst 14669 592 14661 14688 14690
subst 14660 14662 14451 14668 14691
refl 594
law 14693
subst 14659 593 14451 14692 14694
subst 14449 14652 14452 14657 14695
subst 14449 14452 14315 14651 14696
refl 595
law 14698
subst 14448 594 14315 14697 14699
subst 14311 14316 14305 14447 14700
subst 14310 595 14305 14701 14699
+ 14299 14357
+ 14297 14703
+ 14295 14704
+ 64 14705
+ 17 14706
+ 17 14318
+ 14321 14708
+ 14319 14709
+ 14317 14710
+ 9000 14711
+ 127 14712
= 14713 1
+ 17 14705
+ 64 14715
+ 127 14711
+ 9000 14717
= 14718 14333
= 14717 1
+ 17 14704
+ 14295 14721
+ 127 14710
+ 14317 14723
= 14724 14340
= 14723 1
+ 17 14703
+ 14297 14727
+ 127 14709
+ 14319 14729
= 14730 14347
= 14729 1
+ 14299 14358
+ 127 14708
+ 14321 14734
= 14735 14354
refl 14733
law 14737
subst 14736 14358 14301 14363 14738
+ 127 14354
+ 14321 128
= 14740 14741
spec 7012 14299 7013
spec 14742 14357 14743
subst 14732 14733 14302 14739 14744
refl 14728
law 14746
subst 14731 14727 14302 14745 14747
+ 127 14347
+ 14319 128
= 14749 14750
spec 7012 14297 7013
spec 14751 14703 14752
subst 14726 14728 14303 14748 14753
refl 14722
law 14755
subst 14725 14721 14303 14754 14756
+ 127 14340
+ 14317 128
= 14758 14759
spec 7012 14295 7013
spec 14760 14704 14761
subst 14720 14722 14304 14757 14762
refl 14716
law 14764
subst 14719 14715 14304 14763 14765
+ 127 14333
+ 9000 128
= 14767 14768
spec 7012 64 7013
spec 14769 14705 14770
subst 14714 14716 14305 14766 14771
= 14293 128
= 14292 1
+ 1 6960
+ 51 14775
* 14776 14357
* 5 142
+ 5 14778
+ 51 14779
* 14780 14708
= 14781 1
+ 14295 14476
+ 64 14783
+ 14357 14784
+ 14317 14478
+ 9000 14786
+ 14708 14787
= 14788 1
+ 14299 14296
+ 14297 14790
+ 14295 14791
+ 64 14792
+ 5 14793
+ 14321 14318
+ 14319 14795
+ 14317 14796
+ 9000 14797
+ 17 14798
= 14799 1
+ 5 14792
+ 64 14801
+ 17 14797
+ 9000 14803
= 14804 14333
= 14803 1
+ 5 14791
+ 14295 14807
+ 17 14796
+ 14317 14809
= 14810 14340
= 14809 1
+ 5 14790
+ 14297 14813
+ 17 14795
+ 14319 14815
= 14816 14347
+ 17 14354
+ 14321 25
= 14818 14819
spec 6828 14299 6829
spec 14820 14296 14821
refl 14814
law 14823
subst 14817 14813 14703 14822 14824
+ 17 14347
+ 14319 25
= 14826 14827
spec 6828 14297 6829
spec 14828 14790 14829
subst 14812 14814 14704 14825 14830
refl 14808
law 14832
subst 14811 14807 14704 14831 14833
+ 17 14340
+ 14317 25
= 14835 14836
spec 6828 14295 6829
spec 14837 14791 14838
subst 14806 14808 14705 14834 14839
refl 14802
law 14841
subst 14805 14801 14705 14840 14842
+ 17 14333
+ 9000 25
= 14844 14845
spec 6828 64 6829
spec 14846 14792 14847
subst 14800 14802 14706 14843 14848
+ 14296 14784
+ 5 14850
+ 14318 14787
+ 17 14852
= 14853 25
= 14852 1
+ 14296 14783
+ 64 14856
+ 14318 14786
+ 9000 14858
= 14859 14333
= 14858 1
+ 14296 14476
+ 14295 14862
+ 14318 14478
+ 14317 14864
= 14865 14340
= 14864 1
+ 14296 14299
+ 14297 14868
+ 14318 14321
+ 14319 14870
= 14871 14347
spec 14371 14299 14372
refl 14869
law 14874
subst 14872 14868 14790 14873 14875
+ 14318 14347
+ 14319 14369
= 14877 14878
+ 13541 8
+ 13541 1
+ 5 14881
= 14880 14882
all 14883
spec 34 14296 1758
spec 14884 14297 14885
spec 14879 14299 14886
subst 14867 14869 14791 14876 14887
refl 14863
law 14889
subst 14866 14862 14791 14888 14890
+ 14318 14340
+ 14317 14369
= 14892 14893
spec 14884 14295 14885
spec 14894 14476 14895
subst 14861 14863 14792 14891 14896
refl 14857
law 14898
subst 14860 14856 14792 14897 14899
+ 14318 14333
+ 9000 14369
= 14901 14902
spec 14884 64 14885
spec 14903 14783 14904
subst 14855 14857 14793 14900 14905
refl 14851
law 14907
subst 14854 14850 14793 14906 14908
+ 14708 1
+ 17 14369
= 14910 14911
spec 6842 14296 6843
spec 14912 14784 14913
subst 14789 14851 14794 14909 14914
subst 14789 14794 14706 14849 14915
* 51 14357
* 14775 14357
+ 14917 14918
* 51 14708
* 14779 14708
+ 14920 14921
= 14922 1
+ 14357 14918
+ 14708 14921
= 14925 14910
= 14921 1
+ 14295 14299
+ 14661 14928
+ 14317 14321
+ 14663 14930
= 14931 1
+ 14297 14928
+ 64 14933
+ 14319 14930
+ 9000 14935
= 14936 14333
+ 14319 14340
+ 14317 14347
= 14938 14939
+ 14407 1
+ 5 14941
= 14410 14942
all 14943
spec 34 14297 1758
spec 14944 14295 14945
spec 14940 14299 14946
refl 14934
law 14948
subst 14937 14933 14783 14947 14949
spec 14666 14928 14667
subst 14932 14934 14784 14950 14951
* 6960 14357
+ 14671 14953
* 5 14708
* 14778 14708
+ 14955 14956
= 14957 1
+ 14661 14953
+ 14663 14956
= 14960 14664
= 14956 1
* 6960 5
* 6960 14296
+ 14963 14964
* 14778 17
* 14778 14318
+ 14966 14967
= 14968 1
+ 14295 14964
+ 14317 14967
= 14971 14340
= 14967 1
* 127 14296
* 1 14974
* 142 14318
* 5 14976
= 14977 59
= 14976 1
* 496 127
* 9083 142
= 14981 6921
refl 14980
law 14983
subst 14982 496 14296 14680 14984
= 1 14981
* 9083 1
* 142 401
= 14987 14988
all 14187
spec 86 127 1758
spec 14990 17 14991
spec 14989 127 14992
subst 14986 14980 14974 14993 14984
subst 14979 14980 14531 14985 14994
subst 14979 14531 14298 14543 14995
refl 14975
law 14997
subst 14978 14974 14298 14996 14998
* 14778 1
* 5 6250
= 15000 15001
spec 85 127 14175
spec 15002 14296 15003
subst 14973 14975 14299 14999 15004
refl 14970
law 15006
subst 14972 14964 14299 15005 15007
+ 1 14967
= 14968 15009
= 14966 1
* 1 163
* 5 161
= 15013 59
refl 15012
law 15015
subst 15014 163 6947 9703 15016
spec 15002 5 15003
subst 15011 15012 14295 15017 15018
refl 14965
law 15020
subst 15010 14963 14295 15019 15021
subst 14969 14970 14928 15008 15022
* 14778 25
+ 14966 15000
= 15024 15025
* 17 512
* 15027 8
* 15027 5
* 15027 1
+ 15029 15030
= 15028 15031
all 15032
spec 74 6960 1758
spec 15033 5 15034
spec 15026 14296 15035
subst 14962 14965 14928 15023 15036
refl 14959
law 15038
subst 14961 14953 14928 15037 15039
+ 1 14956
= 14957 15041
refl 14954
law 15043
subst 15042 14671 14661 14676 15044
subst 14958 14959 14929 15040 15045
* 14779 1
+ 59 15000
= 15047 15048
spec 79 6960 13780
spec 15049 14357 15050
subst 14927 14954 14929 15046 15051
subst 14927 14929 14784 14952 15052
refl 14924
law 15054
subst 14926 14918 14784 15053 15055
+ 1 14921
= 14922 15057
= 14920 1
* 51 14296
+ 232 15060
* 51 14318
+ 4309 15062
= 15063 1
+ 5 15060
+ 17 15062
= 15066 25
spec 56 14296 1758
refl 15065
law 15069
subst 15067 15060 14296 15068 15070
+ 1 15062
= 15063 15072
refl 15061
law 15074
subst 15073 232 5 9854 15075
subst 15064 15065 14357 15071 15076
* 51 25
+ 4309 55
= 15078 15079
spec 8613 5 8614
spec 15080 14296 15081
subst 15059 15061 14357 15077 15082
refl 14919
law 15084
subst 15058 14917 14357 15083 15085
subst 14923 14924 14785 15056 15086
* 14780 1
+ 55 15047
= 15088 15089
spec 6996 14775 6997
spec 15090 14357 15091
subst 14782 14919 14785 15087 15092
subst 14782 14785 14706 14916 15093
* 14776 589
* 14780 14291
= 15096 15088
refl 15095
law 15098
subst 15097 589 14357 14684 15099
* 1 14291
= 14292 15101
= 810 1
+ 14775 51
+ 14779 51
= 15105 1
+ 51 6960
+ 1 15107
+ 5 231
= 15109 8581
spec 34 1 1758
spec 33 51 15111
spec 15110 6960 15112
+ 6960 51
+ 1 15114
+ 14778 51
+ 5 15116
= 15117 8
+ 14778 1
+ 1 14778
= 15119 15120
spec 15 6960 1758
spec 15121 51 15122
refl 15115
law 15124
subst 15118 15114 15107 15123 15125
+ 14779 1
+ 5 15119
= 15127 15128
spec 22 6960 13657
spec 15129 51 15130
subst 15106 15115 15108 15126 15131
subst 15106 15108 14776 15113 15132
s 14775
= 1 15105
+ 14775 0
s 15136
+ 14779 0
s 15138
= 15139 208
add0 14775
law 15141
refl 15137
law 15143
subst 15140 15136 14775 15142 15144
addS 14775 0
law 15146
subst 15106 15137 15134 15145 15147
refl 15104
law 15149
subst 15135 15104 15134 15148 15150
= 810 208
= 712 1
* 3215 1
* 3154 5
= 15155 1
+ 55 401
+ 232 7433
= 15158 1
+ 1 401
+ 5 7433
= 15161 8
spec 9701 1 9702
refl 15160
law 15164
subst 15162 401 6960 15163 15165
+ 1 7433
= 15158 15167
refl 15157
law 15169
subst 15168 55 1 6985 15170
subst 15159 15160 14775 15166 15171
spec 9861 1 9862
subst 15156 15157 14775 15172 15173
= 712 64
refl 451
law 15176
subst 15175 446 3215 3262 15177
subst 15153 15154 14775 15174 15178
refl 588
law 15180
subst 15152 451 14775 15179 15181
subst 15103 15134 15104 15151 15182
subst 15103 15104 14776 15133 15183
refl 590
law 15185
subst 15102 588 14776 15184 15186
subst 14774 15095 14777 15100 15187
subst 14774 14777 14706 15094 15188
refl 591
law 15190
subst 14773 590 14706 15189 15191
subst 14294 14707 14305 14772 15192
subst 14294 14305 595 14702 15193
gen 15194
gen 15195
gen 15196
gen 15197
mp 600 14290 15198
intro 15199
imp 567 13087
all 15201
imp 15202 89
all 15203
imp 15204 89
imp 219 15205
all 15206
spec 15206 1 1758
mp 107 15208 9602
intro 15209
imp 450 13087
all 15211
imp 15212 89
all 15213
imp 15214 89
imp 527 15215
imp 15206 15216
all 15217
imp 8300 578
all 15219
imp 15220 89
all 15221
imp 15222 89
imp 112 15223
ind 15206
* 6 127
s 15226
* 15227 1
* 252 0
s 15229
= 15228 15230
imp 15231 89
all 15232
imp 15233 89
imp 8300 15234
all 15235
spec 15221 0 1758
mp 15236 15237 8323
intro 15238
intro 15239
mp 15224 15225 15240
spec 12313 5 12314
mp 117 15242 12316
mp 527 15243 1758
mp 219 1758 15244
= 7 705
imp 15246 89
all 15247
imp 15248 89
* 11808 17
s 15250
= 13097 15251
imp 15252 89
all 15253
imp 15254 89
imp 15249 15255
all 15256
imp 15257 89
all 15258
imp 15259 89
* 532 5
= 15261 13284
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
all 15266
* 658 5
= 15268 13295
imp 15269 89
all 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 8479 15275
imp 9229 15276
imp 11806 15277
imp 6288 15278
imp 3721 3626
imp 392 15280
all 15281
* 829 5
s 13320
= 15283 15284
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 527 15291
imp 11929 15292
imp 15282 15293
imp 11852 15294
all 15295
= 231 663
imp 15297 89
all 15298
imp 15299 89
= 59 834
imp 15301 89
all 15302
imp 15303 89
imp 511 15304
imp 392 15305
all 15306
* 862 5
* 11107 1
s 15309
= 15308 15310
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 527 15317
imp 523 15318
imp 15307 15319
imp 15300 15320
all 15321
all 15322
spec 548 127 1758
spec 15323 17 15324
spec 15296 17 15325
spec 15279 5 15326
mp 507 15327 1758
mp 519 15328 1758
mp 9225 15329 9259
mp 884 15330 1758
= 7 707
imp 15332 89
all 15333
imp 15334 89
* 13425 17
s 15336
= 13457 15337
imp 15338 89
all 15339
imp 15340 89
imp 15335 15341
all 15342
imp 15343 89
all 15344
imp 15345 89
= 7 917
imp 15347 89
all 15348
imp 15349 89
* 12068 1
* 12099 17
s 15352
= 15351 15353
imp 15354 89
all 15355
imp 15356 89
imp 15350 15357
all 15358
imp 15359 89
all 15360
imp 15361 89
* 142 15337
+ 15363 17
* 13425 15364
s 15365
= 13457 15366
imp 15367 89
all 15368
imp 15369 89
imp 15335 15370
all 15371
* 17 13284
+ 15373 1
spec 15360 15374 1758
* 862 1
= 15376 5
imp 15377 89
all 15378
imp 15379 89
s 13533
* 13146 15381
* 127 15381
+ 15383 5
* 11808 15384
s 15385
= 1 15366
* 13425 1
s 15388
* 142 15389
+ 15390 1
* 13425 15391
s 15392
* 13427 15389
= 15393 15394
* 12099 1
s 15396
* 5 15397
+ 15398 1
* 12099 15399
s 15400
* 12099 5
s 15402
* 15403 15397
= 15401 15404
all 15405
spec 559 11808 1758
spec 15406 127 15407
spec 15395 5 15408
refl 15386
law 15410
subst 15387 15386 15382 15409 15411
imp 3315 89
* 13427 15337
= 13457 15414
imp 15415 89
all 15416
imp 15417 89
* 12099 512
s 15419
= 15376 15420
imp 15421 89
all 15422
imp 15423 89
* 15420 5
= 15376 15425
imp 15426 89
all 15427
imp 15428 89
imp 15424 15429
= 13377 17
imp 15431 89
all 15432
imp 15433 89
= 13377 69
imp 15435 89
all 15436
imp 15437 89
imp 15434 15438
all 15439
* 208 656
s 15441
spec 412 15442 1758
spec 15440 13146 15443
spec 15430 15381 15444
= 7 512
imp 15446 89
all 15447
imp 15448 89
= 15351 15420
imp 15450 89
all 15451
imp 15452 89
imp 13454 15453
spec 15454 1 1758
spec 224 142 10409
spec 415 1 1758
spec 414 142 15457
mp 15335 15458 1758
mp 3713 15456 15459
mp 15413 15460 1758
mp 15449 15455 15461
mp 13461 15445 15462
mp 15418 1758 15463
intro 15464
* 12099 127
s 15466
* 15420 15467
= 15351 15468
imp 15469 89
all 15470
imp 15471 89
subst 967 1 142 1758 3402
* 917 834
s 15474
* 15475 1
= 15476 5
imp 15477 89
all 15478
imp 15479 89
* 15381 13146
= 1 15414
* 13427 1
* 1 13427
= 15483 15484
spec 66 13146 1758
spec 15485 15381 15486
refl 15382
law 15488
subst 15482 15382 15481 15487 15489
* 11077 1
= 15491 15337
imp 15492 89
all 15493
imp 15494 89
= 15476 15467
imp 15496 89
all 15497
imp 15498 89
* 15467 5
= 15476 15500
imp 15501 89
all 15502
imp 15503 89
imp 15499 15504
* 1598 867
s 15506
* 15507 1
= 15508 17
imp 15509 89
all 15510
imp 15511 89
= 15508 69
imp 15513 89
all 15514
imp 15515 89
imp 15512 15516
all 15517
spec 412 11048 1758
spec 15518 15381 15519
spec 15505 13146 15520
* 11048 17
= 15522 15381
spec 15493 17 1758
mp 15523 15524 1758
intro 15525
mp 15495 15521 15526
subst 15480 15481 15382 15490 15527
subst 15472 142 1 15473 15528
mp 15418 1758 15529
intro 15530
mp 15413 15465 15531
intro 15532
dne 15533
subst 15380 15382 15386 15412 15534
intro 15535
gen 15536
mp 15372 15375 15537
intro 15538
mp 15362 1758 15539
intro 15540
gen 15541
mp 15264 1758 15542
intro 15543
dne 15544
mp 15346 1758 15545
intro 15546
gen 15547
mp 15267 15331 15548
intro 15549
dne 15550
mp 15260 1758 15551
intro 15552
gen 15553
mp 15204 15245 15554
intro 15555
dne 15556
intro 15557
intro 15558
gen 15559
mp 15218 15241 15560
mp 15207 15210 15561
intro 15562
intro 15563
gen 15564
gen 15565
mp 587 15200 15566
intro 15567
* 17 9656
+ 15569 5
* 127 15570
s 15571
= 15572 1
* 5 1140
* 1 15574
+ 6920 9000
+ 15575 15576
+ 51 15577
s 496
* 15579 9656
= 1 15580
= 15580 1
+ 51 9000
+ 51 6920
* 15583 15584
+ 51 14296
* 15586 9690
= 15587 1
+ 15575 9000
+ 15584 15589
* 5 14298
+ 15591 14296
+ 9690 15592
= 15593 1
+ 6920 15589
+ 51 15595
+ 6947 15592
+ 51 15597
= 15598 231
+ 15591 1
+ 6947 15600
+ 15591 6949
= 15601 15602
+ 9694 8
+ 5 9695
= 15604 15605
all 15606
spec 34 6920 1758
spec 15607 15575 15608
spec 15603 9000 15609
refl 15596
law 15611
subst 15599 15595 15577 15610 15612
+ 9690 1
+ 51 6949
= 15614 15615
spec 8583 6920 8584
spec 15616 15589 15617
subst 15594 15596 15578 15613 15618
* 51 15584
* 9000 15584
+ 15620 15621
* 51 9690
* 14296 9690
+ 15623 15624
= 15625 1
+ 15584 15621
+ 9690 15624
= 15628 15614
= 15624 1
+ 9000 15575
+ 14296 1
+ 1 14296
= 15632 15633
spec 15 9000 1758
spec 15634 15575 15635
* 9000 6920
+ 14601 15637
* 14296 51
* 14296 6947
+ 15639 15640
= 15641 1
+ 9000 15637
+ 14296 15640
= 15644 15632
= 15640 1
* 1 1140
* 5 15647
* 5 9046
* 17 15649
= 15650 1
* 64 1140
spec 14610 1140 14611
* 59 1140
* 69 9046
* 1 9046
= 15655 15656
refl 15654
law 15658
subst 15657 59 64 9005 15659
= 1 15655
* 163 1
* 127 59
= 15662 15663
all 15664
spec 86 5 1758
spec 15665 1 15666
spec 84 1140 15667
subst 15661 15654 15648 15668 15659
subst 15651 15654 15652 15660 15669
subst 15651 15652 15575 15653 15670
* 17 6920
* 5 15672
* 127 6947
* 17 15674
= 15675 70
= 15674 1
* 6920 17
* 6947 1
* 5 401
= 15679 15680
spec 85 17 14175
spec 15681 17 15682
* 70 17
* 163 127
= 15685 6960
refl 15684
law 15687
subst 15686 70 6920 6963 15688
= 1 15685
spec 14540 1 14541
spec 15664 17 15691
subst 15690 15684 15672 15692 15688
subst 15677 15684 15678 15689 15693
subst 15677 15678 15647 15683 15694
refl 15673
law 15696
subst 15676 15672 15647 15695 15697
* 17 401
= 14628 15699
spec 15665 17 15666
spec 15700 6920 15701
subst 15646 15673 15648 15698 15702
subst 15646 15648 15575 15671 15703
refl 15643
law 15705
subst 15645 15637 15575 15704 15706
+ 1 15640
= 15641 15708
spec 53 9000 1758
refl 15638
law 15711
subst 15709 14601 9000 15710 15712
subst 15642 15643 15631 15707 15713
* 14296 231
+ 15639 14628
= 15715 15716
* 14318 8
* 14318 5
+ 15719 14536
= 15718 15720
all 15721
spec 74 9000 1758
spec 15722 51 15723
spec 15717 6920 15724
subst 15630 15638 15631 15714 15725
subst 15630 15631 15589 15636 15726
refl 15627
law 15728
subst 15629 15621 15589 15727 15729
+ 1 15624
= 15625 15731
= 15623 1
* 51 6920
+ 1035 15734
* 51 6947
+ 1035 15736
= 15737 1
+ 51 15734
+ 51 15736
= 15740 231
spec 56 6920 1758
refl 15739
law 15743
subst 15741 15734 6920 15742 15744
+ 1 15736
= 15737 15746
refl 15735
law 15748
subst 15747 1035 51 8597 15749
subst 15738 15739 15584 15745 15750
spec 8609 6920 8615
subst 15733 15735 15584 15751 15752
refl 15622
law 15754
subst 15732 15620 15584 15753 15755
subst 15626 15627 15590 15730 15756
* 15586 1
+ 55 14628
= 15758 15759
spec 6996 9000 6997
spec 15760 15584 15761
subst 15588 15622 15590 15757 15762
subst 15588 15590 15578 15619 15763
* 15583 550
* 15586 9656
= 15766 15758
= 9656 1
+ 6920 51
+ 1 6947
= 6949 15770
spec 15 6920 1758
spec 15771 51 15772
s 6920
= 1 9693
= 9693 1
+ 6920 0
s 15777
= 9714 208
add0 6920
law 15780
refl 15778
law 15782
subst 15779 15777 6920 15781 15783
addS 6920 0
law 15785
subst 15776 15778 15774 15784 15786
refl 15769
law 15788
subst 15775 15769 15774 15787 15789
= 9656 208
refl 550
law 15792
subst 15791 70 6920 6963 15793
subst 15768 15774 15769 15790 15794
subst 15768 15769 15584 15773 15795
refl 15765
law 15797
subst 15767 550 15584 15796 15798
* 1 9656
= 15580 15800
= 15579 1
+ 9000 51
spec 15634 51 15635
s 9000
+ 14296 51
= 1 15806
= 15806 1
+ 9000 0
s 15809
+ 14296 0
s 15811
= 15812 208
add0 9000
law 15814
refl 15810
law 15816
subst 15813 15809 9000 15815 15817
addS 9000 0
law 15819
subst 15808 15810 15805 15818 15820
refl 15803
law 15822
subst 15807 15803 15805 15821 15823
= 15579 208
spec 6961 5 6962
refl 555
law 15827
subst 15825 69 9000 15826 15828
subst 15802 15805 15803 15824 15829
subst 15802 15803 15583 15804 15830
refl 556
law 15832
subst 15801 555 15583 15831 15833
subst 15582 15765 15585 15799 15834
subst 15582 15585 15578 15764 15835
subst 15581 556 15578 15836 15833
+ 15577 51
+ 6947 14296
+ 15591 15839
+ 15840 51
= 15841 1
+ 51 15576
+ 15575 15843
+ 15591 231
+ 51 15600
= 15845 15846
* 17 14320
+ 15848 8
+ 15848 1
+ 5 15850
= 15849 15851
all 15852
spec 34 15575 1758
spec 15853 51 15854
spec 15847 15576 15855
+ 15576 51
+ 15575 15857
+ 15839 51
+ 15591 15859
= 15860 15600
= 15859 1
+ 6920 15583
+ 6947 231
= 15864 15615
spec 15607 51 15608
spec 15865 9000 15866
+ 6920 15803
+ 6947 15806
= 15869 6949
refl 15868
law 15871
subst 15870 15803 15583 15804 15872
+ 15839 1
+ 6947 15632
= 15874 15875
+ 9694 5
+ 15877 1
= 15878 15604
all 15879
spec 23 6920 1758
spec 15880 9000 15881
spec 15876 51 15882
subst 15862 15868 15863 15873 15883
subst 15862 15863 15843 15867 15884
refl 15858
law 15886
subst 15861 15857 15843 15885 15887
+ 15840 1
+ 15591 15874
= 15889 15890
+ 15848 5
+ 15892 1
= 15893 15849
all 15894
spec 23 15575 1758
spec 15895 15576 15896
spec 15891 51 15897
subst 15842 15858 15844 15888 15898
subst 15842 15844 15578 15856 15899
s 15577
= 1 15841
+ 15577 0
s 15903
+ 15840 0
s 15905
= 15906 208
add0 15577
law 15908
refl 15904
law 15910
subst 15907 15903 15577 15909 15911
addS 15577 0
law 15913
subst 15842 15904 15901 15912 15914
refl 15838
law 15916
subst 15902 15838 15901 15915 15917
= 15572 208
= 15571 1
* 1 9000
+ 15921 5
+ 1 15922
* 17 15923
* 5 14296
+ 15925 17
+ 5 15926
* 127 15927
= 15928 1
* 17 15922
+ 70 15930
* 127 15926
+ 163 15932
= 15933 1
+ 6920 15930
+ 6947 15932
= 15936 6949
= 15932 1
* 17 15921
+ 15939 69
* 127 15925
+ 15941 496
= 15942 1
+ 15575 69
+ 15591 496
= 15945 15600
refl 15944
law 15947
subst 15946 69 9000 15826 15948
+ 1 496
= 15942 15950
= 15941 1
* 17 9000
* 1 15953
* 5 14974
= 15955 59
= 14974 1
* 9000 17
spec 15700 17 15701
* 69 17
= 14980 6960
refl 15960
law 15962
subst 15961 69 9000 15826 15963
= 1 14980
* 496 1
* 127 70
= 15966 15967
spec 14540 5 14541
spec 15968 17 15969
subst 15965 15960 15953 15970 15963
subst 15957 15960 15958 15964 15971
subst 15957 15958 15574 15959 15972
refl 15954
law 15974
subst 15956 15953 15574 15973 15975
* 6920 9000
spec 15681 9000 15682
* 70 9000
* 163 14296
= 15980 14297
refl 15979
law 15982
subst 15981 70 6920 6963 15983
= 1 15980
spec 15664 9000 15691
subst 15985 15979 15939 15986 15983
subst 15952 15979 15977 15984 15987
subst 15952 15977 15954 15978 15988
subst 15952 15954 15575 15976 15989
refl 15940
law 15991
subst 15951 15939 15575 15990 15992
subst 15943 15944 15589 15949 15993
+ 15925 1
* 127 15995
+ 15941 401
= 15996 15997
spec 14509 15921 14510
spec 15998 5 15999
subst 15938 15940 15589 15994 16000
refl 15935
law 16002
subst 15937 15930 15589 16001 16003
+ 1 15932
= 15933 16005
refl 15931
law 16007
subst 16006 70 6920 6963 16008
subst 15934 15935 15595 16004 16009
spec 14509 1 14510
spec 13723 15922 16011
subst 15929 15931 15595 16010 16012
subst 15929 15595 15577 15610 16013
= 15571 401
= 15570 1
+ 15922 1
+ 15926 5
= 16018 1
+ 15921 13
+ 15925 8
+ 5 15995
= 16021 16022
* 17 14318
+ 16024 8
+ 16024 1
+ 5 16026
= 16025 16027
all 16028
spec 34 15921 1758
spec 16029 1 16030
spec 16023 5 16031
+ 15921 8
+ 15925 18
= 16034 15995
refl 16033
law 16036
subst 16035 8 13 13900 16037
+ 15926 1
+ 15925 25
= 16039 16040
+ 16024 5
+ 16042 1
= 16043 16025
all 16044
spec 23 15921 1758
spec 16045 5 16046
spec 16041 1 16047
subst 16019 16033 16020 16038 16048
subst 16019 16020 15923 16032 16049
= 15570 13
= 15569 1
* 5 15584
* 17 9690
= 16054 1
+ 5 15921
spec 6888 15921 6889
* 5 6920
+ 7065 16058
* 17 6947
+ 13710 16060
= 16061 1
+ 5 16058
+ 17 16060
= 16064 25
= 16060 1
* 64 17
spec 14610 17 14611
* 59 17
* 69 127
= 16070 6960
refl 16069
law 16072
subst 16071 59 64 9005 16073
= 1 16070
spec 84 17 15667
subst 16075 16069 16058 16076 16073
subst 16066 16069 16067 16074 16077
subst 16066 16067 15921 16068 16078
refl 16063
law 16080
subst 16065 16058 15921 16079 16081
+ 1 16060
= 16061 16083
refl 16059
law 16085
subst 16084 7065 5 9032 16086
subst 16062 16063 16056 16082 16087
spec 13739 6920 13740
subst 16055 16059 16056 16088 16089
subst 16055 16056 15922 16057 16090
= 15569 70
refl 551
law 16093
subst 16092 550 15584 15796 16094
subst 16052 16053 15922 16091 16095
refl 552
law 16097
subst 16051 551 15922 16096 16098
subst 16016 16017 15923 16050 16099
refl 553
law 16101
subst 16015 552 15923 16100 16102
subst 15920 15924 15577 16014 16103
refl 554
law 16105
subst 15919 553 15577 16104 16106
subst 15573 15901 15838 15918 16107
subst 15573 15838 15578 15900 16108
subst 15573 15578 556 15837 16109
gen 16110
gen 16111
gen 16112
mp 560 15568 16113
intro 16114
* 5280 5
* 11048 1
s 16117
= 16116 16118
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
all 16123
imp 16124 89
= 58 512
imp 16126 89
all 16127
spec 11805 208 1758
spec 383 1 1758
mp 383 16129 16130
imp 779 201
imp 11674 16132
spec 8313 17 8314
spec 16133 127 16134
+ 208 5
= 16136 17
spec 565 5 1758
+ 6 17
= 16139 1
+ 51 13
+ 183 5
= 1 16142
= 16142 1
+ 6876 5
= 16145 1
+ 51 18
= 16147 231
refl 8581
law 16149
subst 16148 8 13 13900 16150
+ 6876 1
= 16152 6823
spec 8583 5 8584
spec 16153 1 16154
subst 16146 8581 16141 16151 16155
= 16142 13
refl 7
law 16158
subst 16157 6 6874 6908 16159
subst 16144 8580 16141 16156 16160
subst 16143 7 16141 16161 16159
+ 231 5
spec 8582 5 10147
= 16139 42
refl 16136
law 16166
subst 16165 208 231 9554 16167
subst 16140 16163 16141 16164 16168
subst 16140 16141 7 16162 16169
subst 16140 7 17 1758 16170
mp 16137 16138 16171
intro 16172
mp 567 16135 16173
mp 9122 16174 1758
mp 8479 16131 16175
* 11950 5
s 15491
= 16177 16178
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
* 5280 1
* 5279 5279
* 5279 16187
s 16188
= 16186 16189
imp 16190 89
all 16191
= 231 5279
imp 16193 89
all 16194
imp 16195 89
spec 494 528 1758
spec 7966 512 7967
mp 7956 16198 7969
mp 11852 16199 1758
mp 16196 16197 16200
* 707 834
s 16202
* 16203 5
s 15476
= 16204 16205
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
* 705 11949
* 9396 16213
+ 16214 5
* 11950 16215
= 16216 16178
imp 16217 89
all 16218
imp 16219 89
* 446 5279
* 1648 16221
+ 16222 1
spec 16210 16223 1758
* 5280 16223
* 11048 16222
s 16226
= 16225 16227
spec 16218 16222 1758
= 16216 1
* 5280 16222
+ 16231 16186
* 11950 16214
+ 16233 16177
= 16234 1
+ 16231 16189
* 11949 11949
* 11949 16237
s 16238
+ 16233 16239
= 16240 1
* 657 16222
s 16242
+ 16231 16243
* 10986 16214
s 16245
+ 16233 16246
= 16247 1
+ 5280 657
* 16249 16222
s 16250
+ 11950 10986
* 16252 16214
s 16253
* 1 16214
s 16255
= 16254 16256
= 1 11077
= 11077 1
+ 446 183
* 16260 656
s 16261
+ 705 446
* 16263 663
s 16264
= 16265 1
+ 5279 657
s 16267
= 1 16252
+ 11950 1
+ 11949 1
s 16271
= 16270 16272
spec 11 5279 1758
spec 16273 657 16274
refl 16249
law 16276
subst 16269 16249 16268 16275 16277
= 16265 208
* 16263 1
+ 715 451
= 16280 16281
+ 707 5
* 16283 1
+ 7274 59
= 16284 16285
all 16286
spec 80 446 1758
spec 16287 183 16288
spec 16282 656 16289
refl 16262
law 16291
subst 16279 16261 16267 16290 16292
subst 16266 16268 16249 16278 16293
* 1 663
s 16295
= 11077 16296
+ 446 17
s 16298
= 1 16263
addS 446 17
law 16301
refl 16260
law 16303
subst 16300 16260 16299 16302 16304
= 707 208
+ 705 127
= 1 16307
refl 16298
law 16309
subst 16308 16298 142 1758 16310
refl 705
law 16312
subst 16306 142 16298 16311 16313
subst 13871 16299 16260 16305 16314
refl 11048
law 16316
subst 16297 705 16260 16315 16317
subst 16259 16262 16249 16294 16318
subst 16258 11048 16249 16319 16317
refl 16251
law 16321
subst 16257 16249 11048 16320 16322
+ 16231 16242
s 16324
+ 16233 16245
s 16326
= 16327 208
= 1 16253
* 16252 1
* 11950 1
* 10986 1
+ 16331 16332
= 16330 16333
+ 16203 5
* 16335 1
* 16203 1
+ 16337 59
= 16336 16338
all 16339
spec 80 5280 1758
spec 16340 657 16341
spec 16334 16222 16342
refl 16250
law 16344
subst 16329 16250 16324 16343 16345
refl 16325
law 16347
subst 16328 16324 16250 16346 16348
addS 16231 16242
law 16350
subst 16248 16325 16251 16349 16351
subst 16248 16251 16227 16323 16352
+ 16233 208
= 16240 16354
= 1 16245
= 16245 1
* 183 1648
* 656 16221
* 16358 16359
* 663 16213
* 1 16361
= 16362 16238
* 446 9396
= 1 16364
= 16364 1
* 446 349
* 705 9387
= 16368 715
refl 16367
law 16370
subst 16369 349 656 1758 16371
+ 15925 6947
+ 9000 16373
+ 5 16374
= 1 16368
= 16368 1
+ 5 9000
* 3215 16378
* 3154 14300
= 16380 1
+ 16378 16373
+ 14300 1
+ 17 15632
= 16383 16384
spec 6842 9000 6843
spec 16385 16373 16386
* 51 16378
* 127 16378
+ 16388 16389
* 51 14300
* 142 14300
+ 16391 16392
= 16393 1
+ 16378 16389
+ 14300 16392
= 16396 16383
= 16392 1
+ 6947 15925
spec 9697 15925 9698
* 127 9000
+ 163 16401
* 142 14296
+ 161 16403
= 16404 1
+ 6947 16401
+ 9694 16403
= 16407 9695
= 16403 1
* 5 496
* 17 9083
= 16411 70
refl 16410
law 16413
subst 16412 496 14296 14680 16414
* 6947 17
* 9694 1
* 17 6250
= 16417 16418
spec 15665 127 15666
spec 16419 17 16420
* 163 17
* 161 127
= 16423 6960
refl 16422
law 16425
subst 16424 163 6947 9703 16426
= 1 16423
* 161 1
* 142 70
= 16429 16430
spec 14990 5 14991
spec 16431 17 16432
subst 16428 16422 16401 16433 16426
subst 16409 16422 16416 16427 16434
subst 16409 16416 16410 16421 16435
subst 16409 16410 15925 16415 16436
refl 16406
law 16438
subst 16408 16401 15925 16437 16439
+ 1 16403
= 16404 16441
refl 16402
law 16443
subst 16442 163 6947 9703 16444
subst 16405 16406 16399 16440 16445
* 142 25
+ 161 6250
= 16447 16448
* 512 8
+ 6943 6259
= 16450 16451
all 16452
spec 74 127 1758
spec 16453 5 16454
spec 16449 9000 16455
subst 16398 16402 16399 16446 16456
subst 16398 16399 16373 16400 16457
refl 16395
law 16459
subst 16397 16389 16373 16458 16460
+ 1 16392
= 16393 16462
= 16391 1
* 51 9000
+ 232 16465
+ 4309 15060
= 16467 1
+ 5 16465
+ 17 15060
= 16470 25
spec 56 9000 1758
refl 16469
law 16473
subst 16471 16465 9000 16472 16474
+ 1 15060
= 16467 16476
refl 16466
law 16478
subst 16477 232 5 9854 16479
subst 16468 16469 16378 16475 16480
spec 15080 9000 15081
subst 16464 16466 16378 16481 16482
refl 16390
law 16484
subst 16463 16388 16378 16483 16485
subst 16394 16395 16382 16461 16486
spec 9861 16378 9862
subst 16381 16390 16382 16487 16488
subst 16381 16382 16375 16387 16489
* 3215 349
* 3154 9387
= 16492 9859
= 9387 1
* 6876 5
* 3215 17
= 16496 1
+ 232 69
+ 4309 496
= 16499 1
+ 5 69
+ 17 496
= 16502 25
refl 16501
law 16504
subst 16503 69 9000 15826 16505
= 16499 15950
refl 16498
law 16508
subst 16507 232 5 9854 16509
subst 16500 16501 16378 16506 16510
= 15154 15157
spec 6996 17 6997
spec 16512 5 16513
subst 16497 16498 16378 16511 16514
= 9387 6920
= 446 1
spec 11489 51 11490
= 1 3239
= 3239 1
= 3247 208
refl 6895
law 16522
subst 16521 2825 17 2827 16523
addS 17 0
law 16525
subst 16520 6895 183 16524 16526
refl 6098
law 16528
subst 16519 6098 183 16527 16529
subst 16517 6098 6876 16518 16530
refl 349
law 16532
subst 16516 183 6876 16531 16533
subst 16494 16495 16378 16515 16534
refl 16491
law 16536
subst 16493 349 16378 16535 16537
* 1 9387
= 16368 16539
subst 16540 446 3215 3262 16371
subst 16377 16491 16379 16538 16541
subst 16377 16379 16375 16490 16542
subst 16376 16367 16375 16543 16371
* 6876 9837
+ 17 9694
* 3215 16546
= 16547 1
+ 9000 15925
+ 9837 16549
+ 14296 16024
+ 16546 16551
= 16552 1
+ 6947 16549
+ 5 16554
+ 9694 16551
+ 17 16556
= 16557 25
= 16556 1
+ 9000 16399
+ 9694 16024
+ 14296 16561
= 16562 15632
refl 16560
law 16564
subst 16563 16399 16373 16400 16565
+ 9694 15632
+ 14296 9695
= 16567 16568
+ 14423 8
+ 14423 1
+ 5 16571
= 16570 16572
all 16573
spec 34 6947 1758
spec 16574 9000 16575
spec 16569 15925 16576
subst 16559 16560 16374 16566 16577
refl 16555
law 16579
subst 16558 16554 16374 16578 16580
+ 16546 1
+ 17 9695
= 16582 16583
spec 6842 6947 6843
spec 16584 16549 16585
subst 16553 16555 16375 16581 16586
* 51 9837
* 17 9837
+ 16588 16589
* 51 16546
* 127 16546
+ 16591 16592
= 16593 1
+ 9837 16589
+ 16546 16592
= 16596 16582
= 16592 1
+ 69 16060
* 127 9694
+ 496 16600
= 16601 1
+ 9000 16060
+ 14296 16600
= 16604 15632
= 16600 1
* 9000 127
spec 15700 127 15701
* 496 142
= 16609 6921
refl 16070
law 16611
subst 16610 69 9000 15826 16612
= 1 16609
spec 15968 127 15969
subst 16614 16070 16060 16615 16612
subst 16606 16070 16607 16613 16616
subst 16606 16607 15925 16608 16617
refl 16603
law 16619
subst 16605 16060 15925 16618 16620
+ 1 16600
= 16601 16622
refl 16599
law 16624
subst 16623 69 9000 15826 16625
subst 16602 16603 16549 16621 16626
* 127 25
+ 496 401
= 16628 16629
spec 14509 5 14510
spec 16630 6947 16631
subst 16598 16599 16549 16627 16632
refl 16595
law 16634
subst 16597 16589 16549 16633 16635
+ 1 16592
= 16593 16637
= 16591 1
+ 232 15736
* 51 9694
+ 4309 16641
= 16642 1
+ 5 15736
+ 17 16641
= 16645 25
spec 56 6947 1758
refl 16644
law 16648
subst 16646 15736 6947 16647 16649
+ 1 16641
= 16642 16651
refl 16640
law 16653
subst 16652 232 5 9854 16654
subst 16643 16644 9837 16650 16655
spec 15080 6947 15081
subst 16639 16640 9837 16656 16657
refl 16590
law 16659
subst 16638 16588 9837 16658 16660
subst 16594 16595 16550 16636 16661
spec 16512 9837 16513
subst 16548 16590 16550 16662 16663
subst 16548 16550 16375 16587 16664
* 6876 1648
* 3215 9396
= 16667 15154
refl 16666
law 16669
subst 16668 1648 9837 9869 16670
* 1 9396
= 16364 16672
refl 16358
law 16674
subst 16673 183 6876 16531 16675
subst 16366 16666 16545 16671 16676
subst 16366 16545 16375 16665 16677
subst 16366 16375 16367 16544 16678
subst 16366 16367 5279 16372 16679
subst 16365 16358 5279 16680 16675
* 11949 1
= 16682 16238
= 1 16361
= 16361 1
* 656 446
* 16686 5279
* 663 705
* 16688 11949
* 1 11949
= 16689 16690
= 7795 16295
spec 66 656 1758
spec 16692 446 16693
refl 16687
law 16695
subst 16691 16686 5279 16694 16696
= 1 16689
* 16688 1
* 663 715
= 16699 16700
* 834 5
* 16702 1
* 834 59
= 16703 16704
all 16705
spec 86 656 1758
spec 16706 446 16707
spec 16701 5279 16708
subst 16698 16687 16359 16709 16696
subst 16685 16687 16187 16697 16710
refl 16359
law 16712
subst 16684 16359 16187 16711 16713
refl 16188
law 16715
subst 16683 16187 16359 16714 16716
subst 16363 5279 16358 16681 16717
* 9396 1
* 10986 16719
* 16364 7795
= 16720 16721
* 11032 59
* 834 1
* 712 16724
= 16723 16725
all 16726
* 4206 59
* 1264 70
= 16728 16729
all 16730
all 16731
spec 502 183 1758
spec 16732 656 16733
spec 16727 1648 16734
spec 16722 16221 16735
subst 16357 16360 16188 16718 16736
refl 16242
law 16738
subst 16356 16242 16188 16737 16739
refl 16236
law 16741
subst 16355 16188 16242 16740 16742
subst 16241 16244 16227 16353 16743
+ 16233 1
= 16234 16745
refl 16232
law 16747
subst 16746 16186 16189 1758 16748
subst 16235 16236 16227 16744 16749
+ 16214 1
* 11950 16751
+ 16233 16331
= 16752 16753
* 16203 8
+ 16204 16337
= 16755 16756
all 16757
spec 74 5280 1758
spec 16758 16222 16759
spec 16754 1 16760
subst 16230 16232 16227 16750 16761
mp 16228 16229 16762
intro 16763
mp 16220 16224 16764
intro 16765
mp 16212 1758 16766
intro 16767
gen 16768
mp 16192 16201 16769
intro 16770
dne 16771
mp 16185 1758 16772
intro 16773
gen 16774
mp 16128 16176 16775
intro 16776
dne 16777
mp 16125 1758 16778
intro 16779
gen 16780
mp 526 1758 16781
intro 16782
dne 16783
intro 16784
intro 16785
intro 16786
intro 16787
gen 16788
gen 16789
gen 16790
gen 16791
mp 549 16115 16792
intro 16793
* 9083 69
= 16795 1
* 127 83
* 127 69
* 142 16798
= 16799 1
* 127 14609
* 161 163
= 1 16802
spec 16431 70 16432
refl 498
law 16805
subst 16803 498 16801 16804 16806
= 16799 6250
= 16798 1
* 17 163
= 1 16810
= 16810 1
= 16810 70
refl 14609
law 16814
subst 16813 70 6920 6963 16815
subst 16812 16058 15921 16079 16816
subst 16811 14609 15921 16817 16815
* 17 64
= 16401 1
* 1 69
= 16410 59
refl 16821
law 16823
subst 16822 69 9000 15826 16824
* 6920 5
spec 15681 5 15682
* 70 5
= 16422 6920
refl 16828
law 16830
subst 16829 70 6920 6963 16831
= 1 16422
spec 15664 5 15691
subst 16833 16828 16819 16834 16831
subst 16820 16828 16826 16832 16835
subst 16820 16826 16821 16827 16836
subst 16820 16821 15921 16825 16837
= 16798 401
refl 83
law 16840
subst 16839 59 64 9005 16841
subst 16809 16819 15921 16838 16842
subst 16809 15921 14609 16818 16843
refl 16797
law 16845
subst 16808 83 14609 16844 16846
subst 16800 16801 498 16807 16847
spec 14989 59 14992
subst 16796 16797 498 16848 16849
gen 16850
gen 16851
gen 16852
gen 16853
mp 503 16794 16854
intro 16855
spec 485 1 1758
mp 392 16857 1758
* 17 1140
s 16859
= 1291 16860
imp 16861 89
all 16862
imp 16863 89
s 59
* 6 16865
= 16866 489
spec 16862 16865 1758
s 64
* 208 16869
* 1 8829
s 16871
= 16870 16872
subst 278 5 208 1758 3695
* 6 5
s 16875
* 285 16876
= 16877 1
+ 8829 16871
+ 8829 16879
+ 8829 16880
+ 1 16881
+ 1 16882
+ 1 16883
+ 51 16884
+ 51 16885
* 208 9343
s 16887
* 6 1049
s 16889
= 1 16890
= 16890 1
+ 16885 51
+ 487 488
+ 487 16894
+ 487 16895
+ 5 16896
+ 5 16897
+ 5 16898
+ 51 16899
+ 16900 51
= 16901 1
+ 16884 51
+ 51 16903
+ 16899 51
+ 51 16905
= 16906 231
= 16905 1
+ 51 16883
+ 1 16909
spec 15110 16883 15112
+ 16883 51
+ 1 16912
+ 16898 51
+ 5 16914
= 16915 8
= 16914 1
+ 51 16882
+ 1 16918
spec 15110 16882 15112
+ 16882 51
+ 1 16921
+ 16897 51
+ 5 16923
= 16924 8
= 16923 1
+ 51 16881
+ 1 16927
spec 15110 16881 15112
+ 16881 51
+ 1 16930
+ 16896 51
+ 5 16932
= 16933 8
= 16932 1
+ 51 16880
+ 8829 16936
+ 487 231
= 16938 10249
spec 10240 51 10241
spec 16939 16880 16940
+ 16880 51
+ 8829 16942
+ 16895 51
+ 487 16944
= 16945 1055
= 16944 1
+ 51 16879
+ 8829 16948
spec 16939 16879 16940
+ 16879 51
+ 8829 16951
+ 16894 51
+ 487 16953
= 16954 1055
= 16953 1
+ 51 16871
+ 8829 16957
spec 16939 16871 16940
+ 16871 51
+ 8829 16960
+ 488 51
+ 487 16962
= 16963 1055
+ 488 1
+ 1 488
= 16965 16966
spec 15 16871 1758
spec 16967 51 16968
refl 16961
law 16970
subst 16964 16960 16957 16969 16971
+ 16894 1
+ 487 16965
= 16973 16974
+ 1140 5
+ 16976 1
= 16977 10237
all 16978
spec 23 8829 1758
spec 16979 16871 16980
spec 16975 51 16981
subst 16956 16961 16958 16972 16982
subst 16956 16958 16948 16959 16983
refl 16952
law 16985
subst 16955 16951 16948 16984 16986
+ 16895 1
+ 487 16973
= 16988 16989
spec 16979 16879 16980
spec 16990 51 16991
subst 16947 16952 16949 16987 16992
subst 16947 16949 16936 16950 16993
refl 16943
law 16995
subst 16946 16942 16936 16994 16996
+ 16896 1
+ 487 16988
= 16998 16999
spec 16979 16880 16980
spec 17000 51 17001
subst 16935 16943 16937 16997 17002
subst 16935 16937 16927 16941 17003
refl 16931
law 17005
subst 16934 16930 16927 17004 17006
+ 16897 1
+ 5 16998
= 17008 17009
spec 22 16881 13657
spec 17010 51 17011
subst 16926 16931 16928 17007 17012
subst 16926 16928 16918 16929 17013
refl 16922
law 17015
subst 16925 16921 16918 17014 17016
+ 16898 1
+ 5 17008
= 17018 17019
spec 22 16882 13657
spec 17020 51 17021
subst 16917 16922 16919 17017 17022
subst 16917 16919 16909 16920 17023
refl 16913
law 17025
subst 16916 16912 16909 17024 17026
+ 16899 1
+ 5 17018
= 17028 17029
spec 22 16883 13657
spec 17030 51 17031
subst 16908 16913 16910 17027 17032
subst 16908 16910 16885 16911 17033
refl 16904
law 17035
subst 16907 16903 16885 17034 17036
+ 16900 1
+ 51 17028
= 17038 17039
spec 8583 16884 8584
spec 17040 51 17041
subst 16902 16904 16886 17037 17042
s 16885
= 1 16901
+ 16885 0
s 17046
+ 16900 0
s 17048
= 17049 208
add0 16885
law 17051
refl 17047
law 17053
subst 17050 17046 16885 17052 17054
addS 16885 0
law 17056
subst 16902 17047 17044 17055 17057
refl 16893
law 17059
subst 17045 16893 17044 17058 17060
= 16890 208
= 16889 1
* 231 10141
+ 5 487
+ 5 17065
+ 51 17066
* 6874 17067
= 17068 1
+ 1 16880
+ 10141 17070
+ 5 16895
+ 17067 17072
= 17073 1
+ 10140 17070
+ 51 17075
+ 17066 17072
+ 51 17077
= 17078 231
= 17077 1
+ 10139 17070
+ 1 17081
+ 17065 17072
+ 5 17083
= 17084 8
= 17083 1
+ 8829 17070
+ 1 17087
+ 487 17072
+ 5 17089
= 17090 8
spec 10236 16880 10242
refl 17088
law 17093
subst 17091 17087 16882 17092 17094
+ 17065 1
= 17096 10235
spec 22 8829 13657
spec 17097 17070 17098
subst 17086 17088 16883 17095 17099
refl 17082
law 17101
subst 17085 17081 16883 17100 17102
+ 17066 1
+ 5 17096
= 17104 17105
spec 22 10139 13657
spec 17106 17070 17107
subst 17080 17082 16884 17103 17108
refl 17076
law 17110
subst 17079 17075 16884 17109 17111
+ 17067 1
+ 51 17104
= 17113 17114
spec 8583 10140 8584
spec 17115 17070 17116
subst 17074 17076 16885 17112 17117
* 51 10141
* 1 10141
+ 17119 17120
* 51 17067
* 5 17067
+ 17122 17123
= 17124 1
+ 10141 17120
+ 17067 17123
= 17127 17113
= 17123 1
* 1 10140
+ 52 17130
* 5 17066
+ 7065 17132
= 17133 1
+ 1 17130
+ 5 17132
= 17136 8
= 17132 1
* 1 10139
+ 8829 17139
* 5 17065
+ 487 17141
= 17142 1055
* 5 8
+ 487 59
= 17144 17145
spec 73 1 7075
spec 17146 8829 17147
refl 17140
law 17149
subst 17143 17139 16879 17148 17150
spec 17146 10139 17147
subst 17138 17140 16880 17151 17152
refl 17135
law 17154
subst 17137 17130 16880 17153 17155
+ 1 17132
= 17133 17157
refl 17131
law 17159
subst 17158 52 1 7083 17160
subst 17134 17135 17070 17156 17161
spec 7090 10140 7091
subst 17129 17131 17070 17162 17163
refl 17126
law 17165
subst 17128 17120 17070 17164 17166
+ 1 17123
= 17124 17168
= 17122 1
* 51 10140
+ 1035 17171
* 51 17066
+ 1035 17173
= 17174 1
+ 51 17171
+ 51 17173
= 17177 231
= 17173 1
* 51 10139
+ 55 17180
* 51 17065
+ 232 17182
= 17183 1
+ 1 17180
+ 5 17182
= 17186 8
= 17182 1
* 51 8829
+ 55 17189
* 51 487
+ 232 17191
= 17192 1
+ 1 17189
+ 5 17191
= 17195 8
spec 56 8829 1758
refl 17194
law 17198
subst 17196 17189 8829 17197 17199
+ 1 17191
= 17192 17201
refl 17190
law 17203
subst 17202 55 1 6985 17204
subst 17193 17194 10139 17200 17205
spec 8613 1 8614
spec 8612 8829 17207
subst 17188 17190 10139 17206 17208
refl 17185
law 17210
subst 17187 17180 10139 17209 17211
+ 1 17182
= 17183 17213
refl 17181
law 17215
subst 17214 55 1 6985 17216
subst 17184 17185 10140 17212 17217
spec 8612 10139 17207
subst 17179 17181 10140 17218 17219
refl 17176
law 17221
subst 17178 17171 10140 17220 17222
+ 1 17173
= 17174 17224
refl 17172
law 17226
subst 17225 1035 51 8597 17227
subst 17175 17176 10141 17223 17228
spec 8609 10140 8615
subst 17170 17172 10141 17229 17230
refl 17121
law 17232
subst 17169 17119 10141 17231 17233
subst 17125 17126 17071 17167 17234
spec 6995 10141 10194
subst 17069 17121 17071 17235 17236
subst 17069 17071 16885 17118 17237
* 231 9343
* 6874 1049
= 17240 6993
refl 17239
law 17242
subst 17241 9343 10141 10210 17243
* 1 1049
= 16889 17245
refl 16887
law 17247
subst 17246 208 231 9554 17248
subst 17063 17239 17064 17244 17249
subst 17063 17064 16885 17238 17250
refl 16888
law 17252
subst 17062 16887 16885 17251 17253
subst 16892 17044 16893 17061 17254
subst 16892 16893 16886 17043 17255
subst 16891 16888 16886 17256 17253
+ 51 10139
* 8578 17258
+ 51 6874
+ 51 17065
* 17260 17261
= 17262 1
+ 1 17070
+ 51 17264
+ 17258 17265
+ 5 17072
+ 51 17267
+ 17261 17268
= 17269 1
+ 10139 17265
+ 51 17271
+ 17065 17268
+ 51 17273
= 17274 231
= 17273 1
+ 8829 17265
+ 1 17277
+ 487 17268
+ 5 17279
= 17280 8
= 17279 1
+ 8829 17264
+ 51 17283
+ 487 17267
+ 51 17285
= 17286 231
= 17285 1
spec 10236 17070 10242
subst 17288 17088 16883 17095 17289
refl 17284
law 17291
subst 17287 17283 16883 17290 17292
spec 16939 17264 16940
subst 17282 17284 16909 17293 17294
refl 17278
law 17296
subst 17281 17277 16909 17295 17297
spec 17097 17265 17098
subst 17276 17278 16910 17298 17299
subst 17276 16910 16885 16911 17300
refl 17272
law 17302
subst 17275 17271 16885 17301 17303
+ 17261 1
+ 51 17096
= 17305 17306
spec 8583 10139 8584
spec 17307 17265 17308
subst 17270 17272 16886 17304 17309
* 51 17258
* 231 17258
+ 17311 17312
* 51 17261
* 6874 17261
+ 17314 17315
= 17316 1
+ 17258 17312
+ 17261 17315
= 17319 17305
= 17315 1
+ 1 16879
+ 17258 17322
+ 5 16894
+ 17261 17324
= 17325 1
+ 10139 17322
+ 51 17327
+ 17065 17324
+ 51 17329
= 17330 231
= 17329 1
+ 8829 17322
+ 1 17333
+ 487 17324
+ 5 17335
= 17336 8
spec 10236 16879 10242
refl 17334
law 17339
subst 17337 17333 17070 17338 17340
spec 17097 17322 17098
subst 17332 17334 17264 17341 17342
refl 17328
law 17344
subst 17331 17327 17264 17343 17345
spec 17307 17322 17308
subst 17326 17328 17265 17346 17347
* 1 17258
+ 17311 17349
* 5 17261
+ 17314 17351
= 17352 1
+ 17258 17349
+ 17261 17351
= 17355 17305
= 17351 1
+ 52 17139
+ 7065 17141
= 17359 1
+ 1 17139
+ 5 17141
= 17362 8
refl 17361
law 17364
subst 17363 17139 16879 17148 17365
+ 1 17141
= 17359 17367
refl 17358
law 17369
subst 17368 52 1 7083 17370
subst 17360 17361 17322 17366 17371
spec 7090 10139 7091
subst 17357 17358 17322 17372 17373
refl 17354
law 17375
subst 17356 17349 17322 17374 17376
+ 1 17351
= 17352 17378
= 17314 1
+ 1035 17180
+ 1035 17182
= 17382 1
+ 51 17180
+ 51 17182
= 17385 231
refl 17384
law 17387
subst 17386 17180 10139 17209 17388
= 17382 17213
refl 17381
law 17391
subst 17390 1035 51 8597 17392
subst 17383 17384 17258 17389 17393
spec 8609 10139 8615
subst 17380 17381 17258 17394 17395
refl 17350
law 17397
subst 17379 17311 17258 17396 17398
subst 17353 17354 17323 17377 17399
spec 6995 17258 10194
subst 17321 17350 17323 17400 17401
subst 17321 17323 17265 17348 17402
refl 17318
law 17404
subst 17320 17312 17265 17403 17405
+ 1 17315
= 17316 17407
refl 17313
law 17409
subst 17408 17311 17258 17396 17410
subst 17317 17318 17266 17406 17411
* 17260 1
+ 55 6993
= 17413 17414
spec 6996 231 6997
spec 17415 17258 17416
subst 17263 17313 17266 17412 17417
subst 17263 17266 16886 17310 17418
* 208 1
s 17420
* 8578 17421
* 17260 16876
= 17423 17413
= 16876 1
+ 10139 51
+ 17065 51
= 17427 1
+ 1 10212
spec 15110 8829 15112
+ 1 10257
+ 5 10259
= 17432 8
refl 17431
law 17434
subst 17433 10257 10212 10258 17435
spec 17097 51 17098
subst 17428 17431 17429 17436 17437
subst 17428 17429 17258 17430 17438
s 10139
= 1 17427
+ 10139 0
s 17442
+ 17065 0
s 17444
= 17445 208
add0 10139
law 17447
refl 17443
law 17449
subst 17446 17442 10139 17448 17450
addS 10139 0
law 17452
subst 17428 17443 17440 17451 17453
refl 17426
law 17455
subst 17441 17426 17440 17454 17456
= 16876 208
= 16875 1
* 231 1
* 6874 5
= 17461 1
+ 55 8829
+ 232 487
= 17464 10161
refl 17463
law 17466
subst 17465 55 1 6985 17467
spec 6995 1 10194
subst 17462 17463 10139 17468 17469
= 16875 64
refl 17420
law 17472
subst 17471 208 231 9554 17473
subst 17459 17460 10139 17470 17474
refl 17421
law 17476
subst 17458 17420 10139 17475 17477
subst 17425 17440 17426 17457 17478
subst 17425 17426 17258 17439 17479
refl 17422
law 17481
subst 17424 17421 17258 17480 17482
* 1 16876
= 16877 17484
s 208
= 285 1
+ 231 51
+ 6874 51
= 17489 1
+ 51 6108
+ 51 6132
= 17492 231
refl 17491
law 17494
subst 17493 6108 231 9532 17495
spec 8582 51 10147
subst 17490 17491 8578 17496 17497
s 231
= 1 17489
+ 231 0
s 17501
+ 6874 0
s 17503
= 17504 208
add0 231
law 17506
refl 17502
law 17508
subst 17505 17501 231 17507 17509
addS 231 0
law 17511
subst 17490 17502 17499 17510 17512
refl 17488
law 17514
subst 17500 17488 17499 17513 17515
= 285 208
refl 17486
law 17518
subst 17517 208 231 9554 17519
subst 17487 17499 17488 17516 17520
subst 17487 17488 8578 17498 17521
* 17486 17421
refl 17523
law 17524
subst 17485 17486 8578 17522 17525
subst 16878 17422 17259 17483 17526
subst 16878 17259 16886 17419 17527
subst 16878 16886 16888 17257 17528
subst 16873 208 5 16874 17529
mp 16867 16868 17530
intro 17531
mp 16864 1758 17532
intro 17533
gen 17534
mp 211 16858 17535
intro 17536
dne 17537
intro 17538
gen 17539
mp 495 16856 17540
intro 17541
spec 213 1 1758
mp 392 6116 1758
mp 6112 17544 6122
intro 17545
mp 207 17543 17546
intro 17547
gen 17548
mp 486 17542 17549
intro 17550
imp 473 89
all 17552
= 12334 17
imp 17554 89
all 17555
imp 17556 89
imp 17557 89
imp 760 17558
imp 17559 89
imp 17560 89
all 17561
imp 17562 89
* 208 5
spec 463 17564 1758
spec 17563 17 17565
imp 768 89
all 17567
imp 17568 89
spec 17567 1 1758
imp 12341 768
* 529 1
+ 17572 5
= 17573 656
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
imp 4982 17578
imp 17579 89
imp 17580 4991
all 17581
= 466 663
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
imp 256 17587
imp 17588 89
= 663 258
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
imp 256 17594
imp 17595 89
imp 17589 17596
all 17597
all 17598
spec 477 127 1758
spec 17599 17 17600
spec 17582 5 17601
spec 17571 1 17602
mp 473 17603 1758
mp 265 17570 17604
intro 17605
mp 17569 1758 17606
intro 17607
gen 17608
mp 17553 17566 17609
intro 17610
dne 17611
gen 17612
gen 17613
gen 17614
mp 484 17551 17615
intro 17616
mp 472 1758 12480
intro 17618
dne 17619
mp 256 1758 17620
mp 470 1758 1758
intro 17622
intro 17623
mp 472 1758 17624
intro 17625
dne 17626
spec 608 1 1758
= 512 1
= 1 12493
subst 17630 466 142 1758 12503
subst 17629 466 258 12504 17631
mp 259 17628 17632
intro 17633
mp 610 1758 17634
intro 17635
gen 17636
mp 469 17627 17637
intro 17638
dne 17639
mp 262 17621 17640
intro 17641
intro 17642
gen 17643
gen 17644
gen 17645
gen 17646
mp 478 17617 17647
intro 17648
= 452 183
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
imp 450 17654
imp 17655 89
imp 17656 89
all 17657
imp 17658 89
imp 462 17659
all 17660
+ 1291 5
= 17662 0
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
imp 8286 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
ind 462
+ 58 0
= 17674 0
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
imp 383 17679
imp 17680 89
spec 17670 0 1758
mp 383 1758 16130
* 208 0
+ 17684 0
= 17685 0
spec 17676 0 1758
* 6 0
+ 17688 0
= 17689 1
mul0 208
law 17691
add0 17684
law 17693
subst 17690 17684 0 17692 17694
mp 17686 17687 17695
intro 17696
mp 17678 17683 17697
intro 17698
mp 17681 17682 17699
intro 17700
mp 17672 17673 17701
+ 715 5
= 17703 446
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
imp 15249 17708
imp 17709 89
imp 17710 89
all 17711
imp 17712 89
mp 456 1758 1758
intro 17714
intro 17715
mp 458 1758 17716
intro 17717
dne 17718
+ 7274 5
= 17720 705
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
imp 15335 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
= 6 446
imp 17731 89
= 5204 705
imp 17733 89
all 17734
imp 17735 89
+ 715 183
= 17737 446
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
imp 17736 17742
imp 17743 89
spec 17728 6 1758
imp 3428 89
imp 17746 10073
imp 3418 17747
spec 225 6 1758
spec 17748 446 17749
mp 11690 17750 1758
mp 17732 17751 1758
mp 17736 1758 17752
+ 451 6
= 17754 183
spec 17739 1 1758
+ 712 183
= 17757 1
s 452
s 12525
= 17760 208
refl 17759
law 17762
subst 17761 452 17 1758 17763
addS 451 5
law 17765
subst 17758 17759 183 17764 17766
mp 17755 17756 17767
intro 17768
mp 17741 17753 17769
intro 17770
mp 17744 17745 17771
intro 17772
mp 17730 1758 17773
intro 17774
+ 715 0
= 17776 446
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
imp 7960 17781
imp 17782 89
spec 17728 0 1758
spec 383 127 1758
mp 7960 1758 17785
* 446 208
+ 17787 0
= 17788 183
spec 17778 208 1758
+ 12955 0
= 17791 1
+ 451 446
= 12802 1
+ 64 1
+ 64 183
= 17795 17796
= 1 705
subst 3322 6 446 1758 4120
refl 446
law 17800
subst 17798 446 6 17799 17801
+ 58 6
refl 17803
law 17804
subst 17797 6 446 17802 17805
subst 17794 17754 183 17767 17806
mulS 446 1
law 17808
add0 17787
law 17810
subst 17792 17787 17793 17809 17811
subst 17792 17793 183 17807 17812
mp 17789 17790 17813
intro 17814
mp 17780 17786 17815
intro 17816
mp 17783 17784 17817
intro 17818
mp 17730 1758 17819
intro 17820
mp 17732 17775 17821
intro 17822
dne 17823
mp 17730 1758 17824
intro 17825
gen 17826
mp 455 17719 17827
intro 17828
dne 17829
intro 17830
mp 458 1758 12693
intro 17832
dne 17833
mp 450 17831 17834
mp 17713 1758 17835
intro 17836
gen 17837
mp 461 1758 17838
intro 17839
dne 17840
intro 17841
gen 17842
mp 17661 17702 17843
gen 17844
mp 464 17649 17845
intro 17846
imp 1990 431
imp 392 17848
all 17849
imp 17850 435
imp 17851 89
imp 17852 89
imp 392 17853
imp 17854 89
imp 17855 89
all 17856
imp 17857 89
imp 443 17858
all 17859
imp 1321 431
imp 392 17861
all 17862
imp 17863 215
imp 17864 89
imp 17865 89
imp 392 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
ind 443
= 59 183
imp 17873 89
all 17874
imp 17875 89
imp 1321 17876
imp 392 17877
all 17878
imp 117 89
imp 17879 17880
imp 17881 89
imp 17882 89
imp 383 17883
imp 17884 89
spec 17869 208 1758
= 231 0
imp 17887 89
all 17888
imp 17889 89
spec 196 0 1758
spec 6190 1 6191
spec 6189 0 17892
mp 392 17893 1758
mp 1321 17894 1758
mp 17890 17891 17895
intro 17896
dne 17897
intro 17898
intro 17899
gen 17900
mp 17879 1758 17901
mp 117 17902 12316
intro 17903
mp 17882 17683 17904
intro 17905
mp 17885 17886 17906
intro 17907
mp 17871 17872 17908
imp 2030 431
imp 392 17910
all 17911
imp 17912 9157
imp 17913 89
imp 17914 89
imp 392 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
* 5 183
= 231 17921
imp 17922 89
all 17923
imp 17924 89
* 17 446
= 59 17926
imp 17927 89
all 17928
imp 17929 89
imp 1990 17930
imp 392 17931
all 17932
= 128 17921
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
imp 17933 17938
imp 17939 89
imp 17940 89
imp 17925 17941
imp 17942 89
spec 17918 10204 1758
= 231 183
imp 17945 89
all 17946
imp 17947 89
spec 399 1 1758
spec 398 6 17949
mp 392 17950 1758
spec 383 5 1758
mp 17948 17951 17952
mp 17925 1758 17953
imp 3322 89
= 70 163
imp 17956 89
all 17957
imp 17958 89
imp 6158 17959
spec 412 1 1758
spec 411 5 17961
spec 17960 183 17962
imp 511 275
imp 392 17964
spec 17965 1 1758
mp 392 17966 1758
spec 414 17 15457
spec 224 183 10409
mp 1990 17969 1758
mp 17955 17970 1758
mp 450 17968 17971
mp 427 17967 17972
mp 431 17963 17973
mp 17930 1758 17974
intro 17975
= 64 17921
spec 17928 5 1758
= 6920 17926
subst 967 1 183 1758 3402
* 1 446
= 451 17981
spec 66 183 1758
spec 17982 5 17983
subst 17979 183 1 17980 17984
mp 17977 17978 17985
intro 17986
mp 17930 1758 17987
intro 17988
mp 17955 17976 17989
intro 17990
dne 17991
intro 17992
intro 17993
gen 17994
mp 17933 1758 17995
= 8 17921
imp 17997 89
all 17998
imp 17999 89
spec 2882 10204 2891
mp 136 18001 1758
spec 422 1 1758
spec 421 6 18003
mp 17948 18004 17952
mp 18000 18002 18005
mp 17937 17996 18006
intro 18007
mp 17940 17954 18008
intro 18009
mp 17943 17944 18010
intro 18011
intro 18012
mp 136 1758 1758
intro 18014
intro 18015
mp 436 1758 18016
intro 18017
dne 18018
mp 136 18013 18019
intro 18020
mp 434 1758 1758
intro 18022
intro 18023
mp 436 1758 18024
intro 18025
dne 18026
mp 434 18021 18027
intro 18028
mp 437 1758 1758
intro 18030
intro 18031
mp 439 1758 18032
intro 18033
dne 18034
mp 437 18029 18035
intro 18036
mp 439 1758 11652
intro 18038
dne 18039
mp 392 18037 18040
intro 18041
mp 440 18042 1758
mp 17920 1758 18043
intro 18044
gen 18045
mp 442 1758 18046
intro 18047
dne 18048
intro 18049
gen 18050
mp 17860 17909 18051
gen 18052
mp 445 17847 18053
intro 18054
+ 13710 1
= 18056 69
imp 18057 89
all 18058
imp 18059 89
= 25 13710
imp 18061 89
all 18062
imp 18063 89
= 128 14496
imp 18065 89
all 18066
imp 18067 89
+ 14496 1
= 18069 5
imp 18070 89
all 18071
imp 18072 89
imp 18073 136
imp 18068 18074
spec 3421 7065 3422
spec 18075 59 18076
= 5 7065
spec 2765 7065 2766
= 1 13710
refl 7065
law 18081
subst 18080 7065 5 9032 18082
mp 18078 18079 18083
mp 18064 18077 18084
= 18069 163
imp 18086 89
all 18087
imp 18088 89
imp 392 18089
imp 9225 18090
= 162 7433
imp 18092 89
all 18093
imp 18094 89
imp 123 18095
imp 9229 18096
all 18097
spec 9151 5 9152
spec 18098 51 18099
spec 18091 1 18100
mp 9118 18101 9163
mp 392 18102 1758
mp 18060 18085 18103
intro 18104
gen 18105
gen 18106
mp 423 18055 18107
intro 18108
+ 6098 1
= 18110 6132
imp 18111 89
all 18112
imp 18113 89
= 7024 18
imp 18115 89
all 18116
imp 18117 89
imp 18118 2880
all 18119
spec 181 5 1758
spec 18120 1 18121
spec 179 51 18122
= 184 6132
imp 18124 89
all 18125
imp 18126 89
= 18110 183
imp 18128 89
all 18129
imp 18130 89
+ 3239 1
= 18132 446
imp 18133 89
all 18134
imp 18135 89
= 18132 5
imp 18137 89
all 18138
imp 18139 89
imp 3418 18140
imp 18136 18141
+ 3166 1
= 18143 17
imp 18144 89
all 18145
imp 18146 89
= 18143 5
imp 18148 89
all 18149
imp 18150 89
imp 123 18151
imp 18147 18152
all 18153
spec 140 6132 1758
spec 18154 6 18155
spec 18142 6108 18156
= 6132 6
imp 6892 18140
spec 125 6132 1758
spec 18159 6 18160
subst 3322 6 6874 6908 4120
subst 6892 6874 6 18162 6890
mp 18158 18161 18163
mp 18131 18157 18164
= 7 6132
imp 18166 89
all 18167
imp 18168 89
spec 8949 6108 8950
mp 188 18170 1758
= 208 6108
spec 9526 6108 9527
subst 9533 6108 231 9532 9545
subst 3427 231 6108 18174 9554
mp 18172 18173 18175
mp 18169 18171 18176
mp 18127 18165 18177
mp 18114 18123 18178
intro 18179
gen 18180
gen 18181
mp 416 18109 18182
intro 18183
= 6250 496
imp 18185 89
all 18186
imp 18187 89
* 127 64
= 18189 69
spec 18186 64 1758
* 142 9000
= 18192 1
* 401 5
* 7433 17
= 18195 6920
refl 18194
law 18197
subst 18196 401 17 1758 18198
= 1 18195
spec 14990 1 14991
spec 14539 5 18201
subst 18200 18194 18189 18202 18198
subst 18193 18194 69 18199 18203
mp 18190 18191 18204
intro 18205
mp 18188 1758 18206
intro 18207
gen 18208
mp 404 1758 18209
intro 18210
dne 18211
intro 18212
gen 18213
gen 18214
gen 18215
mp 413 18184 18216
intro 18217
+ 1035 1
= 18219 69
imp 18220 89
all 18221
imp 18222 89
= 18219 5
imp 18224 89
all 18225
imp 18226 89
imp 18227 392
imp 1039 18228
spec 6190 1035 6191
spec 18229 59 18230
= 51 1035
imp 7852 392
spec 125 51 1758
spec 18233 1035 18234
mp 18232 18235 10324
mp 1039 18231 18236
= 18219 163
imp 18238 89
all 18239
imp 18240 89
imp 392 18241
imp 637 18242
= 13243 7433
imp 18244 89
all 18245
imp 18246 89
imp 123 18247
imp 507 18248
all 18249
spec 13258 5 13259
spec 18250 51 18251
spec 18243 1 18252
mp 388 18253 1758
mp 392 18254 1758
mp 18223 18237 18255
intro 18256
intro 18257
gen 18258
gen 18259
mp 400 18218 18260
intro 18261
imp 112 383
spec 190 0 1758
spec 18263 1 18264
mp 112 18265 3534
gen 18266
mp 384 18262 18267
intro 18268
= 51 341
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
imp 340 18274
imp 18275 89
= 51 258
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
imp 256 18281
imp 18282 89
= 51 356
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
imp 355 18288
imp 18289 89
imp 18283 18290
imp 250 18291
all 18292
all 18293
imp 18276 89
imp 18294 18295
imp 18296 89
imp 18297 89
imp 18276 18298
imp 18299 89
imp 18300 89
all 18301
imp 18302 89
spec 377 51 1758
s 1035
= 267 18305
imp 18306 89
all 18307
imp 18308 89
* 1 18305
+ 18310 51
= 51 18311
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
imp 18309 18316
imp 18317 89
* 183 51
s 18319
= 7 18320
imp 18321 89
all 18322
imp 18323 89
* 1 18320
+ 18325 5
= 51 18326
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
imp 18324 18331
imp 18332 89
* 287 51
s 18334
= 351 18335
imp 18336 89
all 18337
imp 18338 89
* 1 18335
+ 18340 349
= 51 18341
imp 18342 89
all 18343
imp 18344 89
imp 18345 89
imp 18339 18346
imp 18347 89
imp 18333 18348
imp 250 18349
all 18350
all 18351
imp 18318 89
imp 18352 18353
imp 18354 89
imp 18355 89
imp 18318 18356
imp 18357 89
spec 18301 51 1758
= 8529 18305
spec 18307 0 1758
= 1 18305
= 18305 1
= 18305 208
refl 18305
law 18365
subst 18364 1035 51 8597 18366
subst 18363 266 8533 8549 18367
subst 18362 18305 8533 18368 18366
subst 8532 8533 18305 18369 8561
mp 18360 18361 18370
intro 18371
mp 18309 1758 18372
* 0 18305
+ 18374 51
= 51 18375
spec 18313 0 1758
= 1 18375
= 18375 1
= 18375 6108
= 18374 1
* 0 8533
spec 49 8533 1758
= 18374 48
refl 18374
law 18385
subst 18384 18305 8533 18368 18386
subst 18381 18382 0 18383 18387
refl 18375
law 18389
subst 18380 18374 0 18388 18390
subst 18379 6125 51 6135 18391
subst 18378 18375 51 18392 18390
mp 18376 18377 18393
intro 18394
mp 18315 18373 18395
intro 18396
mp 18318 1758 18397
mp 18352 1758 11741
mp 18318 18399 18397
intro 18400
mp 18355 18398 18401
intro 18402
mp 18358 18359 18403
intro 18404
mp 18303 18304 18405
intro 18406
mp 379 18269 18407
intro 18408
= 0 239
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
imp 237 18414
imp 18415 89
= 0 295
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
imp 293 18421
imp 18422 89
imp 284 18423
= 0 309
imp 18425 89
all 18426
imp 18427 89
imp 18428 89
imp 308 18429
imp 18430 89
imp 304 18431
imp 18432 89
imp 18424 18433
imp 18434 89
imp 11718 18435
imp 250 18436
all 18437
all 18438
imp 18416 89
imp 18439 18440
imp 18441 89
imp 18442 89
imp 18416 18443
imp 18444 89
imp 18445 89
all 18446
imp 18447 89
spec 334 0 1758
* 51 0
s 18450
= 231 18451
imp 18452 89
all 18453
imp 18454 89
* 1 18451
+ 18456 0
= 0 18457
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
imp 18455 18462
imp 18463 89
* 183 0
s 18465
= 7 18466
imp 18467 89
all 18468
imp 18469 89
* 1 18466
+ 18471 5
= 0 18472
imp 18473 89
all 18474
imp 18475 89
imp 18476 89
imp 18470 18477
imp 18478 89
* 287 0
s 18480
= 286 18481
imp 18482 89
all 18483
imp 18484 89
* 1 18481
+ 18486 6
= 0 18487
imp 18488 89
all 18489
imp 18490 89
imp 18491 89
imp 18485 18492
imp 18493 89
imp 284 18494
= 7 18481
imp 18496 89
all 18497
imp 18498 89
+ 18486 5
= 0 18500
imp 18501 89
all 18502
imp 18503 89
imp 18504 89
imp 18499 18505
imp 18506 89
imp 304 18507
imp 18508 89
imp 18495 18509
imp 18510 89
imp 18479 18511
imp 250 18512
all 18513
all 18514
imp 18464 89
imp 18515 18516
imp 18517 89
imp 18518 89
imp 18464 18519
imp 18520 89
spec 18446 0 1758
= 8536 18451
spec 18453 0 1758
= 1 18451
= 18451 208
mul0 51
law 18527
refl 18451
law 18529
subst 18526 18450 0 18528 18530
subst 18525 18451 51 18531 18530
subst 10320 51 18451 18532 8540
mp 18523 18524 18533
intro 18534
mp 18455 1758 18535
* 0 18451
+ 18537 0
= 0 18538
spec 18459 0 1758
= 1 18538
= 18538 1
= 18538 8556
= 18537 1
* 0 51
spec 49 51 1758
= 18537 48
refl 18537
law 18548
subst 18547 18451 51 18531 18549
subst 18544 18545 0 18546 18550
refl 18538
law 18552
subst 18543 18537 0 18551 18553
subst 18542 10305 0 10307 18554
subst 18541 18538 0 18555 18553
mp 18539 18540 18556
intro 18557
mp 18461 18536 18558
intro 18559
mp 18464 1758 18560
mp 18515 1758 11741
mp 18464 18562 18560
intro 18563
mp 18518 18561 18564
intro 18565
mp 18521 18522 18566
intro 18567
mp 18448 18449 18568
intro 18569
mp 336 18409 18570
intro 18571
spec 4481 1 4482
spec 8312 5 18573
spec 5553 1 5554
mp 123 18575 1758
mp 202 18576 1758
mp 201 18574 18577
mp 219 18578 1758
mp 9440 9441 18579
intro 18580
dne 18581
intro 18582
intro 18583
gen 18584
gen 18585
mp 230 18572 18586
intro 18587
mp 207 17543 1758
spec 1111 1 1758
+ 705 5
= 18591 1
= 1 148
refl 150
law 18594
subst 18593 150 17 1758 18595
subst 1560 17 150 18596 4034
= 18591 143
+ 51 11488
+ 127 208
+ 142 6
= 1 18601
= 18601 1
+ 142 6874
= 18604 1
+ 51 6971
= 18606 231
spec 3241 1 3242
refl 7007
law 18609
subst 18607 128 11488 18608 18610
spec 3158 1 3164
subst 18605 7007 18599 18611 18612
= 18601 143
refl 18600
law 18615
subst 18614 208 231 9554 18616
subst 18603 7006 18599 18613 18617
subst 18602 18600 18599 18618 18616
+ 3215 1
+ 3154 5
= 18621 1
+ 3154 1
= 18623 3157
spec 8583 127 8584
spec 18624 1 18625
subst 18622 7007 18599 18611 18626
= 18591 13
refl 809
law 18629
subst 18628 446 3215 3262 18630
subst 18592 18620 18599 18627 18631
subst 18592 18599 18600 18619 18632
subst 18598 208 5 16874 18633
subst 18592 150 17 18597 18634
mp 8307 18590 18635
intro 18636
mp 1113 1758 18637
intro 18638
gen 18639
mp 211 18589 18640
intro 18641
dne 18642
mp 8310 1758 18643
intro 18644
= 127 128
= 1 3246
refl 2825
law 18648
subst 18647 2825 17 2827 18649
subst 18646 0 1 6122 18650
subst 3671 25 5 1758 18651
mp 37 1758 18652
intro 18653
dne 18654
mp 8310 1758 18655
intro 18656
mp 207 18645 18657
intro 18658
dne 18659
mp 8310 1758 18660
intro 18661
gen 18662
mp 122 1758 18663
intro 18664
dne 18665
intro 18666
intro 18667
gen 18668
gen 18669
mp 226 18588 18670
intro 18671
imp 1043 2026
all 18673
imp 221 18674
all 18675
imp 112 89
imp 18677 1321
all 18678
ind 221
mp 112 1758 3534
intro 18681
dne 18682
intro 18683
gen 18684
mp 18679 18680 18685
= 25 446
imp 18687 89
all 18688
imp 18689 89
spec 190 1 1758
spec 189 17 18691
spec 9158 1 1758
imp 779 1998
spec 190 17 1758
spec 18694 1 18695
mp 136 18696 1758
subst 4478 208 5 16874 18697
mp 8310 1758 18698
intro 18699
mp 435 18693 18700
mp 427 18692 18701
subst 2030 208 5 16874 18702
mp 18690 1758 18703
intro 18704
gen 18705
mp 211 18589 18706
intro 18707
dne 18708
mp 2026 1758 18709
intro 18710
spec 112 6 1758
subst 1990 0 1 6122 18712
mp 2026 1758 18713
intro 18714
mp 207 18711 18715
intro 18716
dne 18717
intro 18718
gen 18719
intro 18720
gen 18721
mp 18676 18686 18722
mp 222 18672 18723
intro 18724
= 208 0
imp 18726 89
= 6 208
imp 18728 89
all 18729
imp 18730 89
imp 18727 18731
imp 213 18732
all 18733
= 0 0
imp 18735 89
= 0 208
imp 18737 89
all 18738
imp 18739 89
imp 18736 18740
ind 213
mp 18735 1758 8336
intro 18743
dne 18744
intro 18745
mp 18741 18742 18746
= 208 208
spec 18729 1 1758
refl 208
law 18750
mp 18748 18749 18751
intro 18752
intro 18753
intro 18754
gen 18755
mp 18734 18747 18756
mp 214 18725 18757
intro 18758
mp 201 18574 1758
spec 125 1 1758
spec 124 5 18761
subst 278 5 1 1758 3695
mp 967 18762 18763
mp 219 18760 18764
mp 9440 9441 18765
intro 18766
intro 18767
gen 18768
gen 18769
mp 205 18759 18770
intro 18771
nz 1
law 18773
+ 5 208
= 18775 6893
+ 1 6
= 18777 8556
= 6 0
imp 18778 18779
+ 1 183
= 18781 13
= 183 5
imp 18782 18783
all 18784
spec 46 208 1758
spec 18785 0 18786
spec 18780 5 18787
+ 17 6
= 18789 1
= 1 2825
refl 6893
law 18792
subst 18791 6893 5 6898 18793
subst 16144 5 6893 18794 1758
+ 17 6874
= 18796 1
spec 6824 1 6830
subst 18797 8581 16141 16151 18798
= 18789 25
refl 18775
law 18801
subst 18800 208 231 9554 18802
subst 18790 15109 16141 18799 18803
subst 18790 16141 7 16162 18804
subst 18790 7 6893 18795 18805
mp 18776 18788 18806
mp 18726 18774 18807
mp 89 1758 18808
intro 18809
gen 18810
mp 194 1758 18811
intro 18812
dne 18813
intro 18814
gen 18815
mp 197 18772 18816
intro 18817
spec 8945 1 1758
+ 446 5
= 18820 208
= 1 150
refl 25
law 18823
subst 18822 25 5 1758 18824
subst 278 5 25 18825 3695
= 18820 1
+ 51 42
s 25
= 1 6810
= 6810 1
+ 42 51
= 6817 1
+ 1 6876
spec 15110 17 15112
+ 1 6098
= 6832 8
refl 18836
law 18838
subst 18837 6098 6876 16518 18839
+ 6813 1
= 18841 6826
spec 22 17 13657
spec 18842 51 18843
subst 18833 18836 18834 18840 18844
subst 18833 18834 18828 18835 18845
s 42
= 1 6817
+ 42 0
s 18849
= 6851 208
add0 42
law 18852
refl 18850
law 18854
subst 18851 18849 42 18853 18855
addS 42 0
law 18857
subst 18833 18850 18847 18856 18858
refl 18832
law 18860
subst 18848 18832 18847 18859 18861
= 6810 208
spec 11489 1 11490
refl 18829
law 18865
subst 18863 25 42 18864 18866
subst 18831 18847 18832 18862 18867
subst 18831 18832 18828 18846 18868
subst 18830 18829 18828 18869 18866
+ 3215 5
= 18871 1
= 6879 231
refl 6823
law 18874
subst 18873 25 42 18864 18875
= 18620 7007
spec 8583 17 8584
spec 18877 1 18878
subst 18872 6823 18828 18876 18879
= 18820 13
refl 184
law 18882
subst 18881 183 6876 16531 18883
subst 18827 16152 18828 18880 18884
subst 18827 18828 18829 18870 18885
subst 18821 25 5 18826 18886
mp 185 18819 18887
intro 18888
mp 8947 1758 18889
intro 18890
gen 18891
mp 122 1758 18892
intro 18893
dne 18894
intro 18895
gen 18896
gen 18897
mp 191 18818 18898
intro 18899
spec 145 1 1758
+ 128 5
= 18902 18
= 7024 128
= 6971 127
imp 18904 18905
= 11198 8
= 11197 5
imp 18907 18908
all 18909
spec 40 128 1758
spec 18910 17 18911
spec 18906 5 18912
+ 6971 17
= 18914 1
+ 1 6813
+ 148 5
= 1 18917
= 18917 1
+ 6818 5
= 18920 1
+ 5 11488
spec 32 127 13954
+ 17 6971
= 18924 25
refl 6826
law 18926
subst 18925 128 11488 18608 18927
spec 6840 1 6844
subst 18921 6826 18922 18928 18929
subst 18921 18922 18916 18923 18930
= 18917 13
refl 174
law 18933
subst 18932 150 6813 6867 18934
subst 18919 18841 18916 18931 18935
subst 18918 174 18916 18936 18934
+ 11488 5
+ 5 142
+ 18939 17
= 18940 1
+ 1 150
+ 5 148
= 18943 8
refl 18942
law 18945
subst 18944 150 6813 6867 18946
+ 18939 1
= 18948 7010
spec 22 127 13657
spec 18949 5 18950
subst 18941 18942 18916 18947 18951
= 18914 42
refl 18902
law 18954
subst 18953 128 11488 18608 18955
subst 18915 18938 18916 18952 18956
subst 18915 18916 174 18937 18957
subst 18915 174 18 1758 18958
mp 18903 18913 18959
mp 129 18901 18960
intro 18961
mp 147 1758 18962
intro 18963
gen 18964
mp 177 1758 18965
intro 18966
dne 18967
intro 18968
gen 18969
gen 18970
gen 18971
mp 182 18900 18972
intro 18973
= 9781 161
imp 18975 89
all 18976
imp 18977 89
= 9793 9623
imp 18979 89
all 18980
imp 18981 89
+ 6947 6250
+ 9623 18983
= 18984 161
spec 18980 18983 1758
+ 9694 64
+ 9642 18987
= 18988 6960
= 1 13503
refl 619
law 18991
subst 18990 619 142 1758 18992
subst 3373 142 619 18993 12496
* 13503 5
+ 9694 18995
+ 9642 18996
* 13503 1
= 18997 18998
= 1 6971
refl 128
law 19001
subst 19000 128 17 1758 19002
subst 1560 17 128 19003 4034
= 18997 1
+ 6947 14423
+ 6951 19006
+ 64 19007
* 619 128
* 13503 6971
= 1 19010
= 19010 1
+ 5 512
* 19013 11488
+ 17 656
* 19015 18939
= 19016 1
+ 64 6947
+ 6951 14423
+ 19018 19019
+ 9000 9694
* 142 656
+ 13561 19022
+ 19021 19023
= 19024 1
+ 6947 19019
+ 64 19026
+ 9694 19023
+ 9000 19028
= 19029 14333
+ 9694 13588
+ 13561 9695
= 19031 19032
spec 16574 6951 16575
spec 19033 14423 19034
refl 19027
law 19036
subst 19030 19026 19007 19035 19037
+ 19021 1
+ 9000 9695
= 19039 19040
spec 14443 6947 14444
spec 19041 19019 19042
subst 19025 19027 19008 19038 19043
* 5 11488
* 512 11488
+ 19045 19046
* 17 18939
* 656 18939
+ 19048 19049
= 19050 1
+ 19018 19046
+ 19021 19049
= 19053 19039
= 19049 1
+ 6259 9623
+ 7700 9642
= 19057 1
+ 6951 9623
+ 13561 9642
= 19060 13588
spec 14160 127 14161
refl 19059
law 19063
subst 19061 9623 14423 19062 19064
+ 1 9642
= 19057 19066
refl 19056
law 19068
subst 19067 6259 6951 14162 19069
subst 19058 19059 19019 19065 19070
* 656 8
+ 7700 6270
= 19072 19073
spec 7798 1 7799
spec 19074 127 19075
subst 19055 19056 19019 19071 19076
refl 19052
law 19078
subst 19054 19046 19019 19077 19079
+ 1 19049
= 19050 19081
= 19048 1
+ 59 6947
+ 69 9694
= 19085 9696
refl 19084
law 19087
subst 19086 59 64 9005 19088
spec 13724 1 13725
spec 72 127 19090
subst 19083 19084 19018 19089 19091
refl 19047
law 19093
subst 19082 19045 19018 19092 19094
subst 19051 19052 19020 19080 19095
* 19015 1
+ 70 6270
= 19097 19098
* 150 1
+ 401 59
= 19100 19101
all 19102
spec 80 5 1758
spec 19103 512 19104
spec 19099 11488 19105
subst 19017 19047 19020 19096 19106
subst 19017 19020 19008 19044 19107
* 19013 128
* 19015 6971
= 19110 19097
refl 19109
law 19112
subst 19111 128 11488 18608 19113
* 1 6971
= 19010 19115
spec 13810 5 13811
refl 19009
law 19118
subst 19116 619 19013 19117 19119
subst 19012 19109 19014 19114 19120
subst 19012 19014 19008 19108 19121
subst 19011 19009 19008 19122 19119
+ 6951 6947
+ 64 19124
+ 14423 19125
+ 13561 9694
+ 9000 19127
+ 19022 19128
= 19129 1
+ 14423 19124
+ 64 19131
+ 19022 19127
+ 9000 19133
= 19134 14333
= 19133 1
+ 14423 6947
+ 6951 19137
+ 19022 9694
+ 13561 19139
= 19140 13588
+ 19022 1
+ 1 19022
= 19142 19143
spec 15 14423 1758
spec 19144 6947 19145
refl 19138
law 19147
subst 19141 19137 19006 19146 19148
+ 19022 13588
+ 13561 19142
= 19150 19151
* 512 663
+ 19153 8
+ 19153 1
+ 5 19155
= 19154 19156
all 19157
spec 34 14423 1758
spec 19158 6951 19159
spec 19152 6947 19160
subst 19136 19138 19007 19149 19161
refl 19132
law 19163
subst 19135 19131 19007 19162 19164
+ 19022 14333
+ 9000 19142
= 19166 19167
spec 19158 64 19159
spec 19168 19124 19169
subst 19130 19132 19008 19165 19170
* 619 1
+ 6947 19172
+ 14423 19173
+ 19022 18996
= 19175 19142
= 18996 1
+ 64 6951
+ 6947 19178
+ 9000 13561
+ 9694 19180
= 19181 1
+ 6947 6951
+ 64 19183
+ 9694 13561
+ 9000 19185
= 19186 14333
spec 9697 6951 9698
refl 19184
law 19189
subst 19187 19183 19124 19188 19190
+ 9694 14333
= 19192 19040
spec 16574 64 16575
spec 19193 6951 19194
subst 19182 19184 19125 19191 19195
= 18996 9695
= 18995 1
* 19013 1
* 19015 5
= 19200 1
+ 59 6259
+ 69 7700
= 19203 1
+ 64 6259
+ 9000 7700
= 19206 14333
refl 19205
law 19208
subst 19207 6259 6951 14162 19209
= 19203 7765
refl 19202
law 19212
subst 19211 59 64 9005 19213
subst 19204 19205 19178 19210 19214
spec 19099 1 19105
subst 19201 19202 19178 19215 19216
= 18995 64
refl 19172
law 19219
subst 19218 619 19013 19117 19220
subst 19198 19199 19178 19217 19221
refl 19173
law 19223
subst 19197 19172 19178 19222 19224
subst 19177 19179 19125 19196 19225
refl 19174
law 19227
subst 19176 19173 19125 19226 19228
+ 1 18996
= 18997 19230
+ 9623 19173
refl 19232
law 19233
subst 19231 9623 14423 19062 19234
subst 19005 19174 19126 19229 19235
subst 19005 19126 19008 19171 19236
subst 19005 19008 19009 19123 19237
subst 18999 128 17 19004 19238
subst 18989 619 142 18994 19239
mp 18985 18986 19240
intro 19241
mp 18982 1758 19242
intro 19243
gen 19244
mp 131 1758 19245
intro 19246
dne 19247
mp 18978 1758 19248
intro 19249
gen 19250
mp 146 1758 19251
intro 19252
dne 19253
intro 19254
intro 19255
gen 19256
gen 19257
gen 19258
gen 19259
mp 173 18974 19260
intro 19261
+ 6796 1
= 19263 148
imp 19264 89
all 19265
imp 19266 89
+ 1377 1
= 19268 6796
imp 19269 89
all 19270
imp 19271 89
+ 6796 8
= 19273 148
spec 19270 8 1758
+ 1377 18
= 19276 11488
+ 13503 1
= 19276 19278
= 19276 1
+ 5 6929
+ 1 19281
+ 619 128
+ 13503 6971
= 1 19284
= 19284 1
+ 19013 11488
+ 19015 18939
= 19288 1
+ 1 6929
+ 5 19290
spec 32 6929 13954
+ 512 11488
+ 5 19293
+ 656 18939
+ 17 19295
= 19296 25
= 19295 1
+ 1 6796
+ 5 1377
= 19300 8
spec 13810 127 13811
refl 19299
law 19303
subst 19301 6796 6929 19302 19304
+ 663 8
+ 5 4455
= 19306 19307
all 19308
spec 34 512 1758
spec 19309 1 19310
spec 3231 127 19311
subst 19298 19299 19290 19305 19312
refl 19294
law 19314
subst 19297 19293 19290 19313 19315
+ 19015 1
+ 17 3229
= 19317 19318
spec 6842 512 6843
spec 19319 11488 19320
subst 19289 19294 19291 19316 19321
subst 19289 19291 19282 19292 19322
+ 19013 128
+ 19015 6971
= 19325 19317
refl 19324
law 19327
subst 19326 128 11488 18608 19328
+ 1 6971
= 19284 19330
refl 19283
law 19332
subst 19331 619 19013 19117 19333
subst 19286 19324 19287 19329 19334
subst 19286 19287 19282 19323 19335
subst 19285 19283 19282 19336 19333
+ 6929 13
+ 142 656
+ 19339 13666
= 19340 1
+ 1 19013
+ 127 19342
+ 5 19015
+ 142 19344
= 19345 1
+ 127 19013
+ 1 19347
+ 142 19015
+ 5 19349
= 19350 8
+ 142 25
= 19352 6839
spec 3162 5 3163
spec 19353 512 19354
refl 19348
law 19356
subst 19351 19347 19281 19355 19357
spec 7011 19013 14098
subst 19346 19348 19282 19358 19359
+ 512 13
+ 127 19361
+ 656 13666
+ 142 19363
= 19364 143
= 19363 1
+ 1 619
+ 5 13503
= 19368 8
refl 19367
law 19370
subst 19369 619 19013 19117 19371
spec 3231 5 19311
subst 19366 19367 19342 19372 19373
refl 19362
law 19375
subst 19365 19361 19342 19374 19376
+ 19339 1
+ 142 3229
= 19378 19379
spec 3183 512 3184
spec 19380 13 19381
subst 19341 19362 19343 19377 19382
subst 19341 19343 19282 19360 19383
+ 6929 8
+ 19339 18
= 19386 19378
refl 19385
law 19388
subst 19387 8 13 13900 19389
+ 1 18
= 19276 19391
refl 19273
law 19393
subst 19392 6796 6929 19302 19394
subst 19280 19385 19338 19390 19395
subst 19280 19338 19282 19384 19396
subst 19280 19282 19283 19337 19397
subst 19279 128 17 19004 19398
subst 19277 619 142 18994 19399
mp 19274 19275 19400
intro 19401
mp 19272 1758 19402
intro 19403
gen 19404
mp 131 1758 19405
intro 19406
dne 19407
mp 19267 1758 19408
intro 19409
gen 19410
mp 146 1758 19411
intro 19412
dne 19413
intro 19414
intro 19415
gen 19416
gen 19417
gen 19418
gen 19419
mp 160 19262 19420
intro 19421
= 7009 17
spec 9141 8 1758
+ 512 18
= 19425 1
= 19425 13
= 1 11197
subst 19428 6971 127 1758 11323
refl 127
law 19430
subst 3315 127 6971 19429 19431
+ 1 18939
+ 11197 5
= 1 19434
= 19434 1
+ 11485 5
= 19437 1
+ 5 3240
spec 32 142 13954
+ 17 619
= 19441 25
spec 3172 1 3173
refl 7010
law 19444
subst 19442 143 3240 19443 19445
+ 11485 1
+ 17 2119
= 19447 19448
spec 6842 142 6843
spec 19449 1 19450
subst 19438 7010 19439 19446 19451
subst 19438 19439 19433 19440 19452
= 19434 13
spec 3172 5 3173
refl 7024
law 19456
subst 19454 6971 18939 19455 19457
subst 19436 18948 19433 19453 19458
subst 19435 7024 19433 19459 19457
+ 142 13
+ 512 13666
= 19462 1
+ 5 11197
= 19464 8
refl 19330
law 19466
subst 19465 6971 18939 19455 19467
spec 3232 1 3233
spec 3161 5 19469
subst 19463 19330 19433 19468 19470
= 19425 2119
refl 7009
law 19473
subst 19472 8 13 13900 19474
subst 19426 19461 19433 19471 19475
subst 19426 19433 7024 19460 19476
subst 19427 6971 127 19432 19477
subst 19426 128 17 19004 19478
mp 19423 19424 19479
intro 19480
mp 9143 1758 19481
intro 19482
gen 19483
mp 131 1758 19484
intro 19485
dne 19486
mp 2880 1758 19487
intro 19488
gen 19489
mp 131 1758 19490
intro 19491
dne 19492
intro 19493
intro 19494
gen 19495
gen 19496
gen 19497
mp 141 19422 19498
intro 19499
= 6893 1
spec 121 0 1758
= 2825 1
subst 19503 5 1 1758 6898
mp 19501 19502 19504
intro 19505
intro 19506
gen 19507
gen 19508
mp 126 19500 19509
intro 19510
= 6108 208
spec 115 51 1758
subst 1634 208 231 9554 18751
subst 6133 231 208 19514 9532
mp 19512 19513 19515
intro 19516
gen 19517
mp 118 19511 19518
intro 19519
spec 110 1 1758
spec 3 1 1758
mp 3 19521 19522
intro 19523
gen 19524
mp 113 19520 19525
intro 19526
= 8556 1
spec 105 0 1758
mp 19528 19529 9537
intro 19530
gen 19531
mp 108 19527 19532
intro 19533
* 1 0
= 19535 0
spec 100 0 1758
mul0 1
law 19538
mp 19536 19537 19539
intro 19540
gen 19541
mp 103 19534 19542
intro 19543
spec 95 1 1758
mp 56 19545 6985
intro 19546
gen 19547
mp 98 19544 19548
intro 19549
spec 90 51 1758
mp 53 19551 7083
intro 19552
gen 19553
mp 93 19550 19554
intro 19555
* 69 208
* 5 208
* 17 19558
= 19557 19559
imp 84 19560
all 19561
* 59 0
* 5 19535
= 19563 19564
ind 84
* 69 0
= 19567 1
* 5 0
= 10499 70
= 1 19569
refl 19535
law 19572
subst 19571 19535 0 19539 19573
refl 19569
law 19575
subst 19570 0 19535 19574 19576
= 1 10499
mul0 5
law 19579
subst 19578 19569 0 19580 19576
subst 6112 19569 19564 19577 19581
mul0 59
law 19583
subst 19568 0 19564 19582 19584
mp 19565 19566 19585
* 496 6
= 19587 1
+ 82 69
* 496 5
+ 19590 496
= 19591 1
+ 83 69
+ 16798 496
= 19594 1
+ 59 5
* 17 19596
+ 69 17
* 127 19598
= 19599 401
* 17 6
= 1 19601
mulS 5 1
law 19603
refl 19558
law 19605
subst 19602 19558 19596 19604 19606
refl 19597
law 19608
subst 19600 19596 19558 19607 19609
= 1 19599
+ 69 1
* 127 19612
+ 16798 401
= 19613 19614
spec 14509 59 14510
spec 19615 5 19616
subst 19611 19597 19593 19617 19609
subst 19595 19597 19559 19610 19618
= 19591 15950
refl 19589
law 19621
subst 19620 82 83 1758 19622
subst 19592 19593 19559 19619 19623
mulS 69 1
law 19625
subst 19588 19589 19559 19624 19626
intro 19627
gen 19628
mp 19562 19586 19629
gen 19630
gen 19631
mp 87 19556 19632
intro 19633
* 2875 5
= 19635 1
* 1 18
* 5 2875
= 19638 1
+ 6920 64
+ 6947 9000
= 19641 1
+ 70 64
+ 163 9000
= 19644 10462
spec 66 1 1758
spec 65 5 19646
refl 19643
law 19648
subst 19645 64 59 19647 19649
+ 1 9000
= 19641 19651
spec 65 17 19646
refl 19640
law 19654
subst 19652 6920 70 19653 19655
subst 19642 19643 77 19650 19656
spec 7074 5 7076
subst 19639 19640 77 19657 19658
* 2875 1
* 1 2875
= 19660 19661
spec 66 18 1758
spec 19662 1 19663
subst 19636 19637 77 19659 19664
gen 19665
gen 19666
gen 19667
mp 81 19634 19668
intro 19669
* 17 18775
* 17 208
+ 69 19672
= 19671 19673
imp 72 19674
all 19675
* 5 8556
+ 59 19569
= 19677 19678
ind 72
* 17 6893
= 19681 1
= 69 1
+ 59 0
+ 69 0
= 19685 19612
refl 19684
law 19687
subst 19686 0 19569 19581 19688
= 1 19685
add0 59
law 19691
subst 19690 19684 59 19692 19688
subst 19683 19684 19678 19689 19693
= 19681 70
refl 19677
law 19696
subst 19695 8556 1 9537 19697
subst 19682 59 19678 19694 19698
mp 19679 19680 19699
* 127 18789
= 19701 1
* 17 9
s 18
* 127 19704
= 19705 1
+ 68 17
* 127 18
+ 19708 127
= 19709 1
+ 71 17
+ 496 163
+ 19712 127
= 19713 1
+ 70 17
+ 69 19715
+ 163 127
+ 496 19717
= 19718 9074
* 127 6
= 1 19720
mulS 17 1
law 19722
refl 19672
law 19724
subst 19721 19672 19715 19723 19725
refl 19716
law 19727
subst 19719 19715 19672 19726 19728
+ 19712 1
+ 496 10462
= 19730 19731
+ 9083 5
+ 19733 1
+ 9083 8
= 19734 19735
all 19736
spec 23 69 1758
spec 19737 70 19738
spec 19732 17 19739
subst 19714 19716 19673 19729 19740
= 19709 11488
refl 19707
law 19743
subst 19742 68 71 1758 19744
subst 19710 19711 19673 19741 19745
mulS 17 8
law 19747
subst 19706 19707 19673 19746 19748
= 19701 401
addS 5 1
law 19751
refl 19671
law 19753
subst 19750 18775 9 19752 19754
subst 19702 19703 19673 19749 19755
intro 19756
gen 19757
mp 19676 19700 19758
gen 19759
gen 19760
mp 75 19670 19761
intro 19762
= 19558 17564
imp 65 19764
all 19765
= 19535 48
ind 65
= 19569 1
subst 10535 48 0 10533 10537
subst 19769 0 48 19770 19539
mp 19767 19768 19771
= 19601 1
= 19598 1
+ 64 5
= 1 10866
spec 62 1 1758
spec 61 5 19777
refl 17564
law 19779
subst 19776 17564 19775 19778 19780
= 19598 42
refl 19596
law 19783
subst 19782 59 64 1758 19784
subst 19774 19775 17564 19781 19785
subst 19773 19596 17564 19786 19604
intro 19787
gen 19788
mp 19766 19772 19789
gen 19790
mp 67 19763 19791
intro 19792
* 6 208
+ 19558 208
= 19794 19795
imp 61 19796
all 19797
+ 19535 0
= 17684 19799
ind 61
= 17688 1
+ 19569 0
= 1 19803
add0 19535
law 19805
refl 19799
law 19807
subst 19804 19799 19535 19806 19808
subst 6112 19535 19799 19809 19574
subst 19802 0 19799 19810 17692
mp 19800 19801 19811
* 183 6
= 19813 1
+ 349 183
= 19815 1
+ 60 6
+ 69 5
+ 19818 183
= 19819 1
+ 60 5
s 19821
+ 19818 17
s 19823
= 19824 1
+ 19596 1
s 19826
+ 19598 5
s 19828
= 19829 1
+ 19596 208
+ 19598 6
= 19832 18777
refl 19831
law 19834
subst 19833 19596 19558 19607 19835
= 1 19832
addS 19596 1
law 19838
subst 19837 19831 19827 19839 19835
subst 19830 19831 19795 19836 19840
= 19824 208
+ 19818 1
+ 19612 5
= 19843 19844
+ 589 1
+ 9074 5
= 19846 19847
all 19848
spec 29 59 1758
spec 19849 1 19850
spec 19845 5 19851
refl 19822
law 19853
subst 19842 19821 19826 19852 19854
subst 19825 19827 19795 19841 19855
addS 60 5
law 19857
subst 19820 19822 19795 19856 19858
= 19815 18781
subst 19860 58 60 1758 17805
subst 19816 19817 19795 19859 19861
mulS 6 1
law 19863
subst 19814 17803 19795 19862 19864
intro 19865
gen 19866
mp 19798 19812 19867
gen 19868
mp 63 19793 19869
intro 19870
* 51 208
= 19872 208
imp 56 19873
all 19874
= 18450 0
ind 56
mp 19876 19877 18528
* 51 6
= 19879 1
+ 55 51
+ 232 51
= 19882 1
+ 55 0
s 19884
+ 232 0
s 19886
= 19887 1
subst 9547 55 1 1758 9549
= 19887 208
add0 55
law 19891
refl 19885
law 19893
subst 19890 19884 55 19892 19894
subst 19888 9522 208 19889 19895
addS 55 0
law 19897
subst 19883 19885 208 19896 19898
mulS 51 1
law 19900
subst 19880 19881 208 19899 19901
intro 19902
gen 19903
mp 19875 19878 19904
mp 57 19871 19905
intro 19906
= 7065 1
+ 19535 1
+ 19569 5
= 19910 1
= 19910 13
refl 19909
law 19913
subst 19912 19535 0 19539 19914
subst 19911 2 1 19522 19915
mulS 1 0
law 19917
subst 19908 19909 1 19916 19918
gen 19919
mp 54 19907 19920
intro 19921
* 0 208
= 19923 0
imp 49 19924
all 19925
= 1029 0
ind 49
mp 19927 19928 10310
* 0 6
= 19930 1
+ 48 0
+ 10534 0
= 19933 1
add0 48
law 19935
subst 19934 48 0 1758 19936
mulS 0 1
law 19938
subst 19931 19932 0 19937 19939
intro 19940
gen 19941
mp 19926 19929 19942
mp 50 19922 19943
intro 19944
= 128 25
imp 19946 4024
= 143 8
= 142 5
imp 19948 19949
all 19950
spec 40 17 1758
spec 19951 5 19952
spec 19947 1 19953
= 150 1
= 6813 1
spec 14 5 9531
subst 19956 13 8 19957 1758
subst 19955 42 8 19958 18864
mp 36 19954 19959
intro 19960
gen 19961
gen 19962
gen 19963
mp 47 19945 19964
intro 19965
+ 17 208
= 19967 18775
imp 19968 37
imp 38 19969
all 19970
= 6893 8556
imp 19972 119
ind 38
subst 19503 8556 1 9537 1758
subst 2764 6893 1 19975 18794
intro 19976
mp 19973 19974 19977
= 18829 9
inj 25 8
law 19980
= 6809 1
subst 19982 18775 9 19752 1758
= 1 6809
addS 17 1
law 19985
refl 19967
law 19987
subst 19984 19967 18829 19986 19988
subst 18831 19967 9 19983 19989
mp 19979 19981 19990
mp 36 1758 19991
intro 19992
intro 19993
gen 19994
mp 19971 19978 19995
gen 19996
gen 19997
mp 41 19966 19998
intro 19999
+ 127 18
= 20001 1
+ 2875 5
= 20003 1
+ 13666 1
+ 7562 1
= 20006 14360
spec 6842 17 6843
spec 20007 1 20008
= 20003 13
spec 11489 5 11490
refl 19
law 20012
subst 20010 18 13666 20011 20013
subst 20004 20005 31 20009 20014
= 1 20003
+ 2875 1
= 20017 14359
spec 7026 5 7027
spec 20018 1 20019
subst 20016 19 20 20020 20013
subst 20002 19 31 20015 20021
gen 20022
gen 20023
gen 20024
mp 35 20000 20025
intro 20026
+ 17 13
+ 150 17
= 1 20029
spec 7026 1 7027
spec 6841 5 20031
refl 26
law 20033
subst 20030 26 20028 20032 20034
= 20001 128
refl 20
law 20037
subst 20036 8 13 13900 20038
subst 20002 20028 26 20035 20039
subst 20004 20 26 20040 20020
gen 20041
gen 20042
gen 20043
mp 30 20027 20044
intro 20045
+ 18 208
+ 17 18775
= 20047 20048
imp 21 20049
all 20050
+ 8 0
+ 5 8556
= 20052 20053
ind 21
+ 18 0
= 20056 1
= 18 25
= 1 6893
refl 8556
law 20060
subst 20059 8556 1 9537 20061
refl 8
law 20063
subst 20058 1 8556 20062 20064
add0 8
law 20066
subst 20057 8 20053 20065 20067
mp 20054 20055 20068
+ 2875 6
= 20070 1
s 19
s 20003
= 20073 1
s 20
s 20001
= 20076 1
+ 17 9
+ 127 19704
= 20079 128
= 1 18789
subst 20081 18775 9 19752 18802
refl 20078
law 20083
subst 20080 9 18775 20082 20084
= 1 20079
addS 17 8
law 20087
subst 20086 20078 20075 20088 20084
subst 20077 20078 20048 20085 20089
= 20073 208
refl 20072
law 20092
subst 20091 19 20 1758 20093
subst 20074 20075 20048 20090 20094
addS 18 1
law 20096
subst 20071 20072 20048 20095 20097
intro 20098
gen 20099
mp 20051 20069 20100
gen 20101
gen 20102
mp 24 20046 20103
intro 20104
= 18775 16136
imp 14 20106
all 20107
= 8556 2
ind 14
= 1 7506
refl 2
law 20112
subst 20111 2 1 19522 20113
subst 19501 1 2 20114 9537
mp 20109 20110 20115
= 19704 1
s 13
= 1 16139
spec 11 1 1758
spec 10 5 20120
subst 20119 16136 20118 20121 16167
= 19704 208
refl 9
law 20124
subst 20123 8 13 1758 20125
subst 20117 20118 16136 20122 20126
subst 18790 9 16136 20127 19752
intro 20128
gen 20129
mp 20108 20116 20130
gen 20131
mp 16 20105 20132
intro 20133
+ 6 208
s 18775
= 20135 20136
imp 10 20137
all 20138
+ 208 0
= 20140 9534
ind 10
+ 6 0
= 20143 1
subst 18728 1 8556 20062 18751
add0 208
law 20146
subst 20144 208 9534 20145 20147
mp 20141 20142 20148
+ 183 6
= 20150 1
s 7
s 16142
= 20153 1
s 9
s 19704
= 20156 208
refl 20155
law 20158
subst 20157 9 18775 20082 20159
= 20153 208
refl 20152
law 20162
subst 20161 7 9 1758 20163
subst 20154 20155 20136 20160 20164
addS 6 1
law 20166
subst 20151 20152 20136 20165 20167
intro 20168
gen 20169
mp 20139 20149 20170
gen 20171
mp 12 20134 20172
intro 20173
+ 0 208
= 20175 208
imp 3 20176
all 20177
= 10305 0
ind 3
mp 20179 20180 10307
+ 0 6
= 20182 1
s 2
s 7506
= 20185 208
refl 20184
law 20187
subst 20186 2 1 1758 20188
addS 0 1
law 20190
subst 20183 20184 208 20189 20191
intro 20192
gen 20193
mp 20178 20181 20194
mp 4 20174 20195"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 14
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 14 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 2 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n0))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (n2 = n0))))) :=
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
