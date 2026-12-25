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
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
* 10 3
s 12
= 11 13
imp 14 5
all 15
imp 16 5
* 1 13
+ 18 9
= 0 19
imp 20 5
all 21
imp 22 5
imp 23 5
imp 17 24
imp 25 5
s 0
+ 27 1
v n8
= 28 29
imp 30 5
all 31
imp 32 5
s 3
+ 34 1
v n3
* 27 36
s 37
= 35 38
imp 39 5
all 40
imp 41 5
v n4
* 1 38
+ 44 3
= 43 45
imp 46 5
all 47
imp 48 5
imp 49 5
imp 42 50
imp 51 5
s 10
+ 53 1
= 54 0
imp 55 5
all 56
imp 57 5
* 3 1
= 59 36
imp 60 5
all 61
imp 62 5
= 1 10
imp 64 5
= 1 0
imp 65 66
imp 63 67
all 68
imp 69 5
imp 58 70
imp 71 5
s 34
+ 73 1
s 27
* 75 36
s 76
= 74 77
imp 78 5
all 79
imp 80 5
* 1 77
+ 82 34
= 43 83
imp 84 5
all 85
imp 86 5
imp 87 5
imp 81 88
imp 89 5
imp 72 90
imp 72 5
= 35 77
imp 93 5
all 94
imp 95 5
+ 82 3
= 43 97
imp 98 5
all 99
imp 100 5
imp 101 5
imp 96 102
imp 103 5
imp 92 104
imp 105 5
imp 91 106
imp 107 5
imp 52 108
imp 33 109
all 110
all 111
s 43
+ 113 1
v n6
s 115
* 116 3
s 117
= 114 118
imp 119 5
all 120
imp 121 5
* 1 118
+ 123 43
= 0 124
imp 125 5
all 126
imp 127 5
imp 128 5
imp 122 129
imp 130 5
imp 131 5
imp 112 132
imp 133 5
imp 134 5
imp 26 135
imp 136 5
imp 137 5
all 138
imp 139 5
imp 140 5
all 141
imp 142 5
v n7
= 28 144
imp 145 5
all 146
imp 147 5
imp 148 109
all 149
all 150
s 36
+ 152 1
v n5
s 154
* 155 3
s 156
= 153 157
imp 158 5
all 159
imp 160 5
* 1 157
+ 162 36
= 0 163
imp 164 5
all 165
imp 166 5
imp 167 5
imp 161 168
imp 169 5
imp 170 5
imp 151 171
imp 172 5
imp 173 5
imp 26 174
imp 175 5
imp 176 5
all 177
imp 178 5
imp 179 5
all 180
imp 181 5
imp 182 8
imp 143 183
all 184
all 185
imp 8 186
all 187
all 188"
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
+ 127 17
+ 133 1
+ 112 5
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
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
= 169 0
imp 357 89
all 358
imp 359 89
s 51
+ 361 1
= 362 17
imp 363 89
all 364
imp 365 89
= 59 112
imp 367 89
all 368
imp 369 89
= 1 51
imp 371 89
= 1 17
imp 372 373
imp 370 374
all 375
imp 376 89
imp 366 377
imp 378 89
s 6
+ 380 1
s 168
* 382 112
s 383
= 381 384
imp 385 89
all 386
imp 387 89
* 1 384
+ 389 6
= 127 390
imp 391 89
all 392
imp 393 89
imp 394 89
imp 388 395
imp 396 89
imp 379 397
imp 379 89
= 7 384
imp 400 89
all 401
imp 402 89
+ 389 5
= 127 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 403 409
imp 410 89
imp 399 411
imp 412 89
imp 398 413
imp 414 89
imp 292 415
imp 360 416
all 417
all 418
+ 246 1
= 420 343
imp 421 89
all 422
imp 423 89
+ 348 112
= 17 425
imp 426 89
all 427
imp 428 89
imp 429 89
imp 424 430
imp 431 89
imp 432 89
imp 419 433
imp 434 89
imp 435 89
imp 356 436
imp 437 89
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 191
all 445
= 341 6
imp 447 89
all 448
imp 449 89
all 450
= 264 17
imp 452 89
all 453
imp 454 89
imp 455 89
imp 263 456
imp 457 89
imp 458 89
all 459
imp 460 89
all 461
all 462
imp 301 292
all 464
all 465
all 466
all 467
imp 292 89
all 469
imp 470 89
all 471
all 472
all 473
v n6
s 475
= 169 476
imp 477 89
all 478
imp 479 89
imp 480 416
all 481
all 482
s 223
* 484 5
s 485
= 420 486
imp 487 89
all 488
imp 489 89
* 1 486
+ 491 112
= 17 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
imp 499 89
imp 483 500
imp 501 89
imp 502 89
imp 356 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 508 89
all 509
imp 510 89
v n7
= 169 512
imp 513 89
all 514
imp 515 89
imp 516 416
all 517
all 518
* 226 5
s 520
= 420 521
imp 522 89
all 523
imp 524 89
* 1 521
+ 526 112
= 17 527
imp 528 89
all 529
imp 530 89
imp 531 89
imp 525 532
imp 533 89
imp 534 89
imp 519 535
imp 536 89
imp 537 89
imp 356 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 543 89
all 544
imp 545 89
= 362 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
= 1 112
imp 372 555
imp 554 556
all 557
imp 558 89
imp 550 559
imp 560 89
imp 561 194
imp 561 89
imp 563 104
imp 564 89
imp 562 565
imp 566 89
imp 567 89
imp 546 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 511 573
all 574
all 575
= 224 521
imp 577 89
all 578
imp 579 89
+ 526 127
= 17 581
imp 582 89
all 583
imp 584 89
imp 585 89
imp 580 586
imp 587 89
imp 588 89
imp 519 589
imp 590 89
imp 591 89
imp 356 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 597 89
all 598
imp 599 89
imp 546 104
imp 600 601
all 602
all 603
all 604
imp 356 89
imp 419 606
imp 607 89
imp 608 89
imp 356 609
imp 610 89
imp 611 89
all 612
imp 613 89
imp 614 89
all 615
imp 616 89
= 341 17
imp 618 89
all 619
imp 620 89
= 341 5
imp 622 89
all 623
imp 624 89
= 341 69
imp 626 89
all 627
imp 628 89
imp 625 629
imp 621 630
all 631
all 632
* 112 1
= 634 17
imp 635 89
all 636
imp 637 89
= 634 69
imp 639 89
all 640
imp 641 89
imp 638 642
all 643
all 644
all 645
imp 173 108
all 647
all 648
= 25 69
imp 650 89
all 651
imp 652 89
imp 625 653
all 654
all 655
= 8 112
imp 657 89
all 658
imp 659 89
= 59 17
imp 661 89
all 662
imp 663 89
imp 660 664
imp 625 665
all 666
imp 121 89
imp 667 668
imp 669 89
imp 670 89
imp 625 671
imp 672 89
imp 673 89
all 674
imp 675 89
all 676
all 677
imp 625 197
all 679
* 5 5
* 5 681
s 682
= 58 683
imp 684 89
all 685
imp 686 89
imp 625 687
all 688
* 112 17
* 690 59
* 148 70
= 691 692
all 693
all 694
all 695
all 696
= 341 127
imp 698 89
all 699
imp 700 89
= 8 127
imp 702 89
all 703
imp 704 89
= 59 225
imp 706 89
all 707
imp 708 89
imp 705 709
imp 625 710
all 711
= 25 112
imp 713 89
all 714
imp 715 89
* 168 225
s 717
* 718 5
* 246 225
s 720
* 721 1
s 722
= 719 723
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 219 730
imp 716 731
imp 712 732
imp 701 733
all 734
all 735
all 736
all 737
s 70
* 5 739
+ 740 1
* 17 741
s 742
s 69
* 744 739
= 743 745
all 746
all 747
all 748
imp 204 370
imp 625 750
all 751
= 7 112
imp 753 89
all 754
imp 755 89
* 6 127
s 757
* 758 1
* 308 17
s 760
= 759 761
imp 762 89
all 763
imp 764 89
imp 756 765
all 766
imp 767 89
all 768
imp 769 89
imp 752 770
imp 621 771
all 772
all 773
s 251
+ 690 5
* 775 776
+ 17 777
* 1 776
+ 779 17
* 780 246
+ 781 5
= 778 782
all 783
all 784
all 785
all 786
* 308 1
= 788 5
imp 789 89
all 790
imp 791 89
+ 225 5
= 793 314
imp 794 89
all 795
imp 796 89
imp 797 89
imp 312 798
imp 799 89
imp 792 800
imp 321 801
all 802
all 803
all 804
all 805
all 806
= 341 112
imp 808 89
all 809
imp 810 89
imp 660 554
imp 625 812
all 813
= 5 314
imp 815 89
all 816
imp 817 89
imp 818 89
imp 312 819
imp 820 89
= 169 225
imp 822 89
all 823
imp 824 89
* 168 475
s 826
= 7 827
imp 828 89
all 829
imp 830 89
* 1 827
+ 832 5
= 512 833
imp 834 89
all 835
imp 836 89
imp 837 89
imp 831 838
imp 839 89
= 112 833
imp 841 89
all 842
imp 843 89
imp 844 89
imp 831 845
imp 846 89
imp 840 847
imp 825 848
all 849
all 850
imp 851 89
imp 821 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 660 857
imp 814 858
imp 811 859
all 860
all 861
all 862
all 863
imp 292 705
all 865
all 866
all 867
all 868
= 128 5
imp 870 89
all 871
imp 872 89
* 168 127
s 874
= 7 875
imp 876 89
all 877
imp 878 89
* 1 875
+ 880 5
= 112 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 879 886
imp 887 89
imp 840 888
imp 825 889
all 890
all 891
imp 892 89
all 893
imp 894 89
imp 873 895
imp 667 896
imp 625 897
all 898
all 899
all 900
all 901
s 231
= 420 903
imp 904 89
all 905
imp 906 89
* 1 903
+ 908 112
= 17 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 907 914
imp 915 89
= 169 475
imp 917 89
all 918
imp 919 89
* 168 512
s 921
= 7 922
imp 923 89
all 924
imp 925 89
v n8
* 1 922
+ 928 5
= 927 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 926 934
imp 935 89
imp 936 292
imp 920 937
all 938
all 939
imp 940 89
imp 916 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 89
all 947
imp 948 89
all 949
all 950
all 951
all 952
* 168 927
s 954
= 7 955
imp 956 89
all 957
imp 958 89
v n9
* 1 955
+ 961 5
= 960 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 959 967
imp 968 89
imp 969 840
imp 825 970
all 971
all 972
= 169 112
imp 974 89
all 975
imp 976 89
= 225 881
imp 978 89
all 979
imp 980 89
imp 981 89
imp 879 982
imp 983 89
imp 984 840
imp 977 985
imp 973 986
all 987
all 988
all 989
all 990
all 991
all 992
all 993
imp 920 416
all 995
all 996
imp 916 89
imp 997 998
imp 999 89
imp 1000 89
imp 356 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 399 511
imp 1009 1010
all 1011
all 1012
s 246
+ 1014 1
= 1015 486
imp 1016 89
all 1017
imp 1018 89
+ 491 246
= 17 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
imp 1027 89
imp 483 1028
imp 1029 89
imp 1030 89
imp 356 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 379 1039
imp 1009 1040
all 1041
all 1042
imp 1009 89
all 1044
imp 1045 89
all 1046
s 512
= 169 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 416
all 1053
all 1054
s 226
* 1056 5
s 1057
= 420 1058
imp 1059 89
all 1060
imp 1061 89
* 1 1058
+ 1063 112
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1062 1069
imp 1070 89
imp 1071 89
imp 1055 1072
imp 1073 89
imp 1074 89
imp 356 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
= 1 6
imp 561 1084
= 1 5
imp 563 1086
imp 1087 89
imp 1085 1088
imp 1089 89
imp 1083 1090
imp 600 1091
all 1092
all 1093
all 1094
imp 1083 108
imp 600 1096
all 1097
all 1098
all 1099
= 169 927
imp 1101 89
all 1102
imp 1103 89
imp 1104 416
all 1105
all 1106
* 476 5
s 1108
= 224 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 127
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
imp 1122 89
imp 1107 1123
imp 1124 89
imp 1125 89
imp 356 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
+ 927 512
= 169 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 416
all 1140
all 1141
+ 475 225
s 1143
* 1144 5
s 1145
= 420 1146
imp 1147 89
all 1148
imp 1149 89
* 1 1146
+ 1151 112
= 17 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1150 1157
imp 1158 89
imp 1159 89
imp 1142 1160
imp 1161 89
imp 1162 89
imp 356 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 108
imp 1134 1172
all 1173
all 1174
all 1175
all 1176
hyp
+ 960 225
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 416
all 1184
all 1185
+ 512 112
s 1187
* 1188 5
s 1189
= 224 1190
imp 1191 89
all 1192
imp 1193 89
* 1 1190
+ 1195 127
= 17 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1194 1201
imp 1202 89
imp 1203 89
imp 1186 1204
imp 1205 89
imp 1206 89
imp 356 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
= 169 960
imp 1216 89
all 1217
imp 1218 89
imp 1219 416
all 1220
all 1221
+ 226 1
* 1048 5
s 1224
= 1223 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 225
= 17 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
imp 1238 89
imp 1222 1239
imp 1240 89
imp 1241 89
imp 356 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
v n10
= 169 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 416
all 1256
all 1257
+ 476 1
s 927
* 1260 5
s 1261
= 1259 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 475
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
imp 1275 89
imp 1258 1276
imp 1277 89
imp 1278 89
imp 356 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
+ 1251 475
= 169 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 416
all 1293
all 1294
+ 927 127
s 1296
* 1297 5
s 1298
= 420 1299
imp 1300 89
all 1301
imp 1302 89
* 1 1299
+ 1304 112
= 17 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1303 1310
imp 1311 89
imp 1312 89
imp 1295 1313
imp 1314 89
imp 1315 89
imp 356 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 873
imp 1287 1325
v n11
= 169 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 416
all 1332
all 1333
s 960
* 1335 5
s 1336
= 224 1337
imp 1338 89
all 1339
imp 1340 89
* 1 1337
+ 1342 127
= 17 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1341 1348
imp 1349 89
imp 1350 89
imp 1334 1351
imp 1352 89
imp 1353 89
imp 356 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
+ 1327 512
= 169 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 416
all 1368
all 1369
s 1179
* 1371 5
s 1372
= 420 1373
imp 1374 89
all 1375
imp 1376 89
* 1 1373
+ 1378 112
= 17 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1377 1384
imp 1385 89
imp 1386 89
imp 1370 1387
imp 1388 89
imp 1389 89
imp 356 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 108
imp 1362 1399
all 1400
v n12
= 169 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 416
all 1407
all 1408
s 1251
* 1410 5
s 1411
= 224 1412
imp 1413 89
all 1414
imp 1415 89
* 1 1412
+ 1417 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1416 1423
imp 1424 89
imp 1425 89
imp 1409 1426
imp 1427 89
imp 1428 89
imp 356 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
+ 1402 512
= 169 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 416
all 1443
all 1444
+ 1251 225
s 1446
* 1447 5
s 1448
= 420 1449
imp 1450 89
all 1451
imp 1452 89
* 1 1449
+ 1454 112
= 17 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1453 1460
imp 1461 89
imp 1462 89
imp 1445 1463
imp 1464 89
imp 1465 89
imp 356 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 108
imp 1437 1475
all 1476
all 1477
spec 1176 127 1178
spec 1478 1 1479
spec 1401 17 1480
spec 1326 5 1481
mp 1250 1482 1178
imp 825 416
all 1484
all 1485
* 246 5
s 1487
= 1223 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 225
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1486 1502
imp 1503 89
imp 1504 89
imp 356 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 1 793
refl 128
law 1515
subst 1514 128 112 1178 1516
subst 1513 112 128 1517 1178
mp 1215 1483 1518
mp 117 1178 1519
intro 1520
gen 1521
mp 131 1178 1522
intro 1523
dne 1524
intro 1525
intro 1526
gen 1527
gen 1528
intro 1529
gen 1530
gen 1531
intro 1532
+ 927 1048
= 169 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 416
all 1539
all 1540
+ 475 226
s 1542
* 1543 5
s 1544
= 420 1545
imp 1546 89
all 1547
imp 1548 89
* 1 1545
+ 1550 112
= 17 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1549 1556
imp 1557 89
imp 1558 89
imp 1541 1559
imp 1560 89
imp 1561 89
imp 356 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 108
imp 1134 1571
all 1572
all 1573
imp 1175 1574
all 1575
+ 512 0
= 169 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 416
all 1582
all 1583
+ 225 0
s 1585
* 1586 5
s 1587
= 420 1588
imp 1589 89
all 1590
imp 1591 89
* 1 1588
+ 1593 112
= 17 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1592 1599
imp 1600 89
imp 1601 89
imp 1584 1602
imp 1603 89
imp 1604 89
imp 356 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 108
imp 600 1614
all 1615
all 1616
ind 1175
= 17 1
imp 1619 121
spec 110 5 1178
spec 1620 1 1621
= 1223 1109
imp 1623 89
all 1624
imp 1625 89
+ 1114 225
= 17 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1626 1632
imp 1633 89
imp 1634 89
imp 1107 1635
imp 1636 89
imp 1637 89
imp 356 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
= 420 1109
imp 1647 89
all 1648
imp 1649 89
+ 1114 112
= 17 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1650 1656
imp 1657 89
imp 1658 89
imp 1107 1659
imp 1660 89
imp 1661 89
imp 356 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 1619
imp 1646 1671
= 224 1225
imp 1673 89
all 1674
imp 1675 89
+ 1230 127
= 17 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 1684 89
imp 1222 1685
imp 1686 89
imp 1687 89
imp 356 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
= 420 1225
imp 1697 89
all 1698
imp 1699 89
+ 1230 112
= 17 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1700 1706
imp 1707 89
imp 1708 89
imp 1222 1709
imp 1710 89
imp 1711 89
imp 356 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 104
imp 1696 1721
all 1722
spec 604 17 1178
spec 1723 5 1724
spec 1672 1 1725
mp 600 1726 1178
= 224 1488
imp 1728 89
all 1729
imp 1730 89
+ 1493 127
= 17 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1731 1737
imp 1738 89
imp 1739 89
imp 1486 1740
imp 1741 89
imp 1742 89
imp 356 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
+ 17 0
add0 17
law 1753
subst 1751 1752 17 1754 1178
mp 546 1727 1755
mp 104 1622 1756
intro 1757
intro 1758
gen 1759
gen 1760
mp 1617 1618 1761
+ 960 927
= 169 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 416
all 1768
all 1769
+ 512 475
s 1771
* 1772 5
s 1773
= 420 1774
imp 1775 89
all 1776
imp 1777 89
* 1 1774
+ 1779 112
= 17 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1778 1785
imp 1786 89
imp 1787 89
imp 1770 1788
imp 1789 89
imp 1790 89
imp 356 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
+ 112 17
spec 1046 1802 1178
= 128 17
imp 1804 89
all 1805
imp 1806 89
imp 108 873
imp 1807 1808
+ 225 1
= 1810 17
imp 1811 89
all 1812
imp 1813 89
= 1810 5
imp 1815 89
all 1816
imp 1817 89
imp 108 1818
imp 1814 1819
all 1820
spec 125 17 1178
spec 1821 1 1822
spec 1809 5 1823
+ 1251 960
= 169 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 416
all 1830
all 1831
s 1135
* 1833 5
s 1834
= 420 1835
imp 1836 89
all 1837
imp 1838 89
* 1 1835
+ 1840 112
= 17 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1839 1846
imp 1847 89
imp 1848 89
imp 1832 1849
imp 1850 89
imp 1851 89
imp 356 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 873
imp 1287 1861
+ 1327 1251
= 169 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 416
all 1868
all 1869
s 1763
* 1871 5
s 1872
= 420 1873
imp 1874 89
all 1875
imp 1876 89
* 1 1873
+ 1878 112
= 17 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1877 1884
imp 1885 89
imp 1886 89
imp 1870 1887
imp 1888 89
imp 1889 89
imp 356 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 108
imp 1362 1899
all 1900
spec 1901 17 1178
spec 1862 1 1902
mp 1250 1903 1178
mp 1799 1904 1178
mp 121 1824 1905
= 169 1871
imp 1907 89
all 1908
imp 1909 89
imp 1910 416
all 1911
all 1912
s 1772
* 1914 5
s 1915
= 224 1916
imp 1917 89
all 1918
imp 1919 89
* 1 1916
+ 1921 127
= 17 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
imp 1929 89
imp 1913 1930
imp 1931 89
imp 1932 89
imp 356 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
= 224 1835
imp 1942 89
all 1943
imp 1944 89
+ 1840 127
= 17 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1945 1951
imp 1952 89
imp 1953 89
imp 1832 1954
imp 1955 89
imp 1956 89
imp 356 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
s 1825
= 169 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 416
all 1971
all 1972
s 1833
* 1974 5
s 1975
= 420 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 112
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1973 1990
imp 1991 89
imp 1992 89
imp 356 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 108
imp 1965 2002
= 224 1873
imp 2004 89
all 2005
imp 2006 89
+ 1878 127
= 17 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2007 2013
imp 2014 89
imp 2015 89
imp 1870 2016
imp 2017 89
imp 2018 89
imp 356 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
s 1863
= 169 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 416
all 2033
all 2034
s 1871
* 2036 5
s 2037
= 420 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 112
= 17 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
imp 2051 89
imp 2035 2052
imp 2053 89
imp 2054 89
imp 356 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 108
imp 2027 2064
all 2065
+ 127 112
spec 1099 2067 1178
spec 2066 1 2068
spec 2003 5 2069
mp 1799 2070 1178
+ 127 246
s 2067
+ 225 223
= 2074 1
+ 112 127
+ 51 2076
+ 225 127
s 2078
= 1 2079
= 2079 1
+ 2076 51
+ 127 225
+ 2083 51
= 2084 1
+ 51 127
+ 112 2086
+ 127 341
+ 51 128
= 2088 2089
+ 225 8
+ 5 1810
= 2091 2092
all 2093
spec 34 112 1178
spec 2094 51 2095
spec 2090 127 2096
+ 127 51
+ 112 2098
+ 225 51
+ 127 2100
= 2101 128
+ 1 225
= 1810 2103
spec 15 127 1178
spec 2104 51 2105
refl 2099
law 2107
subst 2102 2098 2086 2106 2108
+ 2083 1
+ 127 1810
= 2110 2111
+ 793 1
= 2113 2091
all 2114
spec 23 112 1178
spec 2115 127 2116
spec 2112 51 2117
subst 2085 2099 2087 2109 2118
subst 2085 2087 2077 2097 2119
s 2076
= 1 2084
+ 2076 0
s 2123
+ 2083 0
s 2125
= 2126 193
add0 2076
law 2128
refl 2124
law 2130
subst 2127 2123 2076 2129 2131
addS 2076 0
law 2133
subst 2085 2124 2121 2132 2134
refl 2082
law 2136
subst 2122 2082 2121 2135 2137
= 2079 193
spec 2104 112 2105
refl 2073
law 2141
subst 2139 2067 2076 2140 2142
subst 2081 2121 2082 2138 2143
subst 2081 2082 2077 2120 2144
subst 2080 2073 2077 2145 2142
+ 51 112
+ 127 2147
+ 225 2086
= 2149 1
+ 51 2067
+ 51 2078
= 2152 341
refl 2151
law 2154
subst 2153 2067 2076 2140 2155
+ 225 341
+ 51 1810
= 2157 2158
+ 475 8
+ 475 1
+ 5 2161
= 2160 2162
all 2163
spec 34 127 1178
spec 2164 51 2165
spec 2159 112 2166
subst 2150 2151 2077 2156 2167
= 2074 1810
= 223 1
+ 112 51
+ 1 127
= 128 2172
spec 15 112 1178
spec 2173 51 2174
= 1 2098
= 2098 1
+ 112 0
s 2178
+ 127 0
s 2180
= 2181 193
add0 112
law 2183
refl 2179
law 2185
subst 2182 2178 112 2184 2186
addS 112 0
law 2188
subst 2177 2179 246 2187 2189
refl 2171
law 2191
subst 2176 2171 246 2190 2192
subst 2170 2171 2147 2175 2193
refl 2072
law 2195
subst 2169 246 2147 2194 2196
subst 2075 2148 2077 2168 2197
subst 2075 2077 2073 2146 2198
subst 1513 2072 2073 2199 1178
mp 1941 2071 2200
mp 204 1906 2201
mp 117 1178 2202
intro 2203
gen 2204
mp 1801 1803 2205
intro 2206
dne 2207
intro 2208
intro 2209
gen 2210
gen 2211
intro 2212
gen 2213
mp 1576 1762 2214
gen 2215
mp 1177 1533 2216
intro 2217
= 169 1260
imp 2219 89
all 2220
imp 2221 89
imp 2222 416
all 2223
all 2224
s 476
* 2226 5
s 2227
= 420 2228
imp 2229 89
all 2230
imp 2231 89
* 1 2228
+ 2233 112
= 17 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
imp 2241 89
imp 2225 2242
imp 2243 89
imp 2244 89
imp 356 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
= 362 127
imp 2254 89
all 2255
imp 2256 89
= 1 127
imp 372 2258
imp 709 2259
all 2260
imp 2261 89
imp 2257 2262
imp 2263 89
= 1 168
imp 2264 2265
imp 2264 89
imp 2267 373
imp 2268 89
imp 2266 2269
imp 2270 89
imp 2253 2271
imp 1646 2272
= 169 1335
imp 2274 89
all 2275
imp 2276 89
imp 2277 416
all 2278
all 2279
s 1048
* 2281 5
s 2282
= 420 2283
imp 2284 89
all 2285
imp 2286 89
* 1 2283
+ 2288 112
= 17 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2287 2294
imp 2295 89
imp 2296 89
imp 2280 2297
imp 2298 89
imp 2299 89
imp 356 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
= 362 225
imp 2309 89
all 2310
imp 2311 89
= 59 475
imp 2313 89
all 2314
imp 2315 89
= 1 225
imp 372 2317
imp 2316 2318
all 2319
imp 2320 89
imp 2312 2321
imp 2322 89
imp 2323 1084
imp 2323 89
imp 2325 1086
imp 2326 89
imp 2324 2327
imp 2328 89
imp 2308 2329
imp 1696 2330
all 2331
spec 1094 17 1178
spec 2332 5 2333
spec 2273 1 2334
mp 600 2335 1178
mp 1083 2336 1178
mp 1087 1178 1178
intro 2338
intro 2339
mp 1089 2337 2340
intro 2341
dne 2342
mp 563 2343 1178
refl 1
law 2345
subst 1086 1 5 2344 2346
mp 104 1622 2347
mp 108 1178 2348
intro 2349
= 25 168
imp 2351 89
all 2352
imp 2353 89
= 113 246
imp 2355 89
all 2356
imp 2357 89
= 420 5
imp 2359 89
all 2360
imp 2361 89
imp 2362 121
imp 2358 2363
all 1809
spec 125 5 1178
spec 2365 6 2366
spec 2364 1 2367
spec 102 5 1178
mp 2354 2368 2369
= 6 1
= 168 1
imp 2372 2362
spec 110 6 1178
spec 2373 1 2374
mp 1085 1178 1178
intro 2376
intro 2377
mp 1089 2337 2378
intro 2379
dne 2380
mp 561 2381 1178
subst 1086 1 6 2382 2346
mp 2371 2375 2383
mp 186 2370 2384
mp 108 1178 2385
intro 2386
mp 563 2350 2387
intro 2388
dne 2389
intro 2390
intro 2391
gen 2392
gen 2393
gen 2394
mp 1100 2218 2395
intro 2396
+ 484 1
= 2398 1058
imp 2399 89
all 2400
imp 2401 89
+ 1063 223
= 17 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2402 2408
imp 2409 89
imp 2410 89
imp 1055 2411
imp 2412 89
imp 2413 89
imp 356 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
= 224 2228
imp 2423 89
all 2424
imp 2425 89
+ 2233 127
= 17 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2426 2432
imp 2433 89
imp 2434 89
imp 2225 2435
imp 2436 89
imp 2437 89
imp 356 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2253 104
imp 2446 2447
= 224 2283
imp 2449 89
all 2450
imp 2451 89
+ 2288 127
= 17 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2460 89
imp 2280 2461
imp 2462 89
imp 2463 89
imp 356 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2308 104
imp 2472 2473
all 2474
spec 604 168 1178
spec 2475 1 2476
spec 2448 6 2477
mp 1083 2478 1178
= 1015 2228
imp 2480 89
all 2481
imp 2482 89
+ 2233 246
= 17 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2483 2489
imp 2490 89
imp 2491 89
imp 2225 2492
imp 2493 89
imp 2494 89
imp 356 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2264 2503
imp 1670 2504
spec 1042 17 1178
spec 2505 5 2506
mp 600 2507 1178
mp 561 2508 1178
mp 2422 2479 2509
intro 2510
mp 1085 1178 2511
= 224 1058
imp 2513 89
all 2514
imp 2515 89
+ 1063 127
= 17 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2516 2522
imp 2523 89
imp 2524 89
imp 1055 2525
imp 2526 89
imp 2527 89
imp 356 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
spec 2448 5 2477
mp 1083 2537 1178
imp 2267 2253
imp 1670 2539
spec 1012 17 1178
spec 2540 5 2541
mp 600 2542 1178
mp 563 2543 1178
mp 2536 2538 2544
intro 2545
mp 1087 2512 2546
intro 2547
intro 2548
intro 2549
gen 2550
gen 2551
gen 2552
mp 1095 2397 2553
intro 2554
imp 511 89
all 2556
imp 2557 89
imp 1046 2558
all 2559
imp 444 89
all 2561
imp 2562 89
ind 1046
spec 2561 0 1178
mp 617 2565 1178
intro 2566
mp 2563 2564 2567
imp 1083 89
all 2569
imp 2570 89
spec 2569 1 1178
imp 563 1083
imp 546 2573
spec 1012 5 1178
spec 2574 1 2575
mp 1009 2576 1178
mp 399 2577 1178
mp 511 2572 2578
intro 2579
mp 2571 1178 2580
intro 2581
spec 2569 193 1178
= 1015 1058
imp 2584 89
all 2585
imp 2586 89
+ 1063 246
= 17 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2587 2593
imp 2594 89
imp 2595 89
imp 1055 2596
imp 2597 89
imp 2598 89
imp 356 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 561 2607
imp 546 2608
spec 1042 5 1178
spec 2609 1 2610
mp 1009 2611 1178
mp 379 2612 1178
mp 1039 2583 2613
intro 2614
mp 2571 1178 2615
intro 2616
mp 399 2582 2617
intro 2618
dne 2619
mp 2571 1178 2620
intro 2621
gen 2622
mp 1045 1178 2623
intro 2624
dne 2625
intro 2626
gen 2627
mp 2560 2568 2628
mp 1047 2555 2629
intro 2630
+ 1056 1
= 2632 2228
imp 2633 89
all 2634
imp 2635 89
+ 2233 226
= 17 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2636 2642
imp 2643 89
imp 2644 89
imp 2225 2645
imp 2646 89
imp 2647 89
imp 356 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
= 7 718
imp 2657 89
all 2658
imp 2659 89
* 1 718
+ 2661 5
= 475 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 292
imp 2222 2670
all 2671
all 2672
imp 2673 89
imp 2644 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 840 292
imp 2277 2682
all 2683
all 2684
imp 2685 89
imp 2296 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
= 960 929
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 926 2699
imp 2700 89
imp 2701 292
imp 920 2702
all 2703
all 2704
imp 2705 89
imp 916 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
all 2714
all 2715
spec 952 5 1178
spec 2716 1 2717
spec 950 246 2718
spec 2694 168 2719
+ 2226 1
= 2721 2283
imp 2722 89
all 2723
imp 2724 89
+ 2288 476
= 17 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2725 2731
imp 2732 89
imp 2733 89
imp 2280 2734
imp 2735 89
imp 2736 89
imp 356 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
= 169 1410
imp 2746 89
all 2747
imp 2748 89
imp 2749 416
all 2750
all 2751
+ 2281 1
s 1260
* 2754 5
s 2755
= 2753 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 1048
= 17 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
imp 2769 89
imp 2752 2770
imp 2771 89
imp 2772 89
imp 356 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
= 362 475
imp 2782 89
all 2783
imp 2784 89
= 59 512
imp 2786 89
all 2787
imp 2788 89
= 1 475
imp 372 2790
imp 2789 2791
all 2792
imp 2793 89
imp 2785 2794
imp 2795 89
imp 2796 2644
imp 2796 89
= 1223 2228
imp 2799 89
all 2800
imp 2801 89
+ 2233 225
= 17 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2802 2808
imp 2809 89
imp 2798 2810
imp 2811 89
imp 2797 2812
imp 2813 89
= 112 349
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 347 2819
imp 2820 89
= 225 285
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 283 2826
imp 2827 89
= 225 390
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 388 2833
imp 2834 89
imp 379 2835
= 225 404
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 403 2841
imp 2842 89
imp 399 2843
imp 2844 89
imp 2836 2845
imp 2846 89
imp 2828 2847
imp 2277 2848
all 2849
all 2850
= 112 2726
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2725 2856
imp 2857 89
imp 2858 89
imp 2851 2859
imp 2860 89
imp 2861 89
imp 2821 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
spec 2779 5 1178
spec 2865 1 1178
* 51 112
s 2870
= 341 2871
imp 2872 89
all 2873
imp 2874 89
* 1 2871
+ 2876 0
= 127 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
= 341 476
imp 2885 89
all 2886
imp 2887 89
= 341 1048
imp 2889 89
all 2890
imp 2891 89
* 51 127
s 2893
= 7 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 5
= 225 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
* 51 17
s 2908
= 7 2909
imp 2910 89
all 2911
imp 2912 89
* 1 2909
+ 2914 5
= 112 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
imp 2907 2922
imp 2892 2923
spec 2672 0 1178
spec 2924 0 2925
spec 450 225 1178
mp 2888 2926 2927
mp 2884 2928 1178
mp 356 1178 2929
= 5 512
imp 2931 89
* 382 225
s 2933
= 381 2934
imp 2935 89
all 2936
imp 2937 89
* 1 2934
+ 2939 6
= 475 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2938 2945
imp 2946 89
+ 382 1
= 2948 1260
imp 2949 89
all 2950
imp 2951 89
= 1015 1335
imp 2953 89
all 2954
imp 2955 89
* 1014 475
s 2957
= 7 2958
imp 2959 89
all 2960
imp 2961 89
* 1 2958
+ 2963 5
= 512 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2962 2969
imp 2970 89
* 1014 127
s 2972
= 7 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 5
= 225 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
imp 2971 2986
imp 2956 2987
imp 936 2669
imp 2749 2989
all 2990
spec 2991 6 1178
spec 2988 193 2992
= 1015 6
imp 2994 89
all 2995
imp 2996 89
imp 2362 2997
spec 175 6 1178
spec 2998 512 2999
mp 1104 3000 1178
mp 2952 2993 3001
imp 379 2947
= 7 2934
imp 3004 89
all 3005
imp 3006 89
+ 2939 5
= 475 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3007 3013
imp 3014 89
imp 399 3015
imp 3016 89
imp 3003 3017
= 420 960
imp 3019 89
all 3020
imp 3021 89
* 246 475
s 3023
= 7 3024
imp 3025 89
all 3026
imp 3027 89
* 1 3024
+ 3029 5
= 512 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3028 3035
imp 3036 89
= 381 2958
imp 3038 89
all 3039
imp 3040 89
+ 2963 6
= 512 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3041 3047
imp 3048 89
imp 561 3049
imp 563 2971
imp 3051 89
imp 3050 3052
imp 3053 89
imp 3037 3054
imp 3022 3055
* 382 512
s 3057
= 381 3058
imp 3059 89
all 3060
imp 3061 89
* 1 3058
+ 3063 6
= 927 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3062 3069
imp 3070 89
imp 379 3071
= 7 3058
imp 3073 89
all 3074
imp 3075 89
+ 3063 5
= 927 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3076 3082
imp 3083 89
imp 399 3084
imp 3085 89
imp 3072 3086
imp 3087 89
imp 936 3088
imp 1255 3089
all 3090
spec 3091 5 1178
spec 3056 1 3092
mp 1104 3093 1178
all 2991
s 1327
= 169 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 970
all 3101
all 3102
= 420 1335
imp 3104 89
all 3105
imp 3106 89
imp 333 3037
imp 3107 3108
imp 3103 3109
s 1402
= 169 3111
imp 3112 89
all 3113
imp 3114 89
* 168 960
s 3116
= 7 3117
imp 3118 89
all 3119
imp 3120 89
* 1 3117
+ 3122 5
= 1251 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3121 3128
imp 3129 89
imp 3130 936
imp 3115 3131
all 3132
all 3133
imp 2669 936
imp 2749 3135
imp 3134 3136
all 3137
* 168 1251
s 3139
= 7 3140
imp 3141 89
all 3142
imp 3143 89
* 1 3140
+ 3145 5
= 1327 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3144 3151
imp 3152 89
imp 3153 969
imp 825 3154
all 3155
all 3156
imp 840 969
imp 977 3158
imp 3157 3159
all 3160
all 3161
* 168 1327
s 3163
= 7 3164
imp 3165 89
all 3166
imp 3167 89
* 1 3164
+ 3169 5
= 1402 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3168 3175
imp 3176 89
= 1251 833
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 831 3182
imp 3183 89
imp 3177 3184
imp 825 3185
all 3186
all 3187
= 927 881
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 879 3193
imp 3194 89
imp 3195 3130
imp 977 3196
imp 3188 3197
all 3198
all 3199
all 3200
* 168 1402
s 3202
= 7 3203
imp 3204 89
all 3205
imp 3206 89
v n13
* 1 3203
+ 3209 5
= 3208 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3207 3215
imp 3216 89
imp 3217 840
imp 825 3218
all 3219
all 3220
imp 984 3153
imp 977 3222
imp 3221 3223
all 3224
all 3225
all 3226
all 3227
v n14
= 3229 962
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 959 3234
imp 3235 89
imp 3236 840
imp 825 3237
all 3238
all 3239
= 1402 833
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 831 3245
imp 3246 89
imp 984 3247
imp 977 3248
imp 3240 3249
all 3250
all 3251
all 3252
all 3253
all 3254
spec 993 225 1178
spec 3255 127 3256
spec 3228 112 3257
spec 3201 17 3258
spec 3162 1048 3259
spec 3138 5 3260
spec 3110 1 3261
mp 3095 3262 1178
mp 2222 3263 1178
mp 292 3264 1178
mp 2669 3094 3265
mp 3003 1178 1178
intro 3267
intro 3268
mp 3018 3266 3269
intro 3270
dne 3271
mp 379 3272 1178
mp 2947 3002 3273
intro 3274
mp 398 1178 3275
spec 2988 1 2992
mp 2952 3277 3001
mp 3016 1178 1178
intro 3279
intro 3280
mp 3018 3266 3281
intro 3282
dne 3283
mp 399 3284 1178
mp 3015 3278 3285
intro 3286
mp 412 3276 3287
intro 3288
intro 3289
= 25 927
imp 3291 89
all 3292
imp 3293 89
imp 1619 89
imp 3295 2362
imp 121 3296
spec 210 5 1178
spec 3297 512 3298
= 420 6
imp 3300 89
all 3301
imp 3302 89
imp 3303 121
spec 648 5 1178
spec 3304 512 3305
mp 2222 3306 1178
mp 3294 3299 3307
mp 2932 3308 1178
mp 1104 3290 3309
mp 415 1178 3310
intro 3311
= 362 5
imp 3313 89
all 3314
imp 3315 89
imp 372 1086
imp 664 3317
all 3318
imp 3319 89
imp 3316 3320
imp 3321 89
* 380 127
s 3323
= 2948 3324
imp 3325 89
all 3326
imp 3327 89
* 1 3324
+ 3329 168
= 225 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
imp 3322 3337
imp 3322 89
= 169 3324
imp 3340 89
all 3341
imp 3342 89
+ 3329 17
= 225 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3343 3349
imp 3350 89
imp 3339 3351
imp 3352 89
imp 3338 3353
imp 3354 89
refl 5
law 3356
subst 373 5 512 1178 3357
= 362 960
imp 3359 89
all 3360
imp 3361 89
= 59 1251
imp 3363 89
all 3364
imp 3365 89
= 1 960
imp 372 3367
imp 3366 3368
all 3369
imp 3370 89
imp 3362 3371
imp 3372 89
s 1335
* 3374 127
s 3375
= 381 3376
imp 3377 89
all 3378
imp 3379 89
* 1 3376
+ 3381 6
= 225 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 3380 3387
imp 3388 89
imp 3373 3389
imp 3373 89
= 7 3376
imp 3392 89
all 3393
imp 3394 89
+ 3381 5
= 225 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 3391 3403
imp 3404 89
imp 3390 3405
imp 3406 89
* 1260 112
s 3408
= 7 3409
imp 3410 89
all 3411
imp 3412 89
* 1 3409
+ 3414 5
= 127 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3413 3420
imp 3421 89
+ 1048 1
= 3423 3409
imp 3424 89
all 3425
imp 3426 89
+ 3414 512
= 127 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3427 3433
imp 3434 89
+ 1260 1
* 1335 127
s 3437
= 3436 3438
imp 3439 89
all 3440
imp 3441 89
* 1 3438
+ 3443 927
= 225 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
imp 3442 3449
imp 3450 89
= 7 3438
imp 3452 89
all 3453
imp 3454 89
+ 3443 5
= 225 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3455 3461
imp 3462 89
= 512 1
imp 3463 3464
imp 3451 3465
* 1410 225
s 3467
= 169 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 17
= 475 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
= 7 3468
imp 3482 89
all 3483
imp 3484 89
+ 3473 5
= 475 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3485 3491
imp 3492 89
imp 3493 104
imp 3481 3494
all 3495
= 169 3024
imp 3497 89
all 3498
imp 3499 89
+ 3029 17
= 512 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3500 3506
imp 3507 89
imp 3037 104
imp 3508 3509
all 3510
all 3511
= 927 314
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 312 3517
imp 3518 89
= 927 326
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 325 3524
imp 3525 89
imp 3526 104
imp 3519 3527
all 3528
all 3529
all 3530
spec 339 112 1178
spec 3531 17 3532
spec 3512 512 3533
spec 3496 475 3534
spec 3466 1 3535
* 1260 225
s 3537
= 3423 3538
imp 3539 89
all 3540
imp 3541 89
* 1 3538
+ 3543 512
= 475 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3542 3549
imp 3550 89
= 3436 1260
imp 3552 89
all 3553
imp 3554 89
+ 1335 1
= 3556 1335
imp 3557 89
all 3558
imp 3559 89
* 1335 475
s 3561
= 7 3562
imp 3563 89
all 3564
imp 3565 89
* 1 3562
+ 3567 5
= 512 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
imp 3575 3463
imp 3560 3576
spec 2991 512 1178
spec 3577 475 3578
spec 92 1048 1178
mp 3555 3579 3580
mp 3551 3581 1178
mp 3435 3536 3582
= 169 758
imp 3584 89
all 3585
imp 3586 89
* 1 758
+ 3588 17
= 225 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3587 3594
imp 3595 89
subst 3596 5 512 1178 1178
mp 3422 3583 3597
subst 3407 475 1 3598 1178
subst 3355 512 5 3358 3599
mp 415 1178 3600
intro 3601
mp 2932 3312 3602
intro 3603
dne 3604
intro 3605
intro 3606
gen 3607
gen 3608
mp 2225 1178 3609
mp 2644 3610 1178
intro 3611
mp 2647 2930 3612
intro 3613
mp 2650 2869 3614
intro 3615
mp 2867 2868 3616
intro 3617
intro 3618
intro 1178
mp 2797 1178 3620
mp 2796 1178 1178
intro 3622
dne 3623
intro 3624
mp 2811 3621 3625
intro 3626
mp 2814 3619 3627
intro 3628
mp 2673 1178 1178
intro 3630
intro 3631
mp 2675 1178 3632
intro 3633
dne 3634
mp 2673 3629 3635
intro 3636
mp 2644 1178 1178
intro 3638
intro 3639
mp 2675 1178 3640
intro 3641
dne 3642
mp 2644 3637 3643
intro 3644
mp 2676 3645 1178
mp 2781 1178 3646
intro 3647
gen 3648
mp 2678 1178 3649
intro 3650
dne 3651
mp 2745 1178 3652
intro 3653
gen 3654
mp 2681 2720 3655
intro 3656
dne 3657
intro 3658
mp 916 1178 1178
intro 3660
intro 3661
mp 999 1178 3662
intro 3663
dne 3664
mp 916 3659 3665
intro 3666
mp 997 1178 1178
intro 3668
intro 3669
mp 999 1178 3670
intro 3671
dne 3672
mp 997 3667 3673
intro 3674
mp 1000 1178 1178
intro 3676
intro 3677
mp 1002 1178 3678
intro 3679
dne 3680
mp 1000 3675 3681
intro 3682
mp 356 1178 1178
intro 3684
intro 3685
mp 1002 1178 3686
intro 3687
dne 3688
mp 356 3683 3689
intro 3690
mp 1003 3691 1178
mp 2656 1178 3692
intro 3693
gen 3694
mp 1005 1178 3695
intro 3696
dne 3697
mp 2422 1178 3698
intro 3699
gen 3700
mp 1008 1178 3701
intro 3702
dne 3703
intro 3704
intro 3705
gen 3706
gen 3707
mp 1043 2631 3708
intro 3709
imp 2810 89
imp 2225 3711
imp 3712 89
imp 3713 89
imp 356 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 2810 2674
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
spec 2694 17 2719
= 1259 2283
imp 3731 89
all 3732
imp 3733 89
+ 2288 475
= 17 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3734 3740
imp 3741 89
imp 3742 89
imp 2280 3743
imp 3744 89
imp 3745 89
imp 356 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
= 3423 2756
imp 3755 89
all 3756
imp 3757 89
+ 2761 512
= 17 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 3766 89
imp 2752 3767
imp 3768 89
imp 3769 89
imp 356 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
= 112 3735
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3734 3783
imp 3784 89
imp 3785 89
imp 2851 3786
imp 3787 89
imp 3788 89
imp 2821 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
spec 3776 5 1178
spec 3792 1 1178
mp 2810 3610 1178
intro 3797
mp 3713 2930 3798
intro 3799
mp 3716 3796 3800
intro 3801
mp 3794 3795 3802
intro 3803
intro 3804
mp 2797 1178 3625
mp 2811 3806 3620
intro 3807
mp 2814 3805 3808
intro 3809
mp 3723 1178 3632
intro 3811
dne 3812
mp 2673 3810 3813
intro 3814
mp 2810 1178 1178
intro 3816
intro 3817
mp 3723 1178 3818
intro 3819
dne 3820
mp 2810 3815 3821
intro 3822
mp 3724 3823 1178
mp 3778 1178 3824
intro 3825
gen 3826
mp 3726 1178 3827
intro 3828
dne 3829
mp 3754 1178 3830
intro 3831
gen 3832
mp 3729 3730 3833
intro 3834
dne 3835
intro 3836
mp 916 3837 3665
intro 3838
mp 997 3839 3673
intro 3840
mp 1000 3841 3681
intro 3842
mp 356 3843 3689
intro 3844
mp 1003 3845 1178
mp 3722 1178 3846
intro 3847
gen 3848
mp 1005 1178 3849
intro 3850
dne 3851
mp 2536 1178 3852
intro 3853
gen 3854
mp 1008 1178 3855
intro 3856
dne 3857
intro 3858
intro 3859
gen 3860
gen 3861
mp 1013 3710 3862
intro 3863
* 246 512
s 3865
= 7 3866
imp 3867 89
all 3868
imp 3869 89
* 1 3866
+ 3871 5
= 927 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 3870 3877
imp 3878 89
imp 3879 89
all 3880
imp 969 89
all 3882
imp 3883 89
= 1251 285
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 283 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
all 3894
spec 473 475 1178
spec 3895 225 3896
spec 3884 5 3897
= 169 3866
imp 3899 89
all 3900
imp 3901 89
+ 3871 17
= 927 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3902 3908
imp 3909 89
* 223 927
s 3911
= 7 3912
imp 3913 89
all 3914
imp 3915 89
* 1 3912
+ 3917 5
= 960 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3916 3923
imp 3924 89
= 169 721
imp 3926 89
all 3927
imp 3928 89
* 1 721
+ 3930 17
= 475 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3929 3936
imp 3937 89
= 7 721
imp 3939 89
all 3940
imp 3941 89
+ 3930 5
= 475 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3942 3948
imp 3949 89
* 223 475
s 3951
= 169 3952
imp 3953 89
all 3954
imp 3955 89
* 1 3952
+ 3957 17
= 512 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3956 3963
imp 3964 89
= 7 3952
imp 3966 89
all 3967
imp 3968 89
+ 3957 5
= 512 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3969 3975
imp 3976 89
imp 3977 104
imp 3965 3978
* 226 512
s 3980
= 169 3981
imp 3982 89
all 3983
imp 3984 89
* 1 3981
+ 3986 17
= 927 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3985 3992
imp 3993 89
= 7 3981
imp 3995 89
all 3996
imp 3997 89
+ 3986 5
= 927 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3998 4004
imp 4005 89
imp 4006 104
imp 3994 4007
all 4008
* 246 927
s 4010
= 169 4011
imp 4012 89
all 4013
imp 4014 89
* 1 4011
+ 4016 17
= 960 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4015 4022
imp 4023 89
= 7 4011
imp 4025 89
all 4026
imp 4027 89
+ 4016 5
= 960 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4028 4034
imp 4035 89
imp 4036 104
imp 4024 4037
all 4038
all 4039
= 1251 314
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 312 4045
imp 4046 89
= 1251 326
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 325 4052
imp 4053 89
imp 4054 104
imp 4047 4055
all 4056
all 4057
all 4058
spec 339 225 1178
spec 4059 127 4060
spec 4040 17 4061
spec 4009 1 4062
spec 3979 5 4063
= 420 127
imp 4065 89
all 4066
imp 4067 89
= 224 225
imp 4069 89
all 4070
imp 4071 89
imp 3925 3977
imp 4072 4073
imp 920 3131
all 4075
spec 4076 17 1178
spec 4074 1 4077
mp 4068 4078 1178
mp 3879 4079 1178
mp 3950 4064 4080
mp 3938 4081 1178
subst 3925 1 5 4082 1178
mp 3910 1178 4083
intro 4084
gen 4085
mp 3881 3898 4086
intro 4087
dne 4088
intro 4089
intro 4090
intro 4091
gen 4092
gen 4093
gen 4094
gen 4095
gen 4096
gen 4097
gen 4098
mp 994 3864 4099
intro 4100
imp 705 664
imp 625 4102
all 4103
+ 225 17
+ 4105 1
= 4106 5
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4104 4111
imp 4112 89
imp 4113 89
imp 625 4114
imp 4115 89
imp 4116 89
all 4117
+ 475 112
+ 4119 1
= 4120 5
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 667 4125
imp 4126 89
imp 4127 89
imp 625 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
spec 677 113 1178
spec 4133 5 4134
imp 969 292
imp 516 4136
all 4137
all 4138
imp 4139 89
imp 588 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 936 888
imp 920 4149
all 4150
all 4151
imp 4152 89
all 4153
= 8 225
imp 4155 89
all 4156
imp 4157 89
imp 4158 664
imp 625 4159
all 4160
= 2161 5
imp 4162 89
all 4163
imp 4164 89
imp 969 888
imp 516 4166
all 4167
all 4168
imp 4169 89
all 4170
imp 4171 89
imp 4165 4172
imp 4161 4173
imp 625 4174
+ 512 1
= 4176 5
imp 4177 89
all 4178
imp 4179 89
imp 3130 888
imp 825 4181
all 4182
all 4183
imp 4184 89
all 4185
imp 4186 89
imp 4180 4187
imp 667 4188
imp 625 4189
all 4190
+ 927 1
= 4192 5
imp 4193 89
all 4194
imp 4195 89
= 1327 833
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 831 4201
imp 4202 89
imp 4203 888
imp 825 4204
all 4205
all 4206
imp 4207 89
all 4208
imp 4209 89
imp 4196 4210
imp 667 4211
imp 625 4212
all 4213
all 4214
spec 901 127 1178
spec 4215 112 4216
spec 4191 17 4217
spec 4175 1 4218
mp 625 4219 1178
mp 4104 4220 1178
= 1810 4105
imp 4222 89
all 4223
imp 4224 89
= 2161 4119
imp 4226 89
all 4227
imp 4228 89
imp 4124 4165
imp 4229 4230
= 4176 17
imp 4232 89
all 4233
imp 4234 89
imp 108 4180
imp 4235 4236
all 4237
+ 127 5
spec 125 127 1178
spec 4238 4239 4240
spec 4231 1 4241
= 4239 4239
spec 4223 5 1178
refl 4239
law 4245
mp 4243 4244 4246
intro 4247
mp 4225 4242 4248
mp 4110 4249 1178
mp 1818 4221 4250
imp 3130 292
imp 1104 4252
all 4253
all 4254
imp 4255 89
imp 1634 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
* 226 112
s 4265
= 224 4266
imp 4267 89
all 4268
imp 4269 89
* 1 4266
+ 4271 127
= 5 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4270 4277
imp 4278 89
= 127 2662
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 2660 4284
imp 4285 89
= 112 2662
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 2660 4291
imp 4292 89
imp 4286 4293
imp 516 4294
all 4295
all 4296
imp 4297 89
imp 4279 4298
imp 4299 89
imp 4300 89
all 4301
imp 4158 370
imp 625 4303
all 4304
= 8 475
imp 4306 89
all 4307
imp 4308 89
imp 4309 554
imp 625 4310
all 4311
* 476 127
s 4313
= 169 4314
imp 4315 89
all 4316
imp 4317 89
* 1 4314
+ 4319 17
= 5 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4318 4325
imp 4326 89
= 225 833
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 831 4332
imp 4333 89
imp 4334 847
imp 1104 4335
all 4336
all 4337
imp 4338 89
imp 4327 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 660 4344
imp 4312 4345
imp 811 4346
imp 660 709
imp 625 4348
all 4349
= 5 3931
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 3929 4355
imp 4356 89
= 475 929
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 926 4362
imp 4363 89
= 112 929
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 926 4369
imp 4370 89
imp 4364 4371
imp 825 4372
all 4373
all 4374
imp 4375 89
imp 4357 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 705 4381
imp 4350 4382
imp 701 4383
all 4384
spec 863 1 1178
spec 862 5 4386
spec 4385 112 4387
spec 4347 17 4388
mp 621 4389 1178
mp 4305 4390 1178
= 4120 17
imp 4392 89
all 4393
imp 4394 89
= 113 4119
imp 4396 89
all 4397
imp 4398 89
+ 512 127
= 128 4400
imp 4401 89
all 4402
imp 4403 89
+ 4400 1
= 4405 5
imp 4406 89
all 4407
imp 4408 89
imp 4409 873
imp 4404 4410
spec 1821 4105 1822
spec 4411 5 4412
+ 17 225
= 4414 4105
spec 4397 225 1178
+ 1 112
= 113 4417
spec 15 17 1178
spec 4418 225 4419
mp 4415 4416 4420
intro 4421
mp 4399 4413 4422
mp 4395 4423 1178
mp 117 4391 4424
= 1259 1225
imp 4426 89
all 4427
imp 4428 89
+ 1230 475
= 17 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4429 4435
imp 4436 89
imp 3153 292
imp 1219 4438
all 4439
all 4440
imp 4441 89
imp 4437 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
spec 4448 1 1178
imp 969 4293
imp 516 4452
all 4453
all 4454
imp 4455 89
imp 4279 4456
imp 4457 89
spec 4259 17 1178
mp 4279 1178 1178
= 420 927
imp 4461 89
all 4462
imp 4463 89
= 225 3030
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 3028 4469
imp 4470 89
= 127 3030
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 3028 4476
imp 4477 89
imp 4471 4478
imp 4464 4479
= 225 929
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 926 4485
imp 4486 89
imp 4364 4487
imp 1219 4488
all 4489
spec 4490 5 1178
spec 4480 1 4491
mp 516 4492 1178
* 246 960
s 4494
= 7 4495
imp 4496 89
all 4497
imp 4498 89
* 1 4495
+ 4500 5
= 1251 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4499 4506
imp 4507 89
imp 4508 4471
imp 4464 4509
imp 3153 4364
imp 1219 4511
all 4512
spec 4513 5 1178
spec 4510 1 4514
mp 516 4515 1178
mp 969 4516 1178
mp 4286 4493 4517
intro 4518
intro 4519
gen 4520
gen 4521
mp 4455 4460 4522
intro 4523
mp 4458 4459 4524
intro 4525
mp 4261 4451 4526
intro 4527
intro 4528
mp 4297 1178 1178
intro 4530
intro 4531
mp 4299 1178 4532
intro 4533
dne 4534
mp 4297 4529 4535
intro 4536
intro 4460
intro 4538
mp 4299 1178 4539
intro 4540
dne 4541
mp 4279 4537 4542
intro 4543
mp 4300 4544 1178
mp 4450 1178 4545
intro 4546
gen 4547
mp 4302 4425 4548
intro 4549
dne 4550
mp 4264 1178 4551
intro 4552
gen 4553
mp 4154 4251 4554
intro 4555
dne 4556
intro 4557
mp 4110 1178 1178
intro 4559
intro 4560
mp 4112 1178 4561
intro 4562
dne 4563
mp 4110 4558 4564
intro 4565
mp 4104 1178 1178
intro 4567
intro 4568
mp 4112 1178 4569
intro 4570
dne 4571
mp 4104 4566 4572
intro 4573
mp 4113 1178 1178
intro 4575
intro 4576
mp 4115 1178 4577
intro 4578
dne 4579
mp 4113 4574 4580
intro 4581
mp 625 1178 1178
intro 4583
intro 4584
mp 4115 1178 4585
intro 4586
dne 4587
mp 625 4582 4588
intro 4589
mp 4116 4590 1178
mp 4148 1178 4591
intro 4592
gen 4593
mp 4118 4135 4594
intro 4595
dne 4596
gen 4597
gen 4598
gen 4599
gen 4600
mp 953 4101 4601
intro 4602
= 169 127
imp 4604 89
all 4605
imp 4606 89
imp 936 4293
imp 4607 4608
all 4609
all 4610
imp 4611 89
all 4612
imp 4613 89
imp 660 4614
all 4615
= 25 17
imp 4617 89
all 4618
imp 4619 89
spec 4615 5 1178
spec 92 5 1178
mp 4620 4621 4622
intro 4623
= 169 223
imp 4625 89
all 4626
imp 4627 89
imp 4628 4608
all 4629
all 4630
imp 4631 89
all 4632
imp 4633 89
imp 756 4634
imp 4615 4635
all 4636
= 2 17
imp 4638 89
all 4639
imp 4640 89
imp 360 889
all 4642
all 4643
imp 4644 89
all 4645
imp 4646 89
imp 4641 4647
ind 4615
= 0 285
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 283 4654
imp 4655 89
imp 2669 4656
imp 360 4657
all 4658
all 4659
spec 4645 0 1178
= 169 17
imp 4662 89
all 4663
imp 4664 89
spec 181 5 1178
= 420 0
imp 4667 89
all 4668
imp 4669 89
imp 97 2362
imp 4670 4671
= 224 17
imp 4673 89
all 4674
imp 4675 89
= 224 5
imp 4677 89
all 4678
imp 4679 89
imp 108 4680
imp 4676 4681
all 4682
spec 125 6 1178
spec 4683 0 4684
spec 4672 5 4685
mp 360 4686 1178
spec 97 5 1178
mp 4641 4687 4688
mp 4665 4666 4689
intro 4690
dne 4691
intro 4692
intro 4693
gen 4694
gen 4695
mp 4660 4661 4696
intro 4697
intro 4698
mp 4648 4649 4699
mp 660 1178 1178
= 169 226
imp 4702 89
all 4703
imp 4704 89
imp 969 847
imp 4705 4706
all 4707
all 4708
imp 4709 89
all 4710
imp 4711 89
imp 3037 89
all 4713
imp 936 89
all 4715
imp 4716 89
= 960 285
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 283 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
all 4727
spec 473 225 1178
spec 4728 127 4729
spec 4717 5 4730
imp 3130 4371
imp 480 4732
all 4733
all 4734
imp 4735 89
all 4736
imp 4737 89
* 223 225
s 4739
= 169 4740
imp 4741 89
all 4742
imp 4743 89
* 1 4740
+ 4745 17
= 5 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 4744 4751
imp 4752 89
imp 4487 4371
imp 920 4754
all 4755
all 4756
imp 4757 89
imp 4753 4758
imp 4759 89
imp 4760 89
all 4761
= 341 225
imp 4763 89
all 4764
imp 4765 89
imp 4158 2316
imp 625 4767
all 4768
* 226 475
s 4770
= 169 4771
imp 4772 89
all 4773
imp 4774 89
* 1 4771
+ 4776 17
= 5 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4775 4782
imp 4783 89
= 475 962
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 959 4789
imp 4790 89
= 112 962
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 959 4796
imp 4797 89
imp 4791 4798
imp 516 4799
all 4800
all 4801
imp 4802 89
imp 4784 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4158 4808
imp 4769 4809
imp 4766 4810
= 341 475
imp 4812 89
all 4813
imp 4814 89
imp 660 2789
imp 625 4816
all 4817
= 5 3903
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 3902 4823
imp 4824 89
= 512 3123
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 3121 4830
imp 4831 89
= 112 3123
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 3121 4837
imp 4838 89
imp 4832 4839
imp 825 4840
all 4841
all 4842
imp 4843 89
imp 4825 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4309 4849
imp 4818 4850
imp 4815 4851
all 4852
= 927 833
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 831 4858
imp 4859 89
imp 4860 847
imp 825 4861
all 4862
all 4863
imp 4864 89
imp 821 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 660 4870
imp 814 4871
imp 811 4872
all 4873
all 4874
spec 863 5 1178
spec 4875 112 4876
spec 4853 17 4877
spec 4811 1 4878
mp 701 4879 1178
= 8 512
imp 4881 89
all 4882
imp 4883 89
imp 4884 2316
imp 625 4885
spec 4886 1 1178
mp 625 4887 1178
= 128 475
imp 4889 89
all 4890
imp 4891 89
= 25 225
imp 4893 89
all 4894
imp 4895 89
imp 1818 108
imp 4896 4897
spec 125 1 1178
spec 124 112 4899
spec 4898 225 4900
mp 705 4901 1178
mp 4892 4902 1178
mp 4309 4888 4903
intro 4904
intro 4905
gen 4906
mp 712 4880 4907
= 4176 127
imp 4909 89
all 4910
imp 4911 89
imp 4196 108
imp 3294 4913
spec 124 475 4899
spec 4914 112 4915
* 223 512
s 4917
= 7 4918
imp 4919 89
all 4920
imp 4921 89
* 1 4918
+ 4923 5
= 927 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
= 8 927
imp 4932 89
all 4933
imp 4934 89
imp 4931 4935
= 8 960
imp 4937 89
all 4938
imp 4939 89
imp 969 4940
all 4941
= 8 1251
imp 4943 89
all 4944
imp 4945 89
imp 3891 4946
all 4947
all 4948
spec 868 475 1178
spec 4949 225 4950
spec 4942 17 4951
spec 4936 1 4952
mp 3037 4953 1178
mp 4884 4916 4954
mp 4912 4955 1178
mp 705 4908 4956
imp 3153 4798
imp 1052 4958
all 4959
all 4960
imp 4961 89
all 4962
imp 4963 89
spec 4962 1 1178
= 5 225
imp 4966 89
= 420 512
imp 4968 89
all 4969
imp 4970 89
= 475 4029
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4028 4976
imp 4977 89
= 127 4029
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4028 4983
imp 4984 89
imp 4978 4985
imp 4971 4986
= 225 3123
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 3121 4992
imp 4993 89
imp 4832 4994
imp 1104 4995
all 4996
spec 4997 5 1178
spec 4987 1 4998
mp 920 4999 1178
* 246 1251
s 5001
= 7 5002
imp 5003 89
all 5004
imp 5005 89
* 1 5002
+ 5007 5
= 1327 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5006 5013
imp 5014 89
imp 5015 4978
imp 4971 5016
imp 3177 4832
imp 1104 5018
all 5019
spec 5020 5 1178
spec 5017 1 5021
mp 920 5022 1178
mp 3130 5023 1178
mp 4487 5000 5024
intro 5025
= 25 475
imp 5027 89
all 5028
imp 5029 89
spec 3297 225 3298
spec 3304 225 3305
mp 480 5032 1178
mp 5030 5031 5033
mp 4967 5034 1178
mp 920 5026 5035
mp 4371 1178 5036
intro 5037
* 6 927
s 5039
= 169 5040
imp 5041 89
all 5042
imp 5043 89
* 1 5040
+ 5045 17
= 127 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5044 5051
imp 5052 89
subst 373 5 225 1178 3357
* 476 960
s 5055
= 7 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 5
= 1251 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
* 1048 927
s 5070
= 7 5071
imp 5072 89
all 5073
imp 5074 89
* 1 5071
+ 5076 5
= 127 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 5075 5082
imp 5083 89
= 224 5056
imp 5085 89
all 5086
imp 5087 89
+ 5061 127
= 1251 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5088 5094
imp 5095 89
* 1048 1251
s 5097
= 1223 5098
imp 5099 89
all 5100
imp 5101 89
* 1 5098
+ 5103 225
= 1327 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5102 5109
imp 5110 89
= 7 5098
imp 5112 89
all 5113
imp 5114 89
+ 5103 5
= 1327 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5115 5121
imp 5122 89
= 127 1
imp 5123 5124
imp 5111 5125
* 1260 1327
s 5127
= 169 5128
imp 5129 89
all 5130
imp 5131 89
* 1 5128
+ 5133 17
= 1402 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5132 5139
imp 5140 89
= 7 5128
imp 5142 89
all 5143
imp 5144 89
+ 5133 5
= 1402 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 5153 104
imp 5141 5154
all 5155
* 246 1402
s 5157
= 169 5158
imp 5159 89
all 5160
imp 5161 89
* 1 5158
+ 5163 17
= 3208 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5162 5169
imp 5170 89
= 7 5158
imp 5172 89
all 5173
imp 5174 89
+ 5163 5
= 3208 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5175 5181
imp 5182 89
imp 5183 104
imp 5171 5184
all 5185
all 5186
= 3229 314
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 312 5192
imp 5193 89
= 3229 326
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 325 5199
imp 5200 89
imp 5201 104
imp 5194 5202
all 5203
all 5204
all 5205
spec 339 960 1178
spec 5206 927 5207
spec 5187 225 5208
spec 5156 112 5209
spec 5126 1 5210
mp 5096 5211 1178
mp 5069 5212 1178
subst 5084 112 1 5213 1178
intro 5214
* 6 1251
s 5216
= 169 5217
imp 5218 89
all 5219
imp 5220 89
* 1 5217
+ 5222 17
= 1327 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 5221 5228
imp 5229 89
refl 225
law 5231
subst 2790 225 5 5054 5232
subst 5230 5 225 5233 1178
mp 5069 5215 5234
subst 5053 225 5 5054 5235
mp 4371 1178 5236
intro 5237
mp 4967 5038 5238
intro 5239
dne 5240
intro 5241
intro 5242
gen 5243
gen 5244
mp 4735 4965 5245
intro 5246
intro 5247
mp 4757 1178 1178
intro 5249
intro 5250
mp 4759 1178 5251
intro 5252
dne 5253
mp 4757 5248 5254
intro 5255
mp 4753 1178 1178
intro 5257
intro 5258
mp 4759 1178 5259
intro 5260
dne 5261
mp 4753 5256 5262
intro 5263
mp 4760 5264 1178
mp 4964 1178 5265
intro 5266
gen 5267
mp 4762 4957 5268
intro 5269
dne 5270
mp 4738 1178 5271
intro 5272
gen 5273
mp 4714 4731 5274
intro 5275
dne 5276
mp 4712 1178 5277
intro 5278
gen 5279
mp 4613 4701 5280
intro 5281
dne 5282
intro 5283
imp 186 108
imp 2354 5285
spec 124 193 4899
spec 5286 17 5287
spec 102 1 1178
mp 102 5288 5289
mp 756 5290 1178
mp 660 5284 5291
intro 5292
intro 5293
gen 5294
mp 4637 4700 5295
mp 4616 4624 5296
intro 5297
intro 5298
intro 5299
gen 5300
gen 5301
gen 5302
gen 5303
mp 902 4603 5304
intro 5305
mp 289 1178 1178
intro 5307
intro 5308
mp 291 1178 5309
intro 5310
dne 5311
+ 5 284
= 5313 127
spec 4894 284 1178
* 5 308
+ 17 5316
= 5317 1
refl 127
law 5319
subst 2317 127 285 1178 5320
= 25 42
spec 15 5 1178
spec 5322 284 5323
subst 5318 285 127 5321 5324
mp 5314 5315 5325
intro 5326
mp 4896 1178 5327
intro 5328
gen 5329
mp 288 5312 5330
intro 5331
dne 5332
intro 5333
gen 5334
gen 5335
gen 5336
gen 5337
mp 869 5306 5338
intro 5339
= 7 127
imp 5341 89
all 5342
imp 5343 89
* 6 225
s 5345
* 5346 1
* 4740 17
s 5348
= 5347 5349
imp 5350 89
all 5351
imp 5352 89
imp 5344 5353
all 5354
imp 5355 89
all 5356
imp 204 709
imp 625 5358
all 5359
* 6 475
s 5361
* 5362 1
* 3024 17
s 5364
= 5363 5365
imp 5366 89
all 5367
imp 5368 89
imp 756 5369
all 5370
imp 5371 89
all 5372
imp 5373 89
imp 5360 5374
imp 701 5375
spec 773 17 1178
spec 5376 5 5377
mp 811 5378 1178
mp 814 5379 1178
= 420 4740
imp 5381 89
all 5382
imp 5383 89
+ 4745 112
= 5 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5384 5390
imp 5391 89
imp 936 4371
imp 920 5393
all 5394
all 5395
imp 5396 89
imp 5392 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
* 308 5
s 5403
* 307 225
+ 5405 17
* 5404 5406
+ 225 5407
= 5408 314
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 312 5413
imp 5414 89
* 4771 112
s 5416
* 4770 512
+ 5418 127
* 5417 5419
+ 512 5420
= 5421 833
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 831 5426
imp 5427 89
imp 840 5428
imp 825 5429
all 5430
all 5431
imp 5432 89
imp 5415 5433
imp 5434 89
s 293
* 278 127
+ 5437 5
* 5436 5438
+ 127 5439
spec 5400 5440 1178
= 25 307
imp 5442 89
all 5443
imp 5444 89
imp 121 3303
spec 175 5 1178
spec 5446 278 5447
= 128 307
imp 5449 89
all 5450
imp 5451 89
= 25 127
imp 5453 89
all 5454
imp 5455 89
= 113 225
imp 5457 89
all 5458
imp 5459 89
imp 1818 121
imp 5460 5461
spec 2365 112 2366
spec 5462 278 5463
mp 5456 5464 1178
+ 2893 1
= 5466 307
imp 5467 89
all 5468
imp 5469 89
= 128 2893
imp 5471 89
all 5472
imp 5473 89
* 51 225
= 1810 5475
imp 5476 89
all 5477
imp 5478 89
+ 5475 1
= 5480 5
imp 5481 89
all 5482
imp 5483 89
imp 5484 1818
imp 5479 5485
= 2161 17
imp 5487 89
all 5488
imp 5489 89
imp 108 4165
imp 5490 5491
all 5492
spec 125 112 1178
spec 5493 2870 5494
spec 5486 278 5495
= 112 2870
imp 5124 1818
spec 110 112 1178
spec 5498 2870 5499
= 1 2893
spec 56 112 1178
refl 2870
law 5503
subst 5501 2870 112 5502 5504
mp 5497 5500 5505
mp 5474 5496 5506
= 128 127
imp 5508 89
all 5509
imp 5510 89
= 341 246
imp 5512 89
all 5513
imp 5514 89
= 341 223
imp 5516 89
all 5517
imp 5518 89
= 5480 231
imp 5520 89
all 5521
imp 5522 89
imp 1818 5523
imp 5519 5524
= 341 226
imp 5526 89
all 5527
imp 5528 89
+ 2908 1
= 5530 520
imp 5531 89
all 5532
imp 5533 89
imp 108 5534
imp 5529 5535
all 5536
= 5530 148
imp 5538 89
all 5539
imp 5540 89
imp 108 5541
imp 811 5542
all 5543
all 5544
spec 157 51 1178
spec 5545 168 5546
spec 5537 112 5547
spec 5525 112 5548
spec 450 17 1178
mp 5515 5549 5550
spec 92 112 1178
mp 5511 5551 5552
mp 5470 5507 5553
mp 5452 5465 5554
mp 5445 5448 5555
mp 312 1178 5556
* 1 5438
+ 5558 127
* 5559 279
+ 5560 5
= 5440 5561
spec 5410 5559 1178
s 788
* 5564 5406
+ 225 5565
* 1 5406
+ 5567 225
* 5568 308
+ 5569 17
= 5566 5570
* 4740 1
s 5572
* 4739 475
+ 5574 5
* 5573 5575
+ 475 5576
* 1 5575
+ 5578 475
* 5579 4740
+ 5580 5
= 5577 5581
all 5582
* 4771 1
s 5584
* 4770 17
+ 5586 5
* 5585 5587
+ 17 5588
* 1 5587
+ 5590 17
* 5591 4771
+ 5592 5
= 5589 5593
all 5594
all 5595
spec 786 278 1178
spec 5596 127 5597
spec 5583 5 5598
spec 5571 1 5599
mp 5562 5563 5600
intro 5601
mp 5412 5557 5602
intro 5603
mp 5415 1178 5604
* 827 1
= 5606 5420
imp 5607 89
all 5608
imp 5609 89
* 3866 1
= 5611 5
imp 5612 89
all 5613
imp 5614 89
+ 927 5
= 5616 3903
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 3902 5621
imp 5622 89
imp 5615 5623
imp 3910 5624
+ 5574 112
* 5349 5626
= 169 3912
imp 5628 89
all 5629
imp 5630 89
+ 3917 17
= 960 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5631 5637
imp 5638 89
* 3912 1
= 5640 5
imp 5641 89
all 5642
imp 5643 89
+ 960 5
= 5645 5632
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5631 5650
imp 5651 89
imp 5644 5652
imp 5639 5653
all 5654
= 169 4495
imp 5656 89
all 5657
imp 5658 89
+ 4500 17
= 1251 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5659 5665
imp 5666 89
* 4495 1
= 5668 5
imp 5669 89
all 5670
imp 5671 89
+ 1251 5
= 5673 5660
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 5659 5678
imp 5679 89
imp 5672 5680
imp 5667 5681
all 5682
all 5683
= 1327 314
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 312 5689
imp 5690 89
+ 1327 5
= 5692 314
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 312 5697
imp 5698 89
imp 792 5699
imp 5691 5700
all 5701
all 5702
all 5703
spec 806 475 1178
spec 5704 225 5705
spec 5684 5 5706
spec 5655 1 5707
spec 5625 5627 5708
mp 840 5709 1178
= 5606 5417
imp 5711 89
all 5712
imp 5713 89
* 476 512
s 5715
* 5716 127
s 5717
= 5611 5718
imp 5719 89
all 5720
imp 5721 89
* 5718 5
= 5611 5723
imp 5724 89
all 5725
imp 5726 89
imp 5722 5727
= 5640 17
imp 5729 89
all 5730
imp 5731 89
= 5640 69
imp 5733 89
all 5734
imp 5735 89
imp 5732 5736
all 5737
spec 645 5346 1178
spec 5738 5349 5739
spec 5728 5626 5740
= 7 475
imp 5742 89
all 5743
imp 5744 89
* 6 512
s 5746
* 5747 1
= 5748 5718
imp 5749 89
all 5750
imp 5751 89
imp 5745 5752
spec 5753 5 1178
mp 825 5754 1178
mp 5714 5741 5755
mp 5610 5710 5756
intro 5757
intro 5758
gen 5759
gen 5760
mp 5432 5605 5761
intro 5762
mp 5435 5441 5763
intro 5764
mp 5402 1178 5765
intro 5766
gen 5767
mp 5357 5380 5768
intro 5769
dne 5770
intro 5771
intro 5772
intro 5773
gen 5774
gen 5775
gen 5776
gen 5777
mp 864 5340 5778
intro 5779
mp 312 1178 1178
intro 5781
intro 5782
mp 320 1178 5783
intro 5784
dne 5785
mp 312 1178 5786
mp 318 1178 1178
intro 5788
intro 5789
mp 320 1178 5790
intro 5791
dne 5792
+ 475 17
= 5794 5385
imp 5795 89
all 5796
imp 5797 89
= 5572 17
imp 5799 89
all 5800
+ 4776 127
= 1187 5802
imp 5803 89
all 5804
imp 5805 89
* 8 4740
+ 5807 112
= 5794 5808
spec 5804 8 1178
* 18 4771
+ 5811 127
= 4417 5812
* 5 4740
+ 5814 112
= 1 512
refl 475
law 5817
subst 5816 475 5815 1178 5818
* 17 4771
+ 5820 127
+ 5821 1
= 5822 5812
* 4771 5
= 1 5824
refl 5572
law 5826
subst 5825 5572 17 1178 5827
refl 17
law 5829
subst 555 17 5572 5828 5830
+ 5821 5824
= 5832 1
* 127 225
* 1 5834
* 1 225
* 5 5834
* 5 225
+ 5838 112
+ 5837 5839
+ 5 5840
+ 5836 5841
+ 5835 5842
+ 1 5843
= 1 5812
= 5812 1
+ 5837 5838
+ 5 5847
+ 5836 5848
+ 5835 5849
+ 1 5850
+ 5851 112
* 225 475
* 5 5853
* 5 475
* 17 5853
* 17 475
+ 5856 5857
+ 17 5858
+ 5855 5859
+ 5854 5860
+ 5 5861
+ 5862 127
= 5863 1
+ 5850 112
+ 1 5865
+ 5861 127
+ 5 5867
= 5868 8
= 5867 1
+ 5849 112
+ 5835 5871
+ 5860 127
+ 5854 5873
+ 5854 1
= 5874 5875
= 5873 1
+ 5848 112
+ 5836 5878
+ 5859 127
+ 5855 5880
+ 5855 1
= 5881 5882
= 5880 1
+ 5847 112
+ 5 5885
+ 5858 127
+ 17 5887
= 5888 25
+ 5858 1
+ 5857 1
+ 5856 5891
= 5890 5892
* 475 512
* 112 5894
+ 5895 5
+ 5896 1
+ 5895 8
= 5897 5898
all 5899
spec 23 5837 1178
spec 5900 5838 5901
spec 5893 112 5902
refl 5886
law 5904
subst 5889 5885 5840 5903 5905
+ 5859 1
+ 17 5890
= 5907 5908
+ 112 8
= 159 5910
all 5911
spec 23 5 1178
spec 5912 5847 5913
spec 5909 112 5914
subst 5884 5886 5841 5906 5915
refl 5879
law 5917
subst 5883 5878 5841 5916 5918
+ 5860 1
+ 5855 5907
= 5920 5921
* 17 512
+ 5923 5
+ 5924 1
+ 5923 8
= 5925 5926
all 5927
spec 23 5836 1178
spec 5928 5848 5929
spec 5922 112 5930
subst 5877 5879 5842 5919 5931
refl 5872
law 5933
subst 5876 5871 5842 5932 5934
+ 5861 1
+ 5854 5920
= 5936 5937
* 17 5894
+ 5939 5
+ 5940 1
+ 5939 8
= 5941 5942
all 5943
spec 23 5835 1178
spec 5944 5849 5945
spec 5938 112 5946
subst 5870 5872 5843 5935 5947
refl 5866
law 5949
subst 5869 5865 5843 5948 5950
+ 5862 1
+ 5 5936
= 5952 5953
spec 23 1 1178
spec 22 5850 5955
spec 5954 112 5956
subst 5864 5866 5844 5951 5957
= 5812 2172
= 5811 1
+ 5834 225
+ 51 5961
* 13 5962
+ 5 17
+ 5853 475
+ 51 5965
* 5964 5966
= 5967 1
+ 5835 5836
+ 1 5969
+ 5970 5848
+ 5854 5855
+ 5 5972
+ 5973 5859
= 5974 1
+ 5969 5848
+ 1 5976
+ 5972 5859
+ 5 5978
= 5979 8
+ 5972 1
+ 5854 5882
= 5981 5982
spec 5944 5836 5945
spec 5983 5848 5984
refl 5977
law 5986
subst 5980 5976 5850 5985 5987
+ 5973 1
+ 5 5981
= 5989 5990
spec 22 5969 5955
spec 5991 5848 5992
subst 5975 5977 5851 5988 5993
* 1 5962
* 5 5962
+ 5995 5996
* 5 5966
* 17 5966
+ 5998 5999
= 6000 1
+ 5970 5996
+ 5973 5999
= 6003 5989
= 5999 1
* 5 51
* 5 5961
+ 6006 6007
* 17 51
* 17 5965
+ 6009 6010
= 6011 1
+ 5 6007
+ 17 6010
= 6014 25
+ 5853 1
* 17 6016
+ 5856 70
= 6017 6018
* 112 8
+ 148 634
= 6020 6021
all 6022
spec 74 5 1178
spec 6023 5834 6024
spec 6019 225 6025
refl 6013
law 6027
subst 6015 6007 5847 6026 6028
+ 1 6010
= 6011 6030
spec 53 5 1178
refl 6008
law 6033
subst 6031 6006 5 6032 6034
subst 6012 6013 5848 6029 6035
* 17 341
+ 6009 70
= 6037 6038
spec 6023 51 6024
spec 6039 5961 6040
subst 6005 6008 5848 6036 6041
refl 6002
law 6043
subst 6004 5996 5848 6042 6044
+ 1 5999
= 6000 6046
= 5998 1
* 1 5961
+ 52 6049
* 5 5965
+ 6006 6051
= 6052 1
+ 1 6049
+ 5 6051
= 6055 8
* 5 6016
+ 5854 59
= 6057 6058
spec 74 1 1178
spec 73 5834 6060
spec 6059 225 6061
refl 6054
law 6063
subst 6056 6049 5969 6062 6064
+ 1 6051
= 6052 6066
spec 53 1 1178
refl 6050
law 6069
subst 6067 52 1 6068 6070
subst 6053 6054 5970 6065 6071
* 5 341
+ 6006 59
= 6073 6074
spec 73 51 6060
spec 6075 5961 6076
subst 6048 6050 5970 6072 6077
refl 5997
law 6079
subst 6047 5995 5970 6078 6080
subst 6001 6002 5971 6045 6081
* 5964 1
+ 59 70
= 6083 6084
spec 80 1 1178
spec 79 5 6086
spec 6085 5962 6087
subst 5968 5997 5971 6082 6088
subst 5968 5971 5851 5994 6089
* 13 4740
* 5964 4771
= 6092 6083
= 4771 1
+ 5961 51
+ 5965 51
= 6096 1
+ 51 225
+ 5834 6098
+ 5853 341
+ 51 6016
= 6100 6101
+ 5894 8
+ 5894 1
+ 5 6104
= 6103 6105
all 6106
spec 34 5834 1178
spec 6107 51 6108
spec 6102 225 6109
+ 5834 2100
+ 475 51
+ 5853 6112
= 6113 6016
+ 1 475
= 2161 6115
spec 15 225 1178
spec 6116 51 6117
refl 6111
law 6119
subst 6114 2100 6098 6118 6120
+ 5965 1
+ 5853 2161
= 6122 6123
+ 5894 5
+ 6125 1
= 6126 6103
all 6127
spec 23 5834 1178
spec 6128 225 6129
spec 6124 51 6130
subst 6097 6111 6099 6121 6131
subst 6097 6099 5962 6110 6132
s 5961
= 1 6096
+ 5961 0
s 6136
+ 5965 0
s 6138
= 6139 193
add0 5961
law 6141
refl 6137
law 6143
subst 6140 6136 5961 6142 6144
addS 5961 0
law 6146
subst 6097 6137 6134 6145 6147
refl 6095
law 6149
subst 6135 6095 6134 6148 6150
= 4771 193
= 4770 1
* 2086 225
* 6098 475
= 6155 1
+ 225 5834
spec 6116 5834 6117
+ 5475 5834
* 51 475
+ 6160 5853
+ 1 5853
= 6161 6162
spec 56 225 1178
refl 6159
law 6165
subst 6163 5475 225 6164 6166
* 6098 1
* 225 1
+ 55 6169
= 6168 6170
+ 51 5
* 6172 1
+ 55 59
= 6173 6174
all 6175
spec 80 51 1178
spec 6176 127 6177
spec 6171 225 6178
subst 6156 6159 6157 6167 6179
subst 6156 6157 5961 6158 6180
* 1 475
= 4770 6182
= 226 1
= 1 2100
= 2100 1
= 1586 193
add0 127
law 6188
refl 2181
law 6190
subst 6187 2180 127 6189 6191
addS 127 0
law 6193
subst 6186 2181 223 6192 6194
refl 2098
law 6196
subst 6185 2098 223 6195 6197
subst 6184 2098 2086 2106 6198
refl 4739
law 6200
subst 6183 223 2086 6199 6201
subst 6153 6154 5961 6181 6202
refl 4740
law 6204
subst 6152 4739 5961 6203 6205
subst 6094 6134 6095 6151 6206
subst 6094 6095 5962 6133 6207
refl 6091
law 6209
subst 6093 4740 5962 6208 6210
= 5811 4776
spec 5322 1 5323
refl 5807
law 6214
subst 6212 8 13 6213 6215
subst 5960 6091 5963 6211 6216
subst 5960 5963 5851 6090 6217
refl 5808
law 6219
subst 5959 5807 5851 6218 6220
subst 5846 5852 5844 5958 6221
subst 5845 5808 5844 6222 6220
+ 5841 5970
+ 5857 127
+ 5856 6225
+ 17 6226
+ 6227 5973
= 6228 1
+ 5836 5840
+ 5835 6230
+ 1 6231
+ 5 6232
+ 5855 6226
+ 5854 6234
+ 5 6235
+ 17 6236
= 6237 1
+ 5 6231
+ 1 6239
+ 17 6235
+ 5 6241
= 6242 8
= 6241 1
+ 5 6230
+ 5835 6245
+ 17 6234
+ 5854 6247
= 6248 5875
+ 17 5882
+ 5855 25
= 6250 6251
+ 5 113
= 5910 6253
all 6254
spec 34 5 1178
spec 6255 5836 6256
spec 6252 5840 6257
refl 6246
law 6259
subst 6249 6245 5842 6258 6260
+ 17 5875
+ 5854 25
= 6262 6263
spec 6255 5835 6256
spec 6264 6230 6265
subst 6244 6246 5843 6261 6266
refl 6240
law 6268
subst 6243 6239 5843 6267 6269
spec 6255 1 6256
spec 32 6231 6271
subst 6238 6240 5844 6270 6272
+ 5840 5970
+ 5 6274
+ 6226 5973
+ 17 6276
= 6277 25
= 6276 1
+ 5836 5839
+ 5835 6280
+ 1 6281
+ 5837 6282
+ 5855 6225
+ 5854 6284
+ 5 6285
+ 5856 6286
= 6287 1
+ 5837 6281
+ 1 6289
+ 5856 6285
+ 5 6291
= 6292 8
= 6291 1
+ 5837 6280
+ 5835 6295
+ 5856 6284
+ 5854 6297
= 6298 5875
+ 5856 5882
+ 5856 1
+ 5855 6301
= 6300 6302
+ 5895 1
+ 5 6304
= 5898 6305
all 6306
spec 34 5837 1178
spec 6307 5836 6308
spec 6303 5839 6309
refl 6296
law 6311
subst 6299 6295 6230 6310 6312
+ 5856 5875
+ 5854 6301
= 6314 6315
spec 6307 5835 6308
spec 6316 6280 6317
subst 6294 6296 6231 6313 6318
refl 6290
law 6320
subst 6293 6289 6231 6319 6321
+ 5856 8
+ 5 6301
= 6323 6324
spec 6307 1 6308
spec 6325 6281 6326
subst 6288 6290 6232 6322 6327
+ 5839 5970
+ 5837 6329
+ 6225 5973
+ 5856 6331
= 6332 6301
= 6331 1
+ 5836 112
+ 5835 6335
+ 1 6336
+ 5838 6337
+ 5855 127
+ 5854 6339
+ 5 6340
+ 5857 6341
= 6342 1
+ 5838 6336
+ 1 6344
+ 5857 6340
+ 5 6346
= 6347 8
= 6346 1
+ 5838 6335
+ 5835 6350
+ 5857 6339
+ 5854 6352
= 6353 5875
+ 5857 5882
+ 5855 5891
= 6355 6356
* 112 512
+ 6358 8
+ 6358 1
+ 5 6360
= 6359 6361
all 6362
spec 34 5838 1178
spec 6363 5836 6364
spec 6357 112 6365
refl 6351
law 6367
subst 6354 6350 6280 6366 6368
+ 5857 5875
+ 5854 5891
= 6370 6371
spec 6363 5835 6364
spec 6372 6335 6373
subst 6349 6351 6281 6369 6374
refl 6345
law 6376
subst 6348 6344 6281 6375 6377
+ 5857 8
+ 5 5891
= 6379 6380
spec 6363 1 6364
spec 6381 6336 6382
subst 6343 6345 6282 6378 6383
+ 112 5970
+ 5838 6385
+ 127 5973
+ 5857 6387
= 6388 5891
= 6387 1
+ 112 5969
+ 1 6391
+ 127 5972
+ 5 6393
= 6394 8
= 6393 1
+ 112 5836
+ 5835 6397
+ 127 5855
+ 5854 6399
= 6400 5875
spec 2173 5836 2174
refl 6398
law 6403
subst 6401 6397 6335 6402 6404
+ 127 5875
+ 5854 128
= 6406 6407
spec 2094 5835 2095
spec 6408 5836 6409
subst 6396 6398 6336 6405 6410
refl 6392
law 6412
subst 6395 6391 6336 6411 6413
+ 127 8
+ 5 128
= 6415 6416
spec 2094 1 2095
spec 6417 5969 6418
subst 6390 6392 6337 6414 6419
refl 6386
law 6421
subst 6389 6385 6337 6420 6422
+ 6225 1
+ 5857 128
= 6424 6425
+ 6358 5
+ 6427 1
= 6428 6359
all 6429
spec 23 5838 1178
spec 6430 112 6431
spec 6426 5970 6432
subst 6334 6386 6338 6423 6433
subst 6334 6338 6282 6384 6434
refl 6330
law 6436
subst 6333 6329 6282 6435 6437
+ 6226 1
+ 5856 6424
= 6439 6440
spec 5900 5839 5901
spec 6441 5970 6442
subst 6279 6330 6283 6438 6443
subst 6279 6283 6232 6328 6444
refl 6275
law 6446
subst 6278 6274 6232 6445 6447
+ 6227 1
+ 17 6439
= 6449 6450
spec 5912 5840 5913
spec 6451 5970 6452
subst 6229 6275 6233 6448 6453
subst 6229 6233 5844 6273 6454
+ 5841 5572
+ 6227 5824
= 6457 6449
= 5824 1
* 5962 1
* 5966 5
= 6461 1
* 5961 1
+ 55 6463
* 5965 5
+ 342 6465
= 6466 1
+ 1 6463
+ 5 6465
= 6469 8
= 6465 1
* 5834 1
+ 6472 6169
* 5853 5
* 475 5
+ 6474 6475
= 6476 1
+ 5835 6169
+ 5854 6475
= 6479 5875
* 475 1
= 6481 6182
spec 66 225 1178
spec 6482 1 6483
refl 6478
law 6485
subst 6480 6169 5836 6484 6486
+ 1 6475
= 6476 6488
= 6474 1
* 127 5836
* 225 5855
= 6492 1
* 1 127
* 6494 225
* 5838 1
* 5 6169
= 6496 6497
spec 86 1 1178
spec 85 127 6499
spec 6498 225 6500
* 127 1
* 6502 225
* 225 5
* 6504 475
= 6505 6182
= 6169 5836
spec 66 127 1178
spec 6507 1 6508
refl 6503
law 6510
subst 6506 6502 6494 6509 6511
= 1 6505
* 6504 1
* 225 59
= 6514 6515
* 6475 1
* 475 59
= 6517 6518
all 6519
spec 86 127 1178
spec 6520 1 6521
spec 6516 225 6522
subst 6513 6503 6491 6523 6511
subst 6493 6503 6495 6512 6524
subst 6493 6495 5835 6501 6525
* 127 6169
* 225 6475
= 6528 6169
refl 6527
law 6530
subst 6529 6169 5836 6484 6531
* 5853 1
* 225 6481
= 6533 6534
spec 6520 225 6521
spec 6535 1 6536
subst 6490 6527 6491 6532 6537
subst 6490 6491 5835 6526 6538
refl 6473
law 6540
subst 6489 6472 5835 6539 6541
subst 6477 6478 5969 6487 6542
* 5965 1
+ 6533 6481
= 6544 6545
* 6125 1
* 5894 1
+ 6548 59
= 6547 6549
all 6550
spec 80 5834 1178
spec 6551 225 6552
spec 6546 1 6553
subst 6471 6473 5969 6543 6554
refl 6468
law 6556
subst 6470 6463 5969 6555 6557
+ 1 6465
= 6466 6559
spec 56 1 1178
refl 6464
law 6562
subst 6560 55 1 6561 6563
subst 6467 6468 5970 6558 6564
* 5966 1
+ 55 6544
= 6566 6567
spec 6176 5961 6177
spec 6568 1 6569
subst 6462 6464 5970 6565 6570
= 5824 64
subst 6572 4740 5962 6208 5827
subst 6459 6460 5970 6571 6573
refl 6456
law 6575
subst 6458 5572 5970 6574 6576
+ 1 5824
= 5832 6578
= 5821 1
= 5821 2172
= 5820 1
= 5820 70
refl 5814
law 6584
subst 6583 4740 5962 6208 6585
subst 6582 5996 5848 6042 6586
refl 5815
law 6588
subst 6581 5814 5848 6587 6589
subst 6580 5878 5841 5916 6590
+ 5815 5572
refl 6592
law 6593
subst 6579 5815 5841 6591 6594
subst 5833 6456 6224 6577 6595
subst 5833 6224 5844 6455 6596
subst 5833 5844 5808 6223 6597
subst 5823 5572 17 5831 6598
subst 5813 5815 475 5819 6599
mp 5809 5810 6600
intro 6601
mp 5806 1178 6602
intro 6603
gen 6604
mp 5801 1178 6605
intro 6606
dne 6607
mp 5798 1178 6608
intro 6609
gen 6610
mp 317 5793 6611
intro 6612
dne 6613
mp 797 5787 6614
intro 6615
intro 6616
intro 6617
gen 6618
gen 6619
gen 6620
gen 6621
gen 6622
mp 807 5780 6623
intro 6624
* 127 112
+ 6626 17
* 903 6627
+ 112 6628
= 6629 1
* 5 112
* 1 6631
* 17 112
* 1 6633
* 112 112
* 17 6635
* 1 6636
+ 17 6633
+ 5 6638
+ 6637 6639
+ 6634 6640
+ 6632 6641
+ 64 6642
* 5 6627
+ 6644 112
* 6645 223
+ 6646 17
= 1 6647
= 6647 1
+ 6637 6638
+ 6634 6650
+ 6632 6651
+ 64 6652
+ 6653 5
* 5 17
* 17 127
* 5 6656
* 112 127
* 5 6658
* 127 127
* 112 6660
* 5 6661
+ 112 6658
+ 6662 6663
+ 6659 6664
+ 6657 6665
+ 6655 6666
+ 6667 17
= 6668 1
+ 6652 5
+ 64 6670
+ 6666 17
+ 6655 6672
+ 6655 1
= 6673 6674
= 6672 1
+ 6651 5
+ 6632 6677
+ 6665 17
+ 6657 6679
+ 6657 1
= 6680 6681
= 6679 1
+ 6650 5
+ 6634 6684
+ 6664 17
+ 6659 6686
+ 6659 1
= 6687 6688
= 6686 1
+ 6638 5
+ 6637 6691
+ 6663 17
+ 6662 6693
+ 6662 1
= 6694 6695
= 6693 1
+ 5 6633
+ 17 6698
+ 112 25
+ 17 113
= 6700 6701
all 6417
spec 34 17 1178
spec 6703 5 6704
spec 6702 6633 6705
+ 6633 5
+ 17 6707
+ 6658 17
+ 112 6709
= 6710 113
+ 6658 1
+ 1 6658
= 6712 6713
spec 15 6633 1178
spec 6714 5 6715
refl 6708
law 6717
subst 6711 6707 6698 6716 6718
+ 6663 1
+ 112 6712
= 6720 6721
+ 4239 1
= 6723 6415
all 6724
spec 23 17 1178
spec 6725 6633 6726
spec 6722 5 6727
subst 6697 6708 6699 6719 6728
subst 6697 6699 6639 6706 6729
refl 6692
law 6731
subst 6696 6691 6639 6730 6732
+ 6664 1
+ 6662 6720
= 6734 6735
* 225 225
* 127 6737
* 17 6738
+ 6739 5
+ 6740 1
+ 6739 8
= 6741 6742
all 6743
spec 23 6637 1178
spec 6744 6638 6745
spec 6736 5 6746
subst 6690 6692 6640 6733 6747
refl 6685
law 6749
subst 6689 6684 6640 6748 6750
+ 6665 1
+ 6659 6734
= 6752 6753
* 17 5834
+ 6755 5
+ 6756 1
+ 6755 8
= 6757 6758
all 6759
spec 23 6634 1178
spec 6760 6650 6761
spec 6754 5 6762
subst 6683 6685 6641 6751 6763
refl 6678
law 6765
subst 6682 6677 6641 6764 6766
+ 6666 1
+ 6657 6752
= 6768 6769
* 112 225
* 17 6771
+ 6772 5
+ 6773 1
+ 6772 8
= 6774 6775
all 6776
spec 23 6632 1178
spec 6777 6651 6778
spec 6770 5 6779
subst 6676 6678 6642 6767 6780
refl 6671
law 6782
subst 6675 6670 6642 6781 6783
+ 6667 1
+ 6655 6768
= 6785 6786
+ 6707 1
+ 6633 8
= 6788 6789
all 6790
spec 23 64 1178
spec 6791 6652 6792
spec 6787 5 6793
subst 6669 6671 6643 6784 6794
= 6647 42
= 6646 1
+ 6634 17
+ 64 6798
* 6799 2147
+ 6659 112
+ 6655 6801
* 6802 2086
= 6803 1
+ 64 6632
+ 6805 6651
+ 6655 6657
+ 6807 1
+ 6655 6681
= 6808 6809
spec 6791 6632 6792
spec 6810 6651 6811
* 64 2147
* 6798 2147
+ 6813 6814
* 6655 2086
* 6801 2086
+ 6816 6817
= 6818 1
+ 6805 6814
+ 6807 6817
= 6821 6808
= 6817 1
+ 6634 6637
+ 6824 6638
+ 6659 6662
+ 6826 1
+ 6659 6695
= 6827 6828
spec 6760 6637 6761
spec 6829 6638 6830
* 6634 2147
* 17 2147
+ 6832 6833
* 6659 2086
* 112 2086
+ 6835 6836
= 6837 1
+ 6824 6833
+ 6826 6836
= 6840 6827
= 6836 1
+ 6009 6633
* 112 51
+ 6844 6658
= 6845 6713
spec 53 17 1178
refl 6843
law 6848
subst 6846 6009 17 6847 6849
* 112 341
+ 6844 634
= 6851 6852
* 127 8
* 127 5
+ 6855 6502
= 6854 6856
all 6857
spec 74 17 1178
spec 6858 51 6859
spec 6853 112 6860
subst 6842 6843 6638 6850 6861
refl 6839
law 6863
subst 6841 6833 6638 6862 6864
+ 1 6836
= 6837 6866
= 6835 1
* 6634 51
* 6634 112
+ 6869 6870
* 6659 51
* 6659 127
+ 6872 6873
= 6874 1
+ 6634 6870
+ 6659 6873
= 6877 6688
= 6873 1
* 6633 112
* 1 6880
* 6658 127
* 5 6882
= 6883 59
* 6658 1
* 112 6502
= 6885 6886
* 6855 1
* 127 59
= 6888 6889
all 6890
spec 86 17 1178
spec 6891 112 6892
spec 6887 112 6893
refl 6881
law 6895
subst 6884 6880 6636 6894 6896
* 6659 1
* 5 6885
= 6898 6899
spec 85 6633 6499
spec 6900 112 6901
subst 6879 6881 6637 6897 6902
refl 6876
law 6904
subst 6878 6870 6637 6903 6905
+ 1 6873
= 6874 6907
spec 53 6634 1178
refl 6871
law 6910
subst 6908 6869 6634 6909 6911
subst 6875 6876 6824 6906 6912
* 6659 341
+ 6872 6898
= 6914 6915
* 6755 8
* 6755 5
* 6755 1
+ 6918 6919
= 6917 6920
all 6921
spec 74 6634 1178
spec 6922 51 6923
spec 6916 112 6924
subst 6868 6871 6824 6913 6925
refl 6834
law 6927
subst 6867 6832 6824 6926 6928
subst 6838 6839 6825 6865 6929
* 6801 1
+ 6898 634
= 6931 6932
* 6756 1
+ 6919 59
= 6934 6935
all 6936
spec 80 6634 1178
spec 6937 17 6938
spec 6933 2147 6939
subst 6823 6834 6825 6930 6940
subst 6823 6825 6651 6831 6941
refl 6820
law 6943
subst 6822 6814 6651 6942 6944
+ 1 6817
= 6818 6946
= 6816 1
* 64 51
* 64 112
+ 6949 6950
* 6655 51
* 6655 127
+ 6952 6953
= 6954 1
+ 64 6950
+ 6655 6953
= 6957 6674
* 6655 1
* 5 70
= 6959 6960
spec 85 5 6499
spec 6961 112 6962
refl 6956
law 6964
subst 6958 6950 6632 6963 6965
+ 1 6953
= 6954 6967
spec 53 64 1178
refl 6951
law 6970
subst 6968 6949 64 6969 6971
subst 6955 6956 6805 6966 6972
* 6655 341
+ 6952 6959
= 6974 6975
* 6633 8
* 6633 5
* 6633 1
+ 6978 6979
= 6977 6980
all 6981
spec 74 64 1178
spec 6982 51 6983
spec 6976 112 6984
subst 6948 6951 6805 6973 6985
refl 6815
law 6987
subst 6947 6813 6805 6986 6988
subst 6819 6820 6806 6945 6989
* 6802 1
+ 6959 6931
= 6991 6992
* 6707 1
+ 6979 59
= 6994 6995
all 6996
spec 80 64 1178
spec 6997 6798 6998
spec 6993 2147 6999
subst 6804 6815 6806 6990 7000
subst 6804 6806 6653 6812 7001
* 6799 246
* 6802 223
= 7004 6991
refl 7003
law 7006
subst 7005 246 2147 2194 7007
* 1 223
= 6646 7009
= 6645 1
+ 64 6634
+ 7012 17
+ 6655 6659
+ 7014 1
+ 6655 6688
= 7015 7016
spec 6791 6634 6792
spec 7017 17 7018
= 6645 4417
= 6644 1
* 1 6698
* 5 25
+ 6655 59
= 7023 7024
spec 73 5 6060
spec 7025 6633 7026
= 6644 59
= 6627 1
= 6627 42
= 6502 6494
spec 66 112 1178
spec 7031 17 7032
refl 776
law 7034
subst 7030 690 6633 7033 7035
subst 7029 6707 6698 6716 7036
refl 779
law 7038
subst 7028 776 6698 7037 7039
subst 7021 7022 7012 7027 7040
refl 780
law 7042
subst 7020 779 7012 7041 7043
subst 7011 7013 6799 7019 7044
refl 781
law 7046
subst 7010 780 6799 7045 7047
subst 6797 7003 6800 7008 7048
subst 6797 6800 6653 7002 7049
refl 782
law 7051
subst 6796 781 6653 7050 7052
subst 6649 6654 6643 6795 7053
subst 6648 782 6643 7054 7052
+ 6637 6698
+ 6634 7056
+ 6632 7057
+ 64 7058
+ 17 7059
+ 17 6658
+ 6662 7061
+ 6659 7062
+ 6657 7063
+ 6655 7064
+ 112 7065
= 7066 1
+ 17 7058
+ 64 7068
+ 112 7064
+ 6655 7070
= 7071 6674
= 7070 1
+ 17 7057
+ 6632 7074
+ 112 7063
+ 6657 7076
= 7077 6681
= 7076 1
+ 17 7056
+ 6634 7080
+ 112 7062
+ 6659 7082
= 7083 6688
= 7082 1
+ 6637 6699
+ 112 7061
+ 6662 7087
= 7088 6695
refl 7086
law 7090
subst 7089 6699 6639 6706 7091
+ 112 6695
+ 6662 113
= 7093 7094
spec 6703 6637 6704
spec 7095 6698 7096
subst 7085 7086 6640 7092 7097
refl 7081
law 7099
subst 7084 7080 6640 7098 7100
+ 112 6688
+ 6659 113
= 7102 7103
spec 6703 6634 6704
spec 7104 7056 7105
subst 7079 7081 6641 7101 7106
refl 7075
law 7108
subst 7078 7074 6641 7107 7109
+ 112 6681
+ 6657 113
= 7111 7112
spec 6703 6632 6704
spec 7113 7057 7114
subst 7073 7075 6642 7110 7115
refl 7069
law 7117
subst 7072 7068 6642 7116 7118
+ 112 6674
+ 6655 113
= 7120 7121
spec 6703 64 6704
spec 7122 7058 7123
subst 7067 7069 6643 7119 7124
= 6629 113
= 6628 1
* 1 112
+ 1 7128
+ 51 7129
* 7130 6698
* 5 127
+ 5 7132
+ 51 7133
* 7134 7061
= 7135 1
+ 6632 6824
+ 64 7137
+ 6698 7138
+ 6657 6826
+ 6655 7140
+ 7061 7141
= 7142 1
+ 6637 6633
+ 6634 7144
+ 6632 7145
+ 64 7146
+ 5 7147
+ 6662 6658
+ 6659 7149
+ 6657 7150
+ 6655 7151
+ 17 7152
= 7153 1
+ 5 7146
+ 64 7155
+ 17 7151
+ 6655 7157
= 7158 6674
= 7157 1
+ 5 7145
+ 6632 7161
+ 17 7150
+ 6657 7163
= 7164 6681
= 7163 1
+ 5 7144
+ 6634 7167
+ 17 7149
+ 6659 7169
= 7170 6688
+ 17 6695
+ 6662 25
= 7172 7173
spec 6255 6637 6256
spec 7174 6633 7175
refl 7168
law 7177
subst 7171 7167 7056 7176 7178
+ 17 6688
+ 6659 25
= 7180 7181
spec 6255 6634 6256
spec 7182 7144 7183
subst 7166 7168 7057 7179 7184
refl 7162
law 7186
subst 7165 7161 7057 7185 7187
+ 17 6681
+ 6657 25
= 7189 7190
spec 6255 6632 6256
spec 7191 7145 7192
subst 7160 7162 7058 7188 7193
refl 7156
law 7195
subst 7159 7155 7058 7194 7196
+ 17 6674
+ 6655 25
= 7198 7199
spec 6255 64 6256
spec 7200 7146 7201
subst 7154 7156 7059 7197 7202
+ 6633 7138
+ 5 7204
+ 6658 7141
+ 17 7206
= 7207 25
= 7206 1
+ 6633 7137
+ 64 7210
+ 6658 7140
+ 6655 7212
= 7213 6674
= 7212 1
+ 6633 6824
+ 6632 7216
+ 6658 6826
+ 6657 7218
= 7219 6681
= 7218 1
+ 6633 6637
+ 6634 7222
+ 6658 6662
+ 6659 7224
= 7225 6688
spec 6714 6637 6715
refl 7223
law 7228
subst 7226 7222 7144 7227 7229
+ 6658 6688
+ 6659 6712
= 7231 7232
+ 5834 8
+ 5834 1
+ 5 7235
= 7234 7236
all 7237
spec 34 6633 1178
spec 7238 6634 7239
spec 7233 6637 7240
subst 7221 7223 7145 7230 7241
refl 7217
law 7243
subst 7220 7216 7145 7242 7244
+ 6658 6681
+ 6657 6712
= 7246 7247
spec 7238 6632 7239
spec 7248 6824 7249
subst 7215 7217 7146 7245 7250
refl 7211
law 7252
subst 7214 7210 7146 7251 7253
+ 6658 6674
+ 6655 6712
= 7255 7256
spec 7238 64 7239
spec 7257 7137 7258
subst 7209 7211 7147 7254 7259
refl 7205
law 7261
subst 7208 7204 7147 7260 7262
+ 7061 1
+ 17 6712
= 7264 7265
spec 5912 6633 5913
spec 7266 7138 7267
subst 7143 7205 7148 7263 7268
subst 7143 7148 7059 7203 7269
* 51 6698
* 7129 6698
+ 7271 7272
* 51 7061
* 7133 7061
+ 7274 7275
= 7276 1
+ 6698 7272
+ 7061 7275
= 7279 7264
= 7275 1
+ 6632 6637
+ 7012 7282
+ 6657 6662
+ 7014 7284
= 7285 1
+ 6634 7282
+ 64 7287
+ 6659 7284
+ 6655 7289
= 7290 6674
+ 6659 6681
+ 6657 6688
= 7292 7293
+ 6755 1
+ 5 7295
= 6758 7296
all 7297
spec 34 6634 1178
spec 7298 6632 7299
spec 7294 6637 7300
refl 7288
law 7302
subst 7291 7287 7137 7301 7303
spec 7017 7282 7018
subst 7286 7288 7138 7304 7305
* 7128 6698
+ 7022 7307
* 5 7061
* 7132 7061
+ 7309 7310
= 7311 1
+ 7012 7307
+ 7014 7310
= 7314 7015
= 7310 1
* 7128 5
* 7128 6633
+ 7317 7318
* 7132 17
* 7132 6658
+ 7320 7321
= 7322 1
+ 6632 7318
+ 6657 7321
= 7325 6681
= 7321 1
* 112 6633
* 1 7328
* 127 6658
* 5 7330
= 7331 59
= 7330 1
* 690 112
* 6626 127
= 7335 6494
refl 7334
law 7337
subst 7336 690 6633 7033 7338
= 1 7335
* 6626 1
* 127 634
= 7341 7342
all 6516
spec 86 112 1178
spec 7344 17 7345
spec 7343 112 7346
subst 7340 7334 7328 7347 7338
subst 7333 7334 6880 7339 7348
subst 7333 6880 6636 6894 7349
refl 7329
law 7351
subst 7332 7328 6636 7350 7352
* 7132 1
* 5 6502
= 7354 7355
spec 85 112 6499
spec 7356 6633 7357
subst 7327 7329 6637 7353 7358
refl 7324
law 7360
subst 7326 7318 6637 7359 7361
+ 1 7321
= 7322 7363
= 7320 1
* 1 148
* 5 146
= 7367 59
spec 7031 5 7032
refl 7366
law 7370
subst 7368 148 6631 7369 7371
spec 7356 5 7357
subst 7365 7366 6632 7372 7373
refl 7319
law 7375
subst 7364 7317 6632 7374 7376
subst 7323 7324 7282 7362 7377
* 7132 25
+ 7320 7354
= 7379 7380
* 17 225
* 7382 8
* 7382 5
* 7382 1
+ 7384 7385
= 7383 7386
all 7387
spec 74 7128 1178
spec 7388 5 7389
spec 7381 6633 7390
subst 7316 7319 7282 7378 7391
refl 7313
law 7393
subst 7315 7307 7282 7392 7394
+ 1 7310
= 7311 7396
refl 7308
law 7398
subst 7397 7022 7012 7027 7399
subst 7312 7313 7283 7395 7400
* 7133 1
+ 59 7354
= 7402 7403
spec 79 7128 6086
spec 7404 6698 7405
subst 7281 7308 7283 7401 7406
subst 7281 7283 7138 7306 7407
refl 7278
law 7409
subst 7280 7272 7138 7408 7410
+ 1 7275
= 7276 7412
= 7274 1
* 51 6633
+ 342 7415
* 51 6658
+ 2908 7417
= 7418 1
+ 5 7415
+ 17 7417
= 7421 25
spec 56 6633 1178
refl 7420
law 7424
subst 7422 7415 6633 7423 7425
+ 1 7417
= 7418 7427
spec 56 5 1178
refl 7416
law 7430
subst 7428 342 5 7429 7431
subst 7419 7420 6698 7426 7432
* 51 25
+ 2908 55
= 7434 7435
* 51 8
+ 342 55
= 7437 7438
all 7439
spec 74 51 1178
spec 7440 5 7441
spec 7436 6633 7442
subst 7414 7416 6698 7433 7443
refl 7273
law 7445
subst 7413 7271 6698 7444 7446
subst 7277 7278 7139 7411 7447
* 7134 1
+ 55 7402
= 7449 7450
spec 6176 7129 6177
spec 7451 6698 7452
subst 7136 7273 7139 7448 7453
subst 7136 7139 7059 7270 7454
* 7130 776
* 7134 6627
= 7457 7449
refl 7456
law 7459
subst 7458 776 6698 7037 7460
* 1 6627
= 6628 7462
= 903 1
+ 7129 51
+ 7133 51
= 7466 1
+ 51 7128
+ 1 7468
+ 5 341
+ 51 8
= 7470 7471
spec 34 1 1178
spec 33 51 7473
spec 7472 7128 7474
+ 7128 51
+ 1 7476
+ 7132 51
+ 5 7478
= 7479 8
+ 7132 1
+ 1 7132
= 7481 7482
spec 15 7128 1178
spec 7483 51 7484
refl 7477
law 7486
subst 7480 7476 7468 7485 7487
+ 7133 1
+ 5 7481
= 7489 7490
spec 22 7128 5955
spec 7491 51 7492
subst 7467 7477 7469 7488 7493
subst 7467 7469 7130 7475 7494
s 7129
= 1 7466
+ 7129 0
s 7498
+ 7133 0
s 7500
= 7501 193
add0 7129
law 7503
refl 7499
law 7505
subst 7502 7498 7129 7504 7506
addS 7129 0
law 7508
subst 7467 7499 7496 7507 7509
refl 7465
law 7511
subst 7497 7465 7496 7510 7512
= 903 193
= 231 1
* 2147 1
* 2086 5
= 7517 1
+ 55 634
+ 342 6855
= 7520 1
+ 1 634
+ 5 6855
= 7523 8
spec 7031 1 7032
refl 7522
law 7526
subst 7524 634 7128 7525 7527
+ 1 6855
= 7520 7529
refl 7519
law 7531
subst 7530 55 1 6561 7532
subst 7521 7522 7129 7528 7533
* 2086 1
+ 55 6502
= 7535 7536
spec 6176 112 6177
spec 7537 1 7538
subst 7518 7519 7129 7534 7539
= 231 64
refl 251
law 7542
subst 7541 246 2147 2194 7543
subst 7515 7516 7129 7540 7544
refl 775
law 7546
subst 7514 251 7129 7545 7547
subst 7464 7496 7465 7513 7548
subst 7464 7465 7130 7495 7549
refl 777
law 7551
subst 7463 775 7130 7550 7552
subst 7127 7456 7131 7461 7553
subst 7127 7131 7059 7455 7554
refl 778
law 7556
subst 7126 777 7059 7555 7557
subst 6630 7060 6643 7125 7558
subst 6630 6643 782 7055 7559
gen 7560
gen 7561
gen 7562
gen 7563
mp 787 6625 7564
intro 7565
imp 756 5353
all 7567
imp 7568 89
all 7569
imp 7570 89
imp 204 7571
all 7572
spec 7572 1 1178
spec 92 1 1178
mp 92 7574 7575
intro 7576
imp 263 5353
all 7578
imp 7579 89
all 7580
imp 7581 89
imp 219 7582
imp 7572 7583
all 7584
= 7 0
imp 7586 89
all 7587
imp 7588 89
imp 7589 765
all 7590
imp 7591 89
all 7592
imp 7593 89
imp 97 7594
ind 7572
* 6 112
s 7597
* 7598 1
* 279 0
s 7600
= 7599 7601
imp 7602 89
all 7603
imp 7604 89
imp 7589 7605
all 7606
spec 7592 0 1178
spec 181 1 1178
imp 97 186
imp 360 7610
= 420 17
imp 7612 89
all 7613
imp 7614 89
imp 108 2362
imp 7615 7616
all 7617
spec 125 193 1178
spec 7618 0 7619
spec 7611 1 7620
mp 7589 7621 1178
spec 97 1 1178
mp 97 7622 7623
mp 180 7609 7624
intro 7625
dne 7626
intro 7627
gen 7628
mp 7607 7608 7629
intro 7630
intro 7631
mp 7595 7596 7632
spec 5286 5 5287
mp 102 7634 5289
mp 219 7635 1178
mp 204 1178 7636
= 7 223
imp 7638 89
all 7639
imp 7640 89
* 4771 17
s 7642
= 5363 7643
imp 7644 89
all 7645
imp 7646 89
imp 7641 7647
all 7648
imp 7649 89
all 7650
imp 7651 89
* 721 5
= 7653 5573
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
= 113 112
imp 7660 89
all 7661
imp 7662 89
* 827 5
= 7664 5585
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 5344 7671
imp 5511 7672
imp 4769 7673
imp 4766 7674
imp 4309 2789
imp 625 7676
all 7677
* 922 5
s 5611
= 7679 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 219 7687
imp 4896 7688
imp 7678 7689
imp 4815 7690
all 7691
= 341 512
imp 7693 89
all 7694
imp 7695 89
= 59 927
imp 7697 89
all 7698
imp 7699 89
imp 705 7700
imp 625 7701
all 7702
* 955 5
* 4011 1
s 7705
= 7704 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 219 7713
imp 716 7714
imp 7703 7715
imp 7696 7716
all 7717
all 7718
spec 737 112 1178
spec 7719 17 7720
spec 7692 17 7721
spec 7675 5 7722
mp 701 7723 1178
mp 712 7724 1178
spec 92 17 1178
mp 7663 7725 7726
mp 977 7727 1178
= 7 226
imp 7729 89
all 7730
imp 7731 89
* 5716 17
s 7733
= 5748 7734
imp 7735 89
all 7736
imp 7737 89
imp 7732 7738
all 7739
imp 7740 89
all 7741
imp 7742 89
= 7 476
imp 7744 89
all 7745
imp 7746 89
* 5040 1
* 5071 17
s 7749
= 7748 7750
imp 7751 89
all 7752
imp 7753 89
imp 7747 7754
all 7755
imp 7756 89
all 7757
imp 7758 89
* 127 7734
+ 7760 17
* 5716 7761
s 7762
= 5748 7763
imp 7764 89
all 7765
imp 7766 89
imp 7732 7767
all 7768
* 17 5573
+ 7770 1
spec 7757 7771 1178
* 955 1
= 7773 5
imp 7774 89
all 7775
imp 7776 89
s 5824
* 5417 7778
* 112 7778
+ 7780 5
* 4771 7781
s 7782
= 1 7763
* 5716 1
s 7785
* 127 7786
+ 7787 1
* 5716 7788
s 7789
* 5718 7786
= 7790 7791
* 5071 1
s 7793
* 5 7794
+ 7795 1
* 5071 7796
s 7797
* 5071 5
s 7799
* 7800 7794
= 7798 7801
all 7802
spec 748 4771 1178
spec 7803 112 7804
spec 7792 5 7805
refl 7783
law 7807
subst 7784 7783 7779 7806 7808
imp 2258 89
* 5718 7734
= 5748 7811
imp 7812 89
all 7813
imp 7814 89
* 5071 225
s 7816
= 7773 7817
imp 7818 89
all 7819
imp 7820 89
* 7817 5
= 7773 7822
imp 7823 89
all 7824
imp 7825 89
imp 7821 7826
= 5668 17
imp 7828 89
all 7829
imp 7830 89
= 5668 69
imp 7832 89
all 7833
imp 7834 89
imp 7831 7835
all 7836
* 193 475
s 7838
spec 645 7839 1178
spec 7837 5417 7840
spec 7827 7778 7841
= 7 225
imp 7843 89
all 7844
imp 7845 89
= 7748 7817
imp 7847 89
all 7848
imp 7849 89
imp 5745 7850
spec 7851 1 1178
spec 210 1 1178
spec 209 127 7853
spec 648 1 1178
spec 647 127 7855
mp 7732 7856 1178
mp 4158 7854 7857
mp 7810 7858 1178
mp 7846 7852 7859
mp 5752 7842 7860
mp 7815 1178 7861
intro 7862
* 5071 112
s 7864
* 7817 7865
= 7748 7866
imp 7867 89
all 7868
imp 7869 89
subst 1086 1 127 1178 2346
* 476 927
s 7872
* 7873 1
= 7874 5
imp 7875 89
all 7876
imp 7877 89
* 7778 5417
= 1 7811
* 5718 1
* 1 5718
= 7881 7882
spec 66 5417 1178
spec 7883 7778 7884
refl 7779
law 7886
subst 7880 7779 7879 7885 7887
* 3981 1
= 7889 7734
imp 7890 89
all 7891
imp 7892 89
= 7874 7865
imp 7894 89
all 7895
imp 7896 89
* 7865 5
= 7874 7898
imp 7899 89
all 7900
imp 7901 89
imp 7897 7902
* 1048 960
s 7904
* 7905 1
= 7906 17
imp 7907 89
all 7908
imp 7909 89
= 7906 69
imp 7911 89
all 7912
imp 7913 89
imp 7910 7914
all 7915
spec 645 3952 1178
spec 7916 7778 7917
spec 7903 5417 7918
* 3952 17
= 7920 7778
spec 7891 17 1178
mp 7921 7922 1178
intro 7923
mp 7893 7919 7924
subst 7878 7879 7779 7888 7925
subst 7870 127 1 7871 7926
mp 7815 1178 7927
intro 7928
mp 7810 7863 7929
intro 7930
dne 7931
subst 7777 7779 7783 7809 7932
intro 7933
gen 7934
mp 7769 7772 7935
intro 7936
mp 7759 1178 7937
intro 7938
gen 7939
mp 7656 1178 7940
intro 7941
dne 7942
mp 7743 1178 7943
intro 7944
gen 7945
mp 7659 7728 7946
intro 7947
dne 7948
mp 7652 1178 7949
intro 7950
gen 7951
mp 7570 7637 7952
intro 7953
dne 7954
intro 7955
intro 7956
gen 7957
mp 7585 7633 7958
mp 7573 7577 7959
intro 7960
intro 7961
gen 7962
gen 7963
mp 774 7566 7964
intro 7965
s 148
* 17 7967
+ 7968 5
* 112 7969
s 7970
= 7971 1
* 17 17
* 5 7973
* 1 7974
* 1 17
+ 7976 6655
+ 7975 7977
+ 51 7978
s 690
* 7980 7967
= 1 7981
= 7981 1
+ 51 6655
+ 51 7976
* 7984 7985
+ 51 6633
+ 51 6631
* 7987 7988
= 7989 1
+ 7975 6655
+ 7985 7991
* 5 6636
+ 7993 6633
+ 7988 7994
= 7995 1
+ 7976 7991
+ 51 7997
+ 6631 7994
+ 51 7999
= 8000 341
+ 7993 1
+ 6631 8002
+ 6631 1
+ 7993 8004
= 8003 8005
+ 6656 8
+ 6656 1
+ 5 8008
= 8007 8009
all 8010
spec 34 7976 1178
spec 8011 7975 8012
spec 8006 6655 8013
refl 7998
law 8015
subst 8001 7997 7978 8014 8016
+ 7988 1
+ 51 8004
= 8018 8019
+ 6172 1
= 8021 7471
all 8022
spec 23 51 1178
spec 8023 7976 8024
spec 8020 7991 8025
subst 7996 7998 7979 8017 8026
* 51 7985
* 6655 7985
+ 8028 8029
* 51 7988
* 6633 7988
+ 8031 8032
= 8033 1
+ 7985 8029
+ 7988 8032
= 8036 8018
= 8032 1
+ 6655 7975
+ 6633 1
+ 1 6633
= 8040 8041
spec 15 6655 1178
spec 8042 7975 8043
* 6655 7976
+ 6952 8045
* 6633 51
* 6633 6631
+ 8047 8048
= 8049 1
+ 6655 8045
+ 6633 8048
= 8052 8040
= 8048 1
* 1 7973
* 5 8055
* 5 6635
* 17 8057
= 8058 1
* 64 7973
spec 6961 7973 6962
* 59 7973
* 69 6635
* 1 6635
= 8063 8064
= 70 7976
spec 66 5 1178
spec 8066 1 8067
refl 8062
law 8069
subst 8065 59 64 8068 8070
= 1 8063
* 148 1
* 112 59
= 8073 8074
all 8075
spec 86 5 1178
spec 8076 1 8077
spec 84 7973 8078
subst 8072 8062 8056 8079 8070
subst 8059 8062 8060 8071 8080
subst 8059 8060 7975 8061 8081
* 17 7976
* 5 8083
* 112 6631
* 17 8085
= 8086 70
= 8085 1
* 7976 17
* 6631 1
* 5 634
= 8090 8091
spec 85 17 6499
spec 8092 17 8093
* 70 17
* 148 112
= 8096 7128
= 634 7128
spec 66 17 1178
spec 8098 1 8099
refl 8095
law 8101
subst 8097 70 7976 8100 8102
= 1 8096
spec 6891 1 6892
spec 8075 17 8105
subst 8104 8095 8083 8106 8102
subst 8088 8095 8089 8103 8107
subst 8088 8089 8055 8094 8108
refl 8084
law 8110
subst 8087 8083 8055 8109 8111
* 17 634
= 6979 8113
spec 8076 17 8077
spec 8114 7976 8115
subst 8054 8084 8056 8112 8116
subst 8054 8056 7975 8082 8117
refl 8051
law 8119
subst 8053 8045 7975 8118 8120
+ 1 8048
= 8049 8122
spec 53 6655 1178
refl 8046
law 8125
subst 8123 6952 6655 8124 8126
subst 8050 8051 8039 8121 8127
* 6633 341
+ 8047 6979
= 8129 8130
* 6658 8
* 6658 5
+ 8133 6885
= 8132 8134
all 8135
spec 74 6655 1178
spec 8136 51 8137
spec 8131 7976 8138
subst 8038 8046 8039 8128 8139
subst 8038 8039 7991 8044 8140
refl 8035
law 8142
subst 8037 8029 7991 8141 8143
+ 1 8032
= 8033 8145
= 8031 1
* 51 51
* 51 7976
+ 8148 8149
* 51 6631
+ 8148 8151
= 8152 1
+ 51 8149
+ 51 8151
= 8155 341
spec 56 7976 1178
refl 8154
law 8158
subst 8156 8149 7976 8157 8159
+ 1 8151
= 8152 8161
spec 56 51 1178
refl 8150
law 8164
subst 8162 8148 51 8163 8165
subst 8153 8154 7985 8160 8166
* 51 341
+ 8148 55
= 8168 8169
spec 7440 51 7441
spec 8170 7976 8171
subst 8147 8150 7985 8167 8172
refl 8030
law 8174
subst 8146 8028 7985 8173 8175
subst 8034 8035 7992 8144 8176
* 7987 1
+ 55 6979
= 8178 8179
spec 6176 6655 6177
spec 8180 7985 8181
subst 7990 8030 7992 8177 8182
subst 7990 7992 7979 8027 8183
* 7984 739
* 7987 7967
= 8186 8178
= 7967 1
+ 7976 51
+ 1 6631
= 8004 8190
spec 15 7976 1178
spec 8191 51 8192
s 7976
+ 6631 51
= 1 8195
= 8195 1
+ 7976 0
s 8198
+ 6631 0
s 8200
= 8201 193
add0 7976
law 8203
refl 8199
law 8205
subst 8202 8198 7976 8204 8206
addS 7976 0
law 8208
subst 8197 8199 8194 8207 8209
refl 8189
law 8211
subst 8196 8189 8194 8210 8212
= 7967 193
refl 739
law 8215
subst 8214 70 7976 8100 8216
subst 8188 8194 8189 8213 8217
subst 8188 8189 7985 8193 8218
refl 8185
law 8220
subst 8187 739 7985 8219 8221
* 1 7967
= 7981 8223
= 7980 1
+ 6655 51
spec 8042 51 8043
s 6655
+ 6633 51
= 1 8229
= 8229 1
+ 6655 0
s 8232
+ 6633 0
s 8234
= 8235 193
add0 6655
law 8237
refl 8233
law 8239
subst 8236 8232 6655 8238 8240
addS 6655 0
law 8242
subst 8231 8233 8228 8241 8243
refl 8226
law 8245
subst 8230 8226 8228 8244 8246
= 7980 193
spec 8098 5 8099
refl 744
law 8250
subst 8248 69 6655 8249 8251
subst 8225 8228 8226 8247 8252
subst 8225 8226 7984 8227 8253
refl 745
law 8255
subst 8224 744 7984 8254 8256
subst 7983 8185 7986 8222 8257
subst 7983 7986 7979 8184 8258
subst 7982 745 7979 8259 8256
+ 7978 51
+ 6631 6633
+ 7993 8262
+ 8263 51
= 8264 1
+ 51 7977
+ 7975 8266
+ 7993 341
+ 51 8002
= 8268 8269
* 17 6661
+ 8271 8
+ 8271 1
+ 5 8273
= 8272 8274
all 8275
spec 34 7975 1178
spec 8276 51 8277
spec 8270 7977 8278
+ 7977 51
+ 7975 8280
+ 8262 51
+ 7993 8282
= 8283 8002
= 8282 1
+ 7976 7984
+ 6631 341
= 8287 8019
spec 8011 51 8012
spec 8288 6655 8289
+ 7976 8226
+ 6631 8229
= 8292 8004
refl 8291
law 8294
subst 8293 8226 7984 8227 8295
+ 8262 1
+ 6631 8040
= 8297 8298
+ 6656 5
+ 8300 1
= 8301 8007
all 8302
spec 23 7976 1178
spec 8303 6655 8304
spec 8299 51 8305
subst 8285 8291 8286 8296 8306
subst 8285 8286 8266 8290 8307
refl 8281
law 8309
subst 8284 8280 8266 8308 8310
+ 8263 1
+ 7993 8297
= 8312 8313
+ 8271 5
+ 8315 1
= 8316 8272
all 8317
spec 23 7975 1178
spec 8318 7977 8319
spec 8314 51 8320
subst 8265 8281 8267 8311 8321
subst 8265 8267 7979 8279 8322
s 7978
= 1 8264
+ 7978 0
s 8326
+ 8263 0
s 8328
= 8329 193
add0 7978
law 8331
refl 8327
law 8333
subst 8330 8326 7978 8332 8334
addS 7978 0
law 8336
subst 8265 8327 8324 8335 8337
refl 8261
law 8339
subst 8325 8261 8324 8338 8340
= 7971 193
= 7970 1
* 1 6655
+ 8344 5
+ 1 8345
* 17 8346
* 5 6633
+ 8348 17
+ 5 8349
* 112 8350
= 8351 1
* 17 8345
+ 70 8353
* 112 8349
+ 148 8355
= 8356 1
+ 7976 8353
+ 6631 8355
= 8359 8004
= 8355 1
* 17 8344
+ 8362 69
* 112 8348
+ 8364 690
= 8365 1
+ 7975 69
+ 7993 690
= 8368 8002
refl 8367
law 8370
subst 8369 69 6655 8249 8371
+ 1 690
= 8365 8373
= 8364 1
* 17 6655
* 1 8376
* 5 7328
= 8378 59
= 7328 1
* 6655 17
spec 8114 17 8115
* 69 17
= 7334 7128
refl 8383
law 8385
subst 8384 69 6655 8249 8386
= 1 7334
* 690 1
* 112 70
= 8389 8390
spec 6891 5 6892
spec 8391 17 8392
subst 8388 8383 8376 8393 8386
subst 8380 8383 8381 8387 8394
subst 8380 8381 7974 8382 8395
refl 8377
law 8397
subst 8379 8376 7974 8396 8398
* 7976 6655
spec 8092 6655 8093
* 70 6655
* 148 6633
= 8403 6634
refl 8402
law 8405
subst 8404 70 7976 8100 8406
= 1 8403
spec 8075 6655 8105
subst 8408 8402 8362 8409 8406
subst 8375 8402 8400 8407 8410
subst 8375 8400 8377 8401 8411
subst 8375 8377 7975 8399 8412
refl 8363
law 8414
subst 8374 8362 7975 8413 8415
subst 8366 8367 7991 8372 8416
+ 8348 1
* 112 8418
+ 8364 634
= 8419 8420
spec 6858 8344 6859
spec 8421 5 8422
subst 8361 8363 7991 8417 8423
refl 8358
law 8425
subst 8360 8353 7991 8424 8426
+ 1 8355
= 8356 8428
refl 8354
law 8430
subst 8429 70 7976 8100 8431
subst 8357 8358 7997 8427 8432
spec 6858 1 6859
spec 6022 8345 8434
subst 8352 8354 7997 8433 8435
subst 8352 7997 7978 8014 8436
= 7970 634
= 7969 1
+ 8345 1
+ 8349 5
= 8441 1
+ 8344 13
+ 8348 8
+ 5 8418
= 8444 8445
* 17 6658
+ 8447 8
+ 8447 1
+ 5 8449
= 8448 8450
all 8451
spec 34 8344 1178
spec 8452 1 8453
spec 8446 5 8454
+ 8344 8
+ 8348 18
= 8457 8418
refl 8456
law 8459
subst 8458 8 13 6213 8460
+ 8349 1
+ 8348 25
= 8462 8463
+ 8447 5
+ 8465 1
= 8466 8448
all 8467
spec 23 8344 1178
spec 8468 5 8469
spec 8464 1 8470
subst 8442 8456 8443 8461 8471
subst 8442 8443 8346 8455 8472
= 7969 13
= 7968 1
* 5 7985
* 17 7988
= 8477 1
+ 5 8344
spec 5322 8344 5323
* 5 7976
+ 6006 8481
* 17 6631
+ 6009 8483
= 8484 1
+ 5 8481
+ 17 8483
= 8487 25
= 8483 1
* 64 17
spec 6961 17 6962
* 59 17
* 69 112
= 8493 7128
refl 8492
law 8495
subst 8494 59 64 8068 8496
= 1 8493
spec 84 17 8078
subst 8498 8492 8481 8499 8496
subst 8489 8492 8490 8497 8500
subst 8489 8490 8344 8491 8501
refl 8486
law 8503
subst 8488 8481 8344 8502 8504
+ 1 8483
= 8484 8506
refl 8482
law 8508
subst 8507 6006 5 6032 8509
subst 8485 8486 8479 8505 8510
spec 6039 7976 6040
subst 8478 8482 8479 8511 8512
subst 8478 8479 8345 8480 8513
= 7968 70
refl 740
law 8516
subst 8515 739 7985 8219 8517
subst 8475 8476 8345 8514 8518
refl 741
law 8520
subst 8474 740 8345 8519 8521
subst 8439 8440 8346 8473 8522
refl 742
law 8524
subst 8438 741 8346 8523 8525
subst 8343 8347 7978 8437 8526
refl 743
law 8528
subst 8342 742 7978 8527 8529
subst 7972 8324 8261 8341 8530
subst 7972 8261 7979 8323 8531
subst 7972 7979 745 8260 8532
gen 8533
gen 8534
gen 8535
mp 749 7966 8536
intro 8537
* 3024 5
* 3952 1
s 8540
= 8539 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
= 58 225
imp 8549 89
all 8550
spec 4768 193 1178
spec 450 1 1178
mp 450 8552 8553
= 113 127
imp 8555 89
all 8556
imp 8557 89
imp 873 186
imp 4607 8559
spec 7618 17 7619
spec 8560 112 8561
+ 193 5
= 8563 17
spec 754 5 1178
+ 6 17
= 8566 1
+ 51 13
+ 168 5
= 1 8569
= 8569 1
+ 51 17
+ 8572 5
= 8573 1
+ 51 18
= 8575 341
refl 7471
law 8577
subst 8576 8 13 6213 8578
+ 8572 1
+ 51 25
= 8580 8581
spec 8023 5 8024
spec 8582 1 8583
subst 8574 7471 8568 8579 8584
= 8569 13
+ 5 51
spec 5322 51 5323
+ 17 51
= 1 8589
= 8589 1
+ 5 0
s 8592
s 1752
= 8594 193
add0 5
law 8596
refl 8593
law 8598
subst 8595 8592 5 8597 8599
addS 5 0
law 8601
subst 8591 8593 6 8600 8602
refl 8587
law 8604
subst 8590 8587 6 8603 8605
subst 2372 8587 6172 8588 8606
refl 7
law 8608
subst 8586 6 6172 8607 8609
subst 8571 8021 8568 8585 8610
subst 8570 7 8568 8611 8609
+ 341 5
spec 8023 1 8024
spec 8022 5 8614
= 8566 42
+ 1 51
spec 15 1 1178
spec 14 51 8618
= 1 8587
= 8587 1
+ 1 0
s 8622
= 8593 193
add0 1
law 8625
refl 8623
law 8627
subst 8624 8622 1 8626 8628
addS 1 0
law 8630
subst 8621 8623 193 8629 8631
refl 8617
law 8633
subst 8620 8617 193 8632 8634
subst 2371 8617 341 8619 8635
refl 8563
law 8637
subst 8616 193 341 8636 8638
subst 8567 8613 8568 8615 8639
subst 8567 8568 7 8612 8640
subst 8567 7 17 1178 8641
mp 8564 8565 8642
intro 8643
mp 756 8562 8644
mp 8558 8645 1178
mp 5344 8554 8646
* 4918 5
s 7889
= 8648 8649
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
* 3024 1
* 3023 3023
* 3023 8658
s 8659
= 8657 8660
imp 8661 89
all 8662
= 341 3023
imp 8664 89
all 8665
imp 8666 89
spec 688 717 1178
= 341 231
imp 8669 89
all 8670
imp 8671 89
imp 625 8672
imp 5519 8673
spec 632 168 1178
spec 8674 225 8675
mp 5515 8676 5550
mp 4815 8677 1178
mp 8667 8668 8678
* 226 927
s 8680
* 8681 5
s 7874
= 8682 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
* 223 17
* 223 4917
* 8691 8692
+ 8693 5
* 4918 8694
= 8695 8649
imp 8696 89
all 8697
imp 8698 89
* 246 3023
* 1487 8700
+ 8701 1
spec 8688 8702 1178
* 3024 8702
* 3952 8701
s 8705
= 8704 8706
spec 8697 8701 1178
= 8695 1
* 3024 8701
+ 8710 8657
* 4918 8693
+ 8712 8648
= 8713 1
+ 8710 8660
* 4917 4917
* 4917 8716
s 8717
+ 8712 8718
= 8719 1
* 826 8701
s 8721
+ 8710 8722
* 3865 8693
s 8724
+ 8712 8725
= 8726 1
+ 3024 826
* 8728 8701
s 8729
+ 4918 3865
* 8731 8693
s 8732
* 1 8693
s 8734
= 8733 8735
= 1 3981
= 3981 1
+ 246 168
* 8739 475
s 8740
+ 223 246
* 8742 512
s 8743
= 8744 1
+ 3023 826
s 8746
= 1 8731
+ 4918 1
+ 4917 1
s 8750
= 8749 8751
spec 11 3023 1178
spec 8752 826 8753
refl 8728
law 8755
subst 8748 8728 8747 8754 8756
= 8744 193
* 8742 1
+ 234 251
= 8759 8760
+ 226 5
* 8762 1
* 226 1
+ 8764 59
= 8763 8765
all 8766
spec 80 246 1178
spec 8767 168 8768
spec 8761 475 8769
refl 8741
law 8771
subst 8758 8740 8746 8770 8772
subst 8745 8747 8728 8757 8773
* 1 512
s 8775
= 3981 8776
+ 246 17
s 8778
= 1 8742
addS 246 17
law 8781
refl 8739
law 8783
subst 8780 8739 8779 8782 8784
= 226 193
+ 223 112
= 1 8787
refl 8778
law 8789
subst 8788 8778 127 1178 8790
refl 223
law 8792
subst 8786 127 8778 8791 8793
subst 6184 8779 8739 8785 8794
refl 3952
law 8796
subst 8777 223 8739 8795 8797
subst 8738 8741 8728 8774 8798
subst 8737 3952 8728 8799 8797
refl 8730
law 8801
subst 8736 8728 3952 8800 8802
+ 8710 8721
s 8804
+ 8712 8724
s 8806
= 8807 193
= 1 8732
* 8731 1
* 4918 1
* 3865 1
+ 8811 8812
= 8810 8813
+ 8681 5
* 8815 1
* 8681 1
+ 8817 59
= 8816 8818
all 8819
spec 80 3024 1178
spec 8820 826 8821
spec 8814 8701 8822
refl 8729
law 8824
subst 8809 8729 8804 8823 8825
refl 8805
law 8827
subst 8808 8804 8729 8826 8828
addS 8710 8721
law 8830
subst 8727 8805 8730 8829 8831
subst 8727 8730 8706 8803 8832
+ 8712 193
= 8719 8834
= 1 8724
= 8724 1
* 168 1487
* 475 8700
* 8838 8839
* 512 8692
* 1 8841
= 8842 8717
* 246 8691
= 1 8844
= 8844 1
* 168 5
* 246 8847
* 246 17
* 223 8849
= 8850 234
refl 8848
law 8852
subst 8851 8847 475 1178 8853
+ 8348 6631
+ 6655 8855
+ 5 8856
= 1 8850
= 8850 1
+ 5 6655
* 2147 8860
* 2086 6638
= 8862 1
+ 8860 8855
+ 6638 1
+ 17 8040
= 8865 8866
spec 5912 6655 5913
spec 8867 8855 8868
* 51 8860
* 112 8860
+ 8870 8871
* 51 6638
* 127 6638
+ 8873 8874
= 8875 1
+ 8860 8871
+ 6638 8874
= 8878 8865
= 8874 1
+ 6631 8348
+ 1 6656
= 8008 8882
spec 15 6631 1178
spec 8883 8348 8884
* 112 6655
+ 148 8886
* 127 6633
+ 146 8888
= 8889 1
+ 6631 8886
+ 6656 8888
= 8892 8008
= 8888 1
* 5 690
* 17 6626
= 8896 70
refl 8895
law 8898
subst 8897 690 6633 7033 8899
* 6631 17
* 6656 1
* 17 6502
= 8902 8903
spec 8076 112 8077
spec 8904 17 8905
* 148 17
* 146 112
= 8908 7128
refl 8907
law 8910
subst 8909 148 6631 7369 8911
= 1 8908
* 146 1
* 127 70
= 8914 8915
spec 7344 5 7345
spec 8916 17 8917
subst 8913 8907 8886 8918 8911
subst 8894 8907 8901 8912 8919
subst 8894 8901 8895 8906 8920
subst 8894 8895 8348 8900 8921
refl 8891
law 8923
subst 8893 8886 8348 8922 8924
+ 1 8888
= 8889 8926
refl 8887
law 8928
subst 8927 148 6631 7369 8929
subst 8890 8891 8881 8925 8930
* 127 25
+ 146 6502
= 8932 8933
* 225 8
+ 6504 6169
= 8935 8936
all 8937
spec 74 112 1178
spec 8938 5 8939
spec 8934 6655 8940
subst 8880 8887 8881 8931 8941
subst 8880 8881 8855 8885 8942
refl 8877
law 8944
subst 8879 8871 8855 8943 8945
+ 1 8874
= 8875 8947
= 8873 1
* 51 6655
+ 342 8950
+ 2908 7415
= 8952 1
+ 5 8950
+ 17 7415
= 8955 25
spec 56 6655 1178
refl 8954
law 8958
subst 8956 8950 6655 8957 8959
+ 1 7415
= 8952 8961
refl 8951
law 8963
subst 8962 342 5 7429 8964
subst 8953 8954 8860 8960 8965
spec 7436 6655 7442
subst 8949 8951 8860 8966 8967
refl 8872
law 8969
subst 8948 8870 8860 8968 8970
subst 8876 8877 8864 8946 8971
spec 7537 8860 7538
subst 8863 8872 8864 8972 8973
subst 8863 8864 8857 8869 8974
* 2147 8847
* 2086 8849
= 8977 7535
= 8849 1
* 8572 5
* 2147 17
= 8981 1
+ 342 69
+ 2908 690
= 8984 1
+ 5 69
+ 17 690
= 8987 25
refl 8986
law 8989
subst 8988 69 6655 8249 8990
= 8984 8373
refl 8983
law 8993
subst 8992 342 5 7429 8994
subst 8985 8986 8860 8991 8995
= 7516 7519
spec 6176 17 6177
spec 8997 5 8998
subst 8982 8983 8860 8996 8999
= 8849 7976
= 246 1
spec 4418 51 4419
= 1 2171
= 2171 1
= 2179 193
refl 8594
law 9007
subst 9006 1752 17 1754 9008
addS 17 0
law 9010
subst 9005 8594 168 9009 9011
refl 8589
law 9013
subst 9004 8589 168 9012 9014
subst 9002 8589 8572 9003 9015
refl 8847
law 9017
subst 9001 168 8572 9016 9018
subst 8979 8980 8860 9000 9019
refl 8976
law 9021
subst 8978 8847 8860 9020 9022
* 1 8849
= 8850 9024
subst 9025 246 2147 2194 8853
subst 8859 8976 8861 9023 9026
subst 8859 8861 8857 8975 9027
subst 8858 8848 8857 9028 8853
+ 5 6631
* 8572 9030
+ 17 6656
* 2147 9032
= 9033 1
+ 6655 8348
+ 9030 9035
+ 6633 8447
+ 9032 9037
= 9038 1
+ 6631 9035
+ 5 9040
+ 6656 9037
+ 17 9042
= 9043 25
= 9042 1
+ 6655 8881
+ 6656 8447
+ 6633 9047
= 9048 8040
refl 9046
law 9050
subst 9049 8881 8855 8885 9051
+ 6656 8040
+ 6633 8008
= 9053 9054
+ 6771 8
+ 6771 1
+ 5 9057
= 9056 9058
all 9059
spec 34 6631 1178
spec 9060 6655 9061
spec 9055 8348 9062
subst 9045 9046 8856 9052 9063
refl 9041
law 9065
subst 9044 9040 8856 9064 9066
+ 9032 1
+ 17 8008
= 9068 9069
spec 5912 6631 5913
spec 9070 9035 9071
subst 9039 9041 8857 9067 9072
* 51 9030
* 17 9030
+ 9074 9075
* 51 9032
* 112 9032
+ 9077 9078
= 9079 1
+ 9030 9075
+ 9032 9078
= 9082 9068
= 9078 1
+ 69 8483
* 112 6656
+ 690 9086
= 9087 1
+ 6655 8483
+ 6633 9086
= 9090 8040
= 9086 1
* 6655 112
spec 8114 112 8115
* 690 127
= 9095 6494
refl 8493
law 9097
subst 9096 69 6655 8249 9098
= 1 9095
spec 8391 112 8392
subst 9100 8493 8483 9101 9098
subst 9092 8493 9093 9099 9102
subst 9092 9093 8348 9094 9103
refl 9089
law 9105
subst 9091 8483 8348 9104 9106
+ 1 9086
= 9087 9108
refl 9085
law 9110
subst 9109 69 6655 8249 9111
subst 9088 9089 9035 9107 9112
* 112 25
+ 690 634
= 9114 9115
spec 6858 5 6859
spec 9116 6631 9117
subst 9084 9085 9035 9113 9118
refl 9081
law 9120
subst 9083 9075 9035 9119 9121
+ 1 9078
= 9079 9123
= 9077 1
+ 342 8151
* 51 6656
+ 2908 9127
= 9128 1
+ 5 8151
+ 17 9127
= 9131 25
spec 56 6631 1178
refl 9130
law 9134
subst 9132 8151 6631 9133 9135
+ 1 9127
= 9128 9137
refl 9126
law 9139
subst 9138 342 5 7429 9140
subst 9129 9130 9030 9136 9141
spec 7436 6631 7442
subst 9125 9126 9030 9142 9143
refl 9076
law 9145
subst 9124 9074 9030 9144 9146
subst 9080 9081 9036 9122 9147
spec 8997 9030 8998
subst 9034 9076 9036 9148 9149
subst 9034 9036 8857 9073 9150
* 8572 1487
* 2147 8691
= 9153 7516
= 8691 1
* 2147 5
* 2086 17
= 9157 1
+ 342 148
+ 2908 146
= 9160 1
+ 5 148
+ 17 146
= 9163 25
refl 9162
law 9165
subst 9164 148 6631 7369 9166
+ 1 146
= 9160 9168
refl 9159
law 9170
subst 9169 342 5 7429 9171
subst 9161 9162 9030 9167 9172
spec 7537 5 7538
subst 9158 9159 9030 9173 9174
= 8691 7976
refl 1487
law 9177
subst 9176 246 2147 2194 9178
subst 9155 9156 9030 9175 9179
refl 9152
law 9181
subst 9154 1487 9030 9180 9182
* 1 8691
= 8844 9184
refl 8838
law 9186
subst 9185 168 8572 9016 9187
subst 8846 9152 9031 9183 9188
subst 8846 9031 8857 9151 9189
subst 8846 8857 8848 9029 9190
subst 8846 8848 3023 8854 9191
subst 8845 8838 3023 9192 9187
* 4917 1
= 9194 8717
= 1 8841
= 8841 1
* 475 246
* 9198 3023
* 512 223
* 9200 4917
* 1 4917
= 9201 9202
* 512 1
= 9204 8775
spec 66 475 1178
spec 9205 246 9206
refl 9199
law 9208
subst 9203 9198 3023 9207 9209
= 1 9201
* 9200 1
* 512 234
= 9212 9213
* 927 5
* 9215 1
* 927 59
= 9216 9217
all 9218
spec 86 475 1178
spec 9219 246 9220
spec 9214 3023 9221
subst 9211 9199 8839 9222 9209
subst 9197 9199 8658 9210 9223
refl 8839
law 9225
subst 9196 8839 8658 9224 9226
refl 8659
law 9228
subst 9195 8658 8839 9227 9229
subst 8843 3023 8838 9193 9230
* 8691 1
* 3865 9232
* 8844 9204
= 9233 9234
* 3911 59
* 927 1
* 231 9237
= 9236 9238
all 9239
* 226 17
* 9241 59
* 520 70
= 9242 9243
all 9244
all 9245
spec 696 168 1178
spec 9246 475 9247
spec 9240 1487 9248
spec 9235 8700 9249
subst 8837 8840 8659 9231 9250
refl 8721
law 9252
subst 8836 8721 8659 9251 9253
refl 8715
law 9255
subst 8835 8659 8721 9254 9256
subst 8720 8723 8706 8833 9257
+ 8712 1
= 8713 9259
refl 8711
law 9261
subst 9260 8657 8660 1178 9262
subst 8714 8715 8706 9258 9263
+ 8693 1
* 4918 9265
+ 8712 8811
= 9266 9267
* 8681 8
+ 8682 8817
= 9269 9270
all 9271
spec 74 3024 1178
spec 9272 8701 9273
spec 9268 1 9274
subst 8709 8711 8706 9264 9275
mp 8707 8708 9276
intro 9277
mp 8699 8703 9278
intro 9279
mp 8690 1178 9280
intro 9281
gen 9282
mp 8663 8679 9283
intro 9284
dne 9285
mp 8656 1178 9286
intro 9287
gen 9288
mp 8551 8647 9289
intro 9290
dne 9291
mp 8548 1178 9292
intro 9293
gen 9294
mp 218 1178 9295
intro 9296
dne 9297
intro 9298
intro 9299
intro 9300
intro 9301
gen 9302
gen 9303
gen 9304
gen 9305
mp 738 8538 9306
intro 9307
* 6626 69
= 9309 1
* 112 83
* 112 69
* 127 9312
= 9313 1
* 112 6960
* 146 148
= 1 9316
spec 8916 70 8917
refl 692
law 9319
subst 9317 692 9315 9318 9320
= 9313 6502
= 9312 1
* 17 148
= 1 9324
= 9324 1
= 9324 70
refl 6960
law 9328
subst 9327 70 7976 8100 9329
subst 9326 8481 8344 8502 9330
subst 9325 6960 8344 9331 9329
* 17 64
= 8886 1
* 1 69
= 8895 59
refl 9335
law 9337
subst 9336 69 6655 8249 9338
* 7976 5
spec 8092 5 8093
* 70 5
= 8907 7976
refl 9342
law 9344
subst 9343 70 7976 8100 9345
= 1 8907
spec 8075 5 8105
subst 9347 9342 9333 9348 9345
subst 9334 9342 9340 9346 9349
subst 9334 9340 9335 9341 9350
subst 9334 9335 8344 9339 9351
= 9312 634
refl 83
law 9354
subst 9353 59 64 8068 9355
subst 9323 9333 8344 9352 9356
subst 9323 8344 6960 9332 9357
refl 9311
law 9359
subst 9322 83 6960 9358 9360
subst 9314 9315 692 9321 9361
spec 7343 59 7346
subst 9310 9311 692 9362 9363
gen 9364
gen 9365
gen 9366
gen 9367
mp 697 9308 9368
intro 9369
spec 679 1 1178
mp 625 9371 1178
* 168 1
* 17 7973
s 9374
= 9373 9375
imp 9376 89
all 9377
imp 9378 89
s 59
* 6 9380
= 9381 683
spec 9377 9380 1178
s 64
* 193 9384
* 1 1
* 1 9386
s 9387
= 9385 9388
subst 373 5 193 1178 3357
* 6 5
s 9391
* 380 9392
= 9393 1
+ 9386 9387
+ 9386 9395
+ 9386 9396
+ 1 9397
+ 1 9398
+ 1 9399
+ 51 9400
+ 51 9401
* 193 193
* 193 9403
s 9404
* 6 6
* 6 9406
s 9407
= 1 9408
= 9408 1
+ 9401 51
+ 681 682
+ 681 9412
+ 681 9413
+ 5 9414
+ 5 9415
+ 5 9416
+ 51 9417
+ 9418 51
= 9419 1
+ 9400 51
+ 51 9421
+ 9417 51
+ 51 9423
= 9424 341
= 9423 1
+ 51 9399
+ 1 9427
spec 7472 9399 7474
+ 9399 51
+ 1 9430
+ 9416 51
+ 5 9432
= 9433 8
= 9432 1
+ 51 9398
+ 1 9436
spec 7472 9398 7474
+ 9398 51
+ 1 9439
+ 9415 51
+ 5 9441
= 9442 8
= 9441 1
+ 51 9397
+ 1 9445
spec 7472 9397 7474
+ 9397 51
+ 1 9448
+ 9414 51
+ 5 9450
= 9451 8
= 9450 1
+ 51 9396
+ 9386 9454
+ 681 341
+ 681 1
+ 51 9457
= 9456 9458
+ 7973 8
+ 7973 1
+ 5 9461
= 9460 9462
all 9463
spec 34 9386 1178
spec 9464 51 9465
spec 9459 9396 9466
+ 9396 51
+ 9386 9468
+ 9413 51
+ 681 9470
= 9471 9457
= 9470 1
+ 51 9395
+ 9386 9474
spec 9459 9395 9466
+ 9395 51
+ 9386 9477
+ 9412 51
+ 681 9479
= 9480 9457
= 9479 1
+ 51 9387
+ 9386 9483
spec 9459 9387 9466
+ 9387 51
+ 9386 9486
+ 682 51
+ 681 9488
= 9489 9457
+ 682 1
+ 1 682
= 9491 9492
spec 15 9387 1178
spec 9493 51 9494
refl 9487
law 9496
subst 9490 9486 9483 9495 9497
+ 9412 1
+ 681 9491
= 9499 9500
+ 7973 5
+ 9502 1
= 9503 9460
all 9504
spec 23 9386 1178
spec 9505 9387 9506
spec 9501 51 9507
subst 9482 9487 9484 9498 9508
subst 9482 9484 9474 9485 9509
refl 9478
law 9511
subst 9481 9477 9474 9510 9512
+ 9413 1
+ 681 9499
= 9514 9515
spec 9505 9395 9506
spec 9516 51 9517
subst 9473 9478 9475 9513 9518
subst 9473 9475 9454 9476 9519
refl 9469
law 9521
subst 9472 9468 9454 9520 9522
+ 9414 1
+ 681 9514
= 9524 9525
spec 9505 9396 9506
spec 9526 51 9527
subst 9453 9469 9455 9523 9528
subst 9453 9455 9445 9467 9529
refl 9449
law 9531
subst 9452 9448 9445 9530 9532
+ 9415 1
+ 5 9524
= 9534 9535
spec 22 9397 5955
spec 9536 51 9537
subst 9444 9449 9446 9533 9538
subst 9444 9446 9436 9447 9539
refl 9440
law 9541
subst 9443 9439 9436 9540 9542
+ 9416 1
+ 5 9534
= 9544 9545
spec 22 9398 5955
spec 9546 51 9547
subst 9435 9440 9437 9543 9548
subst 9435 9437 9427 9438 9549
refl 9431
law 9551
subst 9434 9430 9427 9550 9552
+ 9417 1
+ 5 9544
= 9554 9555
spec 22 9399 5955
spec 9556 51 9557
subst 9426 9431 9428 9553 9558
subst 9426 9428 9401 9429 9559
refl 9422
law 9561
subst 9425 9421 9401 9560 9562
+ 9418 1
+ 51 9554
= 9564 9565
spec 8023 9400 8024
spec 9566 51 9567
subst 9420 9422 9402 9563 9568
s 9401
= 1 9419
+ 9401 0
s 9572
+ 9418 0
s 9574
= 9575 193
add0 9401
law 9577
refl 9573
law 9579
subst 9576 9572 9401 9578 9580
addS 9401 0
law 9582
subst 9420 9573 9570 9581 9583
refl 9411
law 9585
subst 9571 9411 9570 9584 9586
= 9408 193
= 9407 1
+ 1 9386
+ 1 9590
+ 51 9591
* 341 9592
+ 5 681
+ 5 9594
+ 51 9595
* 6172 9596
= 9597 1
+ 1 9396
+ 9592 9599
+ 5 9413
+ 9596 9601
= 9602 1
+ 9591 9599
+ 51 9604
+ 9595 9601
+ 51 9606
= 9607 341
= 9606 1
+ 9590 9599
+ 1 9610
+ 9594 9601
+ 5 9612
= 9613 8
= 9612 1
+ 9386 9599
+ 1 9616
+ 681 9601
+ 5 9618
= 9619 8
+ 681 8
+ 5 9457
= 9621 9622
spec 9464 1 9465
spec 9623 9396 9624
refl 9617
law 9626
subst 9620 9616 9398 9625 9627
+ 9594 1
= 9629 9622
spec 22 9386 5955
spec 9630 9599 9631
subst 9615 9617 9399 9628 9632
refl 9611
law 9634
subst 9614 9610 9399 9633 9635
+ 9595 1
+ 5 9629
= 9637 9638
spec 22 9590 5955
spec 9639 9599 9640
subst 9609 9611 9400 9636 9641
refl 9605
law 9643
subst 9608 9604 9400 9642 9644
+ 9596 1
+ 51 9637
= 9646 9647
spec 8023 9591 8024
spec 9648 9599 9649
subst 9603 9605 9401 9645 9650
* 51 9592
* 1 9592
+ 9652 9653
* 51 9596
* 5 9596
+ 9655 9656
= 9657 1
+ 9592 9653
+ 9596 9656
= 9660 9646
= 9656 1
* 1 9591
+ 52 9663
* 5 9595
+ 6006 9665
= 9666 1
+ 1 9663
+ 5 9665
= 9669 8
= 9665 1
* 1 9590
+ 9386 9672
* 5 9594
+ 681 9674
= 9675 9457
* 5 8
+ 681 59
= 9677 9678
spec 73 1 6060
spec 9679 9386 9680
refl 9673
law 9682
subst 9676 9672 9395 9681 9683
spec 9679 9590 9680
subst 9671 9673 9396 9684 9685
refl 9668
law 9687
subst 9670 9663 9396 9686 9688
+ 1 9665
= 9666 9690
refl 9664
law 9692
subst 9691 52 1 6068 9693
subst 9667 9668 9599 9689 9694
spec 6075 9591 6076
subst 9662 9664 9599 9695 9696
refl 9659
law 9698
subst 9661 9653 9599 9697 9699
+ 1 9656
= 9657 9701
= 9655 1
* 51 9591
+ 8148 9704
* 51 9595
+ 8148 9706
= 9707 1
+ 51 9704
+ 51 9706
= 9710 341
= 9706 1
* 51 9590
+ 55 9713
* 51 9594
+ 342 9715
= 9716 1
+ 1 9713
+ 5 9715
= 9719 8
= 9715 1
* 51 9386
+ 55 9722
* 51 681
+ 342 9724
= 9725 1
+ 1 9722
+ 5 9724
= 9728 8
spec 56 9386 1178
refl 9727
law 9731
subst 9729 9722 9386 9730 9732
+ 1 9724
= 9725 9734
refl 9723
law 9736
subst 9735 55 1 6561 9737
subst 9726 9727 9590 9733 9738
spec 7440 1 7441
spec 7439 9386 9740
subst 9721 9723 9590 9739 9741
refl 9718
law 9743
subst 9720 9713 9590 9742 9744
+ 1 9715
= 9716 9746
refl 9714
law 9748
subst 9747 55 1 6561 9749
subst 9717 9718 9591 9745 9750
spec 7439 9590 9740
subst 9712 9714 9591 9751 9752
refl 9709
law 9754
subst 9711 9704 9591 9753 9755
+ 1 9706
= 9707 9757
refl 9705
law 9759
subst 9758 8148 51 8163 9760
subst 9708 9709 9592 9756 9761
spec 8170 9591 8171
subst 9703 9705 9592 9762 9763
refl 9654
law 9765
subst 9702 9652 9592 9764 9766
subst 9658 9659 9600 9700 9767
spec 6176 1 6177
spec 6175 9592 9769
subst 9598 9654 9600 9768 9770
subst 9598 9600 9401 9651 9771
* 341 9403
* 6172 9406
= 9774 6173
= 9406 1
* 341 341
* 6172 6172
= 9778 1
+ 341 9590
spec 8022 9590 8614
* 1 341
+ 8168 9782
* 51 6172
* 5 6172
+ 9784 9785
= 9786 1
+ 341 9782
+ 6172 9785
= 9789 8021
= 9785 1
+ 52 9386
+ 6006 681
+ 1 681
= 9793 9794
refl 9792
law 9796
subst 9795 52 1 6068 9797
spec 6075 1 6076
subst 9791 9792 9590 9798 9799
refl 9788
law 9801
subst 9790 9782 9590 9800 9802
+ 1 9785
= 9786 9804
= 9784 1
+ 8148 342
= 9807 1
+ 51 55
+ 51 342
= 9810 341
refl 9809
law 9812
subst 9811 55 1 6561 9813
+ 1 342
= 9807 9815
refl 8169
law 9817
subst 9816 8148 51 8163 9818
subst 9808 9809 341 9814 9819
spec 8170 1 8171
subst 9806 8169 341 9820 9821
refl 9783
law 9823
subst 9805 8168 341 9822 9824
subst 9787 9788 9780 9803 9825
spec 6175 341 9769
subst 9779 9783 9780 9826 9827
subst 9779 9780 9592 9781 9828
* 341 193
* 6172 6
= 9831 6173
refl 9830
law 9833
subst 9832 193 341 8636 9834
* 1 6
= 9406 9836
refl 9403
law 9838
subst 9837 193 341 8636 9839
subst 9776 9830 9777 9835 9840
subst 9776 9777 9592 9829 9841
refl 9773
law 9843
subst 9775 9403 9592 9842 9844
* 1 9406
= 9407 9846
refl 9404
law 9848
subst 9847 193 341 8636 9849
subst 9589 9773 9593 9845 9850
subst 9589 9593 9401 9772 9851
refl 9405
law 9853
subst 9588 9404 9401 9852 9854
subst 9410 9570 9411 9587 9855
subst 9410 9411 9402 9569 9856
subst 9409 9405 9402 9857 9854
+ 51 341
+ 51 9590
* 9859 9860
+ 51 6172
+ 51 9594
* 9862 9863
= 9864 1
+ 1 9599
+ 51 9866
+ 9860 9867
+ 5 9601
+ 51 9869
+ 9863 9870
= 9871 1
+ 9590 9867
+ 51 9873
+ 9594 9870
+ 51 9875
= 9876 341
= 9875 1
+ 9386 9867
+ 1 9879
+ 681 9870
+ 5 9881
= 9882 8
= 9881 1
+ 9386 9866
+ 51 9885
+ 681 9869
+ 51 9887
= 9888 341
= 9887 1
spec 9623 9599 9624
subst 9890 9617 9399 9628 9891
refl 9886
law 9893
subst 9889 9885 9399 9892 9894
spec 9459 9866 9466
subst 9884 9886 9427 9895 9896
refl 9880
law 9898
subst 9883 9879 9427 9897 9899
spec 9630 9867 9631
subst 9878 9880 9428 9900 9901
subst 9878 9428 9401 9429 9902
refl 9874
law 9904
subst 9877 9873 9401 9903 9905
+ 9863 1
+ 51 9629
= 9907 9908
spec 8023 9590 8024
spec 9909 9867 9910
subst 9872 9874 9402 9906 9911
* 51 9860
* 341 9860
+ 9913 9914
* 51 9863
* 6172 9863
+ 9916 9917
= 9918 1
+ 9860 9914
+ 9863 9917
= 9921 9907
= 9917 1
+ 1 9395
+ 9860 9924
+ 5 9412
+ 9863 9926
= 9927 1
+ 9590 9924
+ 51 9929
+ 9594 9926
+ 51 9931
= 9932 341
= 9931 1
+ 9386 9924
+ 1 9935
+ 681 9926
+ 5 9937
= 9938 8
spec 9623 9395 9624
refl 9936
law 9941
subst 9939 9935 9599 9940 9942
spec 9630 9924 9631
subst 9934 9936 9866 9943 9944
refl 9930
law 9946
subst 9933 9929 9866 9945 9947
spec 9909 9924 9910
subst 9928 9930 9867 9948 9949
* 1 9860
+ 9913 9951
* 5 9863
+ 9916 9953
= 9954 1
+ 9860 9951
+ 9863 9953
= 9957 9907
= 9953 1
+ 52 9672
+ 6006 9674
= 9961 1
+ 1 9672
+ 5 9674
= 9964 8
refl 9963
law 9966
subst 9965 9672 9395 9681 9967
+ 1 9674
= 9961 9969
refl 9960
law 9971
subst 9970 52 1 6068 9972
subst 9962 9963 9924 9968 9973
spec 6075 9590 6076
subst 9959 9960 9924 9974 9975
refl 9956
law 9977
subst 9958 9951 9924 9976 9978
+ 1 9953
= 9954 9980
= 9916 1
+ 8148 9713
+ 8148 9715
= 9984 1
+ 51 9713
+ 51 9715
= 9987 341
refl 9986
law 9989
subst 9988 9713 9590 9742 9990
= 9984 9746
refl 9983
law 9993
subst 9992 8148 51 8163 9994
subst 9985 9986 9860 9991 9995
spec 8170 9590 8171
subst 9982 9983 9860 9996 9997
refl 9952
law 9999
subst 9981 9913 9860 9998 10000
subst 9955 9956 9925 9979 10001
spec 6175 9860 9769
subst 9923 9952 9925 10002 10003
subst 9923 9925 9867 9950 10004
refl 9920
law 10006
subst 9922 9914 9867 10005 10007
+ 1 9917
= 9918 10009
refl 9915
law 10011
subst 10010 9913 9860 9998 10012
subst 9919 9920 9868 10008 10013
* 9862 1
+ 55 6173
= 10015 10016
spec 6176 341 6177
spec 10017 9860 10018
subst 9865 9915 9868 10014 10019
subst 9865 9868 9402 9912 10020
* 193 1
s 10022
* 9859 10023
* 9862 9392
= 10025 10015
= 9392 1
+ 9590 51
+ 9594 51
= 10029 1
+ 51 9386
+ 1 10031
spec 7472 9386 7474
+ 9386 51
+ 1 10034
+ 681 51
+ 5 10036
= 10037 8
= 9457 9794
spec 15 9386 1178
spec 10039 51 10040
refl 10035
law 10042
subst 10038 10034 10031 10041 10043
spec 9630 51 9631
subst 10030 10035 10032 10044 10045
subst 10030 10032 9860 10033 10046
s 9590
= 1 10029
+ 9590 0
s 10050
+ 9594 0
s 10052
= 10053 193
add0 9590
law 10055
refl 10051
law 10057
subst 10054 10050 9590 10056 10058
addS 9590 0
law 10060
subst 10030 10051 10048 10059 10061
refl 10028
law 10063
subst 10049 10028 10048 10062 10064
= 9392 193
= 9391 1
* 341 1
* 6172 5
= 10069 1
+ 55 9386
+ 342 681
= 10072 9794
refl 10071
law 10074
subst 10073 55 1 6561 10075
spec 6175 1 9769
subst 10070 10071 9590 10076 10077
= 9391 64
refl 10022
law 10080
subst 10079 193 341 8636 10081
subst 10067 10068 9590 10078 10082
refl 10023
law 10084
subst 10066 10022 9590 10083 10085
subst 10027 10048 10028 10065 10086
subst 10027 10028 9860 10047 10087
refl 10024
law 10089
subst 10026 10023 9860 10088 10090
* 1 9392
= 9393 10092
s 193
= 380 1
+ 341 51
+ 6172 51
= 10097 1
+ 51 8617
+ 51 8587
= 10100 341
refl 10099
law 10102
subst 10101 8617 341 8619 10103
spec 8022 51 8614
subst 10098 10099 9859 10104 10105
s 341
= 1 10097
+ 341 0
s 10109
+ 6172 0
s 10111
= 10112 193
add0 341
law 10114
refl 10110
law 10116
subst 10113 10109 341 10115 10117
addS 341 0
law 10119
subst 10098 10110 10107 10118 10120
refl 10096
law 10122
subst 10108 10096 10107 10121 10123
= 380 193
refl 10094
law 10126
subst 10125 193 341 8636 10127
subst 10095 10107 10096 10124 10128
subst 10095 10096 9859 10106 10129
* 10094 10023
refl 10131
law 10132
subst 10093 10094 9859 10130 10133
subst 9394 10024 9861 10091 10134
subst 9394 9861 9402 10021 10135
subst 9394 9402 9405 9858 10136
subst 9389 193 5 9390 10137
mp 9382 9383 10138
intro 10139
mp 9379 1178 10140
intro 10141
gen 10142
mp 196 9372 10143
intro 10144
dne 10145
intro 10146
gen 10147
mp 689 9370 10148
intro 10149
spec 198 1 1178
= 0 1
imp 10152 89
imp 625 10153
spec 189 0 1178
spec 10154 1 10155
mp 625 10156 1178
subst 1086 1 0 1178 2346
mp 10152 10157 10158
intro 10159
mp 192 10151 10160
intro 10161
gen 10162
mp 680 10150 10163
intro 10164
= 8 246
imp 10166 89
all 10167
imp 10168 89
imp 10169 664
imp 625 10170
all 10171
imp 10172 668
imp 10173 89
imp 10174 89
imp 625 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 676 10180
all 10181
= 8 0
imp 10183 89
all 10184
imp 10185 89
imp 10186 664
imp 625 10187
all 10188
imp 10189 200
imp 10190 89
imp 10191 89
imp 625 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
ind 676
= 59 168
imp 10199 89
all 10200
imp 10201 89
imp 10186 10202
imp 625 10203
all 10204
imp 102 89
imp 10205 10206
imp 10207 89
imp 10208 89
imp 450 10209
imp 10210 89
spec 10195 193 1178
mp 450 1178 8553
= 341 0
imp 10214 89
all 10215
imp 10216 89
spec 181 0 1178
imp 108 625
imp 621 10219
all 10220
spec 125 51 1178
spec 10221 1 10222
spec 10220 0 10223
mp 625 10224 1178
mp 10186 10225 1178
mp 10217 10218 10226
intro 10227
dne 10228
intro 10229
intro 10230
gen 10231
mp 10205 1178 10232
mp 102 10233 5289
intro 10234
mp 10208 10213 10235
intro 10236
mp 10211 10212 10237
intro 10238
mp 10197 10198 10239
= 8 223
imp 10241 89
all 10242
imp 10243 89
imp 10244 664
imp 625 10245
all 10246
imp 873 89
imp 10247 10248
imp 10249 89
imp 10250 89
imp 625 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
* 5 168
= 341 10257
imp 10258 89
all 10259
imp 10260 89
* 17 246
= 59 10262
imp 10263 89
all 10264
imp 10265 89
imp 10169 10266
imp 625 10267
all 10268
= 113 10257
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10269 10274
imp 10275 89
imp 10276 89
imp 10261 10277
imp 10278 89
spec 10254 9836 1178
= 341 168
imp 10281 89
all 10282
imp 10283 89
spec 632 1 1178
spec 631 6 10285
mp 625 10286 1178
spec 450 5 1178
mp 10284 10287 10288
mp 10261 1178 10289
imp 2265 89
= 70 112
imp 10292 89
all 10293
imp 10294 89
= 70 148
imp 10296 89
all 10297
imp 10298 89
imp 10295 10299
spec 645 1 1178
spec 644 5 10301
spec 10300 168 10302
imp 705 370
imp 625 10304
spec 10305 1 1178
mp 625 10306 1178
spec 647 17 7855
spec 209 168 7853
mp 10169 10309 1178
mp 10291 10310 1178
mp 263 10308 10311
mp 660 10307 10312
mp 664 10303 10313
mp 10266 1178 10314
intro 10315
= 64 10257
spec 10264 5 1178
= 7976 10262
subst 1086 1 168 1178 2346
* 1 246
= 251 10321
spec 66 168 1178
spec 10322 5 10323
subst 10319 168 1 10320 10324
mp 10317 10318 10325
intro 10326
mp 10266 1178 10327
intro 10328
mp 10291 10316 10329
intro 10330
dne 10331
intro 10332
intro 10333
gen 10334
mp 10269 1178 10335
= 8 10257
imp 10337 89
all 10338
imp 10339 89
spec 1809 9836 1823
mp 121 10341 1178
spec 655 1 1178
spec 654 6 10343
mp 10284 10344 10288
mp 10340 10342 10345
mp 10273 10336 10346
intro 10347
mp 10276 10290 10348
intro 10349
mp 10279 10280 10350
intro 10351
intro 10352
mp 121 1178 1178
intro 10354
intro 10355
mp 669 1178 10356
intro 10357
dne 10358
mp 121 10353 10359
intro 10360
mp 667 1178 1178
intro 10362
intro 10363
mp 669 1178 10364
intro 10365
dne 10366
mp 667 10361 10367
intro 10368
mp 670 1178 1178
intro 10370
intro 10371
mp 672 1178 10372
intro 10373
dne 10374
mp 670 10369 10375
intro 10376
mp 672 1178 4585
intro 10378
dne 10379
mp 625 10377 10380
intro 10381
mp 673 10382 1178
mp 10256 1178 10383
intro 10384
gen 10385
mp 675 1178 10386
intro 10387
dne 10388
intro 10389
gen 10390
mp 10182 10240 10391
gen 10392
mp 678 10165 10393
intro 10394
+ 6009 1
= 10396 69
imp 10397 89
all 10398
imp 10399 89
= 25 6009
imp 10401 89
all 10402
imp 10403 89
= 113 6844
imp 10405 89
all 10406
imp 10407 89
+ 6844 1
= 10409 5
imp 10410 89
all 10411
imp 10412 89
imp 10413 121
imp 10408 10414
spec 2365 6006 2366
spec 10415 59 10416
= 5 6006
spec 1620 6006 1621
= 1 6009
refl 6006
law 10421
subst 10420 6006 5 6032 10422
mp 10418 10419 10423
mp 10404 10417 10424
= 10409 148
imp 10426 89
all 10427
imp 10428 89
imp 625 10429
imp 7663 10430
= 147 6855
imp 10432 89
all 10433
imp 10434 89
imp 108 10435
imp 5511 10436
all 10437
= 1810 112
imp 10439 89
all 10440
imp 10441 89
* 225 17
+ 10443 1
= 10444 148
imp 10445 89
all 10446
imp 10447 89
imp 108 10448
imp 10442 10449
all 10450
all 10451
spec 157 5 1178
spec 10452 5 10453
spec 10438 51 10454
spec 10431 1 10455
mp 4620 10456 4622
mp 625 10457 1178
mp 10400 10425 10458
intro 10459
gen 10460
gen 10461
mp 656 10395 10462
intro 10463
+ 8589 1
= 10465 8587
imp 10466 89
all 10467
imp 10468 89
= 6723 18
imp 10470 89
all 10471
imp 10472 89
imp 10473 1807
all 10474
spec 166 5 1178
spec 10475 1 10476
spec 164 51 10477
= 169 8587
imp 10479 89
all 10480
imp 10481 89
= 10465 168
imp 10483 89
all 10484
imp 10485 89
+ 2171 1
= 10487 246
imp 10488 89
all 10489
imp 10490 89
= 10487 5
imp 10492 89
all 10493
imp 10494 89
imp 2362 10495
imp 10491 10496
+ 2098 1
= 10498 17
imp 10499 89
all 10500
imp 10501 89
= 10498 5
imp 10503 89
all 10504
imp 10505 89
imp 108 10506
imp 10502 10507
all 10508
spec 125 8587 1178
spec 10509 6 10510
spec 10497 8617 10511
= 8587 6
imp 8591 10495
spec 110 8587 1178
spec 10514 6 10515
refl 6
law 10517
subst 2265 6 6172 8607 10518
subst 8591 6172 6 10519 8588
mp 10513 10516 10520
mp 10486 10512 10521
= 7 8587
imp 10523 89
all 10524
imp 10525 89
= 420 168
imp 10527 89
all 10528
imp 10529 89
imp 186 2362
imp 10530 10531
spec 4683 193 4684
spec 10532 8617 10533
mp 173 10534 1178
= 193 8617
imp 2371 186
spec 110 193 1178
spec 10537 8617 10538
subst 8620 8617 341 8619 8634
subst 2371 341 8617 10540 8636
mp 10536 10539 10541
mp 10526 10535 10542
mp 10482 10522 10543
mp 10469 10478 10544
intro 10545
gen 10546
gen 10547
mp 649 10464 10548
intro 10549
= 6502 690
imp 10551 89
all 10552
imp 10553 89
* 112 64
= 10555 69
spec 10552 64 1178
* 127 6655
= 10558 1
* 634 5
* 6855 17
= 10561 7976
refl 10560
law 10563
subst 10562 634 17 1178 10564
= 1 10561
spec 7344 1 7345
spec 6890 5 10567
subst 10566 10560 10555 10568 10564
subst 10559 10560 69 10565 10569
mp 10556 10557 10570
intro 10571
mp 10554 1178 10572
intro 10573
gen 10574
mp 637 1178 10575
intro 10576
dne 10577
intro 10578
gen 10579
gen 10580
gen 10581
mp 646 10550 10582
intro 10583
+ 8148 1
= 10585 69
imp 10586 89
all 10587
imp 10588 89
= 341 8148
imp 10590 89
all 10591
imp 10592 89
= 10585 5
imp 10594 89
all 10595
imp 10596 89
imp 10597 625
imp 10593 10598
spec 10221 8148 10222
spec 10599 59 10600
= 51 8148
= 51 1
imp 10603 625
spec 110 51 1178
spec 10604 8148 10605
= 1 8148
refl 8148
law 10608
subst 10607 8148 51 8163 10609
mp 10602 10606 10610
mp 10593 10601 10611
= 10585 148
imp 10613 89
all 10614
imp 10615 89
imp 625 10616
imp 811 10617
= 5530 6855
imp 10619 89
all 10620
imp 10621 89
imp 108 10622
imp 701 10623
all 10624
spec 5545 5 5546
spec 10625 51 10626
spec 10618 1 10627
mp 621 10628 1178
mp 625 10629 1178
mp 10589 10612 10630
intro 10631
intro 10632
gen 10633
gen 10634
mp 633 10584 10635
intro 10636
= 0 349
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 347 10642
imp 10643 89
= 0 390
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
imp 388 10649
imp 10650 89
imp 379 10651
= 0 404
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 403 10657
imp 10658 89
imp 399 10659
imp 10660 89
imp 10652 10661
imp 10662 89
imp 4656 10663
imp 360 10664
all 10665
all 10666
imp 10644 89
imp 10667 10668
imp 10669 89
imp 10670 89
imp 10644 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
spec 615 0 1178
* 51 0
s 10678
= 341 10679
imp 10680 89
all 10681
imp 10682 89
* 1 10679
+ 10684 0
= 0 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 10683 10690
imp 10691 89
* 168 0
s 10693
= 7 10694
imp 10695 89
all 10696
imp 10697 89
* 1 10694
+ 10699 5
= 0 10700
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
imp 10698 10705
imp 10706 89
* 382 0
s 10708
= 381 10709
imp 10710 89
all 10711
imp 10712 89
* 1 10709
+ 10714 6
= 0 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 10713 10720
imp 10721 89
imp 379 10722
= 7 10709
imp 10724 89
all 10725
imp 10726 89
+ 10714 5
= 0 10728
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
imp 10727 10733
imp 10734 89
imp 399 10735
imp 10736 89
imp 10723 10737
imp 10738 89
imp 10707 10739
imp 360 10740
all 10741
all 10742
imp 10692 89
imp 10743 10744
imp 10745 89
imp 10746 89
imp 10692 10747
imp 10748 89
spec 10674 0 1178
+ 51 0
= 10751 10679
spec 10681 0 1178
= 10751 1
= 1 10679
= 10679 193
mul0 51
law 10757
refl 10679
law 10759
subst 10756 10678 0 10758 10760
subst 10755 10679 51 10761 10760
add0 51
law 10763
subst 10754 51 10679 10762 10764
mp 10752 10753 10765
intro 10766
mp 10683 1178 10767
* 0 10679
+ 10769 0
= 0 10770
spec 10687 0 1178
= 1 10770
= 10770 1
+ 0 0
add0 0
law 10776
= 10770 8622
= 10769 1
* 0 51
spec 49 51 1178
= 10769 48
refl 10769
law 10783
subst 10782 10679 51 10761 10784
subst 10779 10780 0 10781 10785
refl 10770
law 10787
subst 10778 10769 0 10786 10788
subst 10774 10775 0 10777 10789
subst 10773 10770 0 10790 10788
mp 10771 10772 10791
intro 10792
mp 10689 10768 10793
intro 10794
mp 10692 1178 10795
mp 10743 1178 4696
mp 10692 10797 10795
intro 10798
mp 10746 10796 10799
intro 10800
mp 10749 10750 10801
intro 10802
mp 10676 10677 10803
intro 10804
mp 617 10637 10805
intro 10806
imp 1083 104
imp 2536 10808
all 10809
all 10810
imp 604 10811
all 10812
= 224 343
imp 10814 89
all 10815
imp 10816 89
+ 348 127
= 17 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10817 10823
imp 10824 89
imp 10825 89
imp 419 10826
imp 10827 89
imp 10828 89
imp 356 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 444 104
imp 10837 10838
all 10839
all 10840
ind 604
spec 445 1 1178
mp 444 10843 1178
subst 1086 1 0 10844 2346
spec 445 5 1178
mp 10837 10846 1178
subst 1619 0 1 10845 10847
intro 10848
intro 10849
gen 10850
gen 10851
mp 10841 10842 10852
= 17 193
imp 2264 10854
imp 2267 1619
imp 10856 89
imp 10855 10857
imp 10858 89
imp 10859 89
imp 1670 10860
imp 10861 89
imp 10862 89
all 10863
imp 2323 194
imp 2325 104
imp 10866 89
imp 10865 10867
imp 10868 89
imp 10869 89
imp 1720 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
imp 2253 10875
spec 575 17 1178
spec 10876 5 10877
mp 2536 10878 1178
imp 2323 10854
imp 2325 1619
imp 10881 89
imp 10880 10882
imp 10883 89
imp 10884 89
imp 1720 10885
imp 10886 89
imp 10887 89
all 10888
= 420 1262
imp 10890 89
all 10891
imp 10892 89
+ 1267 112
= 17 10894
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
imp 10893 10899
imp 10900 89
imp 10901 89
imp 1258 10902
imp 10903 89
imp 10904 89
imp 356 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 2796 194
imp 2798 104
imp 10915 89
imp 10914 10916
imp 10917 89
imp 10918 89
imp 10913 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 2308 10924
spec 575 112 1178
spec 10925 5 10926
mp 2446 10927 1178
= 112 17
mp 10881 1178 1178
intro 10930
intro 10931
mp 10883 1178 10932
intro 10933
dne 10934
mp 2325 10935 1178
subst 555 17 1 10936 5830
= 1223 1262
imp 10938 89
all 10939
imp 10940 89
+ 1267 225
= 17 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10941 10947
imp 10948 89
imp 10949 89
imp 1258 10950
imp 10951 89
imp 10952 89
imp 356 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10913 1619
imp 10961 10962
= 420 1337
imp 10964 89
all 10965
imp 10966 89
+ 1342 112
= 17 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 10967 10973
imp 10974 89
imp 10975 89
imp 1334 10976
imp 10977 89
imp 10978 89
imp 356 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 104
imp 1362 10988
all 10989
spec 10990 5 1178
spec 10963 1 10991
mp 1696 10992 1178
mp 1720 10993 1178
subst 1619 1 17 10937 10994
= 112 6
imp 2323 10996
= 112 5
imp 2325 10998
imp 10999 89
imp 10997 11000
mp 10999 1178 1178
intro 11002
intro 11003
mp 11001 1178 11004
intro 11005
dne 11006
mp 2325 11007 1178
subst 5124 5 17 10995 11008
mp 10929 1178 11009
intro 11010
mp 10880 1178 1178
intro 11012
intro 11013
mp 10883 1178 11014
intro 11015
dne 11016
mp 2323 11017 1178
subst 555 17 193 11018 5830
= 168 193
subst 11020 5 1 10994 10518
subst 2372 193 17 11019 11021
mp 10997 1178 1178
intro 11023
intro 11024
mp 11001 1178 11025
intro 11026
dne 11027
mp 2323 11028 1178
subst 5124 6 17 11022 11029
mp 10929 1178 11030
intro 11031
mp 2325 11011 11032
intro 11033
dne 11034
intro 11035
mp 10884 1178 1178
intro 11037
intro 11038
mp 10886 1178 11039
intro 11040
dne 11041
mp 10884 11036 11042
intro 11043
mp 1720 1178 1178
intro 11045
intro 11046
mp 10886 1178 11047
intro 11048
dne 11049
mp 1720 11044 11050
intro 11051
mp 10887 11052 1178
mp 10929 1178 11053
intro 11054
gen 11055
mp 10889 10928 11056
intro 11057
dne 11058
intro 11059
mp 10859 1178 1178
intro 11061
intro 11062
mp 10861 1178 11063
intro 11064
dne 11065
mp 10859 11060 11066
intro 11067
mp 1670 1178 1178
intro 11069
intro 11070
mp 10861 1178 11071
intro 11072
dne 11073
mp 1670 11068 11074
intro 11075
mp 10862 11076 1178
mp 37 1178 11077
intro 11078
gen 11079
mp 10864 10879 11080
intro 11081
dne 11082
intro 11083
intro 11084
gen 11085
gen 11086
intro 11087
gen 11088
mp 10813 10853 11089
mp 605 10807 11090
intro 11091
imp 10864 89
= 112 193
imp 2323 11094
= 112 1
imp 2325 11096
imp 11097 89
imp 11095 11098
imp 11099 89
imp 11100 89
imp 1720 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
s 9241
= 7 11107
imp 11108 89
all 11109
imp 11110 89
* 1 11107
+ 11112 5
= 112 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11111 11118
imp 11119 89
imp 11120 89
all 11121
imp 2828 89
all 11123
imp 11124 89
all 11125
spec 473 5 1178
spec 11126 1 11127
spec 471 112 11128
= 127 193
imp 2796 11130
imp 2798 5124
imp 11132 89
imp 11131 11133
imp 11134 89
imp 11135 89
imp 10913 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
spec 11139 1 1178
= 127 349
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
imp 347 11147
imp 11148 89
= 475 285
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
imp 283 11154
imp 11155 89
= 475 390
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
imp 388 11161
imp 11162 89
imp 379 11163
= 475 404
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 403 11169
imp 11170 89
imp 399 11171
imp 11172 89
imp 11164 11173
imp 11174 89
imp 11156 11175
imp 1104 11176
all 11177
all 11178
= 169 1109
imp 11180 89
all 11181
imp 11182 89
+ 1114 17
= 127 11184
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 11183 11189
imp 11190 89
imp 11191 89
imp 11179 11192
imp 11193 89
imp 11194 89
imp 11149 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
spec 1718 17 1178
= 341 2909
imp 11202 89
all 11203
imp 11204 89
+ 2914 0
= 112 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11205 11211
imp 11212 89
* 382 127
s 11214
= 381 11215
imp 11216 89
all 11217
imp 11218 89
* 1 11215
+ 11220 6
= 225 11221
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
imp 11219 11226
imp 11227 89
imp 379 11228
= 7 11215
imp 11230 89
all 11231
imp 11232 89
+ 11220 5
= 225 11234
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
imp 11233 11239
imp 11240 89
imp 399 11241
imp 11242 89
imp 11229 11243
imp 11244 89
imp 984 11245
imp 516 11246
all 11247
all 11248
imp 11249 11121
imp 11250 89
imp 11251 89
imp 11213 11252
imp 11253 89
spec 11198 5 1178
mp 11213 1178 1178
= 420 1260
imp 11257 89
all 11258
imp 11259 89
* 1014 225
s 11261
= 381 11262
imp 11263 89
all 11264
imp 11265 89
* 1 11262
+ 11267 6
= 475 11268
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 11266 11273
imp 11274 89
imp 561 11275
= 7 11262
imp 11277 89
all 11278
imp 11279 89
+ 11267 5
= 475 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11280 11286
imp 11287 89
imp 563 11288
imp 11289 89
imp 11276 11290
imp 11291 89
imp 3950 11292
imp 11260 11293
* 382 475
s 11295
= 381 11296
imp 11297 89
all 11298
imp 11299 89
* 1 11296
+ 11301 6
= 512 11302
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 11300 11307
imp 11308 89
imp 379 11309
= 7 11296
imp 11311 89
all 11312
imp 11313 89
+ 11301 5
= 512 11315
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
imp 11314 11320
imp 11321 89
imp 399 11322
imp 11323 89
imp 11310 11324
imp 11325 89
imp 840 11326
imp 2277 11327
all 11328
spec 11329 5 1178
spec 11294 1 11330
= 4176 1048
imp 11332 89
all 11333
imp 11334 89
imp 4196 2362
imp 4464 11336
spec 4683 475 4684
spec 11337 476 11338
mp 516 11339 1178
spec 102 475 1178
mp 11335 11340 11341
mp 1052 11331 11342
mp 984 11343 1178
intro 11344
intro 11345
gen 11346
gen 11347
mp 11249 1178 11348
mp 11120 11349 1178
intro 11350
mp 11251 11256 11351
intro 11352
mp 11254 11255 11353
intro 11354
mp 11200 11201 11355
intro 11356
mp 1720 1178 11357
* 1056 17
s 11359
= 381 11360
imp 11361 89
all 11362
imp 11363 89
* 1 11360
+ 11365 6
= 112 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11364 11371
imp 11372 89
= 224 11360
imp 11374 89
all 11375
imp 11376 89
+ 11365 127
= 112 11378
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
imp 11377 11383
imp 11384 89
* 2226 112
s 11386
= 1223 11387
imp 11388 89
all 11389
imp 11390 89
* 1 11387
+ 11392 225
= 127 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11391 11398
imp 11399 89
= 7 11387
imp 11401 89
all 11402
imp 11403 89
+ 11392 5
= 127 11405
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 11404 11410
imp 11411 89
imp 11412 5124
imp 11400 11413
* 2281 127
s 11415
= 169 11416
imp 11417 89
all 11418
imp 11419 89
* 1 11416
+ 11421 17
= 225 11422
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11420 11427
imp 11428 89
= 7 11416
imp 11430 89
all 11431
imp 11432 89
+ 11421 5
= 225 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 11433 11439
imp 11440 89
imp 11441 104
imp 11429 11442
all 11443
imp 3950 104
imp 3938 11445
all 11446
all 11447
= 512 314
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 312 11453
imp 11454 89
= 512 326
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 325 11460
imp 11461 89
imp 11462 104
imp 11455 11463
all 11464
all 11465
all 11466
spec 339 17 1178
spec 11467 5 11468
spec 11448 223 11469
spec 11444 112 11470
spec 11414 193 11471
mp 11385 11472 1178
imp 2323 11373
= 7 11360
imp 11475 89
all 11476
imp 11477 89
+ 11365 5
= 112 11479
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 11478 11484
imp 11485 89
imp 2325 11486
imp 11487 89
imp 11474 11488
= 1223 226
imp 11490 89
all 11491
imp 11492 89
= 1259 476
imp 11494 89
all 11495
imp 11496 89
* 476 112
s 11498
= 7 11499
imp 11500 89
all 11501
imp 11502 89
* 1 11499
+ 11504 5
= 127 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11503 11510
imp 11511 89
= 381 11387
imp 11513 89
all 11514
imp 11515 89
+ 11392 6
= 127 11517
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 11516 11522
imp 11523 89
imp 2796 11524
imp 2798 11412
imp 11526 89
imp 11525 11527
imp 11528 89
imp 11512 11529
imp 11497 11530
imp 1052 11246
all 11532
spec 11533 127 1178
spec 11531 1 11534
spec 92 223 1178
mp 11493 11535 11536
mp 11120 11537 1178
mp 11474 1178 1178
intro 11539
intro 11540
mp 11489 11538 11541
intro 11542
dne 11543
mp 2323 11544 1178
mp 11373 11473 11545
intro 11546
mp 11095 1178 11547
spec 11414 1 11471
mp 11385 11549 1178
mp 11487 1178 1178
intro 11551
intro 11552
mp 11489 11538 11553
intro 11554
dne 11555
mp 2325 11556 1178
mp 11486 11550 11557
intro 11558
mp 11097 11548 11559
intro 11560
mp 11100 11358 11561
intro 11562
mp 11103 11142 11563
intro 11564
mp 11141 1178 11565
intro 11566
gen 11567
mp 11122 11129 11568
intro 11569
dne 11570
intro 11571
mp 499 1178 1178
intro 11573
intro 11574
mp 501 1178 11575
intro 11576
dne 11577
mp 499 11572 11578
intro 11579
mp 483 1178 1178
intro 11581
intro 11582
mp 501 1178 11583
intro 11584
dne 11585
mp 483 11580 11586
intro 11587
mp 502 1178 1178
intro 11589
intro 11590
mp 504 1178 11591
intro 11592
dne 11593
mp 502 11588 11594
intro 11595
mp 504 1178 3686
intro 11597
dne 11598
mp 356 11596 11599
intro 11600
mp 505 11601 1178
mp 11106 1178 11602
intro 11603
gen 11604
mp 507 1178 11605
intro 11606
dne 11607
mp 11093 1178 11608
intro 11609
gen 11610
mp 510 1178 11611
intro 11612
dne 11613
intro 11614
gen 11615
gen 11616
mp 576 11092 11617
intro 11618
imp 301 89
all 11620
+ 788 5
= 11622 17
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 325 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
* 193 5
spec 462 11633 1178
spec 11632 17 11634
imp 333 89
all 11636
imp 11637 89
spec 11636 1 1178
= 11622 225
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
imp 325 11644
imp 11645 89
imp 11646 333
* 718 1
+ 11648 5
= 11649 475
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 2660 11654
imp 11655 89
imp 11656 2669
all 11657
= 294 512
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 283 11663
imp 11664 89
= 512 285
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
imp 283 11670
imp 11671 89
imp 11665 11672
all 11673
all 11674
spec 467 112 1178
spec 11675 17 11676
spec 11658 5 11677
spec 11647 1 11678
mp 301 11679 1178
mp 292 11639 11680
intro 11681
mp 11638 1178 11682
intro 11683
gen 11684
mp 11621 11635 11685
intro 11686
dne 11687
gen 11688
gen 11689
gen 11690
mp 474 11619 11691
intro 11692
mp 283 1178 1178
intro 11694
intro 11695
mp 300 1178 11696
intro 11697
dne 11698
mp 283 1178 11699
mp 298 1178 1178
intro 11701
intro 11702
mp 300 1178 11703
intro 11704
dne 11705
spec 316 1 1178
= 225 1
+ 5403 17
= 11709 42
= 788 313
spec 66 279 1178
spec 11711 1 11712
refl 294
law 11714
subst 11710 293 284 11713 11715
= 1 11709
subst 11717 294 127 1178 11715
subst 11708 294 285 11716 11718
mp 286 11707 11719
intro 11720
mp 318 1178 11721
intro 11722
gen 11723
mp 297 11706 11724
intro 11725
dne 11726
mp 289 11700 11727
intro 11728
intro 11729
gen 11730
gen 11731
gen 11732
gen 11733
mp 468 11693 11734
intro 11735
= 264 168
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
imp 263 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 461 11746
all 11747
= 7 168
imp 11749 89
all 11750
imp 11751 89
+ 9373 5
= 11753 0
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
imp 11752 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
ind 461
+ 58 0
= 11765 0
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 450 11770
imp 11771 89
spec 11761 0 1178
* 193 0
+ 11774 0
= 11775 0
spec 11767 0 1178
* 6 0
+ 11778 0
= 11779 1
mul0 193
law 11781
add0 11774
law 11783
subst 11780 11774 0 11782 11784
mp 11776 11777 11785
intro 11786
mp 11769 10213 11787
intro 11788
mp 11772 11773 11789
intro 11790
mp 11763 11764 11791
+ 234 5
= 11793 246
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
imp 7641 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
mp 455 1178 1178
intro 11804
intro 11805
mp 457 1178 11806
intro 11807
dne 11808
+ 8764 5
= 11810 223
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
imp 7732 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
= 6 246
imp 11821 89
= 2948 223
imp 11823 89
all 11824
imp 11825 89
+ 234 168
= 11827 246
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
imp 11826 11832
imp 11833 89
spec 11818 6 1178
imp 2372 89
= 1015 5
imp 11837 89
all 11838
imp 11839 89
imp 11836 11840
imp 2362 11841
spec 210 6 1178
spec 11842 246 11843
mp 4628 11844 1178
mp 11822 11845 1178
mp 11826 1178 11846
+ 251 6
= 11848 168
spec 11829 1 1178
+ 231 168
= 11851 1
s 264
+ 231 17
s 11854
= 11855 193
refl 11853
law 11857
subst 11856 264 17 1178 11858
addS 251 5
law 11860
subst 11852 11853 168 11859 11861
mp 11849 11850 11862
intro 11863
mp 11831 11847 11864
intro 11865
mp 11834 11835 11866
intro 11867
mp 11820 1178 11868
intro 11869
+ 234 0
= 11871 246
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
imp 5519 11876
imp 11877 89
spec 11818 0 1178
spec 450 112 1178
mp 5519 1178 11880
* 246 193
+ 11882 0
= 11883 168
spec 11873 193 1178
* 223 6
+ 11886 0
= 11887 1
+ 251 246
+ 231 223
= 11890 1
+ 64 1
+ 64 168
= 11892 11893
= 1 223
subst 2265 6 246 1178 10518
refl 246
law 11897
subst 11895 246 6 11896 11898
+ 58 6
refl 11900
law 11901
subst 11894 6 246 11899 11902
subst 11891 11848 168 11862 11903
mulS 246 1
law 11905
add0 11882
law 11907
subst 11888 11882 11889 11906 11908
subst 11888 11889 168 11904 11909
mp 11884 11885 11910
intro 11911
mp 11875 11881 11912
intro 11913
mp 11878 11879 11914
intro 11915
mp 11820 1178 11916
intro 11917
mp 11822 11870 11918
intro 11919
dne 11920
mp 11820 1178 11921
intro 11922
gen 11923
mp 454 11809 11924
intro 11925
dne 11926
intro 11927
mp 263 1178 1178
intro 11929
intro 11930
mp 457 1178 11931
intro 11932
dne 11933
mp 263 11928 11934
mp 11803 1178 11935
intro 11936
gen 11937
mp 460 1178 11938
intro 11939
dne 11940
intro 11941
gen 11942
mp 11748 11792 11943
gen 11944
mp 463 11736 11945
intro 11946
imp 97 450
spec 175 0 1178
spec 11948 1 11949
mp 97 11950 7623
gen 11951
mp 451 11947 11952
intro 11953
= 5 0
= 17 0
= 224 2909
imp 11957 89
all 11958
imp 11959 89
+ 2914 127
= 112 11961
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 11960 11966
imp 11967 89
imp 2922 11096
imp 11968 11969
= 169 2871
imp 11971 89
all 11972
imp 11973 89
+ 2876 17
= 127 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11974 11980
imp 11981 89
= 7 2871
imp 11983 89
all 11984
imp 11985 89
+ 2876 5
= 127 11987
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 11986 11992
imp 11993 89
imp 11994 104
imp 11982 11995
all 11996
= 475 314
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 312 12002
imp 12003 89
= 475 326
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 325 12009
imp 12010 89
imp 12011 104
imp 12004 12012
all 12013
all 12014
all 12015
spec 339 5 1178
spec 12016 1 12017
spec 337 0 12018
spec 11997 17 12019
spec 11970 0 12020
mp 432 12021 1178
mp 356 12022 1178
intro 12023
mp 432 1178 1178
intro 12025
intro 12026
mp 434 1178 12027
intro 12028
dne 12029
mp 432 12024 12030
intro 12031
mp 419 1178 1178
intro 12033
intro 12034
mp 434 1178 12035
intro 12036
dne 12037
mp 419 12032 12038
intro 12039
mp 435 1178 1178
intro 12041
intro 12042
mp 437 1178 12043
intro 12044
dne 12045
mp 435 12040 12046
intro 12047
mp 437 1178 3686
intro 12049
dne 12050
mp 356 12048 12051
intro 12052
mp 438 12053 1178
mp 11956 1178 12054
intro 12055
gen 12056
mp 440 1178 12057
intro 12058
dne 12059
mp 11955 1178 12060
intro 12061
gen 12062
mp 443 1178 12063
intro 12064
dne 12065
intro 12066
gen 12067
mp 446 11954 12068
intro 12069
+ 788 17
= 12071 225
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 312 12076
imp 12077 89
+ 5572 112
= 12079 475
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 5384 12084
imp 12085 89
= 7 4740
imp 12087 89
all 12088
imp 12089 89
+ 5572 5
= 12091 475
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
imp 12090 12096
imp 12097 89
imp 12098 1619
imp 12086 12099
+ 5584 17
= 12101 512
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 4775 12106
imp 12107 89
= 7 4771
imp 12109 89
all 12110
imp 12111 89
+ 5584 5
= 12113 512
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
imp 12112 12118
imp 12119 89
imp 12120 104
imp 12108 12121
all 12122
= 252 927
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 250 12128
imp 12129 89
= 264 927
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 263 12135
imp 12136 89
imp 12137 104
imp 12130 12138
all 12139
all 12140
spec 276 127 1178
spec 12141 278 12142
spec 12123 5 12143
spec 12100 1 12144
+ 4745 5
= 475 12146
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
imp 12090 12151
imp 12152 89
imp 12153 12098
+ 5606 5
= 12155 512
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
imp 831 12160
imp 12161 89
imp 840 12162
all 12163
= 927 285
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
imp 283 12169
imp 12170 89
= 294 927
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
imp 283 12176
imp 12177 89
imp 12171 12178
all 12179
all 12180
spec 305 127 1178
spec 12181 112 12182
spec 12164 17 12183
spec 12154 5 12184
mp 321 12185 1178
mp 12078 12145 12186
spec 12154 1 12184
mp 333 12188 1178
mp 11646 12187 12189
intro 12190
intro 12191
gen 12192
gen 12193
gen 12194
gen 12195
gen 12196
mp 340 12070 12197
intro 12198
mp 291 1178 11696
intro 12200
dne 12201
mp 283 1178 12202
spec 12073 1 1178
= 11709 1
subst 12205 285 127 5321 11716
mp 295 12204 12206
intro 12207
mp 12075 1178 12208
intro 12209
gen 12210
mp 288 5312 12211
intro 12212
dne 12213
mp 298 12203 12214
intro 12215
intro 12216
gen 12217
gen 12218
gen 12219
gen 12220
mp 306 12199 12221
intro 12222
imp 236 89
all 12224
= 232 11854
= 2172 4417
= 127 112
imp 12227 12228
= 2103 13
= 225 5
imp 12230 12231
all 12232
spec 46 112 1178
spec 12233 17 12234
spec 12229 231 12235
+ 9241 127
= 12237 1
= 475 1
+ 8764 112
+ 9241 112
= 12240 12241
imp 660 1619
imp 121 12243
spec 214 5 1178
spec 12244 1 12245
= 420 226
imp 12247 89
all 12248
imp 12249 89
= 224 476
imp 12251 89
all 12252
imp 12253 89
+ 520 112
= 12255 475
+ 8764 127
= 12257 475
imp 12258 204
imp 12256 12259
imp 12254 12260
= 1223 1048
imp 12262 89
all 12263
imp 12264 89
+ 1108 127
= 12266 512
* 476 1
+ 12268 225
= 12269 512
imp 12270 204
imp 12267 12271
imp 12265 12272
all 12273
= 1259 1260
imp 12275 89
all 12276
imp 12277 89
+ 1224 225
= 12279 927
* 1048 1
+ 12281 17
= 12282 927
imp 12283 204
imp 12280 12284
imp 12278 12285
all 12286
all 12287
= 224 1335
imp 12289 89
all 12290
imp 12291 89
+ 1261 112
= 12293 960
* 1260 1
+ 12295 17
= 12296 960
imp 12297 204
imp 12294 12298
imp 12292 12299
all 12300
all 12301
all 12302
= 232 1251
= 235 1251
imp 12305 204
imp 12304 12306
imp 230 12307
all 12308
all 12309
all 12310
all 12311
spec 244 225 1178
spec 12312 127 12313
spec 12303 17 12314
spec 12288 112 12315
spec 12274 1 12316
spec 12261 5 12317
mp 12250 12318 1178
mp 236 12319 1178
mp 233 12320 1178
mp 108 12246 12321
= 1223 476
imp 12323 89
all 12324
imp 12325 89
= 12237 475
= 12240 475
imp 12328 660
imp 12327 12329
imp 12326 12330
= 1259 1048
imp 12332 89
all 12333
imp 12334 89
+ 1108 225
= 12336 512
+ 12268 127
= 12338 512
imp 12339 204
imp 12337 12340
imp 12335 12341
all 12342
= 3423 1260
imp 12344 89
all 12345
imp 12346 89
+ 1224 475
= 12348 927
imp 12349 12284
imp 12347 12350
all 12351
all 12352
spec 12303 112 12314
spec 12353 17 12354
spec 12343 5 12355
spec 12331 1 12356
mp 230 12357 1178
mp 233 12358 1178
mp 236 12359 1178
mp 204 12322 12360
subst 373 5 1 12361 3357
subst 1086 1 5 12362 2346
refl 11854
law 12364
subst 12242 5 1 12363 12365
= 1 12255
refl 235
law 12368
subst 12367 235 225 1178 12369
subst 12239 235 11854 12366 12370
subst 12238 225 11854 12371 1178
mp 12226 12236 12372
mp 10929 1178 12373
intro 12374
gen 12375
mp 12225 1178 12376
intro 12377
dne 12378
mp 37 1178 12379
intro 12380
gen 12381
mp 255 1178 12382
intro 12383
dne 12384
intro 12385
mp 268 1178 1178
intro 12387
intro 12388
mp 270 1178 12389
intro 12390
dne 12391
mp 268 12386 12392
intro 12393
mp 270 1178 11931
intro 12395
dne 12396
mp 263 12394 12397
intro 12398
mp 271 12399 1178
intro 12400
mp 256 1178 1178
intro 12402
intro 12403
mp 258 1178 12404
intro 12405
dne 12406
mp 256 12401 12407
intro 12408
mp 250 1178 1178
intro 12410
intro 12411
mp 258 1178 12412
intro 12413
dne 12414
mp 250 12409 12415
intro 12416
mp 259 12417 1178
intro 12418
intro 12419
gen 12420
gen 12421
gen 12422
gen 12423
mp 277 12223 12424
intro 12425
s 12237
+ 12427 1
= 12428 12237
imp 12429 89
all 12430
imp 12431 89
spec 181 232 1178
+ 12255 1
= 12434 12237
imp 12435 89
all 12436
imp 12437 89
= 12428 12255
imp 12439 89
all 12440
imp 12441 89
+ 11498 225
s 12443
+ 12444 1
* 476 17
+ 12446 127
= 12445 12447
imp 12448 89
all 12449
imp 12450 89
+ 12447 1
= 12452 5
imp 12453 89
all 12454
imp 12455 89
= 12445 5
imp 12457 89
all 12458
imp 12459 89
imp 12456 12460
imp 12451 12461
* 1048 127
+ 12463 475
s 12464
+ 12465 1
= 12466 17
imp 12467 89
all 12468
imp 12469 89
= 12466 5
imp 12471 89
all 12472
imp 12473 89
imp 108 12474
imp 12470 12475
all 12476
s 232
spec 125 12478 1178
spec 12477 235 12479
spec 12462 232 12480
+ 9241 226
+ 12482 1
= 12483 12255
imp 12484 89
all 12485
imp 12486 89
= 12428 12482
imp 12488 89
all 12489
imp 12490 89
+ 11498 476
= 12445 12492
imp 12493 89
all 12494
imp 12495 89
+ 12492 1
= 12497 5
imp 12498 89
all 12499
imp 12500 89
imp 12501 12460
imp 12496 12502
spec 12477 11890 12479
spec 12503 235 12504
+ 9241 223
+ 12506 1
= 12507 12482
imp 12508 89
all 12509
imp 12510 89
= 12428 12506
imp 12512 89
all 12513
imp 12514 89
+ 11498 226
= 12445 12516
imp 12517 89
all 12518
imp 12519 89
+ 12516 1
= 12521 5
imp 12522 89
all 12523
imp 12524 89
imp 12525 12460
imp 12520 12526
+ 231 246
spec 12477 12528 12479
spec 12527 11890 12529
= 12478 12528
= 12427 1
imp 12532 12460
spec 110 12478 1178
spec 12533 12528 12534
= 1 12506
addS 231 112
law 12537
refl 12528
law 12539
subst 12536 12528 12478 12538 12540
mp 12531 12535 12541
mp 12515 12530 12542
+ 9241 1
= 12544 9241
imp 12545 89
all 12546
imp 12547 89
+ 11498 1
= 12549 11498
imp 12550 89
all 12551
imp 12552 89
= 1223 5
imp 12554 89
all 12555
imp 12556 89
+ 11498 5
= 12521 12558
imp 12559 89
all 12560
imp 12561 89
imp 12557 12562
imp 12553 12563
+ 12463 1
= 12565 12463
imp 12566 89
all 12567
imp 12568 89
+ 12463 17
+ 12570 1
+ 12463 5
= 12571 12572
imp 12573 89
all 12574
imp 12575 89
imp 108 12576
imp 12569 12577
all 12578
+ 3537 1
= 12580 112
imp 12581 89
all 12582
imp 12583 89
+ 3537 17
+ 12585 1
= 12586 135
imp 12587 89
all 12588
imp 12589 89
imp 108 12590
imp 12584 12591
all 12592
all 12593
spec 144 231 1178
spec 12594 231 12595
spec 12579 246 12596
spec 12564 223 12597
spec 92 231 1178
mp 12548 12598 12599
mp 230 12600 1178
mp 12511 12543 12601
mp 12491 12505 12602
+ 520 1
= 12604 12255
imp 12605 89
all 12606
imp 12607 89
= 12483 520
imp 12609 89
all 12610
imp 12611 89
= 12497 12446
imp 12613 89
all 12614
imp 12615 89
+ 12446 1
= 12617 5
imp 12618 89
all 12619
imp 12620 89
imp 12621 12501
imp 12616 12622
+ 12463 1048
+ 12624 1
= 12625 17
imp 12626 89
all 12627
imp 12628 89
= 12625 5
imp 12630 89
all 12631
imp 12632 89
imp 108 12633
imp 12629 12634
all 12635
spec 125 11890 1178
spec 12636 234 12637
spec 12623 235 12638
* 226 168
+ 12640 1
= 12641 520
imp 12642 89
all 12643
imp 12644 89
= 12483 12640
imp 12646 89
all 12647
imp 12648 89
* 476 246
= 12497 12650
imp 12651 89
all 12652
imp 12653 89
+ 12650 1
= 12655 5
imp 12656 89
all 12657
imp 12658 89
imp 12659 12501
imp 12654 12660
spec 12636 11886 12637
spec 12661 234 12662
= 11890 11886
= 12482 1
imp 12665 12501
spec 110 11890 1178
spec 12666 11886 12667
= 1 12640
mulS 223 5
law 12670
refl 11886
law 12672
subst 12669 11886 11890 12671 12673
mp 12664 12668 12674
mp 12649 12663 12675
= 12655 1108
imp 12677 89
all 12678
imp 12679 89
imp 2362 12680
imp 11497 12681
= 3423 1048
imp 12683 89
all 12684
imp 12685 89
* 1048 17
+ 12687 1
= 12688 1224
imp 12689 89
all 12690
imp 12691 89
imp 108 12692
imp 12686 12693
all 12694
= 3436 112
imp 12696 89
all 12697
imp 12698 89
* 1260 17
+ 12700 1
= 12701 148
imp 12702 89
all 12703
imp 12704 89
imp 108 12705
imp 12699 12706
all 12707
all 12708
spec 157 223 1178
spec 12709 223 12710
spec 12695 6 12711
spec 12682 1 12712
mp 11493 12713 11536
mp 186 12714 1178
mp 12645 12676 12715
mp 12612 12639 12716
= 235 235
spec 12606 17 1178
mp 12718 12719 12369
intro 12720
mp 12608 12717 12721
mp 12487 12603 12722
mp 12442 12481 12723
= 235 232
= 12255 1
imp 12726 12456
spec 110 235 1178
spec 12727 232 12728
= 1 12237
refl 232
law 12731
subst 12730 232 225 1178 12732
subst 12726 225 232 12733 1178
mp 12725 12729 12734
mp 12438 12724 12735
mp 12432 12433 12736
intro 12737
imp 204 89
spec 221 1 1178
spec 220 5 12740
mp 12739 12741 1178
mp 186 12738 12742
intro 12743
dne 12744
intro 12745
intro 12746
intro 12747
gen 12748
gen 12749
gen 12750
gen 12751
gen 12752
gen 12753
mp 245 12426 12754
intro 12755
imp 1086 89
spec 209 5 7853
imp 668 660
spec 206 5 1178
spec 12759 1 12760
mp 200 12761 1178
mp 204 12758 12762
subst 1086 1 5 1178 2346
mp 104 1622 12764
mp 108 1178 12765
intro 12766
mp 12757 12763 12767
intro 12768
gen 12769
gen 12770
mp 222 12756 12771
intro 12772
spec 4683 1 4684
spec 7617 5 12774
spec 3297 1 3298
mp 108 12776 1178
mp 187 12777 1178
mp 186 12775 12778
mp 204 12779 1178
mp 4665 4666 12780
intro 12781
dne 12782
intro 12783
intro 12784
gen 12785
gen 12786
mp 215 12773 12787
intro 12788
mp 192 10151 1178
= 224 112
imp 12791 89
all 12792
imp 12793 89
spec 12792 1 1178
+ 223 5
= 12796 1
= 1 133
refl 135
law 12799
subst 12798 135 17 1178 12800
subst 555 17 135 12801 5830
= 12796 128
+ 51 4417
+ 112 193
+ 127 6
= 1 12806
= 12806 1
+ 112 341
+ 127 6172
= 12810 1
+ 51 113
+ 51 4239
= 12813 341
spec 2173 1 2174
refl 12812
law 12816
subst 12814 113 4417 12815 12817
spec 2090 1 2096
subst 12811 12812 12804 12818 12819
= 12806 128
refl 12805
law 12822
subst 12821 193 341 8636 12823
subst 12808 12809 12804 12820 12824
subst 12807 12805 12804 12825 12823
+ 2147 1
+ 2086 5
= 12828 1
+ 2086 1
= 12830 2089
spec 8023 112 8024
spec 12831 1 12832
subst 12829 12812 12804 12818 12833
= 12796 13
refl 420
law 12836
subst 12835 246 2147 2194 12837
subst 12797 12827 12804 12834 12838
subst 12797 12804 12805 12826 12839
subst 12803 193 5 9390 12840
subst 12797 135 17 12802 12841
mp 7612 12795 12842
intro 12843
mp 12794 1178 12844
intro 12845
gen 12846
mp 196 12790 12847
intro 12848
dne 12849
mp 7615 1178 12850
intro 12851
= 112 113
= 1 2178
refl 1752
law 12855
subst 12854 1752 17 1754 12856
subst 12853 0 1 10158 12857
subst 11096 25 5 1178 12858
mp 37 1178 12859
intro 12860
dne 12861
mp 7615 1178 12862
intro 12863
mp 192 12852 12864
intro 12865
dne 12866
mp 7615 1178 12867
intro 12868
gen 12869
mp 107 1178 12870
intro 12871
dne 12872
intro 12873
intro 12874
gen 12875
gen 12876
mp 211 12789 12877
intro 12878
imp 186 89
= 8 168
imp 12881 89
all 12882
imp 12883 89
imp 12880 12884
all 12885
imp 206 12886
all 12887
imp 97 89
imp 12889 10186
all 12890
ind 206
mp 97 1178 7623
intro 12893
dne 12894
intro 12895
gen 12896
mp 12891 12892 12897
= 25 246
imp 12899 89
all 12900
imp 12901 89
spec 175 1 1178
spec 174 17 12903
imp 10248 705
spec 12905 1 1178
= 224 6
imp 12907 89
all 12908
imp 12909 89
imp 873 12910
spec 175 17 1178
spec 12911 1 12912
mp 121 12913 1178
subst 4680 193 5 9390 12914
mp 7615 1178 12915
intro 12916
mp 668 12906 12917
mp 660 12904 12918
subst 10244 193 5 9390 12919
mp 12902 1178 12920
intro 12921
gen 12922
mp 196 12790 12923
intro 12924
dne 12925
mp 12884 1178 12926
intro 12927
spec 97 6 1178
subst 10169 0 1 10158 12929
mp 12884 1178 12930
intro 12931
mp 192 12928 12932
intro 12933
dne 12934
intro 12935
gen 12936
intro 12937
gen 12938
mp 12888 12898 12939
mp 207 12879 12940
intro 12941
= 193 0
imp 12943 89
= 6 193
imp 12945 89
all 12946
imp 12947 89
imp 12944 12948
imp 198 12949
all 12950
= 0 0
imp 12952 89
= 0 193
imp 12954 89
all 12955
imp 12956 89
imp 12953 12957
ind 198
refl 0
law 12960
mp 12952 1178 12961
intro 12962
dne 12963
intro 12964
mp 12958 12959 12965
= 193 193
spec 12946 1 1178
refl 193
law 12969
mp 12967 12968 12970
intro 12971
intro 12972
intro 12973
gen 12974
mp 12951 12966 12975
mp 199 12942 12976
intro 12977
mp 186 12775 1178
spec 110 1 1178
spec 109 5 12980
subst 373 5 1 1178 3357
mp 1086 12981 12982
mp 204 12979 12983
mp 4665 4666 12984
intro 12985
intro 12986
gen 12987
gen 12988
mp 190 12978 12989
intro 12990
nz 1
law 12992
+ 5 193
= 12994 8592
+ 1 6
= 12996 8622
= 6 0
imp 12997 12998
+ 1 168
= 13000 13
= 168 5
imp 13001 13002
all 13003
spec 46 193 1178
spec 13004 0 13005
spec 12999 5 13006
+ 17 6
= 13008 1
= 1 1752
refl 8592
law 13011
subst 13010 8592 5 8597 13012
subst 8571 5 8592 13013 1178
+ 17 6172
= 13015 1
+ 17 341
= 13017 8581
spec 6255 51 6256
spec 13018 1 13019
subst 13016 7471 8568 8579 13020
= 13008 25
refl 12994
law 13023
subst 13022 193 341 8636 13024
subst 13009 7470 8568 13021 13025
subst 13009 8568 7 8612 13026
subst 13009 7 8592 13014 13027
mp 12995 13007 13028
mp 12943 12993 13029
mp 89 1178 13030
intro 13031
gen 13032
mp 179 1178 13033
intro 13034
dne 13035
intro 13036
gen 13037
mp 182 12991 13038
intro 13039
spec 10528 1 1178
+ 246 5
= 13042 193
= 1 135
refl 25
law 13045
subst 13044 25 5 1178 13046
subst 373 5 25 13047 3357
= 13042 1
+ 51 42
s 25
s 135
= 1 13052
= 13052 1
+ 42 51
+ 5 112
+ 13056 51
= 13057 1
+ 1 8572
spec 7472 17 7474
+ 1 8589
+ 5 2171
= 13062 8
refl 13061
law 13064
subst 13063 8589 8572 9003 13065
+ 13056 1
= 13067 6253
spec 22 17 5955
spec 13068 51 13069
subst 13058 13061 13059 13066 13070
subst 13058 13059 13050 13060 13071
s 42
= 1 13057
+ 42 0
s 13075
+ 13056 0
s 13077
= 13078 193
add0 42
law 13080
refl 13076
law 13082
subst 13079 13075 42 13081 13083
addS 42 0
law 13085
subst 13058 13076 13073 13084 13086
refl 13055
law 13088
subst 13074 13055 13073 13087 13089
= 13052 193
spec 4418 1 4419
refl 13051
law 13093
subst 13091 25 42 13092 13094
subst 13054 13073 13055 13090 13095
subst 13054 13055 13050 13072 13096
subst 13053 13051 13050 13097 13094
+ 2147 5
= 13099 1
+ 51 135
= 13101 341
refl 8581
law 13103
subst 13102 25 42 13092 13104
= 12827 12812
spec 8023 17 8024
spec 13106 1 13107
subst 13100 8581 13050 13105 13108
= 13042 13
refl 169
law 13111
subst 13110 168 8572 9016 13112
subst 13049 8580 13050 13109 13113
subst 13049 13050 13051 13098 13114
subst 13043 25 5 13048 13115
mp 170 13041 13116
intro 13117
mp 10530 1178 13118
intro 13119
gen 13120
mp 107 1178 13121
intro 13122
dne 13123
intro 13124
gen 13125
gen 13126
mp 176 13040 13127
intro 13128
spec 130 1 1178
+ 113 5
= 13131 18
= 6723 113
= 4239 112
imp 13133 13134
= 4106 8
= 4105 5
imp 13136 13137
all 13138
spec 40 113 1178
spec 13139 17 13140
spec 13135 5 13141
+ 4239 17
= 13143 1
+ 1 13056
+ 133 5
= 1 13146
= 13146 1
+ 17 127
+ 13149 5
= 13150 1
+ 5 4417
spec 32 112 6271
+ 17 4239
= 13154 25
refl 6253
law 13156
subst 13155 113 4417 12815 13157
+ 13149 1
+ 17 128
= 13159 13160
spec 5912 112 5913
spec 13161 1 13162
subst 13151 6253 13152 13158 13163
subst 13151 13152 13145 13153 13164
= 13146 13
spec 2173 5 2174
refl 159
law 13168
subst 13166 135 13056 13167 13169
subst 13148 13067 13145 13165 13170
subst 13147 159 13145 13171 13169
+ 4417 5
+ 5 127
+ 13174 17
= 13175 1
+ 1 135
+ 5 133
= 13178 8
refl 13177
law 13180
subst 13179 135 13056 13167 13181
+ 13174 1
= 13183 6416
spec 22 112 5955
spec 13184 5 13185
subst 13176 13177 13145 13182 13186
= 13143 42
refl 13131
law 13189
subst 13188 113 4417 12815 13190
subst 13144 13173 13145 13187 13191
subst 13144 13145 159 13172 13192
subst 13144 159 18 1178 13193
mp 13132 13142 13194
mp 114 13130 13195
intro 13196
mp 132 1178 13197
intro 13198
gen 13199
mp 162 1178 13200
intro 13201
dne 13202
intro 13203
gen 13204
gen 13205
gen 13206
mp 167 13129 13207
intro 13208
* 225 112
+ 13210 1
= 13211 146
imp 13212 89
all 13213
imp 13214 89
* 475 127
+ 13216 1
= 13217 13210
imp 13218 89
all 13219
imp 13220 89
+ 6631 6502
+ 13210 13222
= 13223 146
spec 13219 13222 1178
+ 6656 64
+ 13216 13226
= 13227 7128
= 1 5794
refl 793
law 13230
subst 13229 793 127 1178 13231
subst 2317 127 793 13232 5320
* 5794 5
+ 6656 13234
+ 13216 13235
* 5794 1
= 13236 13237
= 1 4239
refl 113
law 13240
subst 13239 113 17 1178 13241
subst 555 17 113 13242 5830
= 13236 1
+ 6631 6771
+ 5836 13245
+ 64 13246
* 793 113
* 5794 4239
= 1 13249
= 13249 1
+ 5 225
* 13252 4417
+ 17 475
* 13254 13174
= 13255 1
+ 64 6631
+ 5836 6771
+ 13257 13258
+ 6655 6656
* 127 475
+ 5855 13261
+ 13260 13262
= 13263 1
+ 6631 13258
+ 64 13265
+ 6656 13262
+ 6655 13267
= 13268 6674
+ 6656 5882
+ 5855 8008
= 13270 13271
spec 9060 5836 9061
spec 13272 6771 13273
refl 13266
law 13275
subst 13269 13265 13246 13274 13276
+ 13260 1
+ 6655 8008
= 13278 13279
spec 6791 6631 6792
spec 13280 13258 13281
subst 13264 13266 13247 13277 13282
* 5 4417
* 225 4417
+ 13284 13285
* 17 13174
* 475 13174
+ 13287 13288
= 13289 1
+ 13257 13285
+ 13260 13288
= 13292 13278
= 13288 1
+ 6169 13210
+ 6475 13216
= 13296 1
+ 5836 13210
+ 5855 13216
= 13299 5882
spec 6482 112 6483
refl 13298
law 13302
subst 13300 13210 6771 13301 13303
+ 1 13216
= 13296 13305
refl 13295
law 13307
subst 13306 6169 5836 6484 13308
subst 13297 13298 13258 13304 13309
* 475 8
+ 6475 6481
= 13311 13312
* 512 8
* 512 5
+ 13315 9204
= 13314 13316
all 13317
spec 74 225 1178
spec 13318 1 13319
spec 13313 112 13320
subst 13294 13295 13258 13310 13321
refl 13291
law 13323
subst 13293 13285 13258 13322 13324
+ 1 13288
= 13289 13326
= 13287 1
+ 59 6631
+ 69 6656
= 13330 8882
refl 13329
law 13332
subst 13331 59 64 8068 13333
spec 6023 1 6024
spec 72 112 13335
subst 13328 13329 13257 13334 13336
refl 13286
law 13338
subst 13327 13284 13257 13337 13339
subst 13290 13291 13259 13325 13340
* 13254 1
+ 70 6481
= 13342 13343
* 135 1
+ 634 59
= 13345 13346
all 13347
spec 80 5 1178
spec 13348 225 13349
spec 13344 4417 13350
subst 13256 13286 13259 13341 13351
subst 13256 13259 13247 13283 13352
* 13252 113
* 13254 4239
= 13355 13342
refl 13354
law 13357
subst 13356 113 4417 12815 13358
* 1 4239
= 13249 13360
spec 6116 5 6117
refl 13248
law 13363
subst 13361 793 13252 13362 13364
subst 13251 13354 13253 13359 13365
subst 13251 13253 13247 13353 13366
subst 13250 13248 13247 13367 13364
+ 5836 6631
+ 64 13369
+ 6771 13370
+ 5855 6656
+ 6655 13372
+ 13261 13373
= 13374 1
+ 6771 13369
+ 64 13376
+ 13261 13372
+ 6655 13378
= 13379 6674
= 13378 1
+ 6771 6631
+ 5836 13382
+ 13261 6656
+ 5855 13384
= 13385 5882
+ 13261 1
+ 1 13261
= 13387 13388
spec 15 6771 1178
spec 13389 6631 13390
refl 13383
law 13392
subst 13386 13382 13245 13391 13393
+ 13261 5882
+ 5855 13387
= 13395 13396
* 225 512
+ 13398 8
+ 13398 1
+ 5 13400
= 13399 13401
all 13402
spec 34 6771 1178
spec 13403 5836 13404
spec 13397 6631 13405
subst 13381 13383 13246 13394 13406
refl 13377
law 13408
subst 13380 13376 13246 13407 13409
+ 13261 6674
+ 6655 13387
= 13411 13412
spec 13403 64 13404
spec 13413 13369 13414
subst 13375 13377 13247 13410 13415
* 793 1
+ 6631 13417
+ 6771 13418
+ 13261 13235
= 13420 13387
= 13235 1
+ 64 5836
+ 6631 13423
+ 6655 5855
+ 6656 13425
= 13426 1
+ 6631 5836
+ 64 13428
+ 6656 5855
+ 6655 13430
= 13431 6674
spec 8883 5836 8884
refl 13429
law 13434
subst 13432 13428 13369 13433 13435
+ 6656 6674
= 13437 13279
spec 9060 64 9061
spec 13438 5836 13439
subst 13427 13429 13370 13436 13440
= 13235 8008
= 13234 1
* 13252 1
* 13254 5
= 13445 1
+ 59 6169
+ 69 6475
= 13448 1
+ 64 6169
+ 6655 6475
= 13451 6674
refl 13450
law 13453
subst 13452 6169 5836 6484 13454
= 13448 6488
refl 13447
law 13457
subst 13456 59 64 8068 13458
subst 13449 13450 13423 13455 13459
spec 13344 1 13350
subst 13446 13447 13423 13460 13461
= 13234 64
refl 13417
law 13464
subst 13463 793 13252 13362 13465
subst 13443 13444 13423 13462 13466
refl 13418
law 13468
subst 13442 13417 13423 13467 13469
subst 13422 13424 13370 13441 13470
refl 13419
law 13472
subst 13421 13418 13370 13471 13473
+ 1 13235
= 13236 13475
+ 13210 13418
refl 13477
law 13478
subst 13476 13210 6771 13301 13479
subst 13244 13419 13371 13474 13480
subst 13244 13371 13247 13416 13481
subst 13244 13247 13248 13368 13482
subst 13238 113 17 13243 13483
subst 13228 793 127 13233 13484
mp 13224 13225 13485
intro 13486
mp 13221 1178 13487
intro 13488
gen 13489
mp 116 1178 13490
intro 13491
dne 13492
mp 13215 1178 13493
intro 13494
gen 13495
mp 131 1178 13496
intro 13497
dne 13498
intro 13499
intro 13500
gen 13501
gen 13502
gen 13503
gen 13504
mp 158 13209 13505
intro 13506
+ 225 112
+ 13508 1
= 13509 133
imp 13510 89
all 13511
imp 13512 89
+ 475 127
+ 13514 1
= 13515 13508
imp 13516 89
all 13517
imp 13518 89
+ 13508 8
= 13520 133
spec 13517 8 1178
+ 13514 18
= 13523 4417
+ 5794 1
= 13523 13525
= 13523 1
+ 112 225
+ 5 13528
+ 1 13529
+ 793 113
+ 5794 4239
= 1 13532
= 13532 1
+ 13252 4417
+ 13254 13174
= 13536 1
+ 1 13528
+ 5 13538
spec 32 13528 6271
+ 225 4417
+ 5 13541
+ 475 13174
+ 17 13543
= 13544 25
= 13543 1
+ 1 13508
+ 5 13514
= 13548 8
spec 6116 112 6117
refl 13547
law 13551
subst 13549 13508 13528 13550 13552
+ 512 8
+ 5 4176
= 13554 13555
all 13556
spec 34 225 1178
spec 13557 1 13558
spec 2163 112 13559
subst 13546 13547 13538 13553 13560
refl 13542
law 13562
subst 13545 13541 13538 13561 13563
+ 13254 1
+ 17 2161
= 13565 13566
spec 5912 225 5913
spec 13567 4417 13568
subst 13537 13542 13539 13564 13569
subst 13537 13539 13530 13540 13570
+ 13252 113
+ 13254 4239
= 13573 13565
refl 13572
law 13575
subst 13574 113 4417 12815 13576
+ 1 4239
= 13532 13578
refl 13531
law 13580
subst 13579 793 13252 13362 13581
subst 13534 13572 13535 13577 13582
subst 13534 13535 13530 13571 13583
subst 13533 13531 13530 13584 13581
+ 13528 13
+ 127 475
+ 13587 5964
= 13588 1
+ 1 13252
+ 112 13590
+ 5 13254
+ 127 13592
= 13593 1
+ 112 13252
+ 1 13595
+ 127 13254
+ 5 13597
= 13598 8
+ 127 25
= 13600 13160
spec 2094 5 2095
spec 13601 225 13602
refl 13596
law 13604
subst 13599 13595 13529 13603 13605
spec 6417 13252 6418
subst 13594 13596 13530 13606 13607
+ 225 13
+ 112 13609
+ 475 5964
+ 127 13611
= 13612 128
= 13611 1
+ 1 793
+ 5 5794
= 13616 8
refl 13615
law 13618
subst 13617 793 13252 13362 13619
spec 2163 5 13559
subst 13614 13615 13590 13620 13621
refl 13610
law 13623
subst 13613 13609 13590 13622 13624
+ 13587 1
+ 127 2161
= 13626 13627
spec 2115 225 2116
spec 13628 13 13629
subst 13589 13610 13591 13625 13630
subst 13589 13591 13530 13608 13631
+ 13528 8
+ 13587 18
= 13634 13626
refl 13633
law 13636
subst 13635 8 13 6213 13637
+ 1 18
= 13523 13639
refl 13520
law 13641
subst 13640 13508 13528 13550 13642
subst 13527 13633 13586 13638 13643
subst 13527 13586 13530 13632 13644
subst 13527 13530 13531 13585 13645
subst 13526 113 17 13243 13646
subst 13524 793 127 13233 13647
mp 13521 13522 13648
intro 13649
mp 13519 1178 13650
intro 13651
gen 13652
mp 116 1178 13653
intro 13654
dne 13655
mp 13513 1178 13656
intro 13657
gen 13658
mp 131 1178 13659
intro 13660
dne 13661
intro 13662
intro 13663
gen 13664
gen 13665
gen 13666
gen 13667
mp 145 13507 13668
intro 13669
= 6415 17
spec 10440 8 1178
+ 225 18
= 13673 1
= 13673 13
= 1 4105
subst 13676 4239 112 1178 4246
refl 112
law 13678
subst 2258 112 4239 13677 13679
+ 1 13174
+ 4105 5
= 1 13682
= 13682 1
+ 4414 5
= 13685 1
+ 5 2172
spec 32 127 6271
+ 17 793
= 13689 25
spec 2104 1 2105
refl 6416
law 13692
subst 13690 128 2172 13691 13693
+ 4414 1
+ 17 1810
= 13695 13696
spec 5912 127 5913
spec 13697 1 13698
subst 13686 6416 13687 13694 13699
subst 13686 13687 13681 13688 13700
= 13682 13
spec 2104 5 2105
refl 6723
law 13704
subst 13702 4239 13174 13703 13705
subst 13684 13183 13681 13701 13706
subst 13683 6723 13681 13707 13705
+ 127 13
+ 225 5964
= 13710 1
+ 5 4105
= 13712 8
refl 13578
law 13714
subst 13713 4239 13174 13703 13715
spec 2164 1 2165
spec 2093 5 13717
subst 13711 13578 13681 13716 13718
= 13673 1810
refl 6415
law 13721
subst 13720 8 13 6213 13722
subst 13674 13709 13681 13719 13723
subst 13674 13681 6723 13708 13724
subst 13675 4239 112 13680 13725
subst 13674 113 17 13243 13726
mp 13671 13672 13727
intro 13728
mp 10442 1178 13729
intro 13730
gen 13731
mp 116 1178 13732
intro 13733
dne 13734
mp 1807 1178 13735
intro 13736
gen 13737
mp 116 1178 13738
intro 13739
dne 13740
intro 13741
intro 13742
gen 13743
gen 13744
gen 13745
mp 126 13670 13746
intro 13747
= 8592 1
spec 106 0 1178
= 1752 1
subst 13751 5 1 1178 8597
mp 13749 13750 13752
intro 13753
intro 13754
gen 13755
gen 13756
mp 111 13748 13757
intro 13758
= 8617 193
spec 100 51 1178
subst 1084 193 341 8636 12970
subst 8621 341 193 13762 8619
mp 13760 13761 13763
intro 13764
gen 13765
mp 103 13759 13766
intro 13767
spec 95 1 1178
spec 3 1 1178
mp 3 13769 13770
intro 13771
gen 13772
mp 98 13768 13773
intro 13774
= 8622 1
spec 90 0 1178
mp 13776 13777 8626
intro 13778
gen 13779
mp 93 13775 13780
intro 13781
* 69 193
* 5 193
* 17 13784
= 13783 13785
imp 84 13786
all 13787
* 59 0
* 1 0
* 5 13790
= 13789 13791
ind 84
* 69 0
= 13794 1
* 5 0
* 17 0
= 13797 70
= 1 13796
mul0 1
law 13800
refl 13790
law 13802
subst 13799 13790 0 13801 13803
refl 13796
law 13805
subst 13798 0 13790 13804 13806
= 1 13797
mul0 5
law 13809
subst 13808 13796 0 13810 13806
subst 10152 13796 13791 13807 13811
mul0 59
law 13813
subst 13795 0 13791 13812 13814
mp 13792 13793 13815
* 690 6
= 13817 1
+ 82 69
* 690 5
+ 13820 690
= 13821 1
+ 83 69
+ 9312 690
= 13824 1
+ 59 5
* 17 13826
+ 69 17
* 112 13828
= 13829 634
* 17 6
= 1 13831
mulS 5 1
law 13833
refl 13784
law 13835
subst 13832 13784 13826 13834 13836
refl 13827
law 13838
subst 13830 13826 13784 13837 13839
= 1 13829
+ 69 1
* 112 13842
+ 9312 634
= 13843 13844
spec 6858 59 6859
spec 13845 5 13846
subst 13841 13827 13823 13847 13839
subst 13825 13827 13785 13840 13848
= 13821 8373
refl 13819
law 13851
subst 13850 82 83 1178 13852
subst 13822 13823 13785 13849 13853
mulS 69 1
law 13855
subst 13818 13819 13785 13854 13856
intro 13857
gen 13858
mp 13788 13816 13859
gen 13860
gen 13861
mp 87 13782 13862
intro 13863
* 1802 5
= 13865 1
* 1 18
* 5 1802
= 13868 1
+ 7976 64
+ 6631 6655
= 13871 1
+ 70 64
+ 148 6655
+ 148 1
= 13874 13875
spec 66 1 1178
spec 65 5 13877
refl 13873
law 13879
subst 13876 64 59 13878 13880
+ 1 6655
= 13871 13882
spec 65 17 13877
refl 13870
law 13885
subst 13883 7976 70 13884 13886
subst 13872 13873 77 13881 13887
* 5 113
+ 6631 59
= 13889 13890
spec 73 17 6060
spec 13891 5 13892
subst 13869 13870 77 13888 13893
* 1802 1
* 1 1802
= 13895 13896
spec 66 18 1178
spec 13897 1 13898
subst 13866 13867 77 13894 13899
gen 13900
gen 13901
gen 13902
mp 81 13864 13903
intro 13904
* 17 12994
* 17 193
+ 69 13907
= 13906 13908
imp 72 13909
all 13910
* 5 8622
+ 59 13796
= 13912 13913
ind 72
* 17 8592
= 13916 1
= 69 1
+ 59 0
+ 69 0
= 13920 13842
refl 13919
law 13922
subst 13921 0 13796 13811 13923
= 1 13920
add0 59
law 13926
subst 13925 13919 59 13927 13923
subst 13918 13919 13913 13924 13928
= 13916 70
refl 13912
law 13931
subst 13930 8622 1 8626 13932
subst 13917 59 13913 13929 13933
mp 13914 13915 13934
* 112 13008
= 13936 1
* 17 9
s 18
* 112 13939
= 13940 1
+ 68 17
* 112 18
+ 13943 112
= 13944 1
+ 71 17
+ 690 148
+ 13947 112
= 13948 1
+ 70 17
+ 69 13950
+ 148 112
+ 690 13952
+ 690 1
= 13953 13954
* 112 6
= 1 13956
mulS 17 1
law 13958
refl 13907
law 13960
subst 13957 13907 13950 13959 13961
refl 13951
law 13963
subst 13955 13950 13907 13962 13964
+ 13947 1
+ 690 13875
= 13966 13967
+ 6626 5
+ 13969 1
+ 6626 8
= 13970 13971
all 13972
spec 23 69 1178
spec 13973 70 13974
spec 13968 17 13975
subst 13949 13951 13908 13965 13976
= 13944 4417
refl 13942
law 13979
subst 13978 68 71 1178 13980
subst 13945 13946 13908 13977 13981
mulS 17 8
law 13983
subst 13941 13942 13908 13982 13984
= 13936 634
addS 5 1
law 13987
refl 13906
law 13989
subst 13986 12994 9 13988 13990
subst 13937 13938 13908 13985 13991
intro 13992
gen 13993
mp 13911 13935 13994
gen 13995
gen 13996
mp 75 13905 13997
intro 13998
= 13784 11633
imp 65 14000
all 14001
= 13790 48
ind 65
= 13796 1
* 0 5
= 1 14006
spec 49 1 1178
refl 48
law 14009
subst 14007 48 0 14008 14010
subst 14005 0 48 14011 13801
mp 14003 14004 14012
= 13831 1
= 13828 1
+ 64 5
* 6 17
= 1 14017
spec 62 1 1178
spec 61 5 14019
refl 11633
law 14021
subst 14018 11633 14016 14020 14022
= 13828 42
refl 13826
law 14025
subst 14024 59 64 1178 14026
subst 14015 14016 11633 14023 14027
subst 14014 13826 11633 14028 13834
intro 14029
gen 14030
mp 14002 14013 14031
gen 14032
mp 67 13999 14033
intro 14034
* 6 193
+ 13784 193
= 14036 14037
imp 61 14038
all 14039
+ 13790 0
= 11774 14041
ind 61
= 11778 1
+ 13796 0
= 1 14045
add0 13790
law 14047
refl 14041
law 14049
subst 14046 14041 13790 14048 14050
subst 10152 13790 14041 14051 13804
subst 14044 0 14041 14052 11782
mp 14042 14043 14053
* 168 6
= 14055 1
+ 8847 168
= 14057 1
+ 60 6
+ 69 5
+ 14060 168
= 14061 1
+ 60 5
s 14063
+ 14060 17
s 14065
= 14066 1
+ 13826 1
s 14068
+ 13828 5
s 14070
= 14071 1
+ 13826 193
+ 13828 6
= 14074 12996
refl 14073
law 14076
subst 14075 13826 13784 13837 14077
= 1 14074
addS 13826 1
law 14080
subst 14079 14073 14069 14081 14077
subst 14072 14073 14037 14078 14082
= 14066 193
+ 14060 1
+ 13842 5
= 14085 14086
+ 776 1
+ 13954 5
= 14088 14089
all 14090
spec 29 59 1178
spec 14091 1 14092
spec 14087 5 14093
refl 14064
law 14095
subst 14084 14063 14068 14094 14096
subst 14067 14069 14037 14083 14097
addS 60 5
law 14099
subst 14062 14064 14037 14098 14100
= 14057 13000
subst 14102 58 60 1178 11902
subst 14058 14059 14037 14101 14103
mulS 6 1
law 14105
subst 14056 11900 14037 14104 14106
intro 14107
gen 14108
mp 14040 14054 14109
gen 14110
mp 63 14035 14111
intro 14112
* 51 193
= 14114 193
imp 56 14115
all 14116
= 10678 0
ind 56
mp 14118 14119 10758
* 51 6
= 14121 1
+ 55 51
+ 342 51
= 14124 1
+ 55 0
s 14126
+ 342 0
s 14128
= 14129 1
s 55
= 343 193
refl 14131
law 14133
subst 14132 55 1 1178 14134
= 14129 193
add0 55
law 14137
refl 14127
law 14139
subst 14136 14126 55 14138 14140
subst 14130 14131 193 14135 14141
addS 55 0
law 14143
subst 14125 14127 193 14142 14144
mulS 51 1
law 14146
subst 14122 14123 193 14145 14147
intro 14148
gen 14149
mp 14117 14120 14150
mp 57 14113 14151
intro 14152
= 6006 1
+ 13790 1
+ 13796 5
= 14156 1
= 14156 13
refl 14155
law 14159
subst 14158 13790 0 13801 14160
subst 14157 2 1 13770 14161
mulS 1 0
law 14163
subst 14154 14155 1 14162 14164
gen 14165
mp 54 14153 14166
intro 14167
* 0 193
= 14169 0
imp 49 14170
all 14171
* 0 0
= 14173 0
ind 49
mul0 0
law 14176
mp 14174 14175 14177
* 0 6
= 14179 1
+ 48 0
+ 14006 0
= 14182 1
add0 48
law 14184
subst 14183 48 0 1178 14185
mulS 0 1
law 14187
subst 14180 14181 0 14186 14188
intro 14189
gen 14190
mp 14172 14178 14191
mp 50 14168 14192
intro 14193
= 113 25
imp 14195 10929
= 128 8
= 127 5
imp 14197 14198
all 14199
spec 40 17 1178
spec 14200 5 14201
spec 14196 1 14202
= 135 1
= 13056 1
spec 14 5 8618
subst 14205 13 8 14206 1178
subst 14204 42 8 14207 13092
mp 36 14203 14208
intro 14209
gen 14210
gen 14211
gen 14212
mp 47 14194 14213
intro 14214
+ 17 193
= 14216 12994
imp 14217 37
imp 38 14218
all 14219
= 8592 8622
imp 14221 104
ind 38
subst 13751 8622 1 8626 1178
subst 1619 8592 1 14224 13013
intro 14225
mp 14222 14223 14226
= 13051 9
inj 25 8
law 14229
+ 112 6
= 14231 1
subst 14232 12994 9 13988 1178
= 1 14231
addS 17 1
law 14235
refl 14216
law 14237
subst 14234 14216 13051 14236 14238
subst 13054 14216 9 14233 14239
mp 14228 14230 14240
mp 36 1178 14241
intro 14242
intro 14243
gen 14244
mp 14220 14227 14245
gen 14246
gen 14247
mp 41 14215 14248
intro 14249
+ 112 18
= 14251 1
+ 1802 5
= 14253 1
+ 5964 1
+ 17 112
+ 14256 1
= 14257 6701
spec 5912 17 5913
spec 14258 1 14259
= 14253 13
spec 4418 5 4419
refl 19
law 14263
subst 14261 18 5964 14262 14264
subst 14254 14255 31 14260 14265
= 1 14253
+ 1802 1
= 14268 6700
spec 6725 5 6726
spec 14269 1 14270
subst 14267 19 20 14271 14264
subst 14252 19 31 14266 14272
gen 14273
gen 14274
gen 14275
mp 35 14250 14276
intro 14277
+ 17 13
+ 135 17
= 1 14280
spec 6725 1 6726
spec 5911 5 14282
refl 26
law 14284
subst 14281 26 14279 14283 14285
= 14251 113
refl 20
law 14288
subst 14287 8 13 6213 14289
subst 14252 14279 26 14286 14290
subst 14254 20 26 14291 14271
gen 14292
gen 14293
gen 14294
mp 30 14278 14295
intro 14296
+ 18 193
+ 17 12994
= 14298 14299
imp 21 14300
all 14301
+ 8 0
+ 5 8622
= 14303 14304
ind 21
+ 18 0
= 14307 1
= 18 25
= 1 8592
refl 8622
law 14311
subst 14310 8622 1 8626 14312
refl 8
law 14314
subst 14309 1 8622 14313 14315
add0 8
law 14317
subst 14308 8 14304 14316 14318
mp 14305 14306 14319
+ 1802 6
= 14321 1
s 19
s 14253
= 14324 1
s 20
s 14251
= 14327 1
+ 17 9
+ 112 13939
= 14330 113
= 1 13008
subst 14332 12994 9 13988 13024
refl 14329
law 14334
subst 14331 9 12994 14333 14335
= 1 14330
addS 17 8
law 14338
subst 14337 14329 14326 14339 14335
subst 14328 14329 14299 14336 14340
= 14324 193
refl 14323
law 14343
subst 14342 19 20 1178 14344
subst 14325 14326 14299 14341 14345
addS 18 1
law 14347
subst 14322 14323 14299 14346 14348
intro 14349
gen 14350
mp 14302 14320 14351
gen 14352
gen 14353
mp 24 14297 14354
intro 14355
= 12994 8563
imp 14 14357
all 14358
= 8622 2
ind 14
+ 0 5
= 1 14362
refl 2
law 14364
subst 14363 2 1 13770 14365
subst 13749 1 2 14366 8626
mp 14360 14361 14367
= 13939 1
s 13
= 1 8566
spec 11 1 1178
spec 10 5 14372
subst 14371 8563 14370 14373 8638
= 13939 193
refl 9
law 14376
subst 14375 8 13 1178 14377
subst 14369 14370 8563 14374 14378
subst 13009 9 8563 14379 13988
intro 14380
gen 14381
mp 14359 14368 14382
gen 14383
mp 16 14356 14384
intro 14385
+ 6 193
s 12994
= 14387 14388
imp 10 14389
all 14390
+ 193 0
= 14392 8623
ind 10
+ 6 0
= 14395 1
subst 12945 1 8622 14313 12970
add0 193
law 14398
subst 14396 193 8623 14397 14399
mp 14393 14394 14400
+ 168 6
= 14402 1
s 7
s 8569
= 14405 1
s 9
s 13939
= 14408 193
refl 14407
law 14410
subst 14409 9 12994 14333 14411
= 14405 193
refl 14404
law 14414
subst 14413 7 9 1178 14415
subst 14406 14407 14388 14412 14416
addS 6 1
law 14418
subst 14403 14404 14388 14417 14419
intro 14420
gen 14421
mp 14391 14401 14422
gen 14423
mp 12 14386 14424
intro 14425
+ 0 193
= 14427 193
imp 3 14428
all 14429
= 10775 0
ind 3
mp 14431 14432 10777
+ 0 6
= 14434 1
s 2
s 14362
= 14437 193
refl 14436
law 14439
subst 14438 2 1 1178 14440
addS 0 1
law 14442
subst 14435 14436 193 14441 14443
intro 14444
gen 14445
mp 14430 14433 14446
mp 4 14426 14447"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) :=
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
