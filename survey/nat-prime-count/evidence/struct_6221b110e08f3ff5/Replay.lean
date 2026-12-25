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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
+ 1 10
v n3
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
v n1
* 1 25
s 26
= 3 27
imp 28 6
all 29
imp 30 6
* 2 27
+ 32 0
= 10 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 31 38
imp 39 6
s 10
+ 41 2
v n7
s 43
= 42 44
imp 45 6
all 46
imp 47 6
s 25
+ 49 2
* 41 12
s 51
= 50 52
imp 53 6
all 54
imp 55 6
* 2 52
+ 57 25
= 4 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 56 63
imp 64 6
s 1
+ 66 2
= 67 10
imp 68 6
all 69
imp 70 6
* 25 2
= 72 12
imp 73 6
all 74
imp 75 6
= 2 1
imp 77 6
= 2 10
imp 78 79
imp 76 80
all 81
imp 82 6
imp 71 83
imp 84 6
s 49
+ 86 2
s 41
* 88 12
s 89
= 87 90
imp 91 6
all 92
imp 93 6
* 2 90
+ 95 49
= 4 96
imp 97 6
all 98
imp 99 6
imp 100 6
imp 94 101
imp 102 6
imp 85 103
imp 85 6
= 50 90
imp 106 6
all 107
imp 108 6
+ 95 25
= 4 110
imp 111 6
all 112
imp 113 6
imp 114 6
imp 109 115
imp 116 6
imp 105 117
imp 118 6
imp 104 119
imp 120 6
imp 65 121
imp 48 122
all 123
all 124
s 4
+ 126 2
v n5
s 128
s 129
* 130 25
s 131
= 127 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 4
= 10 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 125 146
imp 147 6
imp 148 6
imp 40 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
v n8
= 42 158
imp 159 6
all 160
imp 161 6
imp 162 122
all 163
all 164
s 12
+ 166 2
v n6
s 168
* 169 25
s 170
= 167 171
imp 172 6
all 173
imp 174 6
* 2 171
+ 176 12
= 10 177
imp 178 6
all 179
imp 180 6
imp 181 6
imp 175 182
imp 183 6
imp 184 6
imp 165 185
imp 186 6
imp 187 6
imp 40 188
imp 189 6
imp 190 6
all 191
imp 192 6
imp 193 6
all 194
imp 195 6
= 25 2
imp 196 197
imp 157 198
imp 24 199
all 200
all 201
all 202
all 203"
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
= 25 112
imp 606 89
all 607
imp 608 89
imp 609 201
imp 117 191
imp 611 89
imp 610 612
imp 613 89
imp 614 610
all 615
all 616
all 617
imp 614 611
all 619
all 620
all 621
= 341 17
imp 623 89
all 624
imp 625 89
= 341 5
imp 627 89
all 628
imp 629 89
= 341 69
imp 631 89
all 632
imp 633 89
imp 630 634
imp 626 635
all 636
all 637
* 112 1
= 639 17
imp 640 89
all 641
imp 642 89
= 639 69
imp 644 89
all 645
imp 646 89
imp 643 647
all 648
all 649
all 650
imp 173 108
all 652
all 653
= 25 69
imp 655 89
all 656
imp 657 89
imp 630 658
all 659
all 660
= 8 112
imp 662 89
all 663
imp 664 89
= 59 17
imp 666 89
all 667
imp 668 89
imp 665 669
imp 630 670
all 671
imp 121 89
imp 672 673
imp 674 89
imp 675 89
imp 630 676
imp 677 89
imp 678 89
all 679
imp 680 89
all 681
all 682
imp 630 197
all 684
* 5 5
* 5 686
s 687
= 58 688
imp 689 89
all 690
imp 691 89
imp 630 692
all 693
* 112 17
* 695 59
* 148 70
= 696 697
all 698
all 699
all 700
all 701
= 341 127
imp 703 89
all 704
imp 705 89
= 8 127
imp 707 89
all 708
imp 709 89
= 59 225
imp 711 89
all 712
imp 713 89
imp 710 714
imp 630 715
all 716
* 168 225
s 718
* 719 5
* 246 225
s 721
* 722 1
s 723
= 720 724
imp 725 89
all 726
imp 727 89
imp 728 89
all 729
imp 730 89
imp 219 731
imp 609 732
imp 717 733
imp 706 734
all 735
all 736
all 737
all 738
s 70
* 5 740
+ 741 1
* 17 742
s 743
s 69
* 745 740
= 744 746
all 747
all 748
all 749
imp 204 370
imp 630 751
all 752
= 7 112
imp 754 89
all 755
imp 756 89
* 6 127
s 758
* 759 1
* 308 17
s 761
= 760 762
imp 763 89
all 764
imp 765 89
imp 757 766
all 767
imp 768 89
all 769
imp 770 89
imp 753 771
imp 626 772
all 773
all 774
s 251
+ 695 5
* 776 777
+ 17 778
* 1 777
+ 780 17
* 781 246
+ 782 5
= 779 783
all 784
all 785
all 786
all 787
* 308 1
= 789 5
imp 790 89
all 791
imp 792 89
+ 225 5
= 794 314
imp 795 89
all 796
imp 797 89
imp 798 89
imp 312 799
imp 800 89
imp 793 801
imp 321 802
all 803
all 804
all 805
all 806
all 807
= 341 112
imp 809 89
all 810
imp 811 89
imp 665 554
imp 630 813
all 814
= 5 314
imp 816 89
all 817
imp 818 89
imp 819 89
imp 312 820
imp 821 89
= 169 225
imp 823 89
all 824
imp 825 89
* 168 475
s 827
= 7 828
imp 829 89
all 830
imp 831 89
* 1 828
+ 833 5
= 512 834
imp 835 89
all 836
imp 837 89
imp 838 89
imp 832 839
imp 840 89
= 112 834
imp 842 89
all 843
imp 844 89
imp 845 89
imp 832 846
imp 847 89
imp 841 848
imp 826 849
all 850
all 851
imp 852 89
imp 822 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 665 858
imp 815 859
imp 812 860
all 861
all 862
all 863
all 864
imp 292 710
all 866
all 867
all 868
all 869
= 128 5
imp 871 89
all 872
imp 873 89
* 168 127
s 875
= 7 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 5
= 112 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
imp 841 889
imp 826 890
all 891
all 892
imp 893 89
all 894
imp 895 89
imp 874 896
imp 672 897
imp 630 898
all 899
all 900
all 901
all 902
s 231
= 420 904
imp 905 89
all 906
imp 907 89
* 1 904
+ 909 112
= 17 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 908 915
imp 916 89
= 169 475
imp 918 89
all 919
imp 920 89
* 168 512
s 922
= 7 923
imp 924 89
all 925
imp 926 89
v n8
* 1 923
+ 929 5
= 928 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 927 935
imp 936 89
imp 937 292
imp 921 938
all 939
all 940
imp 941 89
imp 917 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
all 950
all 951
all 952
all 953
* 168 928
s 955
= 7 956
imp 957 89
all 958
imp 959 89
v n9
* 1 956
+ 962 5
= 961 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 960 968
imp 969 89
imp 970 841
imp 826 971
all 972
all 973
= 169 112
imp 975 89
all 976
imp 977 89
= 225 882
imp 979 89
all 980
imp 981 89
imp 982 89
imp 880 983
imp 984 89
imp 985 841
imp 978 986
imp 974 987
all 988
all 989
all 990
all 991
all 992
all 993
all 994
imp 921 416
all 996
all 997
imp 917 89
imp 998 999
imp 1000 89
imp 1001 89
imp 356 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 399 511
imp 1010 1011
all 1012
all 1013
imp 356 89
imp 419 1015
imp 1016 89
imp 1017 89
imp 356 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
= 112 0
imp 1027 89
hyp
= 169 928
imp 1030 89
all 1031
imp 1032 89
imp 1033 416
all 1034
all 1035
* 476 5
s 1037
= 420 1038
imp 1039 89
all 1040
imp 1041 89
* 1 1038
+ 1043 112
= 17 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1042 1049
imp 1050 89
imp 1051 89
imp 1036 1052
imp 1053 89
imp 1054 89
imp 356 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
= 224 1038
imp 1064 89
all 1065
imp 1066 89
+ 1043 127
= 17 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1067 1073
imp 1074 89
imp 1075 89
imp 1036 1076
imp 1077 89
imp 1078 89
imp 356 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
= 169 961
imp 1088 89
all 1089
imp 1090 89
imp 1091 416
all 1092
all 1093
+ 226 1
s 512
* 1096 5
s 1097
= 1095 1098
imp 1099 89
all 1100
imp 1101 89
* 1 1098
+ 1103 225
= 17 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 1102 1109
imp 1110 89
imp 1111 89
imp 1094 1112
imp 1113 89
imp 1114 89
imp 356 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
= 420 1098
imp 1124 89
all 1125
imp 1126 89
+ 1103 112
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1127 1133
imp 1134 89
imp 1135 89
imp 1094 1136
imp 1137 89
imp 1138 89
imp 356 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
= 17 1
imp 1147 1148
imp 1123 1149
v n10
= 169 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 416
all 1156
all 1157
s 928
* 1159 5
s 1160
= 224 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 127
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
imp 1174 89
imp 1158 1175
imp 1176 89
imp 1177 89
imp 356 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
= 420 1161
imp 1187 89
all 1188
imp 1189 89
+ 1166 112
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1190 1196
imp 1197 89
imp 1198 89
imp 1158 1199
imp 1200 89
imp 1201 89
imp 356 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 104
imp 1186 1211
all 1212
spec 604 112 1029
spec 1213 5 1214
spec 1150 1 1215
imp 826 416
all 1217
all 1218
* 246 5
s 1220
= 1095 1221
imp 1222 89
all 1223
imp 1224 89
* 1 1221
+ 1226 225
= 17 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
imp 1234 89
imp 1219 1235
imp 1236 89
imp 1237 89
imp 356 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
= 246 1
+ 51 17
= 1248 112
imp 706 1249
= 128 51
imp 1251 89
all 1252
imp 1253 89
= 17 0
imp 1254 1255
imp 1256 89
imp 1250 1257
imp 1258 89
= 341 225
imp 1260 89
all 1261
imp 1262 89
imp 1263 703
+ 225 1
= 1265 51
imp 1266 89
all 1267
imp 1268 89
imp 1269 191
imp 1270 89
imp 1264 1271
imp 1272 89
imp 1273 1264
= 25 475
imp 1275 89
all 1276
imp 1277 89
= 8 225
imp 1278 1279
+ 475 1
= 1281 17
imp 1282 89
all 1283
imp 1284 89
imp 1285 191
imp 1286 89
imp 1280 1287
imp 1288 89
imp 1289 1280
all 1290
spec 617 112 1029
spec 1291 51 1292
spec 1274 17 1293
mp 1259 1294 1029
= 0 112
imp 1296 89
= 2 127
imp 1298 89
all 1299
imp 1300 89
= 0 1
imp 1302 89
imp 1303 630
imp 97 1304
spec 210 0 1029
spec 1305 112 1306
spec 97 112 1029
mp 1301 1307 1308
refl 0
law 1310
subst 191 0 112 1029 1311
mp 1027 1029 1312
intro 1313
mp 1297 1309 1314
mp 706 1295 1315
+ 17 51
+ 1 112
= 113 1318
spec 15 17 1029
spec 1319 51 1320
+ 112 51
= 1 1322
= 1322 1
+ 17 0
s 1325
+ 112 0
s 1327
= 1328 193
add0 17
law 1330
refl 1326
law 1332
subst 1329 1325 17 1331 1333
addS 17 0
law 1335
subst 1324 1326 168 1334 1336
refl 1317
law 1338
subst 1323 1317 168 1337 1339
subst 1247 1317 1248 1321 1340
subst 1247 1248 112 1316 1341
subst 1246 168 112 1342 1029
mp 1087 1216 1343
mp 1063 1344 1029
mp 104 1029 1345
intro 1346
= 1 5
spec 445 1 1029
= 224 1221
imp 1350 89
all 1351
imp 1352 89
+ 1226 127
= 17 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1353 1359
imp 1360 89
imp 1361 89
imp 1219 1362
imp 1363 89
imp 1364 89
imp 356 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
subst 1373 112 0 1029 1029
mp 444 1349 1374
refl 1
law 1376
subst 1348 1 0 1375 1377
= 169 51
imp 1379 89
all 1380
imp 1381 89
imp 1382 416
all 1383
all 1384
* 361 5
s 1386
= 341 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 0
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 89
imp 1385 1401
imp 1402 89
imp 1403 89
imp 356 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
= 224 1387
imp 1413 89
all 1414
imp 1415 89
+ 1392 127
= 17 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1416 1422
imp 1423 89
imp 1424 89
imp 1385 1425
imp 1426 89
imp 1427 89
imp 356 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
= 1095 1387
imp 1437 89
all 1438
imp 1439 89
+ 1392 225
= 17 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1440 1446
imp 1447 89
imp 1448 89
imp 1385 1449
imp 1450 89
imp 1451 89
imp 356 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
= 420 1387
imp 1461 89
all 1462
imp 1463 89
+ 1392 112
= 17 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1464 1470
imp 1471 89
imp 1472 89
imp 1385 1473
imp 1474 89
imp 1475 89
imp 356 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 1148
imp 1460 1485
imp 1484 104
imp 1436 1487
all 1488
spec 604 51 1029
spec 1489 5 1490
spec 1486 0 1491
= 169 226
imp 1493 89
all 1494
imp 1495 89
imp 1496 416
all 1497
all 1498
s 246
* 1500 5
s 1501
= 1095 1502
imp 1503 89
all 1504
imp 1505 89
* 1 1502
+ 1507 225
= 17 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1506 1513
imp 1514 89
imp 1515 89
imp 1499 1516
imp 1517 89
imp 1518 89
imp 356 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1273 1270
imp 1289 1286
all 1529
spec 621 112 1029
spec 1530 51 1531
spec 1528 17 1532
mp 1259 1533 1029
= 8 51
imp 1535 89
all 1536
imp 1537 89
= 1 127
refl 112
law 1540
subst 1539 112 0 1029 1541
spec 97 51 1029
subst 1538 0 112 1542 1543
mp 1254 1534 1544
subst 1527 17 0 1545 1029
mp 1436 1492 1546
= 362 0
imp 1548 89
all 1549
imp 1550 89
= 59 0
imp 1552 89
all 1553
imp 1554 89
imp 372 191
imp 1555 1556
all 1557
imp 1558 89
imp 1551 1559
imp 1560 89
imp 1561 89
imp 1562 1484
imp 444 1563
spec 1013 0 1029
spec 1564 0 1565
mp 1026 1566 1029
= 362 51
imp 1568 89
all 1569
imp 1570 89
spec 181 51 1029
= 2 51
imp 1573 89
all 1574
imp 1575 89
= 362 5
imp 1577 89
all 1578
imp 1579 89
imp 97 1580
imp 1551 1581
imp 108 1580
imp 366 1583
all 1584
spec 125 361 1029
spec 1585 0 1586
spec 1582 51 1587
mp 1551 1029 1029
intro 1589
intro 1590
mp 1560 1029 1591
intro 1592
dne 1593
mp 1551 1588 1594
mp 1576 1595 1543
mp 1571 1572 1596
intro 1597
mp 1562 1567 1598
mp 1412 1547 1599
subst 1148 0 1 1378 1600
mp 104 1029 1601
intro 1602
mp 1028 1347 1603
intro 1604
dne 1605
intro 1606
intro 1607
intro 1608
gen 1609
gen 1610
gen 1611
gen 1612
intro 1613
= 0 349
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 347 1619
imp 1620 89
= 0 285
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 283 1626
imp 1627 89
= 0 390
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 388 1633
imp 1634 89
imp 379 1635
= 0 404
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 403 1641
imp 1642 89
imp 399 1643
imp 1644 89
imp 1636 1645
imp 1646 89
imp 1628 1647
imp 360 1648
all 1649
all 1650
imp 1621 89
imp 1651 1652
imp 1653 89
imp 1654 89
imp 1621 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
spec 1024 0 1029
* 51 0
s 1662
= 341 1663
imp 1664 89
all 1665
imp 1666 89
* 1 1663
+ 1668 0
= 0 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1667 1674
imp 1675 89
* 168 0
s 1677
= 7 1678
imp 1679 89
all 1680
imp 1681 89
* 1 1678
+ 1683 5
= 0 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1682 1689
imp 1690 89
* 382 0
s 1692
= 381 1693
imp 1694 89
all 1695
imp 1696 89
* 1 1693
+ 1698 6
= 0 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1697 1704
imp 1705 89
imp 379 1706
= 7 1693
imp 1708 89
all 1709
imp 1710 89
+ 1698 5
= 0 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1711 1717
imp 1718 89
imp 399 1719
imp 1720 89
imp 1707 1721
imp 1722 89
imp 1691 1723
imp 360 1724
all 1725
all 1726
imp 1676 89
imp 1727 1728
imp 1729 89
imp 1730 89
imp 1676 1731
imp 1732 89
spec 1658 0 1029
+ 51 0
= 1735 1663
spec 1665 0 1029
= 1735 1
= 1 1663
= 1663 193
mul0 51
law 1741
refl 1663
law 1743
subst 1740 1662 0 1742 1744
subst 1739 1663 51 1745 1744
add0 51
law 1747
subst 1738 51 1663 1746 1748
mp 1736 1737 1749
intro 1750
mp 1667 1029 1751
* 0 1663
+ 1753 0
= 0 1754
spec 1671 0 1029
= 1 1754
= 1754 1
+ 0 0
add0 0
law 1760
+ 1 0
= 1754 1762
= 1753 1
* 0 51
spec 49 51 1029
= 1753 48
refl 1753
law 1768
subst 1767 1663 51 1745 1769
subst 1764 1765 0 1766 1770
refl 1754
law 1772
subst 1763 1753 0 1771 1773
subst 1758 1759 0 1761 1774
subst 1757 1754 0 1775 1773
mp 1755 1756 1776
intro 1777
mp 1673 1752 1778
intro 1779
mp 1676 1029 1780
= 169 17
imp 1782 89
all 1783
imp 1784 89
spec 181 5 1029
= 2 17
imp 1787 89
all 1788
imp 1789 89
= 420 0
imp 1791 89
all 1792
imp 1793 89
= 420 5
imp 1795 89
all 1796
imp 1797 89
imp 97 1798
imp 1794 1799
= 224 17
imp 1801 89
all 1802
imp 1803 89
= 224 5
imp 1805 89
all 1806
imp 1807 89
imp 108 1808
imp 1804 1809
all 1810
spec 125 6 1029
spec 1811 0 1812
spec 1800 5 1813
mp 360 1814 1029
spec 97 5 1029
mp 1790 1815 1816
mp 1785 1786 1817
intro 1818
dne 1819
intro 1820
intro 1821
gen 1822
gen 1823
mp 1727 1029 1824
mp 1676 1825 1780
intro 1826
mp 1730 1781 1827
intro 1828
mp 1733 1734 1829
intro 1830
mp 1660 1661 1831
intro 1832
mp 1026 1614 1833
intro 1834
= 169 1096
imp 1836 89
all 1837
imp 1838 89
imp 1839 416
all 1840
all 1841
s 226
* 1843 5
s 1844
= 224 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 127
= 17 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
imp 1858 89
imp 1842 1859
imp 1860 89
imp 1861 89
imp 356 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
= 169 1159
imp 1871 89
all 1872
imp 1873 89
imp 1874 416
all 1875
all 1876
s 476
* 1878 5
s 1879
= 1095 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 225
= 17 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
imp 1893 89
imp 1877 1894
imp 1895 89
imp 1896 89
imp 356 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
= 7 719
imp 1906 89
all 1907
imp 1908 89
* 1 719
+ 1910 5
= 475 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1909 1916
imp 1917 89
imp 1918 292
imp 1874 1919
all 1920
all 1921
imp 1922 89
imp 1893 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
s 1096
* 1931 5
s 1932
= 420 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 112
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
s 961
= 169 1947
imp 1948 89
all 1949
imp 1950 89
imp 841 292
imp 1951 1952
all 1953
all 1954
imp 1955 89
imp 1946 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
= 961 930
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 927 1969
imp 1970 89
imp 1971 292
imp 921 1972
all 1973
all 1974
imp 1975 89
imp 917 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
all 1984
all 1985
spec 953 5 1029
spec 1986 1 1987
spec 951 246 1988
spec 1964 17 1989
imp 1951 416
all 1991
all 1992
+ 476 1
= 1994 1933
imp 1995 89
all 1996
imp 1997 89
+ 1938 475
= 17 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1998 2004
imp 2005 89
imp 2006 89
imp 1993 2007
imp 2008 89
imp 2009 89
imp 356 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
s 1151
= 169 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 416
all 2024
all 2025
+ 1096 1
s 1159
* 2028 5
s 2029
= 2027 2030
imp 2031 89
all 2032
imp 2033 89
* 1 2030
+ 2035 512
= 17 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
imp 2043 89
imp 2026 2044
imp 2045 89
imp 2046 89
imp 356 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
= 362 475
imp 2056 89
all 2057
imp 2058 89
= 59 512
imp 2060 89
all 2061
imp 2062 89
= 1 475
imp 372 2064
imp 2063 2065
all 2066
imp 2067 89
imp 2059 2068
imp 2069 89
+ 1843 1
= 2071 1880
imp 2072 89
all 2073
imp 2074 89
+ 1885 226
= 17 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 2070 2083
imp 2070 89
imp 2085 1893
imp 2086 89
imp 2084 2087
imp 2088 89
= 112 349
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 347 2094
imp 2095 89
= 225 285
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 283 2101
imp 2102 89
= 225 390
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 388 2108
imp 2109 89
imp 379 2110
= 225 404
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 403 2116
imp 2117 89
imp 399 2118
imp 2119 89
imp 2111 2120
imp 2121 89
imp 2103 2122
imp 1951 2123
all 2124
all 2125
= 112 1999
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 1998 2131
imp 2132 89
imp 2133 89
imp 2126 2134
imp 2135 89
imp 2136 89
imp 2096 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
spec 2053 5 1029
spec 2140 1 1029
* 51 112
s 2145
= 341 2146
imp 2147 89
all 2148
imp 2149 89
* 1 2146
+ 2151 0
= 127 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2150 2157
imp 2158 89
= 341 476
imp 2160 89
all 2161
imp 2162 89
= 341 1096
imp 2164 89
all 2165
imp 2166 89
* 51 127
s 2168
= 7 2169
imp 2170 89
all 2171
imp 2172 89
* 1 2169
+ 2174 5
= 225 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2173 2180
imp 2181 89
* 51 17
s 2183
= 7 2184
imp 2185 89
all 2186
imp 2187 89
* 1 2184
+ 2189 5
= 112 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
imp 2182 2197
imp 2167 2198
spec 1921 0 1029
spec 2199 0 2200
spec 450 225 1029
mp 2163 2201 2202
mp 2159 2203 1029
mp 356 1029 2204
= 5 512
imp 2206 89
* 382 225
s 2208
= 381 2209
imp 2210 89
all 2211
imp 2212 89
* 1 2209
+ 2214 6
= 475 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2213 2220
imp 2221 89
+ 382 1
= 2223 1159
imp 2224 89
all 2225
imp 2226 89
+ 1500 1
= 2228 1947
imp 2229 89
all 2230
imp 2231 89
* 1500 475
s 2233
= 7 2234
imp 2235 89
all 2236
imp 2237 89
* 1 2234
+ 2239 5
= 512 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2238 2245
imp 2246 89
* 1500 127
s 2248
= 7 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 5
= 225 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
imp 2247 2262
imp 2232 2263
imp 937 1918
imp 2023 2265
all 2266
spec 2267 6 1029
spec 2264 193 2268
= 2228 6
imp 2270 89
all 2271
imp 2272 89
imp 1798 2273
spec 175 6 1029
spec 2274 512 2275
mp 1033 2276 1029
mp 2227 2269 2277
imp 379 2222
= 7 2209
imp 2280 89
all 2281
imp 2282 89
+ 2214 5
= 475 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2283 2289
imp 2290 89
imp 399 2291
imp 2292 89
imp 2279 2293
= 420 961
imp 2295 89
all 2296
imp 2297 89
* 246 475
s 2299
= 7 2300
imp 2301 89
all 2302
imp 2303 89
* 1 2300
+ 2305 5
= 512 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2304 2311
imp 2312 89
= 381 2234
imp 2314 89
all 2315
imp 2316 89
+ 2239 6
= 512 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2317 2323
imp 2324 89
imp 561 2325
imp 563 2247
imp 2327 89
imp 2326 2328
imp 2329 89
imp 2313 2330
imp 2298 2331
* 382 512
s 2333
= 381 2334
imp 2335 89
all 2336
imp 2337 89
* 1 2334
+ 2339 6
= 928 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2338 2345
imp 2346 89
imp 379 2347
= 7 2334
imp 2349 89
all 2350
imp 2351 89
+ 2339 5
= 928 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2352 2358
imp 2359 89
imp 399 2360
imp 2361 89
imp 2348 2362
imp 2363 89
imp 937 2364
imp 1155 2365
all 2366
spec 2367 5 1029
spec 2332 1 2368
mp 1033 2369 1029
all 2267
v n11
s 2372
= 169 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 971
all 2378
all 2379
= 420 1947
imp 2381 89
all 2382
imp 2383 89
imp 333 2313
imp 2384 2385
imp 2380 2386
v n12
s 2388
= 169 2389
imp 2390 89
all 2391
imp 2392 89
* 168 961
s 2394
= 7 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 5
= 1151 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
imp 2408 937
imp 2393 2409
all 2410
all 2411
imp 1918 937
imp 2023 2413
imp 2412 2414
all 2415
* 168 1151
s 2417
= 7 2418
imp 2419 89
all 2420
imp 2421 89
* 1 2418
+ 2423 5
= 2372 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2422 2429
imp 2430 89
imp 2431 970
imp 826 2432
all 2433
all 2434
imp 841 970
imp 978 2436
imp 2435 2437
all 2438
all 2439
* 168 2372
s 2441
= 7 2442
imp 2443 89
all 2444
imp 2445 89
* 1 2442
+ 2447 5
= 2388 2448
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 2446 2453
imp 2454 89
= 1151 834
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 832 2460
imp 2461 89
imp 2455 2462
imp 826 2463
all 2464
all 2465
= 928 882
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 880 2471
imp 2472 89
imp 2473 2408
imp 978 2474
imp 2466 2475
all 2476
all 2477
all 2478
* 168 2388
s 2480
= 7 2481
imp 2482 89
all 2483
imp 2484 89
v n13
* 1 2481
+ 2487 5
= 2486 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2485 2493
imp 2494 89
imp 2495 841
imp 826 2496
all 2497
all 2498
imp 985 2431
imp 978 2500
imp 2499 2501
all 2502
all 2503
all 2504
all 2505
v n14
= 2507 963
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 960 2512
imp 2513 89
imp 2514 841
imp 826 2515
all 2516
all 2517
= 2388 834
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 832 2523
imp 2524 89
imp 985 2525
imp 978 2526
imp 2518 2527
all 2528
all 2529
all 2530
all 2531
all 2532
spec 994 225 1029
spec 2533 127 2534
spec 2506 112 2535
spec 2479 17 2536
spec 2440 1096 2537
spec 2416 5 2538
spec 2387 1 2539
mp 2371 2540 1029
mp 1874 2541 1029
mp 292 2542 1029
mp 1918 2370 2543
mp 2279 1029 1029
intro 2545
intro 2546
mp 2294 2544 2547
intro 2548
dne 2549
mp 379 2550 1029
mp 2222 2278 2551
intro 2552
mp 398 1029 2553
spec 2264 1 2268
mp 2227 2555 2277
mp 2292 1029 1029
intro 2557
intro 2558
mp 2294 2544 2559
intro 2560
dne 2561
mp 399 2562 1029
mp 2291 2556 2563
intro 2564
mp 412 2554 2565
intro 2566
intro 2567
= 25 928
imp 2569 89
all 2570
imp 2571 89
imp 1148 89
imp 2573 1798
imp 121 2574
spec 210 5 1029
spec 2575 512 2576
= 420 6
imp 2578 89
all 2579
imp 2580 89
imp 2581 121
spec 653 5 1029
spec 2582 512 2583
mp 1874 2584 1029
mp 2572 2577 2585
mp 2207 2586 1029
mp 1033 2568 2587
mp 415 1029 2588
intro 2589
imp 372 1348
imp 669 2591
all 2592
imp 2593 89
imp 1580 2594
imp 2595 89
* 380 127
s 2597
= 2223 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 168
= 225 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
imp 2596 2611
imp 2596 89
= 169 2598
imp 2614 89
all 2615
imp 2616 89
+ 2603 17
= 225 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2613 2625
imp 2626 89
imp 2612 2627
imp 2628 89
refl 5
law 2630
subst 373 5 512 1029 2631
= 362 961
imp 2633 89
all 2634
imp 2635 89
= 59 1151
imp 2637 89
all 2638
imp 2639 89
= 1 961
imp 372 2641
imp 2640 2642
all 2643
imp 2644 89
imp 2636 2645
imp 2646 89
s 1947
* 2648 127
s 2649
= 381 2650
imp 2651 89
all 2652
imp 2653 89
* 1 2650
+ 2655 6
= 225 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2654 2661
imp 2662 89
imp 2647 2663
imp 2647 89
= 7 2650
imp 2666 89
all 2667
imp 2668 89
+ 2655 5
= 225 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2676 89
imp 2665 2677
imp 2678 89
imp 2664 2679
imp 2680 89
* 1159 112
s 2682
= 7 2683
imp 2684 89
all 2685
imp 2686 89
* 1 2683
+ 2688 5
= 127 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2687 2694
imp 2695 89
= 2027 2683
imp 2697 89
all 2698
imp 2699 89
+ 2688 512
= 127 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
+ 1159 1
* 1947 127
s 2710
= 2709 2711
imp 2712 89
all 2713
imp 2714 89
* 1 2711
+ 2716 928
= 225 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
= 7 2711
imp 2725 89
all 2726
imp 2727 89
+ 2716 5
= 225 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2728 2734
imp 2735 89
= 512 1
imp 2736 2737
imp 2724 2738
* 2019 225
s 2740
= 169 2741
imp 2742 89
all 2743
imp 2744 89
* 1 2741
+ 2746 17
= 475 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2745 2752
imp 2753 89
= 7 2741
imp 2755 89
all 2756
imp 2757 89
+ 2746 5
= 475 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2766 104
imp 2754 2767
all 2768
= 169 2300
imp 2770 89
all 2771
imp 2772 89
+ 2305 17
= 512 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2773 2779
imp 2780 89
imp 2313 104
imp 2781 2782
all 2783
all 2784
= 928 314
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 312 2790
imp 2791 89
= 928 326
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 325 2797
imp 2798 89
imp 2799 104
imp 2792 2800
all 2801
all 2802
all 2803
spec 339 112 1029
spec 2804 17 2805
spec 2785 512 2806
spec 2769 475 2807
spec 2739 1 2808
* 1159 225
s 2810
= 2027 2811
imp 2812 89
all 2813
imp 2814 89
* 1 2811
+ 2816 512
= 475 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2815 2822
imp 2823 89
= 2709 1159
imp 2825 89
all 2826
imp 2827 89
+ 1947 1
= 2829 1947
imp 2830 89
all 2831
imp 2832 89
* 1947 475
s 2834
= 7 2835
imp 2836 89
all 2837
imp 2838 89
* 1 2835
+ 2840 5
= 512 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2839 2846
imp 2847 89
imp 2848 2736
imp 2833 2849
spec 2267 512 1029
spec 2850 475 2851
spec 92 1096 1029
mp 2828 2852 2853
mp 2824 2854 1029
mp 2708 2809 2855
= 169 759
imp 2857 89
all 2858
imp 2859 89
* 1 759
+ 2861 17
= 225 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2860 2867
imp 2868 89
subst 2869 5 512 1029 1029
mp 2696 2856 2870
subst 2681 475 1 2871 1029
subst 2629 512 5 2632 2872
mp 415 1029 2873
intro 2874
mp 2207 2590 2875
intro 2876
dne 2877
intro 2878
intro 2879
gen 2880
gen 2881
mp 1877 1029 2882
mp 1893 2883 1029
intro 2884
mp 1896 2205 2885
intro 2886
mp 1899 2144 2887
intro 2888
mp 2142 2143 2889
intro 2890
intro 2891
mp 2070 1029 1029
intro 2893
dne 2894
intro 2895
mp 2084 1029 2896
intro 1029
mp 2086 2897 2898
intro 2899
mp 2089 2892 2900
intro 2901
mp 1922 1029 1029
intro 2903
intro 2904
mp 1924 1029 2905
intro 2906
dne 2907
mp 1922 2902 2908
intro 2909
mp 1893 1029 1029
intro 2911
intro 2912
mp 1924 1029 2913
intro 2914
dne 2915
mp 1893 2910 2916
intro 2917
mp 1925 2918 1029
mp 2055 1029 2919
intro 2920
gen 2921
mp 1927 1029 2922
intro 2923
dne 2924
mp 2018 1029 2925
intro 2926
gen 2927
mp 1930 1990 2928
intro 2929
dne 2930
intro 2931
mp 917 1029 1029
intro 2933
intro 2934
mp 1000 1029 2935
intro 2936
dne 2937
mp 917 2932 2938
intro 2939
mp 998 1029 1029
intro 2941
intro 2942
mp 1000 1029 2943
intro 2944
dne 2945
mp 998 2940 2946
intro 2947
mp 1001 1029 1029
intro 2949
intro 2950
mp 1003 1029 2951
intro 2952
dne 2953
mp 1001 2948 2954
intro 2955
mp 356 1029 1029
intro 2957
intro 2958
mp 1003 1029 2959
intro 2960
dne 2961
mp 356 2956 2962
intro 2963
mp 1004 2964 1029
mp 1905 1029 2965
intro 2966
gen 2967
mp 1006 1029 2968
intro 2969
dne 2970
mp 1870 1029 2971
intro 2972
gen 2973
mp 1009 1029 2974
intro 2975
dne 2976
intro 2977
intro 2978
gen 2979
gen 2980
mp 1014 1835 2981
intro 2982
* 246 512
s 2984
= 7 2985
imp 2986 89
all 2987
imp 2988 89
* 1 2985
+ 2990 5
= 928 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2989 2996
imp 2997 89
imp 2998 89
all 2999
imp 970 89
all 3001
imp 3002 89
= 1151 285
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 283 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
all 3013
spec 473 475 1029
spec 3014 225 3015
spec 3003 5 3016
= 169 2985
imp 3018 89
all 3019
imp 3020 89
+ 2990 17
= 928 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3021 3027
imp 3028 89
* 223 928
s 3030
= 7 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 5
= 961 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
= 169 722
imp 3045 89
all 3046
imp 3047 89
* 1 722
+ 3049 17
= 475 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3048 3055
imp 3056 89
= 7 722
imp 3058 89
all 3059
imp 3060 89
+ 3049 5
= 475 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3068 89
* 223 475
s 3070
= 169 3071
imp 3072 89
all 3073
imp 3074 89
* 1 3071
+ 3076 17
= 512 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3075 3082
imp 3083 89
= 7 3071
imp 3085 89
all 3086
imp 3087 89
+ 3076 5
= 512 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3088 3094
imp 3095 89
imp 3096 104
imp 3084 3097
* 226 512
s 3099
= 169 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 17
= 928 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
= 7 3100
imp 3114 89
all 3115
imp 3116 89
+ 3105 5
= 928 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3117 3123
imp 3124 89
imp 3125 104
imp 3113 3126
all 3127
* 246 928
s 3129
= 169 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 17
= 961 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
= 7 3130
imp 3144 89
all 3145
imp 3146 89
+ 3135 5
= 961 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3147 3153
imp 3154 89
imp 3155 104
imp 3143 3156
all 3157
all 3158
= 1151 314
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 312 3164
imp 3165 89
= 1151 326
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 325 3171
imp 3172 89
imp 3173 104
imp 3166 3174
all 3175
all 3176
all 3177
spec 339 225 1029
spec 3178 127 3179
spec 3159 17 3180
spec 3128 1 3181
spec 3098 5 3182
= 420 127
imp 3184 89
all 3185
imp 3186 89
= 224 225
imp 3188 89
all 3189
imp 3190 89
imp 3044 3096
imp 3191 3192
imp 921 2409
all 3194
spec 3195 17 1029
spec 3193 1 3196
mp 3187 3197 1029
mp 2998 3198 1029
mp 3069 3183 3199
mp 3057 3200 1029
subst 3044 1 5 3201 1029
mp 3029 1029 3202
intro 3203
gen 3204
mp 3000 3017 3205
intro 3206
dne 3207
intro 3208
intro 3209
intro 3210
gen 3211
gen 3212
gen 3213
gen 3214
gen 3215
gen 3216
gen 3217
mp 995 2983 3218
intro 3219
imp 710 669
imp 630 3221
all 3222
+ 225 17
+ 3224 1
= 3225 5
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3223 3230
imp 3231 89
imp 3232 89
imp 630 3233
imp 3234 89
imp 3235 89
all 3236
+ 475 112
+ 3238 1
= 3239 5
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 672 3244
imp 3245 89
imp 3246 89
imp 630 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
spec 682 113 1029
spec 3252 5 3253
imp 970 292
imp 516 3255
all 3256
all 3257
imp 3258 89
imp 588 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 937 889
imp 921 3268
all 3269
all 3270
imp 3271 89
all 3272
= 1265 5
imp 3274 89
all 3275
imp 3276 89
imp 1279 89
all 3278
imp 3279 89
imp 3280 669
imp 630 3281
all 3282
= 1281 5
imp 3284 89
all 3285
imp 3286 89
imp 970 889
imp 516 3288
all 3289
all 3290
imp 3291 89
all 3292
imp 3293 89
imp 3287 3294
imp 3283 3295
imp 630 3296
+ 512 1
= 3298 5
imp 3299 89
all 3300
imp 3301 89
imp 2408 889
imp 826 3303
all 3304
all 3305
imp 3306 89
all 3307
imp 3308 89
imp 3302 3309
imp 672 3310
imp 630 3311
all 3312
+ 928 1
= 3314 5
imp 3315 89
all 3316
imp 3317 89
= 2372 834
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 832 3323
imp 3324 89
imp 3325 889
imp 826 3326
all 3327
all 3328
imp 3329 89
all 3330
imp 3331 89
imp 3318 3332
imp 672 3333
imp 630 3334
all 3335
all 3336
spec 902 127 1029
spec 3337 112 3338
spec 3313 17 3339
spec 3297 1 3340
mp 630 3341 1029
mp 3223 3342 1029
= 1265 3224
imp 3344 89
all 3345
imp 3346 89
= 1281 3238
imp 3348 89
all 3349
imp 3350 89
imp 3243 3287
imp 3351 3352
= 3298 17
imp 3354 89
all 3355
imp 3356 89
imp 108 3302
imp 3357 3358
all 3359
+ 127 5
spec 125 127 1029
spec 3360 3361 3362
spec 3353 1 3363
= 3361 3361
spec 3345 5 1029
refl 3361
law 3367
mp 3365 3366 3368
intro 3369
mp 3347 3364 3370
mp 3229 3371 1029
mp 3277 3343 3372
= 1095 1038
imp 3374 89
all 3375
imp 3376 89
+ 1043 225
= 17 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3377 3383
imp 3384 89
imp 2408 292
imp 1033 3386
all 3387
all 3388
imp 3389 89
imp 3385 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
* 226 112
s 3399
= 224 3400
imp 3401 89
all 3402
imp 3403 89
* 1 3400
+ 3405 127
= 5 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3404 3411
imp 3412 89
= 127 1911
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 1909 3418
imp 3419 89
= 112 1911
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 1909 3425
imp 3426 89
imp 3420 3427
imp 516 3428
all 3429
all 3430
imp 3431 89
imp 3413 3432
imp 3433 89
imp 3434 89
all 3435
imp 3280 370
imp 630 3437
all 3438
= 8 475
imp 3440 89
all 3441
imp 3442 89
imp 3443 554
imp 630 3444
all 3445
* 476 127
s 3447
= 169 3448
imp 3449 89
all 3450
imp 3451 89
* 1 3448
+ 3453 17
= 5 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3452 3459
imp 3460 89
= 225 834
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 832 3466
imp 3467 89
imp 3468 848
imp 1033 3469
all 3470
all 3471
imp 3472 89
imp 3461 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 665 3478
imp 3446 3479
imp 812 3480
imp 665 714
imp 630 3482
all 3483
= 5 3050
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3048 3489
imp 3490 89
= 475 930
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 927 3496
imp 3497 89
= 112 930
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 927 3503
imp 3504 89
imp 3498 3505
imp 826 3506
all 3507
all 3508
imp 3509 89
imp 3491 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 710 3515
imp 3484 3516
imp 706 3517
all 3518
spec 864 1 1029
spec 863 5 3520
spec 3519 112 3521
spec 3481 17 3522
mp 626 3523 1029
mp 3439 3524 1029
= 3239 17
imp 3526 89
all 3527
imp 3528 89
= 113 3238
imp 3530 89
all 3531
imp 3532 89
+ 512 127
= 128 3534
imp 3535 89
all 3536
imp 3537 89
+ 3534 1
= 3539 5
imp 3540 89
all 3541
imp 3542 89
imp 3543 874
imp 3538 3544
= 1265 17
imp 3546 89
all 3547
imp 3548 89
imp 108 3277
imp 3549 3550
all 3551
spec 125 17 1029
spec 3552 3224 3553
spec 3545 5 3554
+ 17 225
= 3556 3224
spec 3531 225 1029
spec 1319 225 1320
mp 3557 3558 3559
intro 3560
mp 3533 3555 3561
mp 3529 3562 1029
mp 117 3525 3563
= 1994 1098
imp 3565 89
all 3566
imp 3567 89
+ 1103 475
= 17 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3568 3574
imp 3575 89
imp 2431 292
imp 1091 3577
all 3578
all 3579
imp 3580 89
imp 3576 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
spec 3587 1 1029
imp 970 3427
imp 516 3591
all 3592
all 3593
imp 3594 89
imp 3413 3595
imp 3596 89
spec 3393 17 1029
mp 3413 1029 1029
= 420 928
imp 3600 89
all 3601
imp 3602 89
= 225 2306
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 2304 3608
imp 3609 89
= 127 2306
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 2304 3615
imp 3616 89
imp 3610 3617
imp 3603 3618
= 225 930
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 927 3624
imp 3625 89
imp 3498 3626
imp 1091 3627
all 3628
spec 3629 5 1029
spec 3619 1 3630
mp 516 3631 1029
* 246 961
s 3633
= 7 3634
imp 3635 89
all 3636
imp 3637 89
* 1 3634
+ 3639 5
= 1151 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3638 3645
imp 3646 89
imp 3647 3610
imp 3603 3648
imp 2431 3498
imp 1091 3650
all 3651
spec 3652 5 1029
spec 3649 1 3653
mp 516 3654 1029
mp 970 3655 1029
mp 3420 3632 3656
intro 3657
intro 3658
gen 3659
gen 3660
mp 3594 3599 3661
intro 3662
mp 3597 3598 3663
intro 3664
mp 3395 3590 3665
intro 3666
intro 3667
mp 3431 1029 1029
intro 3669
intro 3670
mp 3433 1029 3671
intro 3672
dne 3673
mp 3431 3668 3674
intro 3675
intro 3599
intro 3677
mp 3433 1029 3678
intro 3679
dne 3680
mp 3413 3676 3681
intro 3682
mp 3434 3683 1029
mp 3589 1029 3684
intro 3685
gen 3686
mp 3436 3564 3687
intro 3688
dne 3689
mp 3398 1029 3690
intro 3691
gen 3692
mp 3273 3373 3693
intro 3694
dne 3695
intro 3696
mp 3229 1029 1029
intro 3698
intro 3699
mp 3231 1029 3700
intro 3701
dne 3702
mp 3229 3697 3703
intro 3704
mp 3223 1029 1029
intro 3706
intro 3707
mp 3231 1029 3708
intro 3709
dne 3710
mp 3223 3705 3711
intro 3712
mp 3232 1029 1029
intro 3714
intro 3715
mp 3234 1029 3716
intro 3717
dne 3718
mp 3232 3713 3719
intro 3720
mp 630 1029 1029
intro 3722
intro 3723
mp 3234 1029 3724
intro 3725
dne 3726
mp 630 3721 3727
intro 3728
mp 3235 3729 1029
mp 3267 1029 3730
intro 3731
gen 3732
mp 3237 3254 3733
intro 3734
dne 3735
gen 3736
gen 3737
gen 3738
gen 3739
mp 954 3220 3740
intro 3741
= 169 127
imp 3743 89
all 3744
imp 3745 89
imp 937 3427
imp 3746 3747
all 3748
all 3749
imp 3750 89
all 3751
imp 3752 89
imp 665 3753
all 3754
= 25 17
imp 3756 89
all 3757
imp 3758 89
spec 3754 5 1029
spec 92 5 1029
mp 3759 3760 3761
intro 3762
= 169 223
imp 3764 89
all 3765
imp 3766 89
imp 3767 3747
all 3768
all 3769
imp 3770 89
all 3771
imp 3772 89
imp 757 3773
imp 3754 3774
all 3775
imp 360 890
all 3777
all 3778
imp 3779 89
all 3780
imp 3781 89
imp 1790 3782
ind 3754
imp 1918 1628
imp 360 3785
all 3786
all 3787
spec 3780 0 1029
mp 3788 3789 1824
intro 3790
intro 3791
mp 3783 3784 3792
mp 665 1029 1029
imp 970 848
imp 1496 3795
all 3796
all 3797
imp 3798 89
all 3799
imp 3800 89
imp 2313 89
all 3802
imp 937 89
all 3804
imp 3805 89
= 961 285
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 283 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
all 3816
spec 473 225 1029
spec 3817 127 3818
spec 3806 5 3819
imp 2408 3505
imp 480 3821
all 3822
all 3823
imp 3824 89
all 3825
imp 3826 89
* 223 225
s 3828
= 169 3829
imp 3830 89
all 3831
imp 3832 89
* 1 3829
+ 3834 17
= 5 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3833 3840
imp 3841 89
imp 3626 3505
imp 921 3843
all 3844
all 3845
imp 3846 89
imp 3842 3847
imp 3848 89
imp 3849 89
all 3850
= 59 475
imp 3852 89
all 3853
imp 3854 89
imp 3280 3855
imp 630 3856
all 3857
* 226 475
s 3859
= 169 3860
imp 3861 89
all 3862
imp 3863 89
* 1 3860
+ 3865 17
= 5 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3864 3871
imp 3872 89
= 475 963
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 960 3878
imp 3879 89
= 112 963
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 960 3885
imp 3886 89
imp 3880 3887
imp 516 3888
all 3889
all 3890
imp 3891 89
imp 3873 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3280 3897
imp 3858 3898
imp 1263 3899
= 341 475
imp 3901 89
all 3902
imp 3903 89
imp 665 2063
imp 630 3905
all 3906
= 5 3022
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3021 3912
imp 3913 89
= 512 2401
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 2399 3919
imp 3920 89
= 112 2401
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 2399 3926
imp 3927 89
imp 3921 3928
imp 826 3929
all 3930
all 3931
imp 3932 89
imp 3914 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3443 3938
imp 3907 3939
imp 3904 3940
all 3941
= 928 834
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 832 3947
imp 3948 89
imp 3949 848
imp 826 3950
all 3951
all 3952
imp 3953 89
imp 822 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 665 3959
imp 815 3960
imp 812 3961
all 3962
all 3963
spec 864 5 1029
spec 3964 112 3965
spec 3942 17 3966
spec 3900 1 3967
mp 706 3968 1029
= 8 512
imp 3970 89
all 3971
imp 3972 89
imp 3973 3855
imp 630 3974
spec 3975 1 1029
mp 630 3976 1029
= 128 475
imp 3978 89
all 3979
imp 3980 89
= 25 225
imp 3982 89
all 3983
imp 3984 89
imp 3277 108
imp 3985 3986
spec 125 1 1029
spec 124 112 3988
spec 3987 225 3989
mp 710 3990 1029
mp 3981 3991 1029
mp 3443 3977 3992
intro 3993
intro 3994
gen 3995
mp 717 3969 3996
= 3298 127
imp 3998 89
all 3999
imp 4000 89
imp 3318 108
imp 2572 4002
spec 124 475 3988
spec 4003 112 4004
* 223 512
s 4006
= 7 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 5
= 928 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
= 8 928
imp 4021 89
all 4022
imp 4023 89
imp 4020 4024
= 8 961
imp 4026 89
all 4027
imp 4028 89
imp 970 4029
all 4030
= 8 1151
imp 4032 89
all 4033
imp 4034 89
imp 3010 4035
all 4036
all 4037
spec 869 475 1029
spec 4038 225 4039
spec 4031 17 4040
spec 4025 1 4041
mp 2313 4042 1029
mp 3973 4005 4043
mp 4001 4044 1029
mp 710 3997 4045
imp 2431 3887
imp 1839 4047
all 4048
all 4049
imp 4050 89
all 4051
imp 4052 89
spec 4051 1 1029
= 5 225
imp 4055 89
= 420 512
imp 4057 89
all 4058
imp 4059 89
= 475 3148
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 3147 4065
imp 4066 89
= 127 3148
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 3147 4072
imp 4073 89
imp 4067 4074
imp 4060 4075
= 225 2401
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 2399 4081
imp 4082 89
imp 3921 4083
imp 1033 4084
all 4085
spec 4086 5 1029
spec 4076 1 4087
mp 921 4088 1029
* 246 1151
s 4090
= 7 4091
imp 4092 89
all 4093
imp 4094 89
* 1 4091
+ 4096 5
= 2372 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4095 4102
imp 4103 89
imp 4104 4067
imp 4060 4105
imp 2455 3921
imp 1033 4107
all 4108
spec 4109 5 1029
spec 4106 1 4110
mp 921 4111 1029
mp 2408 4112 1029
mp 3626 4089 4113
intro 4114
spec 2575 225 2576
spec 2582 225 2583
mp 480 4117 1029
mp 1278 4116 4118
mp 4056 4119 1029
mp 921 4115 4120
mp 3505 1029 4121
intro 4122
* 6 928
s 4124
= 169 4125
imp 4126 89
all 4127
imp 4128 89
* 1 4125
+ 4130 17
= 127 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4129 4136
imp 4137 89
subst 373 5 225 1029 2631
* 476 961
s 4140
= 7 4141
imp 4142 89
all 4143
imp 4144 89
* 1 4141
+ 4146 5
= 1151 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4145 4152
imp 4153 89
* 1096 928
s 4155
= 7 4156
imp 4157 89
all 4158
imp 4159 89
* 1 4156
+ 4161 5
= 127 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4160 4167
imp 4168 89
= 224 4141
imp 4170 89
all 4171
imp 4172 89
+ 4146 127
= 1151 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4173 4179
imp 4180 89
* 1096 1151
s 4182
= 1095 4183
imp 4184 89
all 4185
imp 4186 89
* 1 4183
+ 4188 225
= 2372 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4187 4194
imp 4195 89
= 7 4183
imp 4197 89
all 4198
imp 4199 89
+ 4188 5
= 2372 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
= 127 1
imp 4208 4209
imp 4196 4210
* 1159 2372
s 4212
= 169 4213
imp 4214 89
all 4215
imp 4216 89
* 1 4213
+ 4218 17
= 2388 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4217 4224
imp 4225 89
= 7 4213
imp 4227 89
all 4228
imp 4229 89
+ 4218 5
= 2388 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4230 4236
imp 4237 89
imp 4238 104
imp 4226 4239
all 4240
* 246 2388
s 4242
= 169 4243
imp 4244 89
all 4245
imp 4246 89
* 1 4243
+ 4248 17
= 2486 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4247 4254
imp 4255 89
= 7 4243
imp 4257 89
all 4258
imp 4259 89
+ 4248 5
= 2486 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4260 4266
imp 4267 89
imp 4268 104
imp 4256 4269
all 4270
all 4271
= 2507 314
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 312 4277
imp 4278 89
= 2507 326
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 325 4284
imp 4285 89
imp 4286 104
imp 4279 4287
all 4288
all 4289
all 4290
spec 339 961 1029
spec 4291 928 4292
spec 4272 225 4293
spec 4241 112 4294
spec 4211 1 4295
mp 4181 4296 1029
mp 4154 4297 1029
subst 4169 112 1 4298 1029
intro 4299
* 6 1151
s 4301
= 169 4302
imp 4303 89
all 4304
imp 4305 89
* 1 4302
+ 4307 17
= 2372 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4306 4313
imp 4314 89
refl 225
law 4316
subst 2064 225 5 4139 4317
subst 4315 5 225 4318 1029
mp 4154 4300 4319
subst 4138 225 5 4139 4320
mp 3505 1029 4321
intro 4322
mp 4056 4123 4323
intro 4324
dne 4325
intro 4326
intro 4327
gen 4328
gen 4329
mp 3824 4054 4330
intro 4331
intro 4332
mp 3846 1029 1029
intro 4334
intro 4335
mp 3848 1029 4336
intro 4337
dne 4338
mp 3846 4333 4339
intro 4340
mp 3842 1029 1029
intro 4342
intro 4343
mp 3848 1029 4344
intro 4345
dne 4346
mp 3842 4341 4347
intro 4348
mp 3849 4349 1029
mp 4053 1029 4350
intro 4351
gen 4352
mp 3851 4046 4353
intro 4354
dne 4355
mp 3827 1029 4356
intro 4357
gen 4358
mp 3803 3820 4359
intro 4360
dne 4361
mp 3801 1029 4362
intro 4363
gen 4364
mp 3752 3794 4365
intro 4366
dne 4367
intro 4368
= 25 168
imp 4370 89
all 4371
imp 4372 89
imp 186 108
imp 4373 4374
spec 124 193 3988
spec 4375 17 4376
spec 102 1 1029
mp 102 4377 4378
mp 757 4379 1029
mp 665 4369 4380
intro 4381
intro 4382
gen 4383
mp 3776 3793 4384
mp 3755 3763 4385
intro 4386
intro 4387
intro 4388
gen 4389
gen 4390
gen 4391
gen 4392
mp 903 3742 4393
intro 4394
mp 289 1029 1029
intro 4396
intro 4397
mp 291 1029 4398
intro 4399
dne 4400
+ 5 284
= 4402 127
spec 3983 284 1029
* 5 308
+ 17 4405
= 4406 1
= 1 225
refl 127
law 4409
subst 4408 127 285 1029 4410
= 25 42
spec 15 5 1029
spec 4412 284 4413
subst 4407 285 127 4411 4414
mp 4403 4404 4415
intro 4416
mp 3985 1029 4417
intro 4418
gen 4419
mp 288 4401 4420
intro 4421
dne 4422
intro 4423
gen 4424
gen 4425
gen 4426
gen 4427
mp 870 4395 4428
intro 4429
= 7 127
imp 4431 89
all 4432
imp 4433 89
* 6 225
s 4435
* 4436 1
* 3829 17
s 4438
= 4437 4439
imp 4440 89
all 4441
imp 4442 89
imp 4434 4443
all 4444
imp 4445 89
all 4446
imp 204 714
imp 630 4448
all 4449
* 6 475
s 4451
* 4452 1
* 2300 17
s 4454
= 4453 4455
imp 4456 89
all 4457
imp 4458 89
imp 757 4459
all 4460
imp 4461 89
all 4462
imp 4463 89
imp 4450 4464
imp 706 4465
spec 774 17 1029
spec 4466 5 4467
mp 812 4468 1029
mp 815 4469 1029
= 420 3829
imp 4471 89
all 4472
imp 4473 89
+ 3834 112
= 5 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4474 4480
imp 4481 89
imp 937 3505
imp 921 4483
all 4484
all 4485
imp 4486 89
imp 4482 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
* 308 5
s 4493
* 307 225
+ 4495 17
* 4494 4496
+ 225 4497
= 4498 314
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 312 4503
imp 4504 89
* 3860 112
s 4506
* 3859 512
+ 4508 127
* 4507 4509
+ 512 4510
= 4511 834
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 832 4516
imp 4517 89
imp 841 4518
imp 826 4519
all 4520
all 4521
imp 4522 89
imp 4505 4523
imp 4524 89
s 293
* 278 127
+ 4527 5
* 4526 4528
+ 127 4529
spec 4490 4530 1029
= 25 307
imp 4532 89
all 4533
imp 4534 89
imp 121 2581
spec 175 5 1029
spec 4536 278 4537
= 128 307
imp 4539 89
all 4540
imp 4541 89
= 25 127
imp 4543 89
all 4544
imp 4545 89
= 113 225
imp 4547 89
all 4548
imp 4549 89
imp 3277 121
imp 4550 4551
= 128 17
imp 4553 89
all 4554
imp 4555 89
imp 108 874
imp 4556 4557
all 4558
spec 125 5 1029
spec 4559 112 4560
spec 4552 278 4561
mp 4546 4562 1029
+ 2168 1
= 4564 307
imp 4565 89
all 4566
imp 4567 89
= 128 2168
imp 4569 89
all 4570
imp 4571 89
* 51 225
= 1265 4573
imp 4574 89
all 4575
imp 4576 89
+ 4573 1
= 4578 5
imp 4579 89
all 4580
imp 4581 89
imp 4582 3277
imp 4577 4583
imp 108 3287
imp 1285 4585
all 4586
spec 125 112 1029
spec 4587 2145 4588
spec 4584 278 4589
= 112 2145
imp 4209 3277
spec 110 112 1029
spec 4592 2145 4593
= 1 2168
spec 56 112 1029
refl 2145
law 4597
subst 4595 2145 112 4596 4598
mp 4591 4594 4599
mp 4572 4590 4600
= 128 127
imp 4602 89
all 4603
imp 4604 89
= 341 246
imp 4606 89
all 4607
imp 4608 89
= 341 223
imp 4610 89
all 4611
imp 4612 89
= 4578 231
imp 4614 89
all 4615
imp 4616 89
imp 3277 4617
imp 4613 4618
= 341 226
imp 4620 89
all 4621
imp 4622 89
+ 2183 1
= 4624 520
imp 4625 89
all 4626
imp 4627 89
imp 108 4628
imp 4623 4629
all 4630
= 4624 148
imp 4632 89
all 4633
imp 4634 89
imp 108 4635
imp 812 4636
all 4637
all 4638
spec 157 51 1029
spec 4639 168 4640
spec 4631 112 4641
spec 4619 112 4642
spec 450 17 1029
mp 4609 4643 4644
spec 92 112 1029
mp 4605 4645 4646
mp 4568 4601 4647
mp 4542 4563 4648
mp 4535 4538 4649
mp 312 1029 4650
* 1 4528
+ 4652 127
* 4653 279
+ 4654 5
= 4530 4655
spec 4500 4653 1029
s 789
* 4658 4496
+ 225 4659
* 1 4496
+ 4661 225
* 4662 308
+ 4663 17
= 4660 4664
* 3829 1
s 4666
* 3828 475
+ 4668 5
* 4667 4669
+ 475 4670
* 1 4669
+ 4672 475
* 4673 3829
+ 4674 5
= 4671 4675
all 4676
* 3860 1
s 4678
* 3859 17
+ 4680 5
* 4679 4681
+ 17 4682
* 1 4681
+ 4684 17
* 4685 3860
+ 4686 5
= 4683 4687
all 4688
all 4689
spec 787 278 1029
spec 4690 127 4691
spec 4677 5 4692
spec 4665 1 4693
mp 4656 4657 4694
intro 4695
mp 4502 4651 4696
intro 4697
mp 4505 1029 4698
* 828 1
= 4700 4510
imp 4701 89
all 4702
imp 4703 89
* 2985 1
= 4705 5
imp 4706 89
all 4707
imp 4708 89
+ 928 5
= 4710 3022
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 3021 4715
imp 4716 89
imp 4709 4717
imp 3029 4718
+ 4668 112
* 4439 4720
= 169 3031
imp 4722 89
all 4723
imp 4724 89
+ 3036 17
= 961 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
* 3031 1
= 4734 5
imp 4735 89
all 4736
imp 4737 89
+ 961 5
= 4739 4726
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4725 4744
imp 4745 89
imp 4738 4746
imp 4733 4747
all 4748
= 169 3634
imp 4750 89
all 4751
imp 4752 89
+ 3639 17
= 1151 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4753 4759
imp 4760 89
* 3634 1
= 4762 5
imp 4763 89
all 4764
imp 4765 89
+ 1151 5
= 4767 4754
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4753 4772
imp 4773 89
imp 4766 4774
imp 4761 4775
all 4776
all 4777
= 2372 314
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 312 4783
imp 4784 89
+ 2372 5
= 4786 314
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 312 4791
imp 4792 89
imp 793 4793
imp 4785 4794
all 4795
all 4796
all 4797
spec 807 475 1029
spec 4798 225 4799
spec 4778 5 4800
spec 4749 1 4801
spec 4719 4721 4802
mp 841 4803 1029
= 4700 4507
imp 4805 89
all 4806
imp 4807 89
* 476 512
s 4809
* 4810 127
s 4811
= 4705 4812
imp 4813 89
all 4814
imp 4815 89
* 4812 5
= 4705 4817
imp 4818 89
all 4819
imp 4820 89
imp 4816 4821
= 4734 17
imp 4823 89
all 4824
imp 4825 89
= 4734 69
imp 4827 89
all 4828
imp 4829 89
imp 4826 4830
all 4831
spec 650 4436 1029
spec 4832 4439 4833
spec 4822 4720 4834
= 7 475
imp 4836 89
all 4837
imp 4838 89
* 6 512
s 4840
* 4841 1
= 4842 4812
imp 4843 89
all 4844
imp 4845 89
imp 4839 4846
spec 4847 5 1029
mp 826 4848 1029
mp 4808 4835 4849
mp 4704 4804 4850
intro 4851
intro 4852
gen 4853
gen 4854
mp 4522 4699 4855
intro 4856
mp 4525 4531 4857
intro 4858
mp 4492 1029 4859
intro 4860
gen 4861
mp 4447 4470 4862
intro 4863
dne 4864
intro 4865
intro 4866
intro 4867
gen 4868
gen 4869
gen 4870
gen 4871
mp 865 4430 4872
intro 4873
mp 312 1029 1029
intro 4875
intro 4876
mp 320 1029 4877
intro 4878
dne 4879
mp 312 1029 4880
mp 318 1029 1029
intro 4882
intro 4883
mp 320 1029 4884
intro 4885
dne 4886
+ 475 17
= 4888 4475
imp 4889 89
all 4890
imp 4891 89
= 4666 17
imp 4893 89
all 4894
+ 512 112
+ 3865 127
= 4896 4897
imp 4898 89
all 4899
imp 4900 89
* 8 3829
+ 4902 112
= 4888 4903
spec 4899 8 1029
* 18 3860
+ 4906 127
= 1318 4907
* 5 3829
+ 4909 112
= 1 512
refl 475
law 4912
subst 4911 475 4910 1029 4913
* 17 3860
+ 4915 127
+ 4916 1
= 4917 4907
* 3860 5
= 1 4919
refl 4666
law 4921
subst 4920 4666 17 1029 4922
refl 17
law 4924
subst 555 17 4666 4923 4925
+ 4916 4919
= 4927 1
* 127 225
* 1 4929
* 1 225
* 5 4929
* 5 225
+ 4933 112
+ 4932 4934
+ 5 4935
+ 4931 4936
+ 4930 4937
+ 1 4938
= 1 4907
= 4907 1
+ 4932 4933
+ 5 4942
+ 4931 4943
+ 4930 4944
+ 1 4945
+ 4946 112
* 225 475
* 5 4948
* 5 475
* 17 4948
* 17 475
+ 4951 4952
+ 17 4953
+ 4950 4954
+ 4949 4955
+ 5 4956
+ 4957 127
= 4958 1
+ 4945 112
+ 1 4960
+ 4956 127
+ 5 4962
= 4963 8
= 4962 1
+ 4944 112
+ 4930 4966
+ 4955 127
+ 4949 4968
+ 4949 1
= 4969 4970
= 4968 1
+ 4943 112
+ 4931 4973
+ 4954 127
+ 4950 4975
+ 4950 1
= 4976 4977
= 4975 1
+ 4942 112
+ 5 4980
+ 4953 127
+ 17 4982
= 4983 25
+ 4953 1
+ 4952 1
+ 4951 4986
= 4985 4987
* 475 512
* 112 4989
+ 4990 5
+ 4991 1
+ 4990 8
= 4992 4993
all 4994
spec 23 4932 1029
spec 4995 4933 4996
spec 4988 112 4997
refl 4981
law 4999
subst 4984 4980 4935 4998 5000
+ 4954 1
+ 17 4985
= 5002 5003
+ 112 8
= 159 5005
all 5006
spec 23 5 1029
spec 5007 4942 5008
spec 5004 112 5009
subst 4979 4981 4936 5001 5010
refl 4974
law 5012
subst 4978 4973 4936 5011 5013
+ 4955 1
+ 4950 5002
= 5015 5016
* 17 512
+ 5018 5
+ 5019 1
+ 5018 8
= 5020 5021
all 5022
spec 23 4931 1029
spec 5023 4943 5024
spec 5017 112 5025
subst 4972 4974 4937 5014 5026
refl 4967
law 5028
subst 4971 4966 4937 5027 5029
+ 4956 1
+ 4949 5015
= 5031 5032
* 17 4989
+ 5034 5
+ 5035 1
+ 5034 8
= 5036 5037
all 5038
spec 23 4930 1029
spec 5039 4944 5040
spec 5033 112 5041
subst 4965 4967 4938 5030 5042
refl 4961
law 5044
subst 4964 4960 4938 5043 5045
+ 4957 1
+ 5 5031
= 5047 5048
spec 23 1 1029
spec 22 4945 5050
spec 5049 112 5051
subst 4959 4961 4939 5046 5052
+ 1 127
= 4907 5054
= 4906 1
+ 4929 225
+ 51 5057
* 13 5058
+ 5 17
+ 4948 475
+ 51 5061
* 5060 5062
= 5063 1
+ 4930 4931
+ 1 5065
+ 5066 4943
+ 4949 4950
+ 5 5068
+ 5069 4954
= 5070 1
+ 5065 4943
+ 1 5072
+ 5068 4954
+ 5 5074
= 5075 8
+ 5068 1
+ 4949 4977
= 5077 5078
spec 5039 4931 5040
spec 5079 4943 5080
refl 5073
law 5082
subst 5076 5072 4945 5081 5083
+ 5069 1
+ 5 5077
= 5085 5086
spec 22 5065 5050
spec 5087 4943 5088
subst 5071 5073 4946 5084 5089
* 1 5058
* 5 5058
+ 5091 5092
* 5 5062
* 17 5062
+ 5094 5095
= 5096 1
+ 5066 5092
+ 5069 5095
= 5099 5085
= 5095 1
* 5 51
* 5 5057
+ 5102 5103
* 17 51
* 17 5061
+ 5105 5106
= 5107 1
+ 5 5103
+ 17 5106
= 5110 25
+ 4948 1
* 17 5112
+ 4951 70
= 5113 5114
* 112 8
+ 148 639
= 5116 5117
all 5118
spec 74 5 1029
spec 5119 4929 5120
spec 5115 225 5121
refl 5109
law 5123
subst 5111 5103 4942 5122 5124
+ 1 5106
= 5107 5126
spec 53 5 1029
refl 5104
law 5129
subst 5127 5102 5 5128 5130
subst 5108 5109 4943 5125 5131
* 17 341
+ 5105 70
= 5133 5134
spec 5119 51 5120
spec 5135 5057 5136
subst 5101 5104 4943 5132 5137
refl 5098
law 5139
subst 5100 5092 4943 5138 5140
+ 1 5095
= 5096 5142
= 5094 1
* 1 5057
+ 52 5145
* 5 5061
+ 5102 5147
= 5148 1
+ 1 5145
+ 5 5147
= 5151 8
* 5 5112
+ 4949 59
= 5153 5154
spec 74 1 1029
spec 73 4929 5156
spec 5155 225 5157
refl 5150
law 5159
subst 5152 5145 5065 5158 5160
+ 1 5147
= 5148 5162
spec 53 1 1029
refl 5146
law 5165
subst 5163 52 1 5164 5166
subst 5149 5150 5066 5161 5167
* 5 341
+ 5102 59
= 5169 5170
spec 73 51 5156
spec 5171 5057 5172
subst 5144 5146 5066 5168 5173
refl 5093
law 5175
subst 5143 5091 5066 5174 5176
subst 5097 5098 5067 5141 5177
* 5060 1
+ 59 70
= 5179 5180
spec 80 1 1029
spec 79 5 5182
spec 5181 5058 5183
subst 5064 5093 5067 5178 5184
subst 5064 5067 4946 5090 5185
* 13 3829
* 5060 3860
= 5188 5179
= 3860 1
+ 5057 51
+ 5061 51
= 5192 1
+ 51 225
+ 4929 5194
+ 4948 341
+ 51 5112
= 5196 5197
+ 4989 8
+ 4989 1
+ 5 5200
= 5199 5201
all 5202
spec 34 4929 1029
spec 5203 51 5204
spec 5198 225 5205
+ 225 51
+ 4929 5207
+ 475 51
+ 4948 5209
= 5210 5112
+ 1 475
= 1281 5212
spec 15 225 1029
spec 5213 51 5214
refl 5208
law 5216
subst 5211 5207 5194 5215 5217
+ 5061 1
+ 4948 1281
= 5219 5220
+ 4989 5
+ 5222 1
= 5223 5199
all 5224
spec 23 4929 1029
spec 5225 225 5226
spec 5221 51 5227
subst 5193 5208 5195 5218 5228
subst 5193 5195 5058 5206 5229
s 5057
= 1 5192
+ 5057 0
s 5233
+ 5061 0
s 5235
= 5236 193
add0 5057
law 5238
refl 5234
law 5240
subst 5237 5233 5057 5239 5241
addS 5057 0
law 5243
subst 5193 5234 5231 5242 5244
refl 5191
law 5246
subst 5232 5191 5231 5245 5247
= 3860 193
= 3859 1
+ 51 127
* 5251 225
* 5194 475
= 5253 1
+ 225 4929
spec 5213 4929 5214
+ 4573 4929
* 51 475
+ 5258 4948
+ 1 4948
= 5259 5260
spec 56 225 1029
refl 5257
law 5263
subst 5261 4573 225 5262 5264
* 5194 1
* 225 1
+ 55 5267
= 5266 5268
+ 51 5
* 5270 1
+ 55 59
= 5271 5272
all 5273
spec 80 51 1029
spec 5274 127 5275
spec 5269 225 5276
subst 5254 5257 5255 5265 5277
subst 5254 5255 5057 5256 5278
* 1 475
= 3859 5280
= 226 1
+ 127 51
+ 1 225
= 1265 5284
spec 15 127 1029
spec 5285 51 5286
= 1 5207
= 5207 1
+ 127 0
s 5290
+ 225 0
s 5292
= 5293 193
add0 127
law 5295
refl 5291
law 5297
subst 5294 5290 127 5296 5298
addS 127 0
law 5300
subst 5289 5291 223 5299 5301
refl 5283
law 5303
subst 5288 5283 223 5302 5304
subst 5282 5283 5251 5287 5305
refl 3828
law 5307
subst 5281 223 5251 5306 5308
subst 5250 5252 5057 5279 5309
refl 3829
law 5311
subst 5249 3828 5057 5310 5312
subst 5190 5231 5191 5248 5313
subst 5190 5191 5058 5230 5314
refl 5187
law 5316
subst 5189 3829 5058 5315 5317
= 4906 3865
spec 4412 1 4413
refl 4902
law 5321
subst 5319 8 13 5320 5322
subst 5056 5187 5059 5318 5323
subst 5056 5059 4946 5186 5324
refl 4903
law 5326
subst 5055 4902 4946 5325 5327
subst 4941 4947 4939 5053 5328
subst 4940 4903 4939 5329 5327
+ 4936 5066
+ 4952 127
+ 4951 5332
+ 17 5333
+ 5334 5069
= 5335 1
+ 4931 4935
+ 4930 5337
+ 1 5338
+ 5 5339
+ 4950 5333
+ 4949 5341
+ 5 5342
+ 17 5343
= 5344 1
+ 5 5338
+ 1 5346
+ 17 5342
+ 5 5348
= 5349 8
= 5348 1
+ 5 5337
+ 4930 5352
+ 17 5341
+ 4949 5354
= 5355 4970
+ 17 4977
+ 4950 25
= 5357 5358
+ 5 113
= 5005 5360
all 5361
spec 34 5 1029
spec 5362 4931 5363
spec 5359 4935 5364
refl 5353
law 5366
subst 5356 5352 4937 5365 5367
+ 17 4970
+ 4949 25
= 5369 5370
spec 5362 4930 5363
spec 5371 5337 5372
subst 5351 5353 4938 5368 5373
refl 5347
law 5375
subst 5350 5346 4938 5374 5376
spec 5362 1 5363
spec 32 5338 5378
subst 5345 5347 4939 5377 5379
+ 4935 5066
+ 5 5381
+ 5333 5069
+ 17 5383
= 5384 25
= 5383 1
+ 4931 4934
+ 4930 5387
+ 1 5388
+ 4932 5389
+ 4950 5332
+ 4949 5391
+ 5 5392
+ 4951 5393
= 5394 1
+ 4932 5388
+ 1 5396
+ 4951 5392
+ 5 5398
= 5399 8
= 5398 1
+ 4932 5387
+ 4930 5402
+ 4951 5391
+ 4949 5404
= 5405 4970
+ 4951 4977
+ 4951 1
+ 4950 5408
= 5407 5409
+ 4990 1
+ 5 5411
= 4993 5412
all 5413
spec 34 4932 1029
spec 5414 4931 5415
spec 5410 4934 5416
refl 5403
law 5418
subst 5406 5402 5337 5417 5419
+ 4951 4970
+ 4949 5408
= 5421 5422
spec 5414 4930 5415
spec 5423 5387 5424
subst 5401 5403 5338 5420 5425
refl 5397
law 5427
subst 5400 5396 5338 5426 5428
+ 4951 8
+ 5 5408
= 5430 5431
spec 5414 1 5415
spec 5432 5388 5433
subst 5395 5397 5339 5429 5434
+ 4934 5066
+ 4932 5436
+ 5332 5069
+ 4951 5438
= 5439 5408
= 5438 1
+ 4931 112
+ 4930 5442
+ 1 5443
+ 4933 5444
+ 4950 127
+ 4949 5446
+ 5 5447
+ 4952 5448
= 5449 1
+ 4933 5443
+ 1 5451
+ 4952 5447
+ 5 5453
= 5454 8
= 5453 1
+ 4933 5442
+ 4930 5457
+ 4952 5446
+ 4949 5459
= 5460 4970
+ 4952 4977
+ 4950 4986
= 5462 5463
* 112 512
+ 5465 8
+ 5465 1
+ 5 5467
= 5466 5468
all 5469
spec 34 4933 1029
spec 5470 4931 5471
spec 5464 112 5472
refl 5458
law 5474
subst 5461 5457 5387 5473 5475
+ 4952 4970
+ 4949 4986
= 5477 5478
spec 5470 4930 5471
spec 5479 5442 5480
subst 5456 5458 5388 5476 5481
refl 5452
law 5483
subst 5455 5451 5388 5482 5484
+ 4952 8
+ 5 4986
= 5486 5487
spec 5470 1 5471
spec 5488 5443 5489
subst 5450 5452 5389 5485 5490
+ 112 5066
+ 4933 5492
+ 127 5069
+ 4952 5494
= 5495 4986
= 5494 1
+ 112 5065
+ 1 5498
+ 127 5068
+ 5 5500
= 5501 8
= 5500 1
+ 112 4931
+ 4930 5504
+ 127 4950
+ 4949 5506
= 5507 4970
= 128 5054
spec 15 112 1029
spec 5509 4931 5510
refl 5505
law 5512
subst 5508 5504 5442 5511 5513
+ 127 4970
+ 4949 128
= 5515 5516
+ 225 8
+ 5 1265
= 5518 5519
all 5520
spec 34 112 1029
spec 5521 4930 5522
spec 5517 4931 5523
subst 5503 5505 5443 5514 5524
refl 5499
law 5526
subst 5502 5498 5443 5525 5527
+ 127 8
+ 5 128
= 5529 5530
spec 5521 1 5522
spec 5531 5065 5532
subst 5497 5499 5444 5528 5533
refl 5493
law 5535
subst 5496 5492 5444 5534 5536
+ 5332 1
+ 4952 128
= 5538 5539
+ 5465 5
+ 5541 1
= 5542 5466
all 5543
spec 23 4933 1029
spec 5544 112 5545
spec 5540 5066 5546
subst 5441 5493 5445 5537 5547
subst 5441 5445 5389 5491 5548
refl 5437
law 5550
subst 5440 5436 5389 5549 5551
+ 5333 1
+ 4951 5538
= 5553 5554
spec 4995 4934 4996
spec 5555 5066 5556
subst 5386 5437 5390 5552 5557
subst 5386 5390 5339 5435 5558
refl 5382
law 5560
subst 5385 5381 5339 5559 5561
+ 5334 1
+ 17 5553
= 5563 5564
spec 5007 4935 5008
spec 5565 5066 5566
subst 5336 5382 5340 5562 5567
subst 5336 5340 4939 5380 5568
+ 4936 4666
+ 5334 4919
= 5571 5563
= 4919 1
* 5058 1
* 5062 5
= 5575 1
* 5057 1
+ 55 5577
* 5061 5
+ 342 5579
= 5580 1
+ 1 5577
+ 5 5579
= 5583 8
= 5579 1
* 4929 1
+ 5586 5267
* 4948 5
* 475 5
+ 5588 5589
= 5590 1
+ 4930 5267
+ 4949 5589
= 5593 4970
* 475 1
= 5595 5280
spec 66 225 1029
spec 5596 1 5597
refl 5592
law 5599
subst 5594 5267 4931 5598 5600
+ 1 5589
= 5590 5602
= 5588 1
* 127 4931
* 225 4950
= 5606 1
* 1 127
* 5608 225
* 4933 1
* 5 5267
= 5610 5611
spec 86 1 1029
spec 85 127 5613
spec 5612 225 5614
* 127 1
* 5616 225
* 225 5
* 5618 475
= 5619 5280
= 5267 4931
spec 66 127 1029
spec 5621 1 5622
refl 5617
law 5624
subst 5620 5616 5608 5623 5625
= 1 5619
* 5618 1
* 225 59
= 5628 5629
* 5589 1
* 475 59
= 5631 5632
all 5633
spec 86 127 1029
spec 5634 1 5635
spec 5630 225 5636
subst 5627 5617 5605 5637 5625
subst 5607 5617 5609 5626 5638
subst 5607 5609 4930 5615 5639
* 127 5267
* 225 5589
= 5642 5267
refl 5641
law 5644
subst 5643 5267 4931 5598 5645
* 4948 1
* 225 5595
= 5647 5648
spec 5634 225 5635
spec 5649 1 5650
subst 5604 5641 5605 5646 5651
subst 5604 5605 4930 5640 5652
refl 5587
law 5654
subst 5603 5586 4930 5653 5655
subst 5591 5592 5065 5601 5656
* 5061 1
+ 5647 5595
= 5658 5659
* 5222 1
* 4989 1
+ 5662 59
= 5661 5663
all 5664
spec 80 4929 1029
spec 5665 225 5666
spec 5660 1 5667
subst 5585 5587 5065 5657 5668
refl 5582
law 5670
subst 5584 5577 5065 5669 5671
+ 1 5579
= 5580 5673
spec 56 1 1029
refl 5578
law 5676
subst 5674 55 1 5675 5677
subst 5581 5582 5066 5672 5678
* 5062 1
+ 55 5658
= 5680 5681
spec 5274 5057 5275
spec 5682 1 5683
subst 5576 5578 5066 5679 5684
= 4919 64
subst 5686 3829 5058 5315 4922
subst 5573 5574 5066 5685 5687
refl 5570
law 5689
subst 5572 4666 5066 5688 5690
+ 1 4919
= 4927 5692
= 4916 1
= 4916 5054
= 4915 1
= 4915 70
refl 4909
law 5698
subst 5697 3829 5058 5315 5699
subst 5696 5092 4943 5138 5700
refl 4910
law 5702
subst 5695 4909 4943 5701 5703
subst 5694 4973 4936 5011 5704
+ 4910 4666
refl 5706
law 5707
subst 5693 4910 4936 5705 5708
subst 4928 5570 5331 5691 5709
subst 4928 5331 4939 5569 5710
subst 4928 4939 4903 5330 5711
subst 4918 4666 17 4926 5712
subst 4908 4910 475 4914 5713
mp 4904 4905 5714
intro 5715
mp 4901 1029 5716
intro 5717
gen 5718
mp 4895 1029 5719
intro 5720
dne 5721
mp 4892 1029 5722
intro 5723
gen 5724
mp 317 4887 5725
intro 5726
dne 5727
mp 798 4881 5728
intro 5729
intro 5730
intro 5731
gen 5732
gen 5733
gen 5734
gen 5735
gen 5736
mp 808 4874 5737
intro 5738
* 127 112
+ 5740 17
* 904 5741
+ 112 5742
= 5743 1
* 5 112
* 1 5745
* 17 112
* 1 5747
* 112 112
* 17 5749
* 1 5750
+ 17 5747
+ 5 5752
+ 5751 5753
+ 5748 5754
+ 5746 5755
+ 64 5756
* 5 5741
+ 5758 112
* 5759 223
+ 5760 17
= 1 5761
= 5761 1
+ 5751 5752
+ 5748 5764
+ 5746 5765
+ 64 5766
+ 5767 5
* 5 17
* 17 127
* 5 5770
* 112 127
* 5 5772
* 127 127
* 112 5774
* 5 5775
+ 112 5772
+ 5776 5777
+ 5773 5778
+ 5771 5779
+ 5769 5780
+ 5781 17
= 5782 1
+ 5766 5
+ 64 5784
+ 5780 17
+ 5769 5786
+ 5769 1
= 5787 5788
= 5786 1
+ 5765 5
+ 5746 5791
+ 5779 17
+ 5771 5793
+ 5771 1
= 5794 5795
= 5793 1
+ 5764 5
+ 5748 5798
+ 5778 17
+ 5773 5800
+ 5773 1
= 5801 5802
= 5800 1
+ 5752 5
+ 5751 5805
+ 5777 17
+ 5776 5807
+ 5776 1
= 5808 5809
= 5807 1
+ 5 5747
+ 17 5812
+ 112 25
+ 17 113
= 5814 5815
all 5531
spec 34 17 1029
spec 5817 5 5818
spec 5816 5747 5819
+ 5747 5
+ 17 5821
+ 5772 17
+ 112 5823
= 5824 113
+ 5772 1
+ 1 5772
= 5826 5827
spec 15 5747 1029
spec 5828 5 5829
refl 5822
law 5831
subst 5825 5821 5812 5830 5832
+ 5777 1
+ 112 5826
= 5834 5835
+ 3361 1
= 5837 5529
all 5838
spec 23 17 1029
spec 5839 5747 5840
spec 5836 5 5841
subst 5811 5822 5813 5833 5842
subst 5811 5813 5753 5820 5843
refl 5806
law 5845
subst 5810 5805 5753 5844 5846
+ 5778 1
+ 5776 5834
= 5848 5849
* 225 225
* 127 5851
* 17 5852
+ 5853 5
+ 5854 1
+ 5853 8
= 5855 5856
all 5857
spec 23 5751 1029
spec 5858 5752 5859
spec 5850 5 5860
subst 5804 5806 5754 5847 5861
refl 5799
law 5863
subst 5803 5798 5754 5862 5864
+ 5779 1
+ 5773 5848
= 5866 5867
* 17 4929
+ 5869 5
+ 5870 1
+ 5869 8
= 5871 5872
all 5873
spec 23 5748 1029
spec 5874 5764 5875
spec 5868 5 5876
subst 5797 5799 5755 5865 5877
refl 5792
law 5879
subst 5796 5791 5755 5878 5880
+ 5780 1
+ 5771 5866
= 5882 5883
* 112 225
* 17 5885
+ 5886 5
+ 5887 1
+ 5886 8
= 5888 5889
all 5890
spec 23 5746 1029
spec 5891 5765 5892
spec 5884 5 5893
subst 5790 5792 5756 5881 5894
refl 5785
law 5896
subst 5789 5784 5756 5895 5897
+ 5781 1
+ 5769 5882
= 5899 5900
+ 5821 1
+ 5747 8
= 5902 5903
all 5904
spec 23 64 1029
spec 5905 5766 5906
spec 5901 5 5907
subst 5783 5785 5757 5898 5908
= 5761 42
= 5760 1
+ 5748 17
+ 64 5912
+ 51 112
* 5913 5914
+ 5773 112
+ 5769 5916
* 5917 5251
= 5918 1
+ 64 5746
+ 5920 5765
+ 5769 5771
+ 5922 1
+ 5769 5795
= 5923 5924
spec 5905 5746 5906
spec 5925 5765 5926
* 64 5914
* 5912 5914
+ 5928 5929
* 5769 5251
* 5916 5251
+ 5931 5932
= 5933 1
+ 5920 5929
+ 5922 5932
= 5936 5923
= 5932 1
+ 5748 5751
+ 5939 5752
+ 5773 5776
+ 5941 1
+ 5773 5809
= 5942 5943
spec 5874 5751 5875
spec 5944 5752 5945
* 5748 5914
* 17 5914
+ 5947 5948
* 5773 5251
* 112 5251
+ 5950 5951
= 5952 1
+ 5939 5948
+ 5941 5951
= 5955 5942
= 5951 1
+ 5105 5747
* 112 51
+ 5959 5772
= 5960 5827
spec 53 17 1029
refl 5958
law 5963
subst 5961 5105 17 5962 5964
* 112 341
+ 5959 639
= 5966 5967
* 127 8
* 127 5
+ 5970 5616
= 5969 5971
all 5972
spec 74 17 1029
spec 5973 51 5974
spec 5968 112 5975
subst 5957 5958 5752 5965 5976
refl 5954
law 5978
subst 5956 5948 5752 5977 5979
+ 1 5951
= 5952 5981
= 5950 1
* 5748 51
* 5748 112
+ 5984 5985
* 5773 51
* 5773 127
+ 5987 5988
= 5989 1
+ 5748 5985
+ 5773 5988
= 5992 5802
= 5988 1
* 5747 112
* 1 5995
* 5772 127
* 5 5997
= 5998 59
* 5772 1
* 112 5616
= 6000 6001
* 5970 1
* 127 59
= 6003 6004
all 6005
spec 86 17 1029
spec 6006 112 6007
spec 6002 112 6008
refl 5996
law 6010
subst 5999 5995 5750 6009 6011
* 5773 1
* 5 6000
= 6013 6014
spec 85 5747 5613
spec 6015 112 6016
subst 5994 5996 5751 6012 6017
refl 5991
law 6019
subst 5993 5985 5751 6018 6020
+ 1 5988
= 5989 6022
spec 53 5748 1029
refl 5986
law 6025
subst 6023 5984 5748 6024 6026
subst 5990 5991 5939 6021 6027
* 5773 341
+ 5987 6013
= 6029 6030
* 5869 8
* 5869 5
* 5869 1
+ 6033 6034
= 6032 6035
all 6036
spec 74 5748 1029
spec 6037 51 6038
spec 6031 112 6039
subst 5983 5986 5939 6028 6040
refl 5949
law 6042
subst 5982 5947 5939 6041 6043
subst 5953 5954 5940 5980 6044
* 5916 1
+ 6013 639
= 6046 6047
* 5870 1
+ 6034 59
= 6049 6050
all 6051
spec 80 5748 1029
spec 6052 17 6053
spec 6048 5914 6054
subst 5938 5949 5940 6045 6055
subst 5938 5940 5765 5946 6056
refl 5935
law 6058
subst 5937 5929 5765 6057 6059
+ 1 5932
= 5933 6061
= 5931 1
* 64 51
* 64 112
+ 6064 6065
* 5769 51
* 5769 127
+ 6067 6068
= 6069 1
+ 64 6065
+ 5769 6068
= 6072 5788
* 5769 1
* 5 70
= 6074 6075
spec 85 5 5613
spec 6076 112 6077
refl 6071
law 6079
subst 6073 6065 5746 6078 6080
+ 1 6068
= 6069 6082
spec 53 64 1029
refl 6066
law 6085
subst 6083 6064 64 6084 6086
subst 6070 6071 5920 6081 6087
* 5769 341
+ 6067 6074
= 6089 6090
* 5747 8
* 5747 5
* 5747 1
+ 6093 6094
= 6092 6095
all 6096
spec 74 64 1029
spec 6097 51 6098
spec 6091 112 6099
subst 6063 6066 5920 6088 6100
refl 5930
law 6102
subst 6062 5928 5920 6101 6103
subst 5934 5935 5921 6060 6104
* 5917 1
+ 6074 6046
= 6106 6107
* 5821 1
+ 6094 59
= 6109 6110
all 6111
spec 80 64 1029
spec 6112 5912 6113
spec 6108 5914 6114
subst 5919 5930 5921 6105 6115
subst 5919 5921 5767 5927 6116
* 5913 246
* 5917 223
= 6119 6106
= 223 1
spec 5509 51 5510
= 1 5283
= 5283 1
= 5291 193
add0 112
law 6126
refl 1328
law 6128
subst 6125 1327 112 6127 6129
addS 112 0
law 6131
subst 6124 1328 246 6130 6132
refl 1322
law 6134
subst 6123 1322 246 6133 6135
subst 6121 1322 5914 6122 6136
refl 6118
law 6138
subst 6120 246 5914 6137 6139
* 1 223
= 5760 6141
= 5759 1
+ 64 5748
+ 6144 17
+ 5769 5773
+ 6146 1
+ 5769 5802
= 6147 6148
spec 5905 5748 5906
spec 6149 17 6150
= 5759 1318
= 5758 1
* 1 5812
* 5 25
+ 5769 59
= 6155 6156
spec 73 5 5156
spec 6157 5747 6158
= 5758 59
= 5741 1
= 5741 42
= 5616 5608
spec 66 112 1029
spec 6163 17 6164
refl 777
law 6166
subst 6162 695 5747 6165 6167
subst 6161 5821 5812 5830 6168
refl 780
law 6170
subst 6160 777 5812 6169 6171
subst 6153 6154 6144 6159 6172
refl 781
law 6174
subst 6152 780 6144 6173 6175
subst 6143 6145 5913 6151 6176
refl 782
law 6178
subst 6142 781 5913 6177 6179
subst 5911 6118 5915 6140 6180
subst 5911 5915 5767 6117 6181
refl 783
law 6183
subst 5910 782 5767 6182 6184
subst 5763 5768 5757 5909 6185
subst 5762 783 5757 6186 6184
+ 5751 5812
+ 5748 6188
+ 5746 6189
+ 64 6190
+ 17 6191
+ 17 5772
+ 5776 6193
+ 5773 6194
+ 5771 6195
+ 5769 6196
+ 112 6197
= 6198 1
+ 17 6190
+ 64 6200
+ 112 6196
+ 5769 6202
= 6203 5788
= 6202 1
+ 17 6189
+ 5746 6206
+ 112 6195
+ 5771 6208
= 6209 5795
= 6208 1
+ 17 6188
+ 5748 6212
+ 112 6194
+ 5773 6214
= 6215 5802
= 6214 1
+ 5751 5813
+ 112 6193
+ 5776 6219
= 6220 5809
refl 6218
law 6222
subst 6221 5813 5753 5820 6223
+ 112 5809
+ 5776 113
= 6225 6226
spec 5817 5751 5818
spec 6227 5812 6228
subst 6217 6218 5754 6224 6229
refl 6213
law 6231
subst 6216 6212 5754 6230 6232
+ 112 5802
+ 5773 113
= 6234 6235
spec 5817 5748 5818
spec 6236 6188 6237
subst 6211 6213 5755 6233 6238
refl 6207
law 6240
subst 6210 6206 5755 6239 6241
+ 112 5795
+ 5771 113
= 6243 6244
spec 5817 5746 5818
spec 6245 6189 6246
subst 6205 6207 5756 6242 6247
refl 6201
law 6249
subst 6204 6200 5756 6248 6250
+ 112 5788
+ 5769 113
= 6252 6253
spec 5817 64 5818
spec 6254 6190 6255
subst 6199 6201 5757 6251 6256
= 5743 113
= 5742 1
* 1 112
+ 1 6260
+ 51 6261
* 6262 5812
* 5 127
+ 5 6264
+ 51 6265
* 6266 6193
= 6267 1
+ 5746 5939
+ 64 6269
+ 5812 6270
+ 5771 5941
+ 5769 6272
+ 6193 6273
= 6274 1
+ 5751 5747
+ 5748 6276
+ 5746 6277
+ 64 6278
+ 5 6279
+ 5776 5772
+ 5773 6281
+ 5771 6282
+ 5769 6283
+ 17 6284
= 6285 1
+ 5 6278
+ 64 6287
+ 17 6283
+ 5769 6289
= 6290 5788
= 6289 1
+ 5 6277
+ 5746 6293
+ 17 6282
+ 5771 6295
= 6296 5795
= 6295 1
+ 5 6276
+ 5748 6299
+ 17 6281
+ 5773 6301
= 6302 5802
+ 17 5809
+ 5776 25
= 6304 6305
spec 5362 5751 5363
spec 6306 5747 6307
refl 6300
law 6309
subst 6303 6299 6188 6308 6310
+ 17 5802
+ 5773 25
= 6312 6313
spec 5362 5748 5363
spec 6314 6276 6315
subst 6298 6300 6189 6311 6316
refl 6294
law 6318
subst 6297 6293 6189 6317 6319
+ 17 5795
+ 5771 25
= 6321 6322
spec 5362 5746 5363
spec 6323 6277 6324
subst 6292 6294 6190 6320 6325
refl 6288
law 6327
subst 6291 6287 6190 6326 6328
+ 17 5788
+ 5769 25
= 6330 6331
spec 5362 64 5363
spec 6332 6278 6333
subst 6286 6288 6191 6329 6334
+ 5747 6270
+ 5 6336
+ 5772 6273
+ 17 6338
= 6339 25
= 6338 1
+ 5747 6269
+ 64 6342
+ 5772 6272
+ 5769 6344
= 6345 5788
= 6344 1
+ 5747 5939
+ 5746 6348
+ 5772 5941
+ 5771 6350
= 6351 5795
= 6350 1
+ 5747 5751
+ 5748 6354
+ 5772 5776
+ 5773 6356
= 6357 5802
spec 5828 5751 5829
refl 6355
law 6360
subst 6358 6354 6276 6359 6361
+ 5772 5802
+ 5773 5826
= 6363 6364
+ 4929 8
+ 4929 1
+ 5 6367
= 6366 6368
all 6369
spec 34 5747 1029
spec 6370 5748 6371
spec 6365 5751 6372
subst 6353 6355 6277 6362 6373
refl 6349
law 6375
subst 6352 6348 6277 6374 6376
+ 5772 5795
+ 5771 5826
= 6378 6379
spec 6370 5746 6371
spec 6380 5939 6381
subst 6347 6349 6278 6377 6382
refl 6343
law 6384
subst 6346 6342 6278 6383 6385
+ 5772 5788
+ 5769 5826
= 6387 6388
spec 6370 64 6371
spec 6389 6269 6390
subst 6341 6343 6279 6386 6391
refl 6337
law 6393
subst 6340 6336 6279 6392 6394
+ 6193 1
+ 17 5826
= 6396 6397
spec 5007 5747 5008
spec 6398 6270 6399
subst 6275 6337 6280 6395 6400
subst 6275 6280 6191 6335 6401
* 51 5812
* 6261 5812
+ 6403 6404
* 51 6193
* 6265 6193
+ 6406 6407
= 6408 1
+ 5812 6404
+ 6193 6407
= 6411 6396
= 6407 1
+ 5746 5751
+ 6144 6414
+ 5771 5776
+ 6146 6416
= 6417 1
+ 5748 6414
+ 64 6419
+ 5773 6416
+ 5769 6421
= 6422 5788
+ 5773 5795
+ 5771 5802
= 6424 6425
+ 5869 1
+ 5 6427
= 5872 6428
all 6429
spec 34 5748 1029
spec 6430 5746 6431
spec 6426 5751 6432
refl 6420
law 6434
subst 6423 6419 6269 6433 6435
spec 6149 6414 6150
subst 6418 6420 6270 6436 6437
* 6260 5812
+ 6154 6439
* 5 6193
* 6264 6193
+ 6441 6442
= 6443 1
+ 6144 6439
+ 6146 6442
= 6446 6147
= 6442 1
* 6260 5
* 6260 5747
+ 6449 6450
* 6264 17
* 6264 5772
+ 6452 6453
= 6454 1
+ 5746 6450
+ 5771 6453
= 6457 5795
= 6453 1
* 112 5747
* 1 6460
* 127 5772
* 5 6462
= 6463 59
= 6462 1
* 695 112
* 5740 127
= 6467 5608
refl 6466
law 6469
subst 6468 695 5747 6165 6470
= 1 6467
* 5740 1
* 127 639
= 6473 6474
all 5630
spec 86 112 1029
spec 6476 17 6477
spec 6475 112 6478
subst 6472 6466 6460 6479 6470
subst 6465 6466 5995 6471 6480
subst 6465 5995 5750 6009 6481
refl 6461
law 6483
subst 6464 6460 5750 6482 6484
* 6264 1
* 5 5616
= 6486 6487
spec 85 112 5613
spec 6488 5747 6489
subst 6459 6461 5751 6485 6490
refl 6456
law 6492
subst 6458 6450 5751 6491 6493
+ 1 6453
= 6454 6495
= 6452 1
* 1 148
* 5 146
= 6499 59
spec 6163 5 6164
refl 6498
law 6502
subst 6500 148 5745 6501 6503
spec 6488 5 6489
subst 6497 6498 5746 6504 6505
refl 6451
law 6507
subst 6496 6449 5746 6506 6508
subst 6455 6456 6414 6494 6509
* 6264 25
+ 6452 6486
= 6511 6512
* 17 225
* 6514 8
* 6514 5
* 6514 1
+ 6516 6517
= 6515 6518
all 6519
spec 74 6260 1029
spec 6520 5 6521
spec 6513 5747 6522
subst 6448 6451 6414 6510 6523
refl 6445
law 6525
subst 6447 6439 6414 6524 6526
+ 1 6442
= 6443 6528
refl 6440
law 6530
subst 6529 6154 6144 6159 6531
subst 6444 6445 6415 6527 6532
* 6265 1
+ 59 6486
= 6534 6535
spec 79 6260 5182
spec 6536 5812 6537
subst 6413 6440 6415 6533 6538
subst 6413 6415 6270 6438 6539
refl 6410
law 6541
subst 6412 6404 6270 6540 6542
+ 1 6407
= 6408 6544
= 6406 1
* 51 5747
+ 342 6547
* 51 5772
+ 2183 6549
= 6550 1
+ 5 6547
+ 17 6549
= 6553 25
spec 56 5747 1029
refl 6552
law 6556
subst 6554 6547 5747 6555 6557
+ 1 6549
= 6550 6559
spec 56 5 1029
refl 6548
law 6562
subst 6560 342 5 6561 6563
subst 6551 6552 5812 6558 6564
* 51 25
+ 2183 55
= 6566 6567
* 51 8
+ 342 55
= 6569 6570
all 6571
spec 74 51 1029
spec 6572 5 6573
spec 6568 5747 6574
subst 6546 6548 5812 6565 6575
refl 6405
law 6577
subst 6545 6403 5812 6576 6578
subst 6409 6410 6271 6543 6579
* 6266 1
+ 55 6534
= 6581 6582
spec 5274 6261 5275
spec 6583 5812 6584
subst 6268 6405 6271 6580 6585
subst 6268 6271 6191 6402 6586
* 6262 777
* 6266 5741
= 6589 6581
refl 6588
law 6591
subst 6590 777 5812 6169 6592
* 1 5741
= 5742 6594
= 904 1
+ 6261 51
+ 6265 51
= 6598 1
+ 51 6260
+ 1 6600
+ 5 341
+ 51 8
= 6602 6603
spec 34 1 1029
spec 33 51 6605
spec 6604 6260 6606
+ 6260 51
+ 1 6608
+ 6264 51
+ 5 6610
= 6611 8
+ 6264 1
+ 1 6264
= 6613 6614
spec 15 6260 1029
spec 6615 51 6616
refl 6609
law 6618
subst 6612 6608 6600 6617 6619
+ 6265 1
+ 5 6613
= 6621 6622
spec 22 6260 5050
spec 6623 51 6624
subst 6599 6609 6601 6620 6625
subst 6599 6601 6262 6607 6626
s 6261
= 1 6598
+ 6261 0
s 6630
+ 6265 0
s 6632
= 6633 193
add0 6261
law 6635
refl 6631
law 6637
subst 6634 6630 6261 6636 6638
addS 6261 0
law 6640
subst 6599 6631 6628 6639 6641
refl 6597
law 6643
subst 6629 6597 6628 6642 6644
= 904 193
= 231 1
* 5914 1
* 5251 5
= 6649 1
+ 55 639
+ 342 5970
= 6652 1
+ 1 639
+ 5 5970
= 6655 8
spec 6163 1 6164
refl 6654
law 6658
subst 6656 639 6260 6657 6659
+ 1 5970
= 6652 6661
refl 6651
law 6663
subst 6662 55 1 5675 6664
subst 6653 6654 6261 6660 6665
* 5251 1
+ 55 5616
= 6667 6668
spec 5274 112 5275
spec 6669 1 6670
subst 6650 6651 6261 6666 6671
= 231 64
refl 251
law 6674
subst 6673 246 5914 6137 6675
subst 6647 6648 6261 6672 6676
refl 776
law 6678
subst 6646 251 6261 6677 6679
subst 6596 6628 6597 6645 6680
subst 6596 6597 6262 6627 6681
refl 778
law 6683
subst 6595 776 6262 6682 6684
subst 6259 6588 6263 6593 6685
subst 6259 6263 6191 6587 6686
refl 779
law 6688
subst 6258 778 6191 6687 6689
subst 5744 6192 5757 6257 6690
subst 5744 5757 783 6187 6691
gen 6692
gen 6693
gen 6694
gen 6695
mp 788 5739 6696
intro 6697
imp 757 4443
all 6699
imp 6700 89
all 6701
imp 6702 89
imp 204 6703
all 6704
spec 6704 1 1029
spec 92 1 1029
mp 92 6706 6707
intro 6708
imp 263 4443
all 6710
imp 6711 89
all 6712
imp 6713 89
imp 219 6714
imp 6704 6715
all 6716
= 7 0
imp 6718 89
all 6719
imp 6720 89
imp 6721 766
all 6722
imp 6723 89
all 6724
imp 6725 89
imp 97 6726
ind 6704
* 6 112
s 6729
* 6730 1
* 279 0
s 6732
= 6731 6733
imp 6734 89
all 6735
imp 6736 89
imp 6721 6737
all 6738
spec 6724 0 1029
spec 181 1 1029
imp 97 186
imp 360 6742
= 420 17
imp 6744 89
all 6745
imp 6746 89
imp 108 1798
imp 6747 6748
all 6749
spec 125 193 1029
spec 6750 0 6751
spec 6743 1 6752
mp 6721 6753 1029
spec 97 1 1029
mp 97 6754 6755
mp 180 6741 6756
intro 6757
dne 6758
intro 6759
gen 6760
mp 6739 6740 6761
intro 6762
intro 6763
mp 6727 6728 6764
spec 4375 5 4376
mp 102 6766 4378
mp 219 6767 1029
mp 204 1029 6768
= 7 223
imp 6770 89
all 6771
imp 6772 89
* 3860 17
s 6774
= 4453 6775
imp 6776 89
all 6777
imp 6778 89
imp 6773 6779
all 6780
imp 6781 89
all 6782
imp 6783 89
* 722 5
= 6785 4667
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
= 113 112
imp 6792 89
all 6793
imp 6794 89
* 828 5
= 6796 4679
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 4434 6803
imp 4605 6804
imp 3858 6805
imp 1263 6806
imp 3443 2063
imp 630 6808
all 6809
* 923 5
s 4705
= 6811 6812
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 219 6819
imp 3985 6820
imp 6810 6821
imp 3904 6822
all 6823
= 341 512
imp 6825 89
all 6826
imp 6827 89
= 59 928
imp 6829 89
all 6830
imp 6831 89
imp 710 6832
imp 630 6833
all 6834
* 956 5
* 3130 1
s 6837
= 6836 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 219 6845
imp 609 6846
imp 6835 6847
imp 6828 6848
all 6849
all 6850
spec 738 112 1029
spec 6851 17 6852
spec 6824 17 6853
spec 6807 5 6854
mp 706 6855 1029
mp 717 6856 1029
spec 92 17 1029
mp 6795 6857 6858
mp 978 6859 1029
= 7 226
imp 6861 89
all 6862
imp 6863 89
* 4810 17
s 6865
= 4842 6866
imp 6867 89
all 6868
imp 6869 89
imp 6864 6870
all 6871
imp 6872 89
all 6873
imp 6874 89
= 7 476
imp 6876 89
all 6877
imp 6878 89
* 4125 1
* 4156 17
s 6881
= 6880 6882
imp 6883 89
all 6884
imp 6885 89
imp 6879 6886
all 6887
imp 6888 89
all 6889
imp 6890 89
* 127 6866
+ 6892 17
* 4810 6893
s 6894
= 4842 6895
imp 6896 89
all 6897
imp 6898 89
imp 6864 6899
all 6900
* 17 4667
+ 6902 1
spec 6889 6903 1029
* 956 1
= 6905 5
imp 6906 89
all 6907
imp 6908 89
s 4919
* 4507 6910
* 112 6910
+ 6912 5
* 3860 6913
s 6914
= 1 6895
* 4810 1
s 6917
* 127 6918
+ 6919 1
* 4810 6920
s 6921
* 4812 6918
= 6922 6923
* 4156 1
s 6925
* 5 6926
+ 6927 1
* 4156 6928
s 6929
* 4156 5
s 6931
* 6932 6926
= 6930 6933
all 6934
spec 749 3860 1029
spec 6935 112 6936
spec 6924 5 6937
refl 6915
law 6939
subst 6916 6915 6911 6938 6940
imp 1539 89
* 4812 6866
= 4842 6943
imp 6944 89
all 6945
imp 6946 89
* 4156 225
s 6948
= 6905 6949
imp 6950 89
all 6951
imp 6952 89
* 6949 5
= 6905 6954
imp 6955 89
all 6956
imp 6957 89
imp 6953 6958
= 4762 17
imp 6960 89
all 6961
imp 6962 89
= 4762 69
imp 6964 89
all 6965
imp 6966 89
imp 6963 6967
all 6968
* 193 475
s 6970
spec 650 6971 1029
spec 6969 4507 6972
spec 6959 6910 6973
= 7 225
imp 6975 89
all 6976
imp 6977 89
= 6880 6949
imp 6979 89
all 6980
imp 6981 89
imp 4839 6982
spec 6983 1 1029
spec 210 1 1029
spec 209 127 6985
spec 653 1 1029
spec 652 127 6987
mp 6864 6988 1029
mp 3280 6986 6989
mp 6942 6990 1029
mp 6978 6984 6991
mp 4846 6974 6992
mp 6947 1029 6993
intro 6994
* 4156 112
s 6996
* 6949 6997
= 6880 6998
imp 6999 89
all 7000
imp 7001 89
subst 1348 1 127 1029 1377
* 476 928
s 7004
* 7005 1
= 7006 5
imp 7007 89
all 7008
imp 7009 89
* 6910 4507
= 1 6943
* 4812 1
* 1 4812
= 7013 7014
spec 66 4507 1029
spec 7015 6910 7016
refl 6911
law 7018
subst 7012 6911 7011 7017 7019
* 3100 1
= 7021 6866
imp 7022 89
all 7023
imp 7024 89
= 7006 6997
imp 7026 89
all 7027
imp 7028 89
* 6997 5
= 7006 7030
imp 7031 89
all 7032
imp 7033 89
imp 7029 7034
* 1096 961
s 7036
* 7037 1
= 7038 17
imp 7039 89
all 7040
imp 7041 89
= 7038 69
imp 7043 89
all 7044
imp 7045 89
imp 7042 7046
all 7047
spec 650 3071 1029
spec 7048 6910 7049
spec 7035 4507 7050
* 3071 17
= 7052 6910
spec 7023 17 1029
mp 7053 7054 1029
intro 7055
mp 7025 7051 7056
subst 7010 7011 6911 7020 7057
subst 7002 127 1 7003 7058
mp 6947 1029 7059
intro 7060
mp 6942 6995 7061
intro 7062
dne 7063
subst 6909 6911 6915 6941 7064
intro 7065
gen 7066
mp 6901 6904 7067
intro 7068
mp 6891 1029 7069
intro 7070
gen 7071
mp 6788 1029 7072
intro 7073
dne 7074
mp 6875 1029 7075
intro 7076
gen 7077
mp 6791 6860 7078
intro 7079
dne 7080
mp 6784 1029 7081
intro 7082
gen 7083
mp 6702 6769 7084
intro 7085
dne 7086
intro 7087
intro 7088
gen 7089
mp 6717 6765 7090
mp 6705 6709 7091
intro 7092
intro 7093
gen 7094
gen 7095
mp 775 6698 7096
intro 7097
s 148
* 17 7099
+ 7100 5
* 112 7101
s 7102
= 7103 1
* 17 17
* 5 7105
* 1 7106
* 1 17
+ 7108 5769
+ 7107 7109
+ 51 7110
s 695
* 7112 7099
= 1 7113
= 7113 1
+ 51 5769
+ 51 7108
* 7116 7117
+ 51 5747
+ 51 5745
* 7119 7120
= 7121 1
+ 7107 5769
+ 7117 7123
* 5 5750
+ 7125 5747
+ 7120 7126
= 7127 1
+ 7108 7123
+ 51 7129
+ 5745 7126
+ 51 7131
= 7132 341
+ 7125 1
+ 5745 7134
+ 5745 1
+ 7125 7136
= 7135 7137
+ 5770 8
+ 5770 1
+ 5 7140
= 7139 7141
all 7142
spec 34 7108 1029
spec 7143 7107 7144
spec 7138 5769 7145
refl 7130
law 7147
subst 7133 7129 7110 7146 7148
+ 7120 1
+ 51 7136
= 7150 7151
+ 5270 1
= 7153 6603
all 7154
spec 23 51 1029
spec 7155 7108 7156
spec 7152 7123 7157
subst 7128 7130 7111 7149 7158
* 51 7117
* 5769 7117
+ 7160 7161
* 51 7120
* 5747 7120
+ 7163 7164
= 7165 1
+ 7117 7161
+ 7120 7164
= 7168 7150
= 7164 1
+ 5769 7107
+ 5747 1
+ 1 5747
= 7172 7173
spec 15 5769 1029
spec 7174 7107 7175
* 5769 7108
+ 6067 7177
* 5747 51
* 5747 5745
+ 7179 7180
= 7181 1
+ 5769 7177
+ 5747 7180
= 7184 7172
= 7180 1
* 1 7105
* 5 7187
* 5 5749
* 17 7189
= 7190 1
* 64 7105
spec 6076 7105 6077
* 59 7105
* 69 5749
* 1 5749
= 7195 7196
= 70 7108
spec 66 5 1029
spec 7198 1 7199
refl 7194
law 7201
subst 7197 59 64 7200 7202
= 1 7195
* 148 1
* 112 59
= 7205 7206
all 7207
spec 86 5 1029
spec 7208 1 7209
spec 84 7105 7210
subst 7204 7194 7188 7211 7202
subst 7191 7194 7192 7203 7212
subst 7191 7192 7107 7193 7213
* 17 7108
* 5 7215
* 112 5745
* 17 7217
= 7218 70
= 7217 1
* 7108 17
* 5745 1
* 5 639
= 7222 7223
spec 85 17 5613
spec 7224 17 7225
* 70 17
* 148 112
= 7228 6260
= 639 6260
spec 66 17 1029
spec 7230 1 7231
refl 7227
law 7233
subst 7229 70 7108 7232 7234
= 1 7228
spec 6006 1 6007
spec 7207 17 7237
subst 7236 7227 7215 7238 7234
subst 7220 7227 7221 7235 7239
subst 7220 7221 7187 7226 7240
refl 7216
law 7242
subst 7219 7215 7187 7241 7243
* 17 639
= 6094 7245
spec 7208 17 7209
spec 7246 7108 7247
subst 7186 7216 7188 7244 7248
subst 7186 7188 7107 7214 7249
refl 7183
law 7251
subst 7185 7177 7107 7250 7252
+ 1 7180
= 7181 7254
spec 53 5769 1029
refl 7178
law 7257
subst 7255 6067 5769 7256 7258
subst 7182 7183 7171 7253 7259
* 5747 341
+ 7179 6094
= 7261 7262
* 5772 8
* 5772 5
+ 7265 6000
= 7264 7266
all 7267
spec 74 5769 1029
spec 7268 51 7269
spec 7263 7108 7270
subst 7170 7178 7171 7260 7271
subst 7170 7171 7123 7176 7272
refl 7167
law 7274
subst 7169 7161 7123 7273 7275
+ 1 7164
= 7165 7277
= 7163 1
* 51 51
* 51 7108
+ 7280 7281
* 51 5745
+ 7280 7283
= 7284 1
+ 51 7281
+ 51 7283
= 7287 341
spec 56 7108 1029
refl 7286
law 7290
subst 7288 7281 7108 7289 7291
+ 1 7283
= 7284 7293
spec 56 51 1029
refl 7282
law 7296
subst 7294 7280 51 7295 7297
subst 7285 7286 7117 7292 7298
* 51 341
+ 7280 55
= 7300 7301
spec 6572 51 6573
spec 7302 7108 7303
subst 7279 7282 7117 7299 7304
refl 7162
law 7306
subst 7278 7160 7117 7305 7307
subst 7166 7167 7124 7276 7308
* 7119 1
+ 55 6094
= 7310 7311
spec 5274 5769 5275
spec 7312 7117 7313
subst 7122 7162 7124 7309 7314
subst 7122 7124 7111 7159 7315
* 7116 740
* 7119 7099
= 7318 7310
= 7099 1
+ 7108 51
+ 1 5745
= 7136 7322
spec 15 7108 1029
spec 7323 51 7324
s 7108
+ 5745 51
= 1 7327
= 7327 1
+ 7108 0
s 7330
+ 5745 0
s 7332
= 7333 193
add0 7108
law 7335
refl 7331
law 7337
subst 7334 7330 7108 7336 7338
addS 7108 0
law 7340
subst 7329 7331 7326 7339 7341
refl 7321
law 7343
subst 7328 7321 7326 7342 7344
= 7099 193
refl 740
law 7347
subst 7346 70 7108 7232 7348
subst 7320 7326 7321 7345 7349
subst 7320 7321 7117 7325 7350
refl 7317
law 7352
subst 7319 740 7117 7351 7353
* 1 7099
= 7113 7355
= 7112 1
+ 5769 51
spec 7174 51 7175
s 5769
+ 5747 51
= 1 7361
= 7361 1
+ 5769 0
s 7364
+ 5747 0
s 7366
= 7367 193
add0 5769
law 7369
refl 7365
law 7371
subst 7368 7364 5769 7370 7372
addS 5769 0
law 7374
subst 7363 7365 7360 7373 7375
refl 7358
law 7377
subst 7362 7358 7360 7376 7378
= 7112 193
spec 7230 5 7231
refl 745
law 7382
subst 7380 69 5769 7381 7383
subst 7357 7360 7358 7379 7384
subst 7357 7358 7116 7359 7385
refl 746
law 7387
subst 7356 745 7116 7386 7388
subst 7115 7317 7118 7354 7389
subst 7115 7118 7111 7316 7390
subst 7114 746 7111 7391 7388
+ 7110 51
+ 5745 5747
+ 7125 7394
+ 7395 51
= 7396 1
+ 51 7109
+ 7107 7398
+ 7125 341
+ 51 7134
= 7400 7401
* 17 5775
+ 7403 8
+ 7403 1
+ 5 7405
= 7404 7406
all 7407
spec 34 7107 1029
spec 7408 51 7409
spec 7402 7109 7410
+ 7109 51
+ 7107 7412
+ 7394 51
+ 7125 7414
= 7415 7134
= 7414 1
+ 7108 7116
+ 5745 341
= 7419 7151
spec 7143 51 7144
spec 7420 5769 7421
+ 7108 7358
+ 5745 7361
= 7424 7136
refl 7423
law 7426
subst 7425 7358 7116 7359 7427
+ 7394 1
+ 5745 7172
= 7429 7430
+ 5770 5
+ 7432 1
= 7433 7139
all 7434
spec 23 7108 1029
spec 7435 5769 7436
spec 7431 51 7437
subst 7417 7423 7418 7428 7438
subst 7417 7418 7398 7422 7439
refl 7413
law 7441
subst 7416 7412 7398 7440 7442
+ 7395 1
+ 7125 7429
= 7444 7445
+ 7403 5
+ 7447 1
= 7448 7404
all 7449
spec 23 7107 1029
spec 7450 7109 7451
spec 7446 51 7452
subst 7397 7413 7399 7443 7453
subst 7397 7399 7111 7411 7454
s 7110
= 1 7396
+ 7110 0
s 7458
+ 7395 0
s 7460
= 7461 193
add0 7110
law 7463
refl 7459
law 7465
subst 7462 7458 7110 7464 7466
addS 7110 0
law 7468
subst 7397 7459 7456 7467 7469
refl 7393
law 7471
subst 7457 7393 7456 7470 7472
= 7103 193
= 7102 1
* 1 5769
+ 7476 5
+ 1 7477
* 17 7478
* 5 5747
+ 7480 17
+ 5 7481
* 112 7482
= 7483 1
* 17 7477
+ 70 7485
* 112 7481
+ 148 7487
= 7488 1
+ 7108 7485
+ 5745 7487
= 7491 7136
= 7487 1
* 17 7476
+ 7494 69
* 112 7480
+ 7496 695
= 7497 1
+ 7107 69
+ 7125 695
= 7500 7134
refl 7499
law 7502
subst 7501 69 5769 7381 7503
+ 1 695
= 7497 7505
= 7496 1
* 17 5769
* 1 7508
* 5 6460
= 7510 59
= 6460 1
* 5769 17
spec 7246 17 7247
* 69 17
= 6466 6260
refl 7515
law 7517
subst 7516 69 5769 7381 7518
= 1 6466
* 695 1
* 112 70
= 7521 7522
spec 6006 5 6007
spec 7523 17 7524
subst 7520 7515 7508 7525 7518
subst 7512 7515 7513 7519 7526
subst 7512 7513 7106 7514 7527
refl 7509
law 7529
subst 7511 7508 7106 7528 7530
* 7108 5769
spec 7224 5769 7225
* 70 5769
* 148 5747
= 7535 5748
refl 7534
law 7537
subst 7536 70 7108 7232 7538
= 1 7535
spec 7207 5769 7237
subst 7540 7534 7494 7541 7538
subst 7507 7534 7532 7539 7542
subst 7507 7532 7509 7533 7543
subst 7507 7509 7107 7531 7544
refl 7495
law 7546
subst 7506 7494 7107 7545 7547
subst 7498 7499 7123 7504 7548
+ 7480 1
* 112 7550
+ 7496 639
= 7551 7552
spec 5973 7476 5974
spec 7553 5 7554
subst 7493 7495 7123 7549 7555
refl 7490
law 7557
subst 7492 7485 7123 7556 7558
+ 1 7487
= 7488 7560
refl 7486
law 7562
subst 7561 70 7108 7232 7563
subst 7489 7490 7129 7559 7564
spec 5973 1 5974
spec 5118 7477 7566
subst 7484 7486 7129 7565 7567
subst 7484 7129 7110 7146 7568
= 7102 639
= 7101 1
+ 7477 1
+ 7481 5
= 7573 1
+ 7476 13
+ 7480 8
+ 5 7550
= 7576 7577
* 17 5772
+ 7579 8
+ 7579 1
+ 5 7581
= 7580 7582
all 7583
spec 34 7476 1029
spec 7584 1 7585
spec 7578 5 7586
+ 7476 8
+ 7480 18
= 7589 7550
refl 7588
law 7591
subst 7590 8 13 5320 7592
+ 7481 1
+ 7480 25
= 7594 7595
+ 7579 5
+ 7597 1
= 7598 7580
all 7599
spec 23 7476 1029
spec 7600 5 7601
spec 7596 1 7602
subst 7574 7588 7575 7593 7603
subst 7574 7575 7478 7587 7604
= 7101 13
= 7100 1
* 5 7117
* 17 7120
= 7609 1
+ 5 7476
spec 4412 7476 4413
* 5 7108
+ 5102 7613
* 17 5745
+ 5105 7615
= 7616 1
+ 5 7613
+ 17 7615
= 7619 25
= 7615 1
* 64 17
spec 6076 17 6077
* 59 17
* 69 112
= 7625 6260
refl 7624
law 7627
subst 7626 59 64 7200 7628
= 1 7625
spec 84 17 7210
subst 7630 7624 7613 7631 7628
subst 7621 7624 7622 7629 7632
subst 7621 7622 7476 7623 7633
refl 7618
law 7635
subst 7620 7613 7476 7634 7636
+ 1 7615
= 7616 7638
refl 7614
law 7640
subst 7639 5102 5 5128 7641
subst 7617 7618 7611 7637 7642
spec 5135 7108 5136
subst 7610 7614 7611 7643 7644
subst 7610 7611 7477 7612 7645
= 7100 70
refl 741
law 7648
subst 7647 740 7117 7351 7649
subst 7607 7608 7477 7646 7650
refl 742
law 7652
subst 7606 741 7477 7651 7653
subst 7571 7572 7478 7605 7654
refl 743
law 7656
subst 7570 742 7478 7655 7657
subst 7475 7479 7110 7569 7658
refl 744
law 7660
subst 7474 743 7110 7659 7661
subst 7104 7456 7393 7473 7662
subst 7104 7393 7111 7455 7663
subst 7104 7111 746 7392 7664
gen 7665
gen 7666
gen 7667
mp 750 7098 7668
intro 7669
* 2300 5
* 3071 1
s 7672
= 7671 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
= 58 225
imp 7681 89
all 7682
spec 3857 193 1029
spec 450 1 1029
mp 450 7684 7685
= 113 127
imp 7687 89
all 7688
imp 7689 89
imp 874 186
imp 3746 7691
spec 6750 17 6751
spec 7692 112 7693
+ 193 5
= 7695 17
spec 755 5 1029
+ 6 17
= 7698 1
+ 51 13
+ 168 5
= 1 7701
= 7701 1
+ 1248 5
= 7704 1
+ 51 18
= 7706 341
refl 6603
law 7708
subst 7707 8 13 5320 7709
+ 1248 1
+ 51 25
= 7711 7712
spec 7155 5 7156
spec 7713 1 7714
subst 7705 6603 7700 7710 7715
= 7701 13
= 168 1
+ 5 51
spec 4412 51 4413
= 1 1317
= 1317 1
+ 5 0
s 7723
= 1326 193
add0 5
law 7726
refl 7724
law 7728
subst 7725 7723 5 7727 7729
addS 5 0
law 7731
subst 7722 7724 6 7730 7732
refl 7719
law 7734
subst 7721 7719 6 7733 7735
subst 7718 7719 5270 7720 7736
refl 7
law 7738
subst 7717 6 5270 7737 7739
subst 7703 7153 7700 7716 7740
subst 7702 7 7700 7741 7739
+ 341 5
spec 7155 1 7156
spec 7154 5 7744
= 7698 42
= 6 1
+ 1 51
spec 15 1 1029
spec 14 51 7749
= 1 7719
= 7719 1
s 1762
= 7724 193
add0 1
law 7755
refl 7753
law 7757
subst 7754 1762 1 7756 7758
addS 1 0
law 7760
subst 7752 7753 193 7759 7761
refl 7748
law 7763
subst 7751 7748 193 7762 7764
subst 7747 7748 341 7750 7765
refl 7695
law 7767
subst 7746 193 341 7766 7768
subst 7699 7743 7700 7745 7769
subst 7699 7700 7 7742 7770
subst 7699 7 17 1029 7771
mp 7696 7697 7772
intro 7773
mp 757 7694 7774
mp 7690 7775 1029
mp 4434 7686 7776
* 4007 5
s 7021
= 7778 7779
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
* 2300 1
* 2299 2299
* 2299 7788
s 7789
= 7787 7790
imp 7791 89
all 7792
= 341 2299
imp 7794 89
all 7795
imp 7796 89
spec 693 718 1029
= 341 231
imp 7799 89
all 7800
imp 7801 89
imp 630 7802
imp 4613 7803
spec 637 168 1029
spec 7804 225 7805
mp 4609 7806 4644
mp 3904 7807 1029
mp 7797 7798 7808
* 226 928
s 7810
* 7811 5
s 7006
= 7812 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
* 223 17
* 223 4006
* 7821 7822
+ 7823 5
* 4007 7824
= 7825 7779
imp 7826 89
all 7827
imp 7828 89
* 246 2299
* 1220 7830
+ 7831 1
spec 7818 7832 1029
* 2300 7832
* 3071 7831
s 7835
= 7834 7836
spec 7827 7831 1029
= 7825 1
* 2300 7831
+ 7840 7787
* 4007 7823
+ 7842 7778
= 7843 1
+ 7840 7790
* 4006 4006
* 4006 7846
s 7847
+ 7842 7848
= 7849 1
* 827 7831
s 7851
+ 7840 7852
* 2984 7823
s 7854
+ 7842 7855
= 7856 1
+ 2300 827
* 7858 7831
s 7859
+ 4007 2984
* 7861 7823
s 7862
* 1 7823
s 7864
= 7863 7865
= 1 3100
= 3100 1
+ 246 168
* 7869 475
s 7870
+ 223 246
* 7872 512
s 7873
= 7874 1
+ 2299 827
s 7876
= 1 7861
+ 4007 1
+ 4006 1
s 7880
= 7879 7881
spec 11 2299 1029
spec 7882 827 7883
refl 7858
law 7885
subst 7878 7858 7877 7884 7886
= 7874 193
* 7872 1
+ 234 251
= 7889 7890
+ 226 5
* 7892 1
* 226 1
+ 7894 59
= 7893 7895
all 7896
spec 80 246 1029
spec 7897 168 7898
spec 7891 475 7899
refl 7871
law 7901
subst 7888 7870 7876 7900 7902
subst 7875 7877 7858 7887 7903
* 1 512
s 7905
= 3100 7906
+ 246 17
s 7908
= 1 7872
addS 246 17
law 7911
refl 7869
law 7913
subst 7910 7869 7909 7912 7914
= 226 193
+ 223 112
= 1 7917
refl 7908
law 7919
subst 7918 7908 127 1029 7920
refl 223
law 7922
subst 7916 127 7908 7921 7923
subst 5282 7909 7869 7915 7924
refl 3071
law 7926
subst 7907 223 7869 7925 7927
subst 7868 7871 7858 7904 7928
subst 7867 3071 7858 7929 7927
refl 7860
law 7931
subst 7866 7858 3071 7930 7932
+ 7840 7851
s 7934
+ 7842 7854
s 7936
= 7937 193
= 1 7862
* 7861 1
* 4007 1
* 2984 1
+ 7941 7942
= 7940 7943
+ 7811 5
* 7945 1
* 7811 1
+ 7947 59
= 7946 7948
all 7949
spec 80 2300 1029
spec 7950 827 7951
spec 7944 7831 7952
refl 7859
law 7954
subst 7939 7859 7934 7953 7955
refl 7935
law 7957
subst 7938 7934 7859 7956 7958
addS 7840 7851
law 7960
subst 7857 7935 7860 7959 7961
subst 7857 7860 7836 7933 7962
+ 7842 193
= 7849 7964
= 1 7854
= 7854 1
* 168 1220
* 475 7830
* 7968 7969
* 512 7822
* 1 7971
= 7972 7847
* 246 7821
= 1 7974
= 7974 1
* 168 5
* 246 7977
* 246 17
* 223 7979
= 7980 234
refl 7978
law 7982
subst 7981 7977 475 1029 7983
+ 7480 5745
+ 5769 7985
+ 5 7986
= 1 7980
= 7980 1
+ 5 5769
* 5914 7990
* 5251 5752
= 7992 1
+ 7990 7985
+ 5752 1
+ 17 7172
= 7995 7996
spec 5007 5769 5008
spec 7997 7985 7998
* 51 7990
* 112 7990
+ 8000 8001
* 51 5752
* 127 5752
+ 8003 8004
= 8005 1
+ 7990 8001
+ 5752 8004
= 8008 7995
= 8004 1
+ 5745 7480
+ 1 5770
= 7140 8012
spec 15 5745 1029
spec 8013 7480 8014
* 112 5769
+ 148 8016
* 127 5747
+ 146 8018
= 8019 1
+ 5745 8016
+ 5770 8018
= 8022 7140
= 8018 1
* 5 695
* 17 5740
= 8026 70
refl 8025
law 8028
subst 8027 695 5747 6165 8029
* 5745 17
* 5770 1
* 17 5616
= 8032 8033
spec 7208 112 7209
spec 8034 17 8035
* 148 17
* 146 112
= 8038 6260
refl 8037
law 8040
subst 8039 148 5745 6501 8041
= 1 8038
* 146 1
* 127 70
= 8044 8045
spec 6476 5 6477
spec 8046 17 8047
subst 8043 8037 8016 8048 8041
subst 8024 8037 8031 8042 8049
subst 8024 8031 8025 8036 8050
subst 8024 8025 7480 8030 8051
refl 8021
law 8053
subst 8023 8016 7480 8052 8054
+ 1 8018
= 8019 8056
refl 8017
law 8058
subst 8057 148 5745 6501 8059
subst 8020 8021 8011 8055 8060
* 127 25
+ 146 5616
= 8062 8063
* 225 8
+ 5618 5267
= 8065 8066
all 8067
spec 74 112 1029
spec 8068 5 8069
spec 8064 5769 8070
subst 8010 8017 8011 8061 8071
subst 8010 8011 7985 8015 8072
refl 8007
law 8074
subst 8009 8001 7985 8073 8075
+ 1 8004
= 8005 8077
= 8003 1
* 51 5769
+ 342 8080
+ 2183 6547
= 8082 1
+ 5 8080
+ 17 6547
= 8085 25
spec 56 5769 1029
refl 8084
law 8088
subst 8086 8080 5769 8087 8089
+ 1 6547
= 8082 8091
refl 8081
law 8093
subst 8092 342 5 6561 8094
subst 8083 8084 7990 8090 8095
spec 6568 5769 6574
subst 8079 8081 7990 8096 8097
refl 8002
law 8099
subst 8078 8000 7990 8098 8100
subst 8006 8007 7994 8076 8101
spec 6669 7990 6670
subst 7993 8002 7994 8102 8103
subst 7993 7994 7987 7999 8104
* 5914 7977
* 5251 7979
= 8107 6667
= 7979 1
* 1248 5
* 5914 17
= 8111 1
+ 342 69
+ 2183 695
= 8114 1
+ 5 69
+ 17 695
= 8117 25
refl 8116
law 8119
subst 8118 69 5769 7381 8120
= 8114 7505
refl 8113
law 8123
subst 8122 342 5 6561 8124
subst 8115 8116 7990 8121 8125
= 6648 6651
spec 5274 17 5275
spec 8127 5 8128
subst 8112 8113 7990 8126 8129
= 7979 7108
refl 7977
law 8132
subst 8131 168 1248 1341 8133
subst 8109 8110 7990 8130 8134
refl 8106
law 8136
subst 8108 7977 7990 8135 8137
* 1 7979
= 7980 8139
subst 8140 246 5914 6137 7983
subst 7989 8106 7991 8138 8141
subst 7989 7991 7987 8105 8142
subst 7988 7978 7987 8143 7983
+ 5 5745
* 1248 8145
+ 17 5770
* 5914 8147
= 8148 1
+ 5769 7480
+ 8145 8150
+ 5747 7579
+ 8147 8152
= 8153 1
+ 5745 8150
+ 5 8155
+ 5770 8152
+ 17 8157
= 8158 25
= 8157 1
+ 5769 8011
+ 5770 7579
+ 5747 8162
= 8163 7172
refl 8161
law 8165
subst 8164 8011 7985 8015 8166
+ 5770 7172
+ 5747 7140
= 8168 8169
+ 5885 8
+ 5885 1
+ 5 8172
= 8171 8173
all 8174
spec 34 5745 1029
spec 8175 5769 8176
spec 8170 7480 8177
subst 8160 8161 7986 8167 8178
refl 8156
law 8180
subst 8159 8155 7986 8179 8181
+ 8147 1
+ 17 7140
= 8183 8184
spec 5007 5745 5008
spec 8185 8150 8186
subst 8154 8156 7987 8182 8187
* 51 8145
* 17 8145
+ 8189 8190
* 51 8147
* 112 8147
+ 8192 8193
= 8194 1
+ 8145 8190
+ 8147 8193
= 8197 8183
= 8193 1
+ 69 7615
* 112 5770
+ 695 8201
= 8202 1
+ 5769 7615
+ 5747 8201
= 8205 7172
= 8201 1
* 5769 112
spec 7246 112 7247
* 695 127
= 8210 5608
refl 7625
law 8212
subst 8211 69 5769 7381 8213
= 1 8210
spec 7523 112 7524
subst 8215 7625 7615 8216 8213
subst 8207 7625 8208 8214 8217
subst 8207 8208 7480 8209 8218
refl 8204
law 8220
subst 8206 7615 7480 8219 8221
+ 1 8201
= 8202 8223
refl 8200
law 8225
subst 8224 69 5769 7381 8226
subst 8203 8204 8150 8222 8227
* 112 25
+ 695 639
= 8229 8230
spec 5973 5 5974
spec 8231 5745 8232
subst 8199 8200 8150 8228 8233
refl 8196
law 8235
subst 8198 8190 8150 8234 8236
+ 1 8193
= 8194 8238
= 8192 1
+ 342 7283
* 51 5770
+ 2183 8242
= 8243 1
+ 5 7283
+ 17 8242
= 8246 25
spec 56 5745 1029
refl 8245
law 8249
subst 8247 7283 5745 8248 8250
+ 1 8242
= 8243 8252
refl 8241
law 8254
subst 8253 342 5 6561 8255
subst 8244 8245 8145 8251 8256
spec 6568 5745 6574
subst 8240 8241 8145 8257 8258
refl 8191
law 8260
subst 8239 8189 8145 8259 8261
subst 8195 8196 8151 8237 8262
spec 8127 8145 8128
subst 8149 8191 8151 8263 8264
subst 8149 8151 7987 8188 8265
* 1248 1220
* 5914 7821
= 8268 6648
= 7821 1
* 5914 5
* 5251 17
= 8272 1
+ 342 148
+ 2183 146
= 8275 1
+ 5 148
+ 17 146
= 8278 25
refl 8277
law 8280
subst 8279 148 5745 6501 8281
+ 1 146
= 8275 8283
refl 8274
law 8285
subst 8284 342 5 6561 8286
subst 8276 8277 8145 8282 8287
spec 6669 5 6670
subst 8273 8274 8145 8288 8289
= 7821 7108
refl 1220
law 8292
subst 8291 246 5914 6137 8293
subst 8270 8271 8145 8290 8294
refl 8267
law 8296
subst 8269 1220 8145 8295 8297
* 1 7821
= 7974 8299
refl 7968
law 8301
subst 8300 168 1248 1341 8302
subst 7976 8267 8146 8298 8303
subst 7976 8146 7987 8266 8304
subst 7976 7987 7978 8144 8305
subst 7976 7978 2299 7984 8306
subst 7975 7968 2299 8307 8302
* 4006 1
= 8309 7847
= 1 7971
= 7971 1
* 475 246
* 8313 2299
* 512 223
* 8315 4006
* 1 4006
= 8316 8317
* 512 1
= 8319 7905
spec 66 475 1029
spec 8320 246 8321
refl 8314
law 8323
subst 8318 8313 2299 8322 8324
= 1 8316
* 8315 1
* 512 234
= 8327 8328
* 928 5
* 8330 1
* 928 59
= 8331 8332
all 8333
spec 86 475 1029
spec 8334 246 8335
spec 8329 2299 8336
subst 8326 8314 7969 8337 8324
subst 8312 8314 7788 8325 8338
refl 7969
law 8340
subst 8311 7969 7788 8339 8341
refl 7789
law 8343
subst 8310 7788 7969 8342 8344
subst 7973 2299 7968 8308 8345
* 7821 1
* 2984 8347
* 7974 8319
= 8348 8349
* 3030 59
* 928 1
* 231 8352
= 8351 8353
all 8354
* 226 17
* 8356 59
* 520 70
= 8357 8358
all 8359
all 8360
spec 701 168 1029
spec 8361 475 8362
spec 8355 1220 8363
spec 8350 7830 8364
subst 7967 7970 7789 8346 8365
refl 7851
law 8367
subst 7966 7851 7789 8366 8368
refl 7845
law 8370
subst 7965 7789 7851 8369 8371
subst 7850 7853 7836 7963 8372
+ 7842 1
= 7843 8374
refl 7841
law 8376
subst 8375 7787 7790 1029 8377
subst 7844 7845 7836 8373 8378
+ 7823 1
* 4007 8380
+ 7842 7941
= 8381 8382
* 7811 8
+ 7812 7947
= 8384 8385
all 8386
spec 74 2300 1029
spec 8387 7831 8388
spec 8383 1 8389
subst 7839 7841 7836 8379 8390
mp 7837 7838 8391
intro 8392
mp 7829 7833 8393
intro 8394
mp 7820 1029 8395
intro 8396
gen 8397
mp 7793 7809 8398
intro 8399
dne 8400
mp 7786 1029 8401
intro 8402
gen 8403
mp 7683 7777 8404
intro 8405
dne 8406
mp 7680 1029 8407
intro 8408
gen 8409
mp 218 1029 8410
intro 8411
dne 8412
intro 8413
intro 8414
intro 8415
intro 8416
gen 8417
gen 8418
gen 8419
gen 8420
mp 739 7670 8421
intro 8422
* 5740 69
= 8424 1
* 112 83
* 112 69
* 127 8427
= 8428 1
* 112 6075
* 146 148
= 1 8431
spec 8046 70 8047
refl 697
law 8434
subst 8432 697 8430 8433 8435
= 8428 5616
= 8427 1
* 17 148
= 1 8439
= 8439 1
= 8439 70
refl 6075
law 8443
subst 8442 70 7108 7232 8444
subst 8441 7613 7476 7634 8445
subst 8440 6075 7476 8446 8444
* 17 64
= 8016 1
* 1 69
= 8025 59
refl 8450
law 8452
subst 8451 69 5769 7381 8453
* 7108 5
spec 7224 5 7225
* 70 5
= 8037 7108
refl 8457
law 8459
subst 8458 70 7108 7232 8460
= 1 8037
spec 7207 5 7237
subst 8462 8457 8448 8463 8460
subst 8449 8457 8455 8461 8464
subst 8449 8455 8450 8456 8465
subst 8449 8450 7476 8454 8466
= 8427 639
refl 83
law 8469
subst 8468 59 64 7200 8470
subst 8438 8448 7476 8467 8471
subst 8438 7476 6075 8447 8472
refl 8426
law 8474
subst 8437 83 6075 8473 8475
subst 8429 8430 697 8436 8476
spec 6475 59 6478
subst 8425 8426 697 8477 8478
gen 8479
gen 8480
gen 8481
gen 8482
mp 702 8423 8483
intro 8484
spec 684 1 1029
mp 630 8486 1029
* 168 1
* 17 7105
s 8489
= 8488 8490
imp 8491 89
all 8492
imp 8493 89
s 59
* 6 8495
= 8496 688
spec 8492 8495 1029
s 64
* 193 8499
* 1 1
* 1 8501
s 8502
= 8500 8503
subst 373 5 193 1029 2631
* 6 5
s 8506
* 380 8507
= 8508 1
+ 8501 8502
+ 8501 8510
+ 8501 8511
+ 1 8512
+ 1 8513
+ 1 8514
+ 51 8515
+ 51 8516
* 193 193
* 193 8518
s 8519
* 6 6
* 6 8521
s 8522
= 1 8523
= 8523 1
+ 8516 51
+ 686 687
+ 686 8527
+ 686 8528
+ 5 8529
+ 5 8530
+ 5 8531
+ 51 8532
+ 8533 51
= 8534 1
+ 8515 51
+ 51 8536
+ 8532 51
+ 51 8538
= 8539 341
= 8538 1
+ 51 8514
+ 1 8542
spec 6604 8514 6606
+ 8514 51
+ 1 8545
+ 8531 51
+ 5 8547
= 8548 8
= 8547 1
+ 51 8513
+ 1 8551
spec 6604 8513 6606
+ 8513 51
+ 1 8554
+ 8530 51
+ 5 8556
= 8557 8
= 8556 1
+ 51 8512
+ 1 8560
spec 6604 8512 6606
+ 8512 51
+ 1 8563
+ 8529 51
+ 5 8565
= 8566 8
= 8565 1
+ 51 8511
+ 8501 8569
+ 686 341
+ 686 1
+ 51 8572
= 8571 8573
+ 7105 8
+ 7105 1
+ 5 8576
= 8575 8577
all 8578
spec 34 8501 1029
spec 8579 51 8580
spec 8574 8511 8581
+ 8511 51
+ 8501 8583
+ 8528 51
+ 686 8585
= 8586 8572
= 8585 1
+ 51 8510
+ 8501 8589
spec 8574 8510 8581
+ 8510 51
+ 8501 8592
+ 8527 51
+ 686 8594
= 8595 8572
= 8594 1
+ 51 8502
+ 8501 8598
spec 8574 8502 8581
+ 8502 51
+ 8501 8601
+ 687 51
+ 686 8603
= 8604 8572
+ 687 1
+ 1 687
= 8606 8607
spec 15 8502 1029
spec 8608 51 8609
refl 8602
law 8611
subst 8605 8601 8598 8610 8612
+ 8527 1
+ 686 8606
= 8614 8615
+ 7105 5
+ 8617 1
= 8618 8575
all 8619
spec 23 8501 1029
spec 8620 8502 8621
spec 8616 51 8622
subst 8597 8602 8599 8613 8623
subst 8597 8599 8589 8600 8624
refl 8593
law 8626
subst 8596 8592 8589 8625 8627
+ 8528 1
+ 686 8614
= 8629 8630
spec 8620 8510 8621
spec 8631 51 8632
subst 8588 8593 8590 8628 8633
subst 8588 8590 8569 8591 8634
refl 8584
law 8636
subst 8587 8583 8569 8635 8637
+ 8529 1
+ 686 8629
= 8639 8640
spec 8620 8511 8621
spec 8641 51 8642
subst 8568 8584 8570 8638 8643
subst 8568 8570 8560 8582 8644
refl 8564
law 8646
subst 8567 8563 8560 8645 8647
+ 8530 1
+ 5 8639
= 8649 8650
spec 22 8512 5050
spec 8651 51 8652
subst 8559 8564 8561 8648 8653
subst 8559 8561 8551 8562 8654
refl 8555
law 8656
subst 8558 8554 8551 8655 8657
+ 8531 1
+ 5 8649
= 8659 8660
spec 22 8513 5050
spec 8661 51 8662
subst 8550 8555 8552 8658 8663
subst 8550 8552 8542 8553 8664
refl 8546
law 8666
subst 8549 8545 8542 8665 8667
+ 8532 1
+ 5 8659
= 8669 8670
spec 22 8514 5050
spec 8671 51 8672
subst 8541 8546 8543 8668 8673
subst 8541 8543 8516 8544 8674
refl 8537
law 8676
subst 8540 8536 8516 8675 8677
+ 8533 1
+ 51 8669
= 8679 8680
spec 7155 8515 7156
spec 8681 51 8682
subst 8535 8537 8517 8678 8683
s 8516
= 1 8534
+ 8516 0
s 8687
+ 8533 0
s 8689
= 8690 193
add0 8516
law 8692
refl 8688
law 8694
subst 8691 8687 8516 8693 8695
addS 8516 0
law 8697
subst 8535 8688 8685 8696 8698
refl 8526
law 8700
subst 8686 8526 8685 8699 8701
= 8523 193
= 8522 1
+ 1 8501
+ 1 8705
+ 51 8706
* 341 8707
+ 5 686
+ 5 8709
+ 51 8710
* 5270 8711
= 8712 1
+ 1 8511
+ 8707 8714
+ 5 8528
+ 8711 8716
= 8717 1
+ 8706 8714
+ 51 8719
+ 8710 8716
+ 51 8721
= 8722 341
= 8721 1
+ 8705 8714
+ 1 8725
+ 8709 8716
+ 5 8727
= 8728 8
= 8727 1
+ 8501 8714
+ 1 8731
+ 686 8716
+ 5 8733
= 8734 8
+ 686 8
+ 5 8572
= 8736 8737
spec 8579 1 8580
spec 8738 8511 8739
refl 8732
law 8741
subst 8735 8731 8513 8740 8742
+ 8709 1
= 8744 8737
spec 22 8501 5050
spec 8745 8714 8746
subst 8730 8732 8514 8743 8747
refl 8726
law 8749
subst 8729 8725 8514 8748 8750
+ 8710 1
+ 5 8744
= 8752 8753
spec 22 8705 5050
spec 8754 8714 8755
subst 8724 8726 8515 8751 8756
refl 8720
law 8758
subst 8723 8719 8515 8757 8759
+ 8711 1
+ 51 8752
= 8761 8762
spec 7155 8706 7156
spec 8763 8714 8764
subst 8718 8720 8516 8760 8765
* 51 8707
* 1 8707
+ 8767 8768
* 51 8711
* 5 8711
+ 8770 8771
= 8772 1
+ 8707 8768
+ 8711 8771
= 8775 8761
= 8771 1
* 1 8706
+ 52 8778
* 5 8710
+ 5102 8780
= 8781 1
+ 1 8778
+ 5 8780
= 8784 8
= 8780 1
* 1 8705
+ 8501 8787
* 5 8709
+ 686 8789
= 8790 8572
* 5 8
+ 686 59
= 8792 8793
spec 73 1 5156
spec 8794 8501 8795
refl 8788
law 8797
subst 8791 8787 8510 8796 8798
spec 8794 8705 8795
subst 8786 8788 8511 8799 8800
refl 8783
law 8802
subst 8785 8778 8511 8801 8803
+ 1 8780
= 8781 8805
refl 8779
law 8807
subst 8806 52 1 5164 8808
subst 8782 8783 8714 8804 8809
spec 5171 8706 5172
subst 8777 8779 8714 8810 8811
refl 8774
law 8813
subst 8776 8768 8714 8812 8814
+ 1 8771
= 8772 8816
= 8770 1
* 51 8706
+ 7280 8819
* 51 8710
+ 7280 8821
= 8822 1
+ 51 8819
+ 51 8821
= 8825 341
= 8821 1
* 51 8705
+ 55 8828
* 51 8709
+ 342 8830
= 8831 1
+ 1 8828
+ 5 8830
= 8834 8
= 8830 1
* 51 8501
+ 55 8837
* 51 686
+ 342 8839
= 8840 1
+ 1 8837
+ 5 8839
= 8843 8
spec 56 8501 1029
refl 8842
law 8846
subst 8844 8837 8501 8845 8847
+ 1 8839
= 8840 8849
refl 8838
law 8851
subst 8850 55 1 5675 8852
subst 8841 8842 8705 8848 8853
spec 6572 1 6573
spec 6571 8501 8855
subst 8836 8838 8705 8854 8856
refl 8833
law 8858
subst 8835 8828 8705 8857 8859
+ 1 8830
= 8831 8861
refl 8829
law 8863
subst 8862 55 1 5675 8864
subst 8832 8833 8706 8860 8865
spec 6571 8705 8855
subst 8827 8829 8706 8866 8867
refl 8824
law 8869
subst 8826 8819 8706 8868 8870
+ 1 8821
= 8822 8872
refl 8820
law 8874
subst 8873 7280 51 7295 8875
subst 8823 8824 8707 8871 8876
spec 7302 8706 7303
subst 8818 8820 8707 8877 8878
refl 8769
law 8880
subst 8817 8767 8707 8879 8881
subst 8773 8774 8715 8815 8882
spec 5274 1 5275
spec 5273 8707 8884
subst 8713 8769 8715 8883 8885
subst 8713 8715 8516 8766 8886
* 341 8518
* 5270 8521
= 8889 5271
= 8521 1
* 341 341
* 5270 5270
= 8893 1
+ 341 8705
spec 7154 8705 7744
* 1 341
+ 7300 8897
* 51 5270
* 5 5270
+ 8899 8900
= 8901 1
+ 341 8897
+ 5270 8900
= 8904 7153
= 8900 1
+ 52 8501
+ 5102 686
+ 1 686
= 8908 8909
refl 8907
law 8911
subst 8910 52 1 5164 8912
spec 5171 1 5172
subst 8906 8907 8705 8913 8914
refl 8903
law 8916
subst 8905 8897 8705 8915 8917
+ 1 8900
= 8901 8919
= 8899 1
+ 7280 342
= 8922 1
+ 51 55
+ 51 342
= 8925 341
refl 8924
law 8927
subst 8926 55 1 5675 8928
+ 1 342
= 8922 8930
refl 7301
law 8932
subst 8931 7280 51 7295 8933
subst 8923 8924 341 8929 8934
spec 7302 1 7303
subst 8921 7301 341 8935 8936
refl 8898
law 8938
subst 8920 7300 341 8937 8939
subst 8902 8903 8895 8918 8940
spec 5273 341 8884
subst 8894 8898 8895 8941 8942
subst 8894 8895 8707 8896 8943
* 341 193
* 5270 6
= 8946 5271
refl 8945
law 8948
subst 8947 193 341 7766 8949
* 1 6
= 8521 8951
refl 8518
law 8953
subst 8952 193 341 7766 8954
subst 8891 8945 8892 8950 8955
subst 8891 8892 8707 8944 8956
refl 8888
law 8958
subst 8890 8518 8707 8957 8959
* 1 8521
= 8522 8961
refl 8519
law 8963
subst 8962 193 341 7766 8964
subst 8704 8888 8708 8960 8965
subst 8704 8708 8516 8887 8966
refl 8520
law 8968
subst 8703 8519 8516 8967 8969
subst 8525 8685 8526 8702 8970
subst 8525 8526 8517 8684 8971
subst 8524 8520 8517 8972 8969
+ 51 341
+ 51 8705
* 8974 8975
+ 51 5270
+ 51 8709
* 8977 8978
= 8979 1
+ 1 8714
+ 51 8981
+ 8975 8982
+ 5 8716
+ 51 8984
+ 8978 8985
= 8986 1
+ 8705 8982
+ 51 8988
+ 8709 8985
+ 51 8990
= 8991 341
= 8990 1
+ 8501 8982
+ 1 8994
+ 686 8985
+ 5 8996
= 8997 8
= 8996 1
+ 8501 8981
+ 51 9000
+ 686 8984
+ 51 9002
= 9003 341
= 9002 1
spec 8738 8714 8739
subst 9005 8732 8514 8743 9006
refl 9001
law 9008
subst 9004 9000 8514 9007 9009
spec 8574 8981 8581
subst 8999 9001 8542 9010 9011
refl 8995
law 9013
subst 8998 8994 8542 9012 9014
spec 8745 8982 8746
subst 8993 8995 8543 9015 9016
subst 8993 8543 8516 8544 9017
refl 8989
law 9019
subst 8992 8988 8516 9018 9020
+ 8978 1
+ 51 8744
= 9022 9023
spec 7155 8705 7156
spec 9024 8982 9025
subst 8987 8989 8517 9021 9026
* 51 8975
* 341 8975
+ 9028 9029
* 51 8978
* 5270 8978
+ 9031 9032
= 9033 1
+ 8975 9029
+ 8978 9032
= 9036 9022
= 9032 1
+ 1 8510
+ 8975 9039
+ 5 8527
+ 8978 9041
= 9042 1
+ 8705 9039
+ 51 9044
+ 8709 9041
+ 51 9046
= 9047 341
= 9046 1
+ 8501 9039
+ 1 9050
+ 686 9041
+ 5 9052
= 9053 8
spec 8738 8510 8739
refl 9051
law 9056
subst 9054 9050 8714 9055 9057
spec 8745 9039 8746
subst 9049 9051 8981 9058 9059
refl 9045
law 9061
subst 9048 9044 8981 9060 9062
spec 9024 9039 9025
subst 9043 9045 8982 9063 9064
* 1 8975
+ 9028 9066
* 5 8978
+ 9031 9068
= 9069 1
+ 8975 9066
+ 8978 9068
= 9072 9022
= 9068 1
+ 52 8787
+ 5102 8789
= 9076 1
+ 1 8787
+ 5 8789
= 9079 8
refl 9078
law 9081
subst 9080 8787 8510 8796 9082
+ 1 8789
= 9076 9084
refl 9075
law 9086
subst 9085 52 1 5164 9087
subst 9077 9078 9039 9083 9088
spec 5171 8705 5172
subst 9074 9075 9039 9089 9090
refl 9071
law 9092
subst 9073 9066 9039 9091 9093
+ 1 9068
= 9069 9095
= 9031 1
+ 7280 8828
+ 7280 8830
= 9099 1
+ 51 8828
+ 51 8830
= 9102 341
refl 9101
law 9104
subst 9103 8828 8705 8857 9105
= 9099 8861
refl 9098
law 9108
subst 9107 7280 51 7295 9109
subst 9100 9101 8975 9106 9110
spec 7302 8705 7303
subst 9097 9098 8975 9111 9112
refl 9067
law 9114
subst 9096 9028 8975 9113 9115
subst 9070 9071 9040 9094 9116
spec 5273 8975 8884
subst 9038 9067 9040 9117 9118
subst 9038 9040 8982 9065 9119
refl 9035
law 9121
subst 9037 9029 8982 9120 9122
+ 1 9032
= 9033 9124
refl 9030
law 9126
subst 9125 9028 8975 9113 9127
subst 9034 9035 8983 9123 9128
* 8977 1
+ 55 5271
= 9130 9131
spec 5274 341 5275
spec 9132 8975 9133
subst 8980 9030 8983 9129 9134
subst 8980 8983 8517 9027 9135
* 193 1
s 9137
* 8974 9138
* 8977 8507
= 9140 9130
= 8507 1
+ 8705 51
+ 8709 51
= 9144 1
+ 51 8501
+ 1 9146
spec 6604 8501 6606
+ 8501 51
+ 1 9149
+ 686 51
+ 5 9151
= 9152 8
= 8572 8909
spec 15 8501 1029
spec 9154 51 9155
refl 9150
law 9157
subst 9153 9149 9146 9156 9158
spec 8745 51 8746
subst 9145 9150 9147 9159 9160
subst 9145 9147 8975 9148 9161
s 8705
= 1 9144
+ 8705 0
s 9165
+ 8709 0
s 9167
= 9168 193
add0 8705
law 9170
refl 9166
law 9172
subst 9169 9165 8705 9171 9173
addS 8705 0
law 9175
subst 9145 9166 9163 9174 9176
refl 9143
law 9178
subst 9164 9143 9163 9177 9179
= 8507 193
= 8506 1
* 341 1
* 5270 5
= 9184 1
+ 55 8501
+ 342 686
= 9187 8909
refl 9186
law 9189
subst 9188 55 1 5675 9190
spec 5273 1 8884
subst 9185 9186 8705 9191 9192
= 8506 64
refl 9137
law 9195
subst 9194 193 341 7766 9196
subst 9182 9183 8705 9193 9197
refl 9138
law 9199
subst 9181 9137 8705 9198 9200
subst 9142 9163 9143 9180 9201
subst 9142 9143 8975 9162 9202
refl 9139
law 9204
subst 9141 9138 8975 9203 9205
* 1 8507
= 8508 9207
s 193
= 380 1
+ 341 51
+ 5270 51
= 9212 1
+ 51 7748
+ 51 7719
= 9215 341
refl 9214
law 9217
subst 9216 7748 341 7750 9218
spec 7154 51 7744
subst 9213 9214 8974 9219 9220
s 341
= 1 9212
+ 341 0
s 9224
+ 5270 0
s 9226
= 9227 193
add0 341
law 9229
refl 9225
law 9231
subst 9228 9224 341 9230 9232
addS 341 0
law 9234
subst 9213 9225 9222 9233 9235
refl 9211
law 9237
subst 9223 9211 9222 9236 9238
= 380 193
refl 9209
law 9241
subst 9240 193 341 7766 9242
subst 9210 9222 9211 9239 9243
subst 9210 9211 8974 9221 9244
* 9209 9138
refl 9246
law 9247
subst 9208 9209 8974 9245 9248
subst 8509 9139 8976 9206 9249
subst 8509 8976 8517 9136 9250
subst 8509 8517 8520 8973 9251
subst 8504 193 5 8505 9252
mp 8497 8498 9253
intro 9254
mp 8494 1029 9255
intro 9256
gen 9257
mp 196 8487 9258
intro 9259
dne 9260
intro 9261
gen 9262
mp 694 8485 9263
intro 9264
spec 198 1 1029
imp 630 1303
spec 189 0 1029
spec 9267 1 9268
mp 630 9269 1029
subst 1348 1 0 1029 1377
mp 1302 9270 9271
intro 9272
mp 192 9266 9273
intro 9274
gen 9275
mp 685 9265 9276
intro 9277
= 8 246
imp 9279 89
all 9280
imp 9281 89
imp 9282 669
imp 630 9283
all 9284
imp 9285 673
imp 9286 89
imp 9287 89
imp 630 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 681 9293
all 9294
= 8 0
imp 9296 89
all 9297
imp 9298 89
imp 9299 669
imp 630 9300
all 9301
imp 9302 200
imp 9303 89
imp 9304 89
imp 630 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
ind 681
= 59 168
imp 9312 89
all 9313
imp 9314 89
imp 9299 9315
imp 630 9316
all 9317
imp 102 89
imp 9318 9319
imp 9320 89
imp 9321 89
imp 450 9322
imp 9323 89
spec 9308 193 1029
mp 450 1029 7685
= 341 0
imp 9327 89
all 9328
imp 9329 89
spec 181 0 1029
imp 108 630
imp 626 9332
all 9333
spec 125 51 1029
spec 9334 1 9335
spec 9333 0 9336
mp 630 9337 1029
mp 9299 9338 1029
mp 9330 9331 9339
intro 9340
dne 9341
intro 9342
intro 9343
gen 9344
mp 9318 1029 9345
mp 102 9346 4378
intro 9347
mp 9321 9326 9348
intro 9349
mp 9324 9325 9350
intro 9351
mp 9310 9311 9352
= 8 223
imp 9354 89
all 9355
imp 9356 89
imp 9357 669
imp 630 9358
all 9359
imp 874 89
imp 9360 9361
imp 9362 89
imp 9363 89
imp 630 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
* 5 168
= 341 9370
imp 9371 89
all 9372
imp 9373 89
* 17 246
= 59 9375
imp 9376 89
all 9377
imp 9378 89
imp 9282 9379
imp 630 9380
all 9381
= 113 9370
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9382 9387
imp 9388 89
imp 9389 89
imp 9374 9390
imp 9391 89
spec 9367 8951 1029
= 341 168
imp 9394 89
all 9395
imp 9396 89
spec 637 1 1029
spec 636 6 9398
mp 630 9399 1029
spec 450 5 1029
mp 9397 9400 9401
mp 9374 1029 9402
= 1 168
imp 9404 89
= 70 112
imp 9406 89
all 9407
imp 9408 89
= 70 148
imp 9410 89
all 9411
imp 9412 89
imp 9409 9413
spec 650 1 1029
spec 649 5 9415
spec 9414 168 9416
imp 710 370
imp 630 9418
spec 9419 1 1029
mp 630 9420 1029
spec 652 17 6987
spec 209 168 6985
mp 9282 9423 1029
mp 9405 9424 1029
mp 263 9422 9425
mp 665 9421 9426
mp 669 9417 9427
mp 9379 1029 9428
intro 9429
= 64 9370
spec 9377 5 1029
= 7108 9375
subst 1348 1 168 1029 1377
* 1 246
= 251 9435
spec 66 168 1029
spec 9436 5 9437
subst 9433 168 1 9434 9438
mp 9431 9432 9439
intro 9440
mp 9379 1029 9441
intro 9442
mp 9405 9430 9443
intro 9444
dne 9445
intro 9446
intro 9447
gen 9448
mp 9382 1029 9449
= 8 9370
imp 9451 89
all 9452
imp 9453 89
spec 3552 1 3553
spec 4558 8951 9455
mp 121 9456 1029
spec 660 1 1029
spec 659 6 9458
mp 9397 9459 9401
mp 9454 9457 9460
mp 9386 9450 9461
intro 9462
mp 9389 9403 9463
intro 9464
mp 9392 9393 9465
intro 9466
intro 9467
mp 121 1029 1029
intro 9469
intro 9470
mp 674 1029 9471
intro 9472
dne 9473
mp 121 9468 9474
intro 9475
mp 672 1029 1029
intro 9477
intro 9478
mp 674 1029 9479
intro 9480
dne 9481
mp 672 9476 9482
intro 9483
mp 675 1029 1029
intro 9485
intro 9486
mp 677 1029 9487
intro 9488
dne 9489
mp 675 9484 9490
intro 9491
mp 677 1029 3724
intro 9493
dne 9494
mp 630 9492 9495
intro 9496
mp 678 9497 1029
mp 9369 1029 9498
intro 9499
gen 9500
mp 680 1029 9501
intro 9502
dne 9503
intro 9504
gen 9505
mp 9295 9353 9506
gen 9507
mp 683 9278 9508
intro 9509
+ 5105 1
= 9511 69
imp 9512 89
all 9513
imp 9514 89
= 25 5105
imp 9516 89
all 9517
imp 9518 89
= 113 5959
imp 9520 89
all 9521
imp 9522 89
+ 5959 1
= 9524 5
imp 9525 89
all 9526
imp 9527 89
imp 9528 121
imp 9523 9529
spec 4559 5102 4560
spec 9530 59 9531
= 5 5102
imp 1148 121
spec 110 5 1029
spec 9534 5102 9535
= 1 5105
refl 5102
law 9538
subst 9537 5102 5 5128 9539
mp 9533 9536 9540
mp 9519 9532 9541
= 9524 148
imp 9543 89
all 9544
imp 9545 89
imp 630 9546
imp 6795 9547
= 147 5970
imp 9549 89
all 9550
imp 9551 89
imp 108 9552
imp 4605 9553
all 9554
= 1265 112
imp 9556 89
all 9557
imp 9558 89
* 225 17
+ 9560 1
= 9561 148
imp 9562 89
all 9563
imp 9564 89
imp 108 9565
imp 9559 9566
all 9567
all 9568
spec 157 5 1029
spec 9569 5 9570
spec 9555 51 9571
spec 9548 1 9572
mp 3759 9573 3761
mp 630 9574 1029
mp 9515 9542 9575
intro 9576
gen 9577
gen 9578
mp 661 9510 9579
intro 9580
+ 1317 1
= 9582 7719
imp 9583 89
all 9584
imp 9585 89
= 5837 18
imp 9587 89
all 9588
imp 9589 89
imp 9590 4556
all 9591
spec 166 5 1029
spec 9592 1 9593
spec 164 51 9594
= 169 7719
imp 9596 89
all 9597
imp 9598 89
= 9582 168
imp 9600 89
all 9601
imp 9602 89
+ 1322 1
= 9604 246
imp 9605 89
all 9606
imp 9607 89
= 9604 5
imp 9609 89
all 9610
imp 9611 89
imp 1798 9612
imp 9608 9613
+ 5283 1
= 9615 17
imp 9616 89
all 9617
imp 9618 89
= 9615 5
imp 9620 89
all 9621
imp 9622 89
imp 108 9623
imp 9619 9624
all 9625
spec 125 7719 1029
spec 9626 6 9627
spec 9614 7748 9628
= 7719 6
imp 7722 9612
spec 110 7719 1029
spec 9631 6 9632
refl 6
law 9634
subst 9404 6 5270 7737 9635
subst 7722 5270 6 9636 7720
mp 9630 9633 9637
mp 9603 9629 9638
= 7 7719
imp 9640 89
all 9641
imp 9642 89
= 420 168
imp 9644 89
all 9645
imp 9646 89
imp 186 1798
imp 9647 9648
spec 1811 193 1812
spec 9649 7748 9650
mp 173 9651 1029
= 193 7748
imp 7747 186
spec 110 193 1029
spec 9654 7748 9655
subst 7751 7748 341 7750 7764
subst 7747 341 7748 9657 7766
mp 9653 9656 9658
mp 9643 9652 9659
mp 9599 9639 9660
mp 9586 9595 9661
intro 9662
gen 9663
gen 9664
mp 654 9581 9665
intro 9666
= 5616 695
imp 9668 89
all 9669
imp 9670 89
* 112 64
= 9672 69
spec 9669 64 1029
* 127 5769
= 9675 1
* 639 5
* 5970 17
= 9678 7108
refl 9677
law 9680
subst 9679 639 17 1029 9681
= 1 9678
spec 6476 1 6477
spec 6005 5 9684
subst 9683 9677 9672 9685 9681
subst 9676 9677 69 9682 9686
mp 9673 9674 9687
intro 9688
mp 9671 1029 9689
intro 9690
gen 9691
mp 642 1029 9692
intro 9693
dne 9694
intro 9695
gen 9696
gen 9697
gen 9698
mp 651 9667 9699
intro 9700
+ 7280 1
= 9702 69
imp 9703 89
all 9704
imp 9705 89
= 341 7280
imp 9707 89
all 9708
imp 9709 89
= 9702 5
imp 9711 89
all 9712
imp 9713 89
imp 9714 630
imp 9710 9715
spec 9334 7280 9335
spec 9716 59 9717
= 51 7280
= 51 1
imp 9720 630
spec 110 51 1029
spec 9721 7280 9722
= 1 7280
refl 7280
law 9725
subst 9724 7280 51 7295 9726
mp 9719 9723 9727
mp 9710 9718 9728
= 9702 148
imp 9730 89
all 9731
imp 9732 89
imp 630 9733
imp 812 9734
= 4624 5970
imp 9736 89
all 9737
imp 9738 89
imp 108 9739
imp 706 9740
all 9741
spec 4639 5 4640
spec 9742 51 9743
spec 9735 1 9744
mp 626 9745 1029
mp 630 9746 1029
mp 9706 9729 9747
intro 9748
intro 9749
gen 9750
gen 9751
mp 638 9701 9752
intro 9753
mp 611 1029 1029
intro 9755
intro 9756
mp 613 1029 9757
intro 9758
dne 9759
mp 117 9760 1029
intro 9761
intro 9762
gen 9763
gen 9764
gen 9765
mp 622 9754 9766
intro 9767
mp 610 1029 1029
intro 9769
intro 9770
mp 613 1029 9771
intro 9772
dne 9773
mp 609 9774 1029
intro 9775
intro 9776
gen 9777
gen 9778
gen 9779
mp 618 9768 9780
intro 9781
= 420 1845
imp 9783 89
all 9784
imp 9785 89
+ 1850 112
= 17 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9786 9792
imp 9793 89
imp 9794 89
imp 1842 9795
imp 9796 89
imp 9797 89
imp 356 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 104
imp 1870 9807
all 9808
all 9809
imp 604 9810
all 9811
= 224 343
imp 9813 89
all 9814
imp 9815 89
+ 348 127
= 17 9817
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 9816 9822
imp 9823 89
imp 9824 89
imp 419 9825
imp 9826 89
imp 9827 89
imp 356 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 444 104
imp 9836 9837
all 9838
all 9839
ind 604
mp 444 1349 1029
subst 1348 1 0 9842 1377
spec 445 5 1029
mp 9836 9844 1029
subst 1148 0 1 9843 9845
intro 9846
intro 9847
gen 9848
gen 9849
mp 9840 9841 9850
= 362 127
imp 9852 89
all 9853
imp 9854 89
imp 372 1539
imp 714 9856
all 9857
imp 9858 89
imp 9855 9859
imp 9860 89
= 17 193
imp 9861 9862
imp 9861 89
imp 9864 1148
imp 9865 89
imp 9863 9866
imp 9867 89
imp 9868 89
imp 1063 9869
imp 9870 89
imp 9871 89
all 9872
= 420 1880
imp 9874 89
all 9875
imp 9876 89
+ 1885 112
= 17 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9877 9883
imp 9884 89
imp 9885 89
imp 1877 9886
imp 9887 89
imp 9888 89
imp 356 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
= 362 225
imp 9898 89
all 9899
imp 9900 89
imp 372 4408
imp 3855 9902
all 9903
imp 9904 89
imp 9901 9905
imp 9906 89
imp 9907 194
imp 9907 89
imp 9909 104
imp 9910 89
imp 9908 9911
imp 9912 89
imp 9913 89
imp 1147 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9897 9919
spec 575 17 1029
spec 9920 5 9921
mp 1870 9922 1029
imp 9907 9862
imp 9909 1148
imp 9925 89
imp 9924 9926
imp 9927 89
imp 9928 89
imp 1147 9929
imp 9930 89
imp 9931 89
all 9932
= 224 1880
imp 9934 89
all 9935
imp 9936 89
+ 1885 127
= 17 9938
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 9937 9943
imp 9944 89
imp 9945 89
imp 1877 9946
imp 9947 89
imp 9948 89
imp 356 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 1946 89
imp 1993 9958
imp 9959 89
imp 9960 89
imp 356 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 2070 194
imp 2085 104
imp 9971 89
imp 9970 9972
imp 9973 89
imp 9974 89
imp 1210 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9969 9980
spec 575 112 1029
spec 9981 5 9982
mp 9957 9983 1029
= 112 17
mp 9925 1029 1029
intro 9986
intro 9987
mp 9927 1029 9988
intro 9989
dne 9990
mp 9909 9991 1029
subst 555 17 1 9992 4925
= 224 1098
imp 9994 89
all 9995
imp 9996 89
+ 1103 127
= 17 9998
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 9997 10003
imp 10004 89
imp 10005 89
imp 1094 10006
imp 10007 89
imp 10008 89
imp 356 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
= 1095 1161
imp 10018 89
all 10019
imp 10020 89
+ 1166 225
= 17 10022
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
imp 10021 10027
imp 10028 89
imp 10029 89
imp 1158 10030
imp 10031 89
imp 10032 89
imp 356 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 1210 1148
imp 10041 10042
= 169 2372
imp 10044 89
all 10045
imp 10046 89
imp 10047 416
all 10048
all 10049
* 1947 5
s 10051
= 224 10052
imp 10053 89
all 10054
imp 10055 89
* 1 10052
+ 10057 127
= 17 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10056 10063
imp 10064 89
imp 10065 89
imp 10050 10066
imp 10067 89
imp 10068 89
imp 356 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
= 420 10052
imp 10078 89
all 10079
imp 10080 89
+ 10057 112
= 17 10082
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 10081 10087
imp 10088 89
imp 10089 89
imp 10050 10090
imp 10091 89
imp 10092 89
imp 356 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10101 104
imp 10077 10102
all 10103
spec 10104 5 1029
spec 10043 1 10105
mp 10017 10106 1029
mp 1147 10107 1029
subst 1148 1 17 9993 10108
= 112 6
imp 9907 10110
= 112 5
imp 9909 10112
imp 10113 89
imp 10111 10114
mp 10113 1029 1029
intro 10116
intro 10117
mp 10115 1029 10118
intro 10119
dne 10120
mp 9909 10121 1029
subst 4209 5 17 10109 10122
mp 9985 1029 10123
intro 10124
mp 9924 1029 1029
intro 10126
intro 10127
mp 9927 1029 10128
intro 10129
dne 10130
mp 9907 10131 1029
subst 555 17 193 10132 4925
= 168 193
subst 10134 5 1 10108 9635
subst 7718 193 17 10133 10135
mp 10111 1029 1029
intro 10137
intro 10138
mp 10115 1029 10139
intro 10140
dne 10141
mp 9907 10142 1029
subst 4209 6 17 10136 10143
mp 9985 1029 10144
intro 10145
mp 9909 10125 10146
intro 10147
dne 10148
intro 10149
mp 9928 1029 1029
intro 10151
intro 10152
mp 9930 1029 10153
intro 10154
dne 10155
mp 9928 10150 10156
intro 10157
mp 1147 1029 1029
intro 10159
intro 10160
mp 9930 1029 10161
intro 10162
dne 10163
mp 1147 10158 10164
intro 10165
mp 9931 10166 1029
mp 9985 1029 10167
intro 10168
gen 10169
mp 9933 9984 10170
intro 10171
dne 10172
intro 10173
mp 9868 1029 1029
intro 10175
intro 10176
mp 9870 1029 10177
intro 10178
dne 10179
mp 9868 10174 10180
intro 10181
mp 1063 1029 1029
intro 10183
intro 10184
mp 9870 1029 10185
intro 10186
dne 10187
mp 1063 10182 10188
intro 10189
mp 9871 10190 1029
mp 37 1029 10191
intro 10192
gen 10193
mp 9873 9923 10194
intro 10195
dne 10196
intro 10197
intro 10198
gen 10199
gen 10200
intro 10201
gen 10202
mp 9812 9851 10203
mp 605 9782 10204
intro 10205
imp 9873 89
= 112 193
imp 9907 10208
= 112 1
imp 9909 10210
imp 10211 89
imp 10209 10212
imp 10213 89
imp 10214 89
imp 1147 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
s 8356
= 7 10221
imp 10222 89
all 10223
imp 10224 89
* 1 10221
+ 10226 5
= 112 10227
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
imp 10225 10232
imp 10233 89
imp 10234 89
all 10235
imp 2103 89
all 10237
imp 10238 89
all 10239
spec 473 5 1029
spec 10240 1 10241
spec 471 112 10242
= 127 193
imp 2070 10244
imp 2085 4209
imp 10246 89
imp 10245 10247
imp 10248 89
imp 10249 89
imp 1210 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
spec 10253 1 1029
= 127 349
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 347 10261
imp 10262 89
= 475 285
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 283 10268
imp 10269 89
= 475 390
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 388 10275
imp 10276 89
imp 379 10277
= 475 404
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 403 10283
imp 10284 89
imp 399 10285
imp 10286 89
imp 10278 10287
imp 10288 89
imp 10270 10289
imp 1033 10290
all 10291
all 10292
= 169 1038
imp 10294 89
all 10295
imp 10296 89
+ 1043 17
= 127 10298
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
imp 10297 10303
imp 10304 89
imp 10305 89
imp 10293 10306
imp 10307 89
imp 10308 89
imp 10263 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
spec 1145 17 1029
= 341 2184
imp 10316 89
all 10317
imp 10318 89
+ 2189 0
= 112 10320
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
imp 10319 10325
imp 10326 89
* 382 127
s 10328
= 381 10329
imp 10330 89
all 10331
imp 10332 89
* 1 10329
+ 10334 6
= 225 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 10333 10340
imp 10341 89
imp 379 10342
= 7 10329
imp 10344 89
all 10345
imp 10346 89
+ 10334 5
= 225 10348
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
imp 10347 10353
imp 10354 89
imp 399 10355
imp 10356 89
imp 10343 10357
imp 10358 89
imp 985 10359
imp 516 10360
all 10361
all 10362
imp 10363 10235
imp 10364 89
imp 10365 89
imp 10327 10366
imp 10367 89
spec 10312 5 1029
mp 10327 1029 1029
= 420 1159
imp 10371 89
all 10372
imp 10373 89
* 1500 225
s 10375
= 381 10376
imp 10377 89
all 10378
imp 10379 89
* 1 10376
+ 10381 6
= 475 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10380 10387
imp 10388 89
imp 561 10389
= 7 10376
imp 10391 89
all 10392
imp 10393 89
+ 10381 5
= 475 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10394 10400
imp 10401 89
imp 563 10402
imp 10403 89
imp 10390 10404
imp 10405 89
imp 3069 10406
imp 10374 10407
* 382 475
s 10409
= 381 10410
imp 10411 89
all 10412
imp 10413 89
* 1 10410
+ 10415 6
= 512 10416
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 10414 10421
imp 10422 89
imp 379 10423
= 7 10410
imp 10425 89
all 10426
imp 10427 89
+ 10415 5
= 512 10429
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 10428 10434
imp 10435 89
imp 399 10436
imp 10437 89
imp 10424 10438
imp 10439 89
imp 841 10440
imp 1951 10441
all 10442
spec 10443 5 1029
spec 10408 1 10444
= 3298 1096
imp 10446 89
all 10447
imp 10448 89
imp 3318 1798
imp 3603 10450
spec 1811 475 1812
spec 10451 476 10452
mp 516 10453 1029
spec 102 475 1029
mp 10449 10454 10455
mp 1839 10445 10456
mp 985 10457 1029
intro 10458
intro 10459
gen 10460
gen 10461
mp 10363 1029 10462
mp 10234 10463 1029
intro 10464
mp 10365 10370 10465
intro 10466
mp 10368 10369 10467
intro 10468
mp 10314 10315 10469
intro 10470
mp 1147 1029 10471
* 1843 17
s 10473
= 381 10474
imp 10475 89
all 10476
imp 10477 89
* 1 10474
+ 10479 6
= 112 10480
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 10478 10485
imp 10486 89
= 224 10474
imp 10488 89
all 10489
imp 10490 89
+ 10479 127
= 112 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 10491 10497
imp 10498 89
* 1878 112
s 10500
= 1095 10501
imp 10502 89
all 10503
imp 10504 89
* 1 10501
+ 10506 225
= 127 10507
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
imp 10505 10512
imp 10513 89
= 7 10501
imp 10515 89
all 10516
imp 10517 89
+ 10506 5
= 127 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 10518 10524
imp 10525 89
imp 10526 4209
imp 10514 10527
* 1931 127
s 10529
= 169 10530
imp 10531 89
all 10532
imp 10533 89
* 1 10530
+ 10535 17
= 225 10536
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
imp 10534 10541
imp 10542 89
= 7 10530
imp 10544 89
all 10545
imp 10546 89
+ 10535 5
= 225 10548
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
imp 10547 10553
imp 10554 89
imp 10555 104
imp 10543 10556
all 10557
imp 3069 104
imp 3057 10559
all 10560
all 10561
= 512 314
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
imp 312 10567
imp 10568 89
= 512 326
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
imp 325 10574
imp 10575 89
imp 10576 104
imp 10569 10577
all 10578
all 10579
all 10580
spec 339 17 1029
spec 10581 5 10582
spec 10562 223 10583
spec 10558 112 10584
spec 10528 193 10585
mp 10499 10586 1029
imp 9907 10487
= 7 10474
imp 10589 89
all 10590
imp 10591 89
+ 10479 5
= 112 10593
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 10592 10598
imp 10599 89
imp 9909 10600
imp 10601 89
imp 10588 10602
= 1095 226
imp 10604 89
all 10605
imp 10606 89
= 1994 476
imp 10608 89
all 10609
imp 10610 89
* 476 112
s 10612
= 7 10613
imp 10614 89
all 10615
imp 10616 89
* 1 10613
+ 10618 5
= 127 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10617 10624
imp 10625 89
= 381 10501
imp 10627 89
all 10628
imp 10629 89
+ 10506 6
= 127 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10630 10636
imp 10637 89
imp 2070 10638
imp 2085 10526
imp 10640 89
imp 10639 10641
imp 10642 89
imp 10626 10643
imp 10611 10644
imp 1839 10360
all 10646
spec 10647 127 1029
spec 10645 1 10648
spec 92 223 1029
mp 10607 10649 10650
mp 10234 10651 1029
mp 10588 1029 1029
intro 10653
intro 10654
mp 10603 10652 10655
intro 10656
dne 10657
mp 9907 10658 1029
mp 10487 10587 10659
intro 10660
mp 10209 1029 10661
spec 10528 1 10585
mp 10499 10663 1029
mp 10601 1029 1029
intro 10665
intro 10666
mp 10603 10652 10667
intro 10668
dne 10669
mp 9909 10670 1029
mp 10600 10664 10671
intro 10672
mp 10211 10662 10673
intro 10674
mp 10214 10472 10675
intro 10676
mp 10217 10256 10677
intro 10678
mp 10255 1029 10679
intro 10680
gen 10681
mp 10236 10243 10682
intro 10683
dne 10684
intro 10685
mp 499 1029 1029
intro 10687
intro 10688
mp 501 1029 10689
intro 10690
dne 10691
mp 499 10686 10692
intro 10693
mp 483 1029 1029
intro 10695
intro 10696
mp 501 1029 10697
intro 10698
dne 10699
mp 483 10694 10700
intro 10701
mp 502 1029 1029
intro 10703
intro 10704
mp 504 1029 10705
intro 10706
dne 10707
mp 502 10702 10708
intro 10709
mp 504 1029 2959
intro 10711
dne 10712
mp 356 10710 10713
intro 10714
mp 505 10715 1029
mp 10220 1029 10716
intro 10717
gen 10718
mp 507 1029 10719
intro 10720
dne 10721
mp 10207 1029 10722
intro 10723
gen 10724
mp 510 1029 10725
intro 10726
dne 10727
intro 10728
gen 10729
gen 10730
mp 576 10206 10731
intro 10732
imp 301 89
all 10734
+ 789 5
= 10736 17
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
imp 325 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
* 193 5
spec 462 10747 1029
spec 10746 17 10748
imp 333 89
all 10750
imp 10751 89
spec 10750 1 1029
= 10736 225
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
imp 325 10758
imp 10759 89
imp 10760 333
* 719 1
+ 10762 5
= 10763 475
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 1909 10768
imp 10769 89
imp 10770 1918
all 10771
= 294 512
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 283 10777
imp 10778 89
= 512 285
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 283 10784
imp 10785 89
imp 10779 10786
all 10787
all 10788
spec 467 112 1029
spec 10789 17 10790
spec 10772 5 10791
spec 10761 1 10792
mp 301 10793 1029
mp 292 10753 10794
intro 10795
mp 10752 1029 10796
intro 10797
gen 10798
mp 10735 10749 10799
intro 10800
dne 10801
gen 10802
gen 10803
gen 10804
mp 474 10733 10805
intro 10806
mp 283 1029 1029
intro 10808
intro 10809
mp 300 1029 10810
intro 10811
dne 10812
mp 283 1029 10813
mp 298 1029 1029
intro 10815
intro 10816
mp 300 1029 10817
intro 10818
dne 10819
spec 316 1 1029
= 225 1
+ 4493 17
= 10823 42
= 789 313
spec 66 279 1029
spec 10825 1 10826
refl 294
law 10828
subst 10824 293 284 10827 10829
= 1 10823
subst 10831 294 127 1029 10829
subst 10822 294 285 10830 10832
mp 286 10821 10833
intro 10834
mp 318 1029 10835
intro 10836
gen 10837
mp 297 10820 10838
intro 10839
dne 10840
mp 289 10814 10841
intro 10842
intro 10843
gen 10844
gen 10845
gen 10846
gen 10847
mp 468 10807 10848
intro 10849
= 264 168
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 263 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 461 10860
all 10861
= 7 168
imp 10863 89
all 10864
imp 10865 89
+ 8488 5
= 10867 0
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
imp 10866 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
ind 461
+ 58 0
= 10879 0
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 450 10884
imp 10885 89
spec 10875 0 1029
* 193 0
+ 10888 0
= 10889 0
spec 10881 0 1029
* 6 0
+ 10892 0
= 10893 1
mul0 193
law 10895
add0 10888
law 10897
subst 10894 10888 0 10896 10898
mp 10890 10891 10899
intro 10900
mp 10883 9326 10901
intro 10902
mp 10886 10887 10903
intro 10904
mp 10877 10878 10905
+ 234 5
= 10907 246
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 6773 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
mp 455 1029 1029
intro 10918
intro 10919
mp 457 1029 10920
intro 10921
dne 10922
+ 7894 5
= 10924 223
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 6864 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
= 6 246
imp 10935 89
= 2223 223
imp 10937 89
all 10938
imp 10939 89
+ 234 168
= 10941 246
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10940 10946
imp 10947 89
spec 10932 6 1029
imp 7718 89
= 2228 5
imp 10951 89
all 10952
imp 10953 89
imp 10950 10954
imp 1798 10955
spec 210 6 1029
spec 10956 246 10957
mp 3767 10958 1029
mp 10936 10959 1029
mp 10940 1029 10960
+ 251 6
= 10962 168
spec 10943 1 1029
+ 231 168
= 10965 1
s 264
+ 231 17
s 10968
= 10969 193
refl 10967
law 10971
subst 10970 264 17 1029 10972
addS 251 5
law 10974
subst 10966 10967 168 10973 10975
mp 10963 10964 10976
intro 10977
mp 10945 10961 10978
intro 10979
mp 10948 10949 10980
intro 10981
mp 10934 1029 10982
intro 10983
+ 234 0
= 10985 246
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 4613 10990
imp 10991 89
spec 10932 0 1029
spec 450 112 1029
mp 4613 1029 10994
* 246 193
+ 10996 0
= 10997 168
spec 10987 193 1029
* 223 6
+ 11000 0
= 11001 1
+ 251 246
+ 231 223
= 11004 1
+ 64 1
+ 64 168
= 11006 11007
= 1 223
subst 9404 6 246 1029 9635
refl 246
law 11011
subst 11009 246 6 11010 11012
+ 58 6
refl 11014
law 11015
subst 11008 6 246 11013 11016
subst 11005 10962 168 10976 11017
mulS 246 1
law 11019
add0 10996
law 11021
subst 11002 10996 11003 11020 11022
subst 11002 11003 168 11018 11023
mp 10998 10999 11024
intro 11025
mp 10989 10995 11026
intro 11027
mp 10992 10993 11028
intro 11029
mp 10934 1029 11030
intro 11031
mp 10936 10984 11032
intro 11033
dne 11034
mp 10934 1029 11035
intro 11036
gen 11037
mp 454 10923 11038
intro 11039
dne 11040
intro 11041
mp 263 1029 1029
intro 11043
intro 11044
mp 457 1029 11045
intro 11046
dne 11047
mp 263 11042 11048
mp 10917 1029 11049
intro 11050
gen 11051
mp 460 1029 11052
intro 11053
dne 11054
intro 11055
gen 11056
mp 10862 10906 11057
gen 11058
mp 463 10850 11059
intro 11060
imp 97 450
spec 175 0 1029
spec 11062 1 11063
mp 97 11064 6755
gen 11065
mp 451 11061 11066
intro 11067
= 5 0
= 224 2184
imp 11070 89
all 11071
imp 11072 89
+ 2189 127
= 112 11074
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
imp 11073 11079
imp 11080 89
imp 2197 10210
imp 11081 11082
= 169 2146
imp 11084 89
all 11085
imp 11086 89
+ 2151 17
= 127 11088
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
imp 11087 11093
imp 11094 89
= 7 2146
imp 11096 89
all 11097
imp 11098 89
+ 2151 5
= 127 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
imp 11099 11105
imp 11106 89
imp 11107 104
imp 11095 11108
all 11109
= 475 314
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 312 11115
imp 11116 89
= 475 326
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 325 11122
imp 11123 89
imp 11124 104
imp 11117 11125
all 11126
all 11127
all 11128
spec 339 5 1029
spec 11129 1 11130
spec 337 0 11131
spec 11110 17 11132
spec 11083 0 11133
mp 432 11134 1029
mp 356 11135 1029
intro 11136
mp 432 1029 1029
intro 11138
intro 11139
mp 434 1029 11140
intro 11141
dne 11142
mp 432 11137 11143
intro 11144
mp 419 1029 1029
intro 11146
intro 11147
mp 434 1029 11148
intro 11149
dne 11150
mp 419 11145 11151
intro 11152
mp 435 1029 1029
intro 11154
intro 11155
mp 437 1029 11156
intro 11157
dne 11158
mp 435 11153 11159
intro 11160
mp 437 1029 2959
intro 11162
dne 11163
mp 356 11161 11164
intro 11165
mp 438 11166 1029
mp 1255 1029 11167
intro 11168
gen 11169
mp 440 1029 11170
intro 11171
dne 11172
mp 11069 1029 11173
intro 11174
gen 11175
mp 443 1029 11176
intro 11177
dne 11178
intro 11179
gen 11180
mp 446 11068 11181
intro 11182
+ 789 17
= 11184 225
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 312 11189
imp 11190 89
+ 4666 112
= 11192 475
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
imp 4474 11197
imp 11198 89
= 7 3829
imp 11200 89
all 11201
imp 11202 89
+ 4666 5
= 11204 475
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
imp 11203 11209
imp 11210 89
imp 11211 1148
imp 11199 11212
+ 4678 17
= 11214 512
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
imp 3864 11219
imp 11220 89
= 7 3860
imp 11222 89
all 11223
imp 11224 89
+ 4678 5
= 11226 512
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 11225 11231
imp 11232 89
imp 11233 104
imp 11221 11234
all 11235
= 252 928
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 250 11241
imp 11242 89
= 264 928
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
imp 263 11248
imp 11249 89
imp 11250 104
imp 11243 11251
all 11252
all 11253
spec 276 127 1029
spec 11254 278 11255
spec 11236 5 11256
spec 11213 1 11257
+ 3834 5
= 475 11259
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 11203 11264
imp 11265 89
imp 11266 11211
+ 4700 5
= 11268 512
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 832 11273
imp 11274 89
imp 841 11275
all 11276
= 928 285
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 283 11282
imp 11283 89
= 294 928
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
imp 283 11289
imp 11290 89
imp 11284 11291
all 11292
all 11293
spec 305 127 1029
spec 11294 112 11295
spec 11277 17 11296
spec 11267 5 11297
mp 321 11298 1029
mp 11191 11258 11299
spec 11267 1 11297
mp 333 11301 1029
mp 10760 11300 11302
intro 11303
intro 11304
gen 11305
gen 11306
gen 11307
gen 11308
gen 11309
mp 340 11183 11310
intro 11311
mp 291 1029 10810
intro 11313
dne 11314
mp 283 1029 11315
spec 11186 1 1029
= 10823 1
subst 11318 285 127 4411 10830
mp 295 11317 11319
intro 11320
mp 11188 1029 11321
intro 11322
gen 11323
mp 288 4401 11324
intro 11325
dne 11326
mp 298 11316 11327
intro 11328
intro 11329
gen 11330
gen 11331
gen 11332
gen 11333
mp 306 11312 11334
intro 11335
imp 236 89
all 11337
= 232 10968
= 5054 1318
= 127 112
imp 11340 11341
= 5284 13
= 225 5
imp 11343 11344
all 11345
spec 46 112 1029
spec 11346 17 11347
spec 11342 231 11348
+ 8356 127
= 11350 1
= 475 1
+ 7894 112
+ 8356 112
= 11353 11354
imp 665 1148
imp 121 11356
spec 214 5 1029
spec 11357 1 11358
= 420 226
imp 11360 89
all 11361
imp 11362 89
= 224 476
imp 11364 89
all 11365
imp 11366 89
+ 520 112
= 11368 475
+ 7894 127
= 11370 475
imp 11371 204
imp 11369 11372
imp 11367 11373
= 1095 1096
imp 11375 89
all 11376
imp 11377 89
+ 1037 127
= 11379 512
* 476 1
+ 11381 225
= 11382 512
imp 11383 204
imp 11380 11384
imp 11378 11385
all 11386
= 1994 1159
imp 11388 89
all 11389
imp 11390 89
+ 1097 225
= 11392 928
* 1096 1
+ 11394 17
= 11395 928
imp 11396 204
imp 11393 11397
imp 11391 11398
all 11399
all 11400
= 224 1947
imp 11402 89
all 11403
imp 11404 89
+ 1160 112
= 11406 961
* 1159 1
+ 11408 17
= 11409 961
imp 11410 204
imp 11407 11411
imp 11405 11412
all 11413
all 11414
all 11415
= 232 1151
= 235 1151
imp 11418 204
imp 11417 11419
imp 230 11420
all 11421
all 11422
all 11423
all 11424
spec 244 225 1029
spec 11425 127 11426
spec 11416 17 11427
spec 11401 112 11428
spec 11387 1 11429
spec 11374 5 11430
mp 11363 11431 1029
mp 236 11432 1029
mp 233 11433 1029
mp 108 11359 11434
= 1095 476
imp 11436 89
all 11437
imp 11438 89
= 11350 475
= 11353 475
imp 11441 665
imp 11440 11442
imp 11439 11443
= 1994 1096
imp 11445 89
all 11446
imp 11447 89
+ 1037 225
= 11449 512
+ 11381 127
= 11451 512
imp 11452 204
imp 11450 11453
imp 11448 11454
all 11455
= 2027 1159
imp 11457 89
all 11458
imp 11459 89
+ 1097 475
= 11461 928
imp 11462 11397
imp 11460 11463
all 11464
all 11465
spec 11416 112 11427
spec 11466 17 11467
spec 11456 5 11468
spec 11444 1 11469
mp 230 11470 1029
mp 233 11471 1029
mp 236 11472 1029
mp 204 11435 11473
subst 373 5 1 11474 2631
subst 1348 1 5 11475 1377
refl 10968
law 11477
subst 11355 5 1 11476 11478
= 1 11368
refl 235
law 11481
subst 11480 235 225 1029 11482
subst 11352 235 10968 11479 11483
subst 11351 225 10968 11484 1029
mp 11339 11349 11485
mp 9985 1029 11486
intro 11487
gen 11488
mp 11338 1029 11489
intro 11490
dne 11491
mp 37 1029 11492
intro 11493
gen 11494
mp 255 1029 11495
intro 11496
dne 11497
intro 11498
mp 268 1029 1029
intro 11500
intro 11501
mp 270 1029 11502
intro 11503
dne 11504
mp 268 11499 11505
intro 11506
mp 270 1029 11045
intro 11508
dne 11509
mp 263 11507 11510
intro 11511
mp 271 11512 1029
intro 11513
mp 256 1029 1029
intro 11515
intro 11516
mp 258 1029 11517
intro 11518
dne 11519
mp 256 11514 11520
intro 11521
mp 250 1029 1029
intro 11523
intro 11524
mp 258 1029 11525
intro 11526
dne 11527
mp 250 11522 11528
intro 11529
mp 259 11530 1029
intro 11531
intro 11532
gen 11533
gen 11534
gen 11535
gen 11536
mp 277 11336 11537
intro 11538
s 11350
+ 11540 1
= 11541 11350
imp 11542 89
all 11543
imp 11544 89
spec 181 232 1029
+ 11368 1
= 11547 11350
imp 11548 89
all 11549
imp 11550 89
= 11541 11368
imp 11552 89
all 11553
imp 11554 89
+ 10612 225
s 11556
+ 11557 1
* 476 17
+ 11559 127
= 11558 11560
imp 11561 89
all 11562
imp 11563 89
+ 11560 1
= 11565 5
imp 11566 89
all 11567
imp 11568 89
= 11558 5
imp 11570 89
all 11571
imp 11572 89
imp 11569 11573
imp 11564 11574
* 1096 127
+ 11576 475
s 11577
+ 11578 1
= 11579 17
imp 11580 89
all 11581
imp 11582 89
= 11579 5
imp 11584 89
all 11585
imp 11586 89
imp 108 11587
imp 11583 11588
all 11589
s 232
spec 125 11591 1029
spec 11590 235 11592
spec 11575 232 11593
+ 8356 226
+ 11595 1
= 11596 11368
imp 11597 89
all 11598
imp 11599 89
= 11541 11595
imp 11601 89
all 11602
imp 11603 89
+ 10612 476
= 11558 11605
imp 11606 89
all 11607
imp 11608 89
+ 11605 1
= 11610 5
imp 11611 89
all 11612
imp 11613 89
imp 11614 11573
imp 11609 11615
spec 11590 11004 11592
spec 11616 235 11617
+ 8356 223
+ 11619 1
= 11620 11595
imp 11621 89
all 11622
imp 11623 89
= 11541 11619
imp 11625 89
all 11626
imp 11627 89
+ 10612 226
= 11558 11629
imp 11630 89
all 11631
imp 11632 89
+ 11629 1
= 11634 5
imp 11635 89
all 11636
imp 11637 89
imp 11638 11573
imp 11633 11639
+ 231 246
spec 11590 11641 11592
spec 11640 11004 11642
= 11591 11641
= 11540 1
imp 11645 11573
spec 110 11591 1029
spec 11646 11641 11647
= 1 11619
addS 231 112
law 11650
refl 11641
law 11652
subst 11649 11641 11591 11651 11653
mp 11644 11648 11654
mp 11628 11643 11655
+ 8356 1
= 11657 8356
imp 11658 89
all 11659
imp 11660 89
+ 10612 1
= 11662 10612
imp 11663 89
all 11664
imp 11665 89
= 1095 5
imp 11667 89
all 11668
imp 11669 89
+ 10612 5
= 11634 11671
imp 11672 89
all 11673
imp 11674 89
imp 11670 11675
imp 11666 11676
+ 11576 1
= 11678 11576
imp 11679 89
all 11680
imp 11681 89
+ 11576 17
+ 11683 1
+ 11576 5
= 11684 11685
imp 11686 89
all 11687
imp 11688 89
imp 108 11689
imp 11682 11690
all 11691
+ 2810 1
= 11693 112
imp 11694 89
all 11695
imp 11696 89
+ 2810 17
+ 11698 1
= 11699 135
imp 11700 89
all 11701
imp 11702 89
imp 108 11703
imp 11697 11704
all 11705
all 11706
spec 144 231 1029
spec 11707 231 11708
spec 11692 246 11709
spec 11677 223 11710
spec 92 231 1029
mp 11661 11711 11712
mp 230 11713 1029
mp 11624 11656 11714
mp 11604 11618 11715
+ 520 1
= 11717 11368
imp 11718 89
all 11719
imp 11720 89
= 11596 520
imp 11722 89
all 11723
imp 11724 89
= 11610 11559
imp 11726 89
all 11727
imp 11728 89
+ 11559 1
= 11730 5
imp 11731 89
all 11732
imp 11733 89
imp 11734 11614
imp 11729 11735
+ 11576 1096
+ 11737 1
= 11738 17
imp 11739 89
all 11740
imp 11741 89
= 11738 5
imp 11743 89
all 11744
imp 11745 89
imp 108 11746
imp 11742 11747
all 11748
spec 125 11004 1029
spec 11749 234 11750
spec 11736 235 11751
* 226 168
+ 11753 1
= 11754 520
imp 11755 89
all 11756
imp 11757 89
= 11596 11753
imp 11759 89
all 11760
imp 11761 89
* 476 246
= 11610 11763
imp 11764 89
all 11765
imp 11766 89
+ 11763 1
= 11768 5
imp 11769 89
all 11770
imp 11771 89
imp 11772 11614
imp 11767 11773
spec 11749 11000 11750
spec 11774 234 11775
= 11004 11000
= 11595 1
imp 11778 11614
spec 110 11004 1029
spec 11779 11000 11780
= 1 11753
mulS 223 5
law 11783
refl 11000
law 11785
subst 11782 11000 11004 11784 11786
mp 11777 11781 11787
mp 11762 11776 11788
= 11768 1037
imp 11790 89
all 11791
imp 11792 89
imp 1798 11793
imp 10611 11794
= 2027 1096
imp 11796 89
all 11797
imp 11798 89
* 1096 17
+ 11800 1
= 11801 1097
imp 11802 89
all 11803
imp 11804 89
imp 108 11805
imp 11799 11806
all 11807
= 2709 112
imp 11809 89
all 11810
imp 11811 89
* 1159 17
+ 11813 1
= 11814 148
imp 11815 89
all 11816
imp 11817 89
imp 108 11818
imp 11812 11819
all 11820
all 11821
spec 157 223 1029
spec 11822 223 11823
spec 11808 6 11824
spec 11795 1 11825
mp 10607 11826 10650
mp 186 11827 1029
mp 11758 11789 11828
mp 11725 11752 11829
= 235 235
spec 11719 17 1029
mp 11831 11832 11482
intro 11833
mp 11721 11830 11834
mp 11600 11716 11835
mp 11555 11594 11836
= 235 232
= 11368 1
imp 11839 11569
spec 110 235 1029
spec 11840 232 11841
= 1 11350
refl 232
law 11844
subst 11843 232 225 1029 11845
subst 11839 225 232 11846 1029
mp 11838 11842 11847
mp 11551 11837 11848
mp 11545 11546 11849
intro 11850
imp 204 89
spec 221 1 1029
spec 220 5 11853
mp 11852 11854 1029
mp 186 11851 11855
intro 11856
dne 11857
intro 11858
intro 11859
intro 11860
gen 11861
gen 11862
gen 11863
gen 11864
gen 11865
gen 11866
mp 245 11539 11867
intro 11868
imp 1348 89
spec 209 5 6985
imp 673 665
spec 206 5 1029
spec 11872 1 11873
mp 200 11874 1029
mp 204 11871 11875
spec 9534 1 9535
subst 1348 1 5 1029 1377
mp 104 11877 11878
mp 108 1029 11879
intro 11880
mp 11870 11876 11881
intro 11882
gen 11883
gen 11884
mp 222 11869 11885
intro 11886
spec 1811 1 1812
spec 6749 5 11888
spec 2575 1 2576
mp 108 11890 1029
mp 187 11891 1029
mp 186 11889 11892
mp 204 11893 1029
mp 1785 1786 11894
intro 11895
dne 11896
intro 11897
intro 11898
gen 11899
gen 11900
mp 215 11887 11901
intro 11902
mp 192 9266 1029
= 224 112
imp 11905 89
all 11906
imp 11907 89
spec 11906 1 1029
+ 223 5
= 11910 1
= 1 133
refl 135
law 11913
subst 11912 135 17 1029 11914
subst 555 17 135 11915 4925
= 11910 128
+ 51 1318
+ 112 193
+ 127 6
= 1 11920
= 11920 1
+ 112 341
+ 127 5270
= 11924 1
+ 51 113
+ 51 3361
= 11927 341
spec 5509 1 5510
refl 11926
law 11930
subst 11928 113 1318 11929 11931
+ 127 341
+ 51 128
= 11933 11934
spec 5521 51 5522
spec 11935 1 11936
subst 11925 11926 11918 11932 11937
= 11920 128
refl 11919
law 11940
subst 11939 193 341 7766 11941
subst 11922 11923 11918 11938 11942
subst 11921 11919 11918 11943 11941
+ 5914 1
+ 5251 5
= 11946 1
+ 5251 1
= 11948 11934
spec 7155 112 7156
spec 11949 1 11950
subst 11947 11926 11918 11932 11951
= 11910 13
refl 420
law 11954
subst 11953 246 5914 6137 11955
subst 11911 11945 11918 11952 11956
subst 11911 11918 11919 11944 11957
subst 11917 193 5 8505 11958
subst 11911 135 17 11916 11959
mp 6744 11909 11960
intro 11961
mp 11908 1029 11962
intro 11963
gen 11964
mp 196 11904 11965
intro 11966
dne 11967
mp 6747 1029 11968
intro 11969
= 112 113
= 1 1327
refl 1325
law 11973
subst 11972 1325 17 1331 11974
subst 11971 0 1 9271 11975
subst 10210 25 5 1029 11976
mp 37 1029 11977
intro 11978
dne 11979
mp 6747 1029 11980
intro 11981
mp 192 11970 11982
intro 11983
dne 11984
mp 6747 1029 11985
intro 11986
gen 11987
mp 107 1029 11988
intro 11989
dne 11990
intro 11991
intro 11992
gen 11993
gen 11994
mp 211 11903 11995
intro 11996
imp 186 89
= 8 168
imp 11999 89
all 12000
imp 12001 89
imp 11998 12002
all 12003
imp 206 12004
all 12005
imp 97 89
imp 12007 9299
all 12008
ind 206
mp 97 1029 6755
intro 12011
dne 12012
intro 12013
gen 12014
mp 12009 12010 12015
= 25 246
imp 12017 89
all 12018
imp 12019 89
spec 175 1 1029
spec 174 17 12021
imp 9361 710
spec 12023 1 1029
= 224 6
imp 12025 89
all 12026
imp 12027 89
imp 874 12028
spec 175 17 1029
spec 12029 1 12030
mp 121 12031 1029
subst 1808 193 5 8505 12032
mp 6747 1029 12033
intro 12034
mp 673 12024 12035
mp 665 12022 12036
subst 9357 193 5 8505 12037
mp 12020 1029 12038
intro 12039
gen 12040
mp 196 11904 12041
intro 12042
dne 12043
mp 12002 1029 12044
intro 12045
spec 97 6 1029
subst 9282 0 1 9271 12047
mp 12002 1029 12048
intro 12049
mp 192 12046 12050
intro 12051
dne 12052
intro 12053
gen 12054
intro 12055
gen 12056
mp 12006 12016 12057
mp 207 11997 12058
intro 12059
= 193 0
imp 12061 89
= 6 193
imp 12063 89
all 12064
imp 12065 89
imp 12062 12066
imp 198 12067
all 12068
= 0 0
imp 12070 89
= 0 193
imp 12072 89
all 12073
imp 12074 89
imp 12071 12075
ind 198
mp 12070 1029 1311
intro 12078
dne 12079
intro 12080
mp 12076 12077 12081
= 193 193
spec 12064 1 1029
refl 193
law 12085
mp 12083 12084 12086
intro 12087
intro 12088
intro 12089
gen 12090
mp 12069 12082 12091
mp 199 12060 12092
intro 12093
mp 186 11889 1029
spec 110 1 1029
spec 109 5 12096
subst 373 5 1 1029 2631
mp 1348 12097 12098
mp 204 12095 12099
mp 1785 1786 12100
intro 12101
intro 12102
gen 12103
gen 12104
mp 190 12094 12105
intro 12106
nz 1
law 12108
+ 5 193
= 12110 7723
+ 1 6
= 12112 1762
= 6 0
imp 12113 12114
+ 1 168
= 12116 13
= 168 5
imp 12117 12118
all 12119
spec 46 193 1029
spec 12120 0 12121
spec 12115 5 12122
+ 17 6
= 12124 1
= 1 1325
refl 7723
law 12127
subst 12126 7723 5 7727 12128
subst 7703 5 7723 12129 1029
+ 17 5270
= 12131 1
+ 17 341
= 12133 7712
spec 5362 51 5363
spec 12134 1 12135
subst 12132 6603 7700 7710 12136
= 12124 25
refl 12110
law 12139
subst 12138 193 341 7766 12140
subst 12125 6602 7700 12137 12141
subst 12125 7700 7 7742 12142
subst 12125 7 7723 12130 12143
mp 12111 12123 12144
mp 12061 12109 12145
mp 89 1029 12146
intro 12147
gen 12148
mp 179 1029 12149
intro 12150
dne 12151
intro 12152
gen 12153
mp 182 12107 12154
intro 12155
spec 9645 1 1029
+ 246 5
= 12158 193
= 1 135
refl 25
law 12161
subst 12160 25 5 1029 12162
subst 373 5 25 12163 2631
= 12158 1
+ 51 42
s 25
s 135
= 1 12168
= 12168 1
+ 42 51
+ 5 112
+ 12172 51
= 12173 1
+ 1 1248
spec 6604 17 6606
+ 1 1317
+ 5 1322
= 12178 8
refl 12177
law 12180
subst 12179 1317 1248 1321 12181
+ 12172 1
= 12183 5360
spec 22 17 5050
spec 12184 51 12185
subst 12174 12177 12175 12182 12186
subst 12174 12175 12166 12176 12187
s 42
= 1 12173
+ 42 0
s 12191
+ 12172 0
s 12193
= 12194 193
add0 42
law 12196
refl 12192
law 12198
subst 12195 12191 42 12197 12199
addS 42 0
law 12201
subst 12174 12192 12189 12200 12202
refl 12171
law 12204
subst 12190 12171 12189 12203 12205
= 12168 193
spec 1319 1 1320
refl 12167
law 12209
subst 12207 25 42 12208 12210
subst 12170 12189 12171 12206 12211
subst 12170 12171 12166 12188 12212
subst 12169 12167 12166 12213 12210
+ 5914 5
= 12215 1
+ 51 135
= 12217 341
refl 7712
law 12219
subst 12218 25 42 12208 12220
= 11945 11926
spec 7155 17 7156
spec 12222 1 12223
subst 12216 7712 12166 12221 12224
= 12158 13
refl 169
law 12227
subst 12226 168 1248 1341 12228
subst 12165 7711 12166 12225 12229
subst 12165 12166 12167 12214 12230
subst 12159 25 5 12164 12231
mp 170 12157 12232
intro 12233
mp 9647 1029 12234
intro 12235
gen 12236
mp 107 1029 12237
intro 12238
dne 12239
intro 12240
gen 12241
gen 12242
mp 176 12156 12243
intro 12244
spec 130 1 1029
+ 113 5
= 12247 18
= 5837 113
= 3361 112
imp 12249 12250
= 3225 8
= 3224 5
imp 12252 12253
all 12254
spec 40 113 1029
spec 12255 17 12256
spec 12251 5 12257
+ 3361 17
= 12259 1
+ 1 12172
+ 133 5
= 1 12262
= 12262 1
+ 17 127
+ 12265 5
= 12266 1
+ 5 1318
spec 32 112 5378
+ 17 3361
= 12270 25
refl 5360
law 12272
subst 12271 113 1318 11929 12273
+ 12265 1
+ 17 128
= 12275 12276
spec 5007 112 5008
spec 12277 1 12278
subst 12267 5360 12268 12274 12279
subst 12267 12268 12261 12269 12280
= 12262 13
spec 5509 5 5510
refl 159
law 12284
subst 12282 135 12172 12283 12285
subst 12264 12183 12261 12281 12286
subst 12263 159 12261 12287 12285
+ 1318 5
+ 5 127
+ 12290 17
= 12291 1
+ 1 135
+ 5 133
= 12294 8
refl 12293
law 12296
subst 12295 135 12172 12283 12297
+ 12290 1
= 12299 5530
spec 22 112 5050
spec 12300 5 12301
subst 12292 12293 12261 12298 12302
= 12259 42
refl 12247
law 12305
subst 12304 113 1318 11929 12306
subst 12260 12289 12261 12303 12307
subst 12260 12261 159 12288 12308
subst 12260 159 18 1029 12309
mp 12248 12258 12310
mp 114 12246 12311
intro 12312
mp 132 1029 12313
intro 12314
gen 12315
mp 162 1029 12316
intro 12317
dne 12318
intro 12319
gen 12320
gen 12321
gen 12322
mp 167 12245 12323
intro 12324
* 225 112
+ 12326 1
= 12327 146
imp 12328 89
all 12329
imp 12330 89
* 475 127
+ 12332 1
= 12333 12326
imp 12334 89
all 12335
imp 12336 89
+ 5745 5616
+ 12326 12338
= 12339 146
spec 12335 12338 1029
+ 5770 64
+ 12332 12342
= 12343 6260
= 1 4888
refl 794
law 12346
subst 12345 794 127 1029 12347
subst 4408 127 794 12348 4410
* 4888 5
+ 5770 12350
+ 12332 12351
* 4888 1
= 12352 12353
= 1 3361
refl 113
law 12356
subst 12355 113 17 1029 12357
subst 555 17 113 12358 4925
= 12352 1
+ 5745 5885
+ 4931 12361
+ 64 12362
* 794 113
* 4888 3361
= 1 12365
= 12365 1
+ 5 225
* 12368 1318
+ 17 475
* 12370 12290
= 12371 1
+ 64 5745
+ 4931 5885
+ 12373 12374
+ 5769 5770
* 127 475
+ 4950 12377
+ 12376 12378
= 12379 1
+ 5745 12374
+ 64 12381
+ 5770 12378
+ 5769 12383
= 12384 5788
+ 5770 4977
+ 4950 7140
= 12386 12387
spec 8175 4931 8176
spec 12388 5885 12389
refl 12382
law 12391
subst 12385 12381 12362 12390 12392
+ 12376 1
+ 5769 7140
= 12394 12395
spec 5905 5745 5906
spec 12396 12374 12397
subst 12380 12382 12363 12393 12398
* 5 1318
* 225 1318
+ 12400 12401
* 17 12290
* 475 12290
+ 12403 12404
= 12405 1
+ 12373 12401
+ 12376 12404
= 12408 12394
= 12404 1
+ 5267 12326
+ 5589 12332
= 12412 1
+ 4931 12326
+ 4950 12332
= 12415 4977
spec 5596 112 5597
refl 12414
law 12418
subst 12416 12326 5885 12417 12419
+ 1 12332
= 12412 12421
refl 12411
law 12423
subst 12422 5267 4931 5598 12424
subst 12413 12414 12374 12420 12425
* 475 8
+ 5589 5595
= 12427 12428
* 512 8
* 512 5
+ 12431 8319
= 12430 12432
all 12433
spec 74 225 1029
spec 12434 1 12435
spec 12429 112 12436
subst 12410 12411 12374 12426 12437
refl 12407
law 12439
subst 12409 12401 12374 12438 12440
+ 1 12404
= 12405 12442
= 12403 1
+ 59 5745
+ 69 5770
= 12446 8012
refl 12445
law 12448
subst 12447 59 64 7200 12449
spec 5119 1 5120
spec 72 112 12451
subst 12444 12445 12373 12450 12452
refl 12402
law 12454
subst 12443 12400 12373 12453 12455
subst 12406 12407 12375 12441 12456
* 12370 1
+ 70 5595
= 12458 12459
* 135 1
+ 639 59
= 12461 12462
all 12463
spec 80 5 1029
spec 12464 225 12465
spec 12460 1318 12466
subst 12372 12402 12375 12457 12467
subst 12372 12375 12363 12399 12468
* 12368 113
* 12370 3361
= 12471 12458
refl 12470
law 12473
subst 12472 113 1318 11929 12474
* 1 3361
= 12365 12476
spec 5213 5 5214
refl 12364
law 12479
subst 12477 794 12368 12478 12480
subst 12367 12470 12369 12475 12481
subst 12367 12369 12363 12469 12482
subst 12366 12364 12363 12483 12480
+ 4931 5745
+ 64 12485
+ 5885 12486
+ 4950 5770
+ 5769 12488
+ 12377 12489
= 12490 1
+ 5885 12485
+ 64 12492
+ 12377 12488
+ 5769 12494
= 12495 5788
= 12494 1
+ 5885 5745
+ 4931 12498
+ 12377 5770
+ 4950 12500
= 12501 4977
+ 12377 1
+ 1 12377
= 12503 12504
spec 15 5885 1029
spec 12505 5745 12506
refl 12499
law 12508
subst 12502 12498 12361 12507 12509
+ 12377 4977
+ 4950 12503
= 12511 12512
* 225 512
+ 12514 8
+ 12514 1
+ 5 12516
= 12515 12517
all 12518
spec 34 5885 1029
spec 12519 4931 12520
spec 12513 5745 12521
subst 12497 12499 12362 12510 12522
refl 12493
law 12524
subst 12496 12492 12362 12523 12525
+ 12377 5788
+ 5769 12503
= 12527 12528
spec 12519 64 12520
spec 12529 12485 12530
subst 12491 12493 12363 12526 12531
* 794 1
+ 5745 12533
+ 5885 12534
+ 12377 12351
= 12536 12503
= 12351 1
+ 64 4931
+ 5745 12539
+ 5769 4950
+ 5770 12541
= 12542 1
+ 5745 4931
+ 64 12544
+ 5770 4950
+ 5769 12546
= 12547 5788
spec 8013 4931 8014
refl 12545
law 12550
subst 12548 12544 12485 12549 12551
+ 5770 5788
= 12553 12395
spec 8175 64 8176
spec 12554 4931 12555
subst 12543 12545 12486 12552 12556
= 12351 7140
= 12350 1
* 12368 1
* 12370 5
= 12561 1
+ 59 5267
+ 69 5589
= 12564 1
+ 64 5267
+ 5769 5589
= 12567 5788
refl 12566
law 12569
subst 12568 5267 4931 5598 12570
= 12564 5602
refl 12563
law 12573
subst 12572 59 64 7200 12574
subst 12565 12566 12539 12571 12575
spec 12460 1 12466
subst 12562 12563 12539 12576 12577
= 12350 64
refl 12533
law 12580
subst 12579 794 12368 12478 12581
subst 12559 12560 12539 12578 12582
refl 12534
law 12584
subst 12558 12533 12539 12583 12585
subst 12538 12540 12486 12557 12586
refl 12535
law 12588
subst 12537 12534 12486 12587 12589
+ 1 12351
= 12352 12591
+ 12326 12534
refl 12593
law 12594
subst 12592 12326 5885 12417 12595
subst 12360 12535 12487 12590 12596
subst 12360 12487 12363 12532 12597
subst 12360 12363 12364 12484 12598
subst 12354 113 17 12359 12599
subst 12344 794 127 12349 12600
mp 12340 12341 12601
intro 12602
mp 12337 1029 12603
intro 12604
gen 12605
mp 116 1029 12606
intro 12607
dne 12608
mp 12331 1029 12609
intro 12610
gen 12611
mp 131 1029 12612
intro 12613
dne 12614
intro 12615
intro 12616
gen 12617
gen 12618
gen 12619
gen 12620
mp 158 12325 12621
intro 12622
+ 225 112
+ 12624 1
= 12625 133
imp 12626 89
all 12627
imp 12628 89
+ 475 127
+ 12630 1
= 12631 12624
imp 12632 89
all 12633
imp 12634 89
+ 12624 8
= 12636 133
spec 12633 8 1029
+ 12630 18
= 12639 1318
+ 4888 1
= 12639 12641
= 12639 1
+ 112 225
+ 5 12644
+ 1 12645
+ 794 113
+ 4888 3361
= 1 12648
= 12648 1
+ 12368 1318
+ 12370 12290
= 12652 1
+ 1 12644
+ 5 12654
spec 32 12644 5378
+ 225 1318
+ 5 12657
+ 475 12290
+ 17 12659
= 12660 25
= 12659 1
+ 1 12624
+ 5 12630
= 12664 8
spec 5213 112 5214
refl 12663
law 12667
subst 12665 12624 12644 12666 12668
+ 475 8
+ 5 1281
= 12670 12671
+ 512 8
+ 5 3298
= 12673 12674
all 12675
spec 34 225 1029
spec 12676 1 12677
spec 12672 112 12678
subst 12662 12663 12654 12669 12679
refl 12658
law 12681
subst 12661 12657 12654 12680 12682
+ 12370 1
+ 17 1281
= 12684 12685
spec 5007 225 5008
spec 12686 1318 12687
subst 12653 12658 12655 12683 12688
subst 12653 12655 12646 12656 12689
+ 12368 113
+ 12370 3361
= 12692 12684
refl 12691
law 12694
subst 12693 113 1318 11929 12695
+ 1 3361
= 12648 12697
refl 12647
law 12699
subst 12698 794 12368 12478 12700
subst 12650 12691 12651 12696 12701
subst 12650 12651 12646 12690 12702
subst 12649 12647 12646 12703 12700
+ 12644 13
+ 127 475
+ 12706 5060
= 12707 1
+ 1 12368
+ 112 12709
+ 5 12370
+ 127 12711
= 12712 1
+ 112 12368
+ 1 12714
+ 127 12370
+ 5 12716
= 12717 8
+ 127 25
= 12719 12276
spec 5521 5 5522
spec 12720 225 12721
refl 12715
law 12723
subst 12718 12714 12645 12722 12724
spec 5531 12368 5532
subst 12713 12715 12646 12725 12726
+ 225 13
+ 112 12728
+ 475 5060
+ 127 12730
= 12731 128
= 12730 1
+ 1 794
+ 5 4888
= 12735 8
refl 12734
law 12737
subst 12736 794 12368 12478 12738
spec 12672 5 12678
subst 12733 12734 12709 12739 12740
refl 12729
law 12742
subst 12732 12728 12709 12741 12743
+ 12706 1
+ 127 1281
= 12745 12746
+ 794 1
= 12748 5518
all 12749
spec 23 112 1029
spec 12750 225 12751
spec 12747 13 12752
subst 12708 12729 12710 12744 12753
subst 12708 12710 12646 12727 12754
+ 12644 8
+ 12706 18
= 12757 12745
refl 12756
law 12759
subst 12758 8 13 5320 12760
+ 1 18
= 12639 12762
refl 12636
law 12764
subst 12763 12624 12644 12666 12765
subst 12643 12756 12705 12761 12766
subst 12643 12705 12646 12755 12767
subst 12643 12646 12647 12704 12768
subst 12642 113 17 12359 12769
subst 12640 794 127 12349 12770
mp 12637 12638 12771
intro 12772
mp 12635 1029 12773
intro 12774
gen 12775
mp 116 1029 12776
intro 12777
dne 12778
mp 12629 1029 12779
intro 12780
gen 12781
mp 131 1029 12782
intro 12783
dne 12784
intro 12785
intro 12786
gen 12787
gen 12788
gen 12789
gen 12790
mp 145 12623 12791
intro 12792
= 5529 17
spec 9557 8 1029
+ 225 18
= 12796 1
= 12796 13
= 1 3224
subst 12799 3361 112 1029 3368
subst 1539 112 3361 12800 1541
+ 1 12290
+ 3224 5
= 1 12803
= 12803 1
+ 3556 5
= 12806 1
+ 5 5054
spec 32 127 5378
+ 17 794
= 12810 25
spec 5285 1 5286
refl 5530
law 12813
subst 12811 128 5054 12812 12814
+ 3556 1
+ 17 1265
= 12816 12817
spec 5007 127 5008
spec 12818 1 12819
subst 12807 5530 12808 12815 12820
subst 12807 12808 12802 12809 12821
= 12803 13
spec 5285 5 5286
refl 5837
law 12825
subst 12823 3361 12290 12824 12826
subst 12805 12299 12802 12822 12827
subst 12804 5837 12802 12828 12826
+ 127 13
+ 225 5060
= 12831 1
+ 5 3224
= 12833 8
refl 12697
law 12835
subst 12834 3361 12290 12824 12836
all 12672
spec 34 127 1029
spec 12838 1 12839
spec 5520 5 12840
subst 12832 12697 12802 12837 12841
= 12796 1265
refl 5529
law 12844
subst 12843 8 13 5320 12845
subst 12797 12830 12802 12842 12846
subst 12797 12802 5837 12829 12847
subst 12798 3361 112 12801 12848
subst 12797 113 17 12359 12849
mp 12794 12795 12850
intro 12851
mp 9559 1029 12852
intro 12853
gen 12854
mp 116 1029 12855
intro 12856
dne 12857
mp 4556 1029 12858
intro 12859
gen 12860
mp 116 1029 12861
intro 12862
dne 12863
intro 12864
intro 12865
gen 12866
gen 12867
gen 12868
mp 126 12793 12869
intro 12870
= 7723 1
spec 106 0 1029
= 1325 1
subst 12874 5 1 1029 7727
mp 12872 12873 12875
intro 12876
intro 12877
gen 12878
gen 12879
mp 111 12871 12880
intro 12881
= 7748 193
spec 100 51 1029
= 1 6
subst 12885 193 341 7766 12086
subst 7752 341 193 12886 7750
mp 12883 12884 12887
intro 12888
gen 12889
mp 103 12882 12890
intro 12891
spec 95 1 1029
spec 3 1 1029
mp 3 12893 12894
intro 12895
gen 12896
mp 98 12892 12897
intro 12898
= 1762 1
spec 90 0 1029
mp 12900 12901 7756
intro 12902
gen 12903
mp 93 12899 12904
intro 12905
* 69 193
* 5 193
* 17 12908
= 12907 12909
imp 84 12910
all 12911
* 59 0
* 1 0
* 5 12914
= 12913 12915
ind 84
* 69 0
= 12918 1
* 5 0
* 17 0
= 12921 70
= 1 12920
mul0 1
law 12924
refl 12914
law 12926
subst 12923 12914 0 12925 12927
refl 12920
law 12929
subst 12922 0 12914 12928 12930
= 1 12921
mul0 5
law 12933
subst 12932 12920 0 12934 12930
subst 1302 12920 12915 12931 12935
mul0 59
law 12937
subst 12919 0 12915 12936 12938
mp 12916 12917 12939
* 695 6
= 12941 1
+ 82 69
* 695 5
+ 12944 695
= 12945 1
+ 83 69
+ 8427 695
= 12948 1
+ 59 5
* 17 12950
+ 69 17
* 112 12952
= 12953 639
* 17 6
= 1 12955
mulS 5 1
law 12957
refl 12908
law 12959
subst 12956 12908 12950 12958 12960
refl 12951
law 12962
subst 12954 12950 12908 12961 12963
= 1 12953
+ 69 1
* 112 12966
+ 8427 639
= 12967 12968
spec 5973 59 5974
spec 12969 5 12970
subst 12965 12951 12947 12971 12963
subst 12949 12951 12909 12964 12972
= 12945 7505
refl 12943
law 12975
subst 12974 82 83 1029 12976
subst 12946 12947 12909 12973 12977
mulS 69 1
law 12979
subst 12942 12943 12909 12978 12980
intro 12981
gen 12982
mp 12912 12940 12983
gen 12984
gen 12985
mp 87 12906 12986
intro 12987
+ 112 17
* 12989 5
= 12990 1
* 1 18
* 5 12989
= 12993 1
+ 7108 64
+ 5745 5769
= 12996 1
+ 70 64
+ 148 5769
+ 148 1
= 12999 13000
spec 66 1 1029
spec 65 5 13002
refl 12998
law 13004
subst 13001 64 59 13003 13005
+ 1 5769
= 12996 13007
spec 65 17 13002
refl 12995
law 13010
subst 13008 7108 70 13009 13011
subst 12997 12998 77 13006 13012
* 5 113
+ 5745 59
= 13014 13015
spec 73 17 5156
spec 13016 5 13017
subst 12994 12995 77 13013 13018
* 12989 1
* 1 12989
= 13020 13021
spec 66 18 1029
spec 13022 1 13023
subst 12991 12992 77 13019 13024
gen 13025
gen 13026
gen 13027
mp 81 12988 13028
intro 13029
* 17 12110
* 17 193
+ 69 13032
= 13031 13033
imp 72 13034
all 13035
* 5 1762
+ 59 12920
= 13037 13038
ind 72
* 17 7723
= 13041 1
= 69 1
+ 59 0
+ 69 0
= 13045 12966
refl 13044
law 13047
subst 13046 0 12920 12935 13048
= 1 13045
add0 59
law 13051
subst 13050 13044 59 13052 13048
subst 13043 13044 13038 13049 13053
= 13041 70
refl 13037
law 13056
subst 13055 1762 1 7756 13057
subst 13042 59 13038 13054 13058
mp 13039 13040 13059
* 112 12124
= 13061 1
* 17 9
s 18
* 112 13064
= 13065 1
+ 68 17
* 112 18
+ 13068 112
= 13069 1
+ 71 17
+ 695 148
+ 13072 112
= 13073 1
+ 70 17
+ 69 13075
+ 148 112
+ 695 13077
+ 695 1
= 13078 13079
* 112 6
= 1 13081
mulS 17 1
law 13083
refl 13032
law 13085
subst 13082 13032 13075 13084 13086
refl 13076
law 13088
subst 13080 13075 13032 13087 13089
+ 13072 1
+ 695 13000
= 13091 13092
+ 5740 5
+ 13094 1
+ 5740 8
= 13095 13096
all 13097
spec 23 69 1029
spec 13098 70 13099
spec 13093 17 13100
subst 13074 13076 13033 13090 13101
= 13069 1318
refl 13067
law 13104
subst 13103 68 71 1029 13105
subst 13070 13071 13033 13102 13106
mulS 17 8
law 13108
subst 13066 13067 13033 13107 13109
= 13061 639
addS 5 1
law 13112
refl 13031
law 13114
subst 13111 12110 9 13113 13115
subst 13062 13063 13033 13110 13116
intro 13117
gen 13118
mp 13036 13060 13119
gen 13120
gen 13121
mp 75 13030 13122
intro 13123
= 12908 10747
imp 65 13125
all 13126
= 12914 48
ind 65
= 12920 1
* 0 5
= 1 13131
spec 49 1 1029
refl 48
law 13134
subst 13132 48 0 13133 13135
subst 13130 0 48 13136 12925
mp 13128 13129 13137
= 12955 1
= 12952 1
+ 64 5
* 6 17
= 1 13142
spec 62 1 1029
spec 61 5 13144
refl 10747
law 13146
subst 13143 10747 13141 13145 13147
= 12952 42
refl 12950
law 13150
subst 13149 59 64 1029 13151
subst 13140 13141 10747 13148 13152
subst 13139 12950 10747 13153 12958
intro 13154
gen 13155
mp 13127 13138 13156
gen 13157
mp 67 13124 13158
intro 13159
* 6 193
+ 12908 193
= 13161 13162
imp 61 13163
all 13164
+ 12914 0
= 10888 13166
ind 61
= 10892 1
+ 12920 0
= 1 13170
add0 12914
law 13172
refl 13166
law 13174
subst 13171 13166 12914 13173 13175
subst 1302 12914 13166 13176 12928
subst 13169 0 13166 13177 10896
mp 13167 13168 13178
* 168 6
= 13180 1
+ 7977 168
= 13182 1
+ 60 6
+ 69 5
+ 13185 168
= 13186 1
+ 60 5
s 13188
+ 13185 17
s 13190
= 13191 1
+ 12950 1
s 13193
+ 12952 5
s 13195
= 13196 1
+ 12950 193
+ 12952 6
= 13199 12112
refl 13198
law 13201
subst 13200 12950 12908 12961 13202
= 1 13199
addS 12950 1
law 13205
subst 13204 13198 13194 13206 13202
subst 13197 13198 13162 13203 13207
= 13191 193
+ 13185 1
+ 12966 5
= 13210 13211
+ 777 1
+ 13079 5
= 13213 13214
all 13215
spec 29 59 1029
spec 13216 1 13217
spec 13212 5 13218
refl 13189
law 13220
subst 13209 13188 13193 13219 13221
subst 13192 13194 13162 13208 13222
addS 60 5
law 13224
subst 13187 13189 13162 13223 13225
= 13182 12116
subst 13227 58 60 1029 11016
subst 13183 13184 13162 13226 13228
mulS 6 1
law 13230
subst 13181 11014 13162 13229 13231
intro 13232
gen 13233
mp 13165 13179 13234
gen 13235
mp 63 13160 13236
intro 13237
* 51 193
= 13239 193
imp 56 13240
all 13241
= 1662 0
ind 56
mp 13243 13244 1742
* 51 6
= 13246 1
+ 55 51
+ 342 51
= 13249 1
+ 55 0
s 13251
+ 342 0
s 13253
= 13254 1
s 55
= 343 193
refl 13256
law 13258
subst 13257 55 1 1029 13259
= 13254 193
add0 55
law 13262
refl 13252
law 13264
subst 13261 13251 55 13263 13265
subst 13255 13256 193 13260 13266
addS 55 0
law 13268
subst 13250 13252 193 13267 13269
mulS 51 1
law 13271
subst 13247 13248 193 13270 13272
intro 13273
gen 13274
mp 13242 13245 13275
mp 57 13238 13276
intro 13277
= 5102 1
+ 12914 1
+ 12920 5
= 13281 1
= 13281 13
refl 13280
law 13284
subst 13283 12914 0 12925 13285
subst 13282 2 1 12894 13286
mulS 1 0
law 13288
subst 13279 13280 1 13287 13289
gen 13290
mp 54 13278 13291
intro 13292
* 0 193
= 13294 0
imp 49 13295
all 13296
* 0 0
= 13298 0
ind 49
mul0 0
law 13301
mp 13299 13300 13302
* 0 6
= 13304 1
+ 48 0
+ 13131 0
= 13307 1
add0 48
law 13309
subst 13308 48 0 1029 13310
mulS 0 1
law 13312
subst 13305 13306 0 13311 13313
intro 13314
gen 13315
mp 13297 13303 13316
mp 50 13293 13317
intro 13318
= 113 25
imp 13320 9985
= 128 8
= 127 5
imp 13322 13323
all 13324
spec 40 17 1029
spec 13325 5 13326
spec 13321 1 13327
= 135 1
= 12172 1
spec 14 5 7749
subst 13330 13 8 13331 1029
subst 13329 42 8 13332 12208
mp 36 13328 13333
intro 13334
gen 13335
gen 13336
gen 13337
mp 47 13319 13338
intro 13339
+ 17 193
= 13341 12110
imp 13342 37
imp 38 13343
all 13344
= 7723 1762
imp 13346 104
ind 38
subst 12874 1762 1 7756 1029
subst 1148 7723 1 13349 12129
intro 13350
mp 13347 13348 13351
= 12167 9
inj 25 8
law 13354
+ 112 6
= 13356 1
subst 13357 12110 9 13113 1029
= 1 13356
addS 17 1
law 13360
refl 13341
law 13362
subst 13359 13341 12167 13361 13363
subst 12170 13341 9 13358 13364
mp 13353 13355 13365
mp 36 1029 13366
intro 13367
intro 13368
gen 13369
mp 13345 13352 13370
gen 13371
gen 13372
mp 41 13340 13373
intro 13374
+ 112 18
= 13376 1
+ 12989 5
= 13378 1
+ 5060 1
+ 17 112
+ 13381 1
= 13382 5815
spec 5007 17 5008
spec 13383 1 13384
= 13378 13
spec 1319 5 1320
refl 19
law 13388
subst 13386 18 5060 13387 13389
subst 13379 13380 31 13385 13390
= 1 13378
+ 12989 1
= 13393 5814
spec 5839 5 5840
spec 13394 1 13395
subst 13392 19 20 13396 13389
subst 13377 19 31 13391 13397
gen 13398
gen 13399
gen 13400
mp 35 13375 13401
intro 13402
+ 17 13
+ 135 17
= 1 13405
spec 5839 1 5840
spec 5006 5 13407
refl 26
law 13409
subst 13406 26 13404 13408 13410
= 13376 113
refl 20
law 13413
subst 13412 8 13 5320 13414
subst 13377 13404 26 13411 13415
subst 13379 20 26 13416 13396
gen 13417
gen 13418
gen 13419
mp 30 13403 13420
intro 13421
+ 18 193
+ 17 12110
= 13423 13424
imp 21 13425
all 13426
+ 8 0
+ 5 1762
= 13428 13429
ind 21
+ 18 0
= 13432 1
= 18 25
= 1 7723
refl 1762
law 13436
subst 13435 1762 1 7756 13437
refl 8
law 13439
subst 13434 1 1762 13438 13440
add0 8
law 13442
subst 13433 8 13429 13441 13443
mp 13430 13431 13444
+ 12989 6
= 13446 1
s 19
s 13378
= 13449 1
s 20
s 13376
= 13452 1
+ 17 9
+ 112 13064
= 13455 113
= 1 12124
subst 13457 12110 9 13113 12140
refl 13454
law 13459
subst 13456 9 12110 13458 13460
= 1 13455
addS 17 8
law 13463
subst 13462 13454 13451 13464 13460
subst 13453 13454 13424 13461 13465
= 13449 193
refl 13448
law 13468
subst 13467 19 20 1029 13469
subst 13450 13451 13424 13466 13470
addS 18 1
law 13472
subst 13447 13448 13424 13471 13473
intro 13474
gen 13475
mp 13427 13445 13476
gen 13477
gen 13478
mp 24 13422 13479
intro 13480
= 12110 7695
imp 14 13482
all 13483
= 1762 2
ind 14
+ 0 5
= 1 13487
refl 2
law 13489
subst 13488 2 1 12894 13490
subst 12872 1 2 13491 7756
mp 13485 13486 13492
= 13064 1
s 13
= 1 7698
spec 11 1 1029
spec 10 5 13497
subst 13496 7695 13495 13498 7768
= 13064 193
refl 9
law 13501
subst 13500 8 13 1029 13502
subst 13494 13495 7695 13499 13503
subst 12125 9 7695 13504 13113
intro 13505
gen 13506
mp 13484 13493 13507
gen 13508
mp 16 13481 13509
intro 13510
+ 6 193
s 12110
= 13512 13513
imp 10 13514
all 13515
+ 193 0
= 13517 7753
ind 10
+ 6 0
= 13520 1
subst 12063 1 1762 13438 12086
add0 193
law 13523
subst 13521 193 7753 13522 13524
mp 13518 13519 13525
+ 168 6
= 13527 1
s 7
s 7701
= 13530 1
s 9
s 13064
= 13533 193
refl 13532
law 13535
subst 13534 9 12110 13458 13536
= 13530 193
refl 13529
law 13539
subst 13538 7 9 1029 13540
subst 13531 13532 13513 13537 13541
addS 6 1
law 13543
subst 13528 13529 13513 13542 13544
intro 13545
gen 13546
mp 13516 13526 13547
gen 13548
mp 12 13511 13549
intro 13550
+ 0 193
= 13552 193
imp 3 13553
all 13554
= 1759 0
ind 3
mp 13556 13557 1761
+ 0 6
= 13559 1
s 2
s 13487
= 13562 193
refl 13561
law 13564
subst 13563 2 1 1029 13565
addS 0 1
law 13567
subst 13560 13561 193 13566 13568
intro 13569
gen 13570
mp 13555 13558 13571
mp 4 13551 13572"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n1 = 0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (n2 = n3)))))))) :=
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
